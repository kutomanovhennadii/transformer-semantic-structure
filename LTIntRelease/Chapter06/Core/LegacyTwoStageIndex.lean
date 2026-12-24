/- Formation and reuse of semantic structures.
In the paper: Appendix G.5.
Related paper statements: Proposition 844. -/
import LTIntRelease.Chapter06.Core.LegacyIndexAttention

import Mathlib.Data.Nat.Log

namespace LTIntRelease.LTInt.P05

open Finset LTIntRelease.LTabs.A04 LTIntRelease.LTInt.P01

open scoped BigOperators

noncomputable section

def indexCodeWidth (n : ℕ) : ℕ := Nat.clog 2 n

def indexCode (n : ℕ) : Fin n ↪ (Fin (indexCodeWidth n)→Bool) := by
  classical
  have hc : n≤Fintype.card (Fin (indexCodeWidth n)→Bool) := by
    simpa [Fintype.card_fun,indexCodeWidth] using Nat.le_pow_clog (by decide : 1<2) n
  let e := Fintype.equivFin (Fin (indexCodeWidth n)→Bool)
  exact ⟨fun u=>e.symm (Fin.castLE hc u),by
    intro u v h
    apply Fin.ext
    exact (show (Fin.castLE hc u).val = (Fin.castLE hc v).val from congrArg Fin.val (e.symm.injective h))⟩

def jointIndexCode (n : ℕ) (u v : Fin n) :
    Sum (Fin (indexCodeWidth n)) (Fin (indexCodeWidth n))→Bool :=
  Sum.elim (indexCode n u) (indexCode n v)

theorem joint_index_injective (n : ℕ) :
    Function.Injective (fun a : Fin n×Fin n=>jointIndexCode n a.1 a.2) := by
  intro a b h
  apply Prod.ext
  · apply (indexCode n).injective
    funext i
    exact congrFun h (.inl i)
  · apply (indexCode n).injective
    funext i
    exact congrFun h (.inr i)

abbrev IndexToken (n : ℕ) := Tok (IndexObj n) (IndexBase n)

def firstRoleFeature {n : ℕ} (t : IndexToken n)
    (i : Fin (indexCodeWidth n)) : ℝ :=
  match t with
  | .name (.a u) => addressSign (indexCode n u i)
  | _ => 0

def secondRoleFeature {n : ℕ} (t : IndexToken n)
    (i : Fin (indexCodeWidth n)) : ℝ :=
  match t with
  | .base (.inr v) => addressSign (indexCode n v i)
  | _ => 0

def tableBitFeature {n : ℕ} (t : IndexToken n) : ℝ :=
  match t with
  | .name (.y b) => addressSign b
  | _ => 0

theorem first_role_feature_bounded {n : ℕ} (t : IndexToken n)
    (i : Fin (indexCodeWidth n)) : |firstRoleFeature t i|≤1 := by
  cases t <;> simp [firstRoleFeature]
  case name a => cases a <;> simp [firstRoleFeature,address_sign_abs]

theorem second_role_feature_bounded {n : ℕ} (t : IndexToken n)
    (i : Fin (indexCodeWidth n)) : |secondRoleFeature t i|≤1 := by
  cases t <;> simp [secondRoleFeature]
  case base a => cases a <;> simp [secondRoleFeature,address_sign_abs]

theorem table_bit_feature_bounded {n : ℕ} (t : IndexToken n) :
    |tableBitFeature t|≤1 := by
  cases t <;> simp [tableBitFeature]
  case name a => cases a <;> simp [tableBitFeature,address_sign_abs]

section Layout

variable {I : Type*} [DecidableEq I]

variable {n : ℕ}

-- Fixed positions of the two request-role tokens and of all property
-- values. The position-to-address map is fixed; bits are token values.

structure IndexReadLayout (I : Type*) (n : ℕ) [DecidableEq I] where
  mask : Finset I
  first : I
  second : I
  table : Fin n×Fin n ↪ I
  first_mem : first∈mask
  second_mem : second∈mask
  table_mem : ∀ a,table a∈mask

def layoutAddress (L : IndexReadLayout I n) (j : I) : Option (Fin n×Fin n) :=
  if h : ∃ a,L.table a=j then some (Classical.choose h) else none

theorem layout_address_table (L : IndexReadLayout I n) (a : Fin n×Fin n) :
    layoutAddress L (L.table a)=some a := by
  classical
  unfold layoutAddress
  let h : ∃ b,L.table b=L.table a := ⟨a,rfl⟩
  rw [dif_pos h]
  exact congrArg some (L.table.injective (Classical.choose_spec h))

theorem layout_address_sound (L : IndexReadLayout I n) (j : I) (a : Fin n×Fin n)
    (h : layoutAddress L j=some a) : L.table a=j := by
  classical
  unfold layoutAddress at h
  split at h
  next he =>
    have h' := Option.some.inj h
    rw [← h']
    exact Classical.choose_spec he
  next => simp at h

abbrev JointCoordinates (n : ℕ) :=
  Sum (Fin (indexCodeWidth n)) (Fin (indexCodeWidth n))

-- These are the first two actual weighted reads. A separate value
-- coordinate is projected from the same token embedding, with the
-- same marker weights across coordinates in each head.

def firstStagePair (L : IndexReadLayout I n) (tok : I→IndexToken n)
    (A : ℝ) : JointCoordinates n→ℝ :=
  Sum.elim
    (fun k=>attend L.mask (fun j=>if j=L.first then A else 0)
      (fun j=>firstRoleFeature (tok j) k))
    (fun k=>attend L.mask (fun j=>if j=L.second then A else 0)
      (fun j=>secondRoleFeature (tok j) k))

theorem first_stage_pair_error (L : IndexReadLayout I n) (tok : I→IndexToken n)
    (u v : Fin n) (hu : tok L.first=.name (.a u)) (hv : tok L.second=.base (.inr v))
    (A delta N : ℝ) (hd : 0<delta) (hN : 0<N)
    (hcard : (L.mask.card:ℝ)≤N) (hA : Real.log (N/delta)≤A) :
    ∀ k,|firstStagePair L tok A k-addressSign (jointIndexCode n u v k)|≤2*delta := by
  have hcard' (j : I) : ((L.mask.erase j).card:ℝ)≤N := by
    exact (show ((L.mask.erase j).card:ℝ)≤L.mask.card by
      exact_mod_cast Finset.card_le_card (Finset.erase_subset j L.mask)).trans hcard
  intro k
  cases k with
  | inl i =>
    have H := index_first_marker_read L.mask L.first L.first_mem
      (fun j=>firstRoleFeature (tok j) i) 1 A delta N
      (by norm_num) hd hN (hcard' L.first) hA
      (fun j _=>by simpa [Real.norm_eq_abs] using first_role_feature_bounded (tok j) i)
    simpa [firstStagePair,jointIndexCode,hu,firstRoleFeature,Real.norm_eq_abs] using H
  | inr i =>
    have H := index_first_marker_read L.mask L.second L.second_mem
      (fun j=>secondRoleFeature (tok j) i) 1 A delta N
      (by norm_num) hd hN (hcard' L.second) hA
      (fun j _=>by simpa [Real.norm_eq_abs] using second_role_feature_bounded (tok j) i)
    simpa [firstStagePair,jointIndexCode,hv,secondRoleFeature,Real.norm_eq_abs] using H

def jointReadScore (L : IndexReadLayout I n) (q : JointCoordinates n→ℝ)
    (lam : ℝ) (j : I) : ℝ :=
  lam*(match layoutAddress L j with
    | some a=>addressDot q (jointIndexCode n a.1 a.2)
    | none=>-((Fintype.card (JointCoordinates n):ℝ)+2))

-- The complete second-stage output uses the same query for all
-- positions and actual tokens as values; no B lookup in its definition.

def twoStageBit (L : IndexReadLayout I n) (tok : I→IndexToken n)
    (A lam : ℝ) : ℝ :=
  attend L.mask (jointReadScore L (firstStagePair L tok A) lam)
    (fun j=>tableBitFeature (tok j))

theorem second_stage_score_gap (L : IndexReadLayout I n)
    (q : JointCoordinates n→ℝ) (u v : Fin n) (e lam : ℝ)
    (hlam : 0≤lam)
    (he : ∀ k,|q k-addressSign (jointIndexCode n u v k)|≤e)
    (hsmall : 2*(Fintype.card (JointCoordinates n):ℝ)*e≤1)
    (he0 : 0≤e) :
    ∀ j∈L.mask.erase (L.table (u,v)),
      lam≤jointReadScore L q lam (L.table (u,v))-jointReadScore L q lam j := by
  intro j hj
  unfold jointReadScore
  rw [layout_address_table]
  cases h : layoutAddress L j with
  | none =>
    dsimp only
    have hs : (Fintype.card (JointCoordinates n):ℝ)*e≤1 := by
      nlinarith [mul_nonneg (show (0:ℝ)≤Fintype.card (JointCoordinates n) by positivity) he0]
    have H := address_nontable_gap q (jointIndexCode n u v) e he hs
    have H' := mul_le_mul_of_nonneg_left H hlam
    simpa only [mul_one,mul_sub] using H'
  | some a =>
    dsimp only
    have hne : (u,v)≠a := by
      intro heq
      have hj' := layout_address_sound L j a h
      rw [← heq] at hj'
      exact (Finset.ne_of_mem_erase hj) hj'.symm
    have hcode : jointIndexCode n u v≠jointIndexCode n a.1 a.2 :=
      fun h=>hne (joint_index_injective n h)
    have H := perturbed_address_gap q (jointIndexCode n u v)
      (jointIndexCode n a.1 a.2) hcode e he hsmall
    have H' := mul_le_mul_of_nonneg_left H hlam
    linarith

-- Quantitative numerical witness for actual ordinary tokens. The
-- only dependence on B is the natural table-token property htable.

/- Paper: Proposition 844 "Two attention blocks" (Appendix G.5). -/
theorem actual_two_stage_index_read (L : IndexReadLayout I n)
    (tok : I→IndexToken n) (B : IndexBits n) (u v : Fin n)
    (hu : tok L.first=.name (.a u)) (hv : tok L.second=.base (.inr v))
    (htable : ∀ a : Fin n×Fin n,tok (L.table a)=.name (.y (B a.1 a.2)))
    (A lam delta delta' N : ℝ)
    (hd : 0<delta) (hd' : 0<delta') (hN : 0<N)
    (hlam : 0≤lam) (hcard : (L.mask.card:ℝ)≤N)
    (hA : Real.log (N/delta)≤A) (hL : Real.log (N/delta')≤lam)
    (hsmall : 2*(Fintype.card (JointCoordinates n):ℝ)*(2*delta)≤1) :
    |twoStageBit L tok A lam-addressSign (B u v)|≤2*delta' := by
  have hpair := first_stage_pair_error L tok u v hu hv A delta N hd hN hcard hA
  have hgap := second_stage_score_gap L (firstStagePair L tok A) u v (2*delta)
    lam hlam hpair hsmall (by positivity)
  have hcard' : ((L.mask.erase (L.table (u,v))).card:ℝ)≤N :=
    (show ((L.mask.erase (L.table (u,v))).card:ℝ)≤L.mask.card by
      exact_mod_cast Finset.card_le_card (Finset.erase_subset _ _)).trans hcard
  have H := index_head_requested_tolerance L.mask (L.table (u,v)) (L.table_mem (u,v))
    (jointReadScore L (firstStagePair L tok A) lam) (fun j=>tableBitFeature (tok j))
    1 lam delta' N (by norm_num) hd' hN hcard' hL
    (fun j _=>by simpa [Real.norm_eq_abs] using table_bit_feature_bounded (tok j)) hgap
  simpa [twoStageBit,htable (u,v),tableBitFeature,Real.norm_eq_abs] using H

end Layout

end

end LTIntRelease.LTInt.P05

