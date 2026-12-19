/- Formation and reuse of semantic structures. -/
/- Formation and reuse of semantic structures. -/
/- Formation and reuse of semantic structures. -/
/- Formation and reuse of semantic structures.
Auxiliary declarations required by the selected proofs and their elaboration context. -/
import LTIntRelease.Chapter06.Core.LegacyIndexOutputSchedule

import LTIntRelease.Chapter02.Revised.Demand

namespace LTIntRelease.LTInt.P05

open Finset LTIntRelease.LTInt.P01R

open scoped BigOperators

noncomputable section

-- Exact marginal of the table, not a fresh independent-world hypothesis.

abbrev IndexEarlyWorld (n : ℕ) := IndexBits n × Fin n × Fin n

def indexEarlyData {n : ℕ} (w : IndexLawWorld n) : IndexEarlyWorld n :=
  (w.1,w.2.1,w.2.2.1)

def indexEarlyMass (n : ℕ) (_ : IndexEarlyWorld n) : ℝ :=
  1/((Fintype.card (IndexBits n):ℝ)*(n:ℝ)^2)

theorem index_early_mass_positive (n : ℕ) (hn : 0<n) (x : IndexEarlyWorld n) :
    0< indexEarlyMass n x := by
  unfold indexEarlyMass
  have hc : 0<Fintype.card (IndexBits n) := Fintype.card_pos
  have hc' : 0<(Fintype.card (IndexBits n):ℝ) := by exact_mod_cast hc
  have hn' : 0<(n:ℝ) := by exact_mod_cast hn
  positivity

theorem index_early_pushforward {n : ℕ} {Y : Type*} [DecidableEq Y]
    (f : IndexEarlyWorld n→Y) (y : Y) :
    prb (indexWorldMass n) (fun w=>f (indexEarlyData w)) y=
      prb (indexEarlyMass n) f y := by
  classical
  unfold prb
  simp only [Finset.sum_filter,Fintype.sum_prod_type,IndexLawWorld,IndexEarlyWorld,
    indexEarlyData]
  apply Finset.sum_congr rfl
  intro B _
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro v _
  by_cases h : f (B,u,v)=y
  · simp only [h,if_true,indexWorldMass,indexEarlyMass]
    exact index_joint_address_mass n B u v
  · simp [h]

-- A finite uniform coordinate, proved by mass-preserving bijections
-- on the actual observed prefix fiber.

section Balance

variable {X C H T : Type*} [Fintype X] [Fintype C] [Nonempty C]
  [DecidableEq C] [DecidableEq H] [DecidableEq T]

theorem index_balanced_joint (m : X→ℝ) (P : X→H) (Q : X→C) (h : H)
    (a b : C) (e : X≃X) (hm : ∀ x,m (e x)=m x)
    (hp : ∀ x,P (e x)=P x)
    (hq : ∀ x,Q (e x)=Equiv.swap a b (Q x)) :
    prb m (fun x=>(P x,Q x)) (h,a)=
      prb m (fun x=>(P x,Q x)) (h,b) := by
  classical
  unfold prb
  simp only [Finset.sum_filter]
  apply Fintype.sum_equiv e
  intro x
  simp only [hm,hp,hq]
  have hs : Equiv.swap a b (Q x)=b↔Q x=a := by
    rw [Equiv.swap_apply_eq_iff,Equiv.swap_apply_right]
  simp [Prod.mk.injEq,hs]

theorem index_joint_sum_over_coordinate (m : X→ℝ) (P : X→H)
    (Q : X→C) (h : H) :
    ∑ c,prb m (fun x=>(P x,Q x)) (h,c)=prb m P h := by
  classical
  unfold prb
  simp only [Finset.sum_filter,Prod.mk.injEq]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : P x=h
  · simp [hx,eq_comm]
  · simp [hx]

theorem index_balanced_conditional (m : X→ℝ) (P : X→H) (Q : X→C) (h : H)
    (hmass : 0<prb m P h)
    (hs : ∀ a b : C,∃ e : X≃X,
      (∀ x,m (e x)=m x) ∧ (∀ x,P (e x)=P x) ∧
      (∀ x,Q (e x)=Equiv.swap a b (Q x))) (c : C) :
    prb m (fun x=>(P x,Q x)) (h,c)/prb m P h=
      1/(Fintype.card C:ℝ) := by
  classical
  have he (a : C) : prb m (fun x=>(P x,Q x)) (h,a)=
      prb m (fun x=>(P x,Q x)) (h,c) := by
    obtain ⟨e,hm,hp,hq⟩ := hs a c
    exact index_balanced_joint m P Q h a c e hm hp hq
  have H := index_joint_sum_over_coordinate m P Q h
  simp_rw [he] at H
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at H
  have hc : (Fintype.card C:ℝ)≠0 := by exact_mod_cast Fintype.card_ne_zero
  apply (div_eq_div_iff hmass.ne' hc).mpr
  linarith

theorem index_conditional_injective_emission (m : X→ℝ) (P : X→H)
    (Q : X→C) (g : C↪T) (h : H)
    (hc : ∀ c,prb m (fun x=>(P x,Q x)) (h,c)/prb m P h=
      1/(Fintype.card C:ℝ)) (t : T) :
    prb m (fun x=>(P x,g (Q x))) (h,t)/prb m P h=
      categoryLaw (univ.image g) t := by
  classical
  have hcard : (univ.image g).card=Fintype.card C := by
    rw [Finset.card_image_of_injective _ g.injective,Finset.card_univ]
  by_cases ht : ∃ c,g c=t
  · obtain ⟨c,rfl⟩ := ht
    have hf : (univ : Finset X).filter (fun x=>(P x,g (Q x))=(h,g c))=
        univ.filter (fun x=>(P x,Q x)=(h,c)) := by
      ext x
      simp [Prod.mk.injEq,g.injective.eq_iff]
    change (∑ x∈univ.filter (fun x=>(P x,g (Q x))=(h,g c)),m x)/
      prb m P h=_
    rw [hf]
    simpa [prb,categoryLaw,hcard] using hc c
  · have hf : (univ : Finset X).filter (fun x=>(P x,g (Q x))=(h,t))=∅ := by
      ext x
      simp only [Finset.mem_filter,Finset.mem_univ,true_and,Prod.mk.injEq,
        Finset.not_mem_empty,iff_false]
      exact fun hh=>ht ⟨Q x,hh.2⟩
    have hn : t∉univ.image g := by simpa [Finset.mem_image] using ht
    unfold prb categoryLaw
    rw [hf,Finset.sum_empty,zero_div,if_neg hn]

theorem index_deterministic_conditional (m : X→ℝ) (P : X→H) (N : X→T)
    (h : H) (t : T) (hmass : 0<prb m P h) (ht : ∀ x,P x=h→N x=t)
    (y : T) :
    prb m (fun x=>(P x,N x)) (h,y)/prb m P h=categoryLaw {t} y := by
  classical
  by_cases hy : y=t
  · subst y
    have hf : (univ : Finset X).filter (fun x=>(P x,N x)=(h,t))=
        univ.filter (fun x=>P x=h) := by
      ext x
      simp only [Finset.mem_filter,Finset.mem_univ,true_and,Prod.mk.injEq]
      exact ⟨And.left,fun h=>⟨h,ht x h⟩⟩
    change (∑ x∈univ.filter (fun x=>(P x,N x)=(h,t)),m x)/prb m P h=_
    rw [hf]
    change prb m P h / prb m P h = _
    simp [hmass.ne',categoryLaw]
  · have hf : (univ : Finset X).filter (fun x=>(P x,N x)=(h,y))=∅ := by
      ext x
      simp only [Finset.mem_filter,Finset.mem_univ,true_and,Prod.mk.injEq,
        Finset.not_mem_empty,iff_false]
      exact fun h=>hy (h.2.symm.trans (ht x h.1))
    unfold prb categoryLaw
    rw [hf,Finset.sum_empty,zero_div]
    simp [hy]

end Balance

-- Local swaps of the independent uniform coordinates of the exact
-- Table marginal. They do not change the other entries of the table.

def indexTableSwap (n : ℕ) (u v : Fin n) (a b : Bool) : IndexBits n≃IndexBits n :=
  Equiv.piCongrRight (fun i=>Equiv.piCongrRight
    (fun j=>if i=u ∧ j=v then Equiv.swap a b else Equiv.refl Bool))

def indexEarlyTableSwap (n : ℕ) (u v : Fin n) (a b : Bool) :
    IndexEarlyWorld n≃IndexEarlyWorld n :=
  (indexTableSwap n u v a b).prodCongr (Equiv.refl _)

def indexEarlyRoleASwap (n : ℕ) (a b : Fin n) : IndexEarlyWorld n≃IndexEarlyWorld n :=
  (Equiv.refl _).prodCongr ((Equiv.swap a b).prodCongr (Equiv.refl _))

def indexEarlyRoleBSwap (n : ℕ) (a b : Fin n) : IndexEarlyWorld n≃IndexEarlyWorld n :=
  (Equiv.refl _).prodCongr ((Equiv.refl _).prodCongr (Equiv.swap a b))

theorem index_table_swap_target (n : ℕ) (u v : Fin n) (a b : Bool) (B : IndexBits n) :
    indexTableSwap n u v a b B u v=Equiv.swap a b (B u v) := by
  simp [indexTableSwap,Equiv.piCongrRight]

theorem index_table_swap_other (n : ℕ) (u v i j : Fin n) (a b : Bool)
    (B : IndexBits n) (h : (i,j)≠(u,v)) :
    indexTableSwap n u v a b B i j=B i j := by
  have h' : ¬(i=u ∧ j=v) := by simpa [Prod.mk.injEq] using h
  simp [indexTableSwap,Equiv.piCongrRight,h']

end

end LTIntRelease.LTInt.P05

