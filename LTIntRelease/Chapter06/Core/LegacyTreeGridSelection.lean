/- Formation and reuse of semantic structures. -/
/- Formation and reuse of semantic structures. -/
/- Formation and reuse of semantic structures. -/
/- Formation and reuse of semantic structures.
Auxiliary declarations required by the selected proofs and their elaboration context. -/
import LTIntRelease.Chapter06.Core.LegacyTreeNaturalNLL

namespace LTIntRelease.LTInt.P05

open Finset Filter Topology

open scoped BigOperators

noncomputable section

-- A finite grid including both endpoints at each sample size.

def treeGridPoint (R : ℝ) (n : ℕ) (k : Fin (n+2)) : ℝ :=
  R*(k.val:ℝ)/(n+1:ℕ)

theorem tree_grid_point_mem (R : ℝ) (hR : 0≤R) (n : ℕ) (k : Fin (n+2)) :
    treeGridPoint R n k∈Set.Icc 0 R := by
  have hk : (k.val:ℝ)≤((n+1:ℕ):ℝ) := by exact_mod_cast (show k.val≤n+1 by omega)
  have hd : (0:ℝ)<((n+1:ℕ):ℝ) := by positivity
  exact ⟨by unfold treeGridPoint; positivity,
    (div_le_iff₀ hd).mpr (mul_le_mul_of_nonneg_left hk hR)⟩

theorem tree_grid_near (R rho : ℝ) (hR : 0<R) (hr : rho∈Set.Icc 0 R)
    (n : ℕ) :
    ∃ k:Fin (n+2),0≤rho-treeGridPoint R n k ∧
      rho-treeGridPoint R n k<R/(n+1:ℕ) := by
  let q := ((n+1:ℕ):ℝ)*rho/R
  have hq : 0≤q := by
    dsimp [q]
    exact div_nonneg (mul_nonneg (by positivity) hr.1) hR.le
  have hq' : q≤((n+1:ℕ):ℝ) := by
    dsimp [q]
    apply (div_le_iff₀ hR).mpr
    exact mul_le_mul_of_nonneg_left hr.2 (by positivity)
  let k : Fin (n+2) := ⟨⌊q⌋₊,by
    have H : ⌊q⌋₊≤n+1 := Nat.floor_le_of_le hq'
    omega⟩
  have h0 := Nat.floor_le hq
  have h1 := Nat.lt_floor_add_one q
  have hd : (0:ℝ)<((n+1:ℕ):ℝ) := by positivity
  refine ⟨k,?_,?_⟩
  · apply sub_nonneg.mpr
    unfold treeGridPoint
    apply (div_le_iff₀ hd).mpr
    have H := mul_le_mul_of_nonneg_left h0 hR.le
    have he : R*q=((n+1:ℕ):ℝ)*rho := by dsimp [q]; field_simp
    rw [he] at H
    simpa [k,mul_comm] using H
  · have H := mul_lt_mul_of_pos_left h1 hR
    have he : R*q=((n+1:ℕ):ℝ)*rho := by dsimp [q]; field_simp
    rw [he,mul_add,mul_one] at H
    apply (lt_div_iff₀ hd).mpr
    unfold treeGridPoint
    have he' : (rho-R*(k.val:ℝ)/((n+1:ℕ):ℝ))*((n+1:ℕ):ℝ)=
        rho*((n+1:ℕ):ℝ)-R*(k.val:ℝ) := by field_simp
    rw [he']
    change ((n+1:ℕ):ℝ)*rho<R*(k.val:ℝ)+R at H
    linarith

def treeGridComparator (R rho : ℝ) (hR : 0<R) (hr : rho∈Set.Icc 0 R)
    (n : ℕ) : Fin (n+2) := Classical.choose (tree_grid_near R rho hR hr n)

theorem tree_grid_comparator_tendsto (R rho : ℝ) (hR : 0<R)
    (hr : rho∈Set.Icc 0 R) :
    Tendsto (fun n=>treeGridPoint R n (treeGridComparator R rho hR hr n)) atTop (𝓝 rho) := by
  apply Metric.tendsto_atTop.mpr
  intro e he
  obtain ⟨N,hN⟩:=exists_nat_gt (R/e)
  refine ⟨N,fun n hn=>?_⟩
  have H := Classical.choose_spec (tree_grid_near R rho hR hr n)
  have h := H.2
  change rho-treeGridPoint R n (treeGridComparator R rho hR hr n)<R/(n+1:ℕ) at h
  have h0 : treeGridPoint R n (treeGridComparator R rho hR hr n)≤rho :=
    sub_nonneg.mp H.1
  rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr h0),neg_sub]
  apply h.trans
  have hnR : (N:ℝ)≤(n:ℝ) := by exact_mod_cast hn
  apply (div_lt_iff₀ (by positivity : (0:ℝ)<((n+1:ℕ):ℝ))).mpr
  have H' := (div_lt_iff₀ he).mp hN
  push_cast
  nlinarith [mul_nonneg (sub_nonneg.mpr hnR) he.le]

section FiniteERM

variable {X C : Type*} [Fintype X] [Fintype C] [Nonempty C]

def treeRisk (P loss : X→ℝ) : ℝ := ∑ x,P x*loss x

-- Only the sampled text frequencies and the fixed candidate NLLs
-- are used by this selector. No true law or latent labels enter.

def treeGridERM (n : ℕ) (freq : X→ℝ)
    (loss : C×Fin (n+2)→X→ℝ) : C×Fin (n+2) :=
  Classical.choose (Finset.exists_min_image (univ:Finset (C×Fin (n+2)))
    (fun k=>treeRisk freq (loss k)) univ_nonempty)

theorem tree_grid_erm_min (n : ℕ) (freq : X→ℝ)
    (loss : C×Fin (n+2)→X→ℝ) (k : C×Fin (n+2)) :
    treeRisk freq (loss (treeGridERM n freq loss))≤treeRisk freq (loss k) :=
  (Classical.choose_spec (Finset.exists_min_image (univ:Finset (C×Fin (n+2)))
    (fun k=>treeRisk freq (loss k)) univ_nonempty)).2 k (mem_univ k)

theorem tree_risk_uniform_approx (P f g : X→ℝ)
    (hP : ∀ x,0≤P x) (hm : ∑ x,P x=1) (e : ℝ)
    (h : ∀ x,|f x-g x|≤e) :
    |treeRisk P f-treeRisk P g|≤e := by
  unfold treeRisk
  rw [←Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _≤∑ x,P x*e := by
      apply Finset.sum_le_sum
      intro x _
      rw [←mul_sub,abs_mul,abs_of_nonneg (hP x)]
      exact mul_le_mul_of_nonneg_left (h x) (hP x)
    _=e := by rw [←Finset.sum_mul,hm,one_mul]

theorem tree_erm_exact_risk_comparison (n : ℕ) (P freq : X→ℝ)
    (hP : ∀ x,0≤P x) (hm : ∑ x,P x=1)
    (loss ideal : C×Fin (n+2)→X→ℝ) (M e : ℝ)
    (hM : ∀ k x,|loss k x|≤M)
    (happrox : ∀ k x,|loss k x-ideal k x|≤e)
    (best : C×Fin (n+2)) :
    treeRisk P (ideal (treeGridERM n freq loss))≤
      treeRisk P (ideal best)+2*e+2*M*∑ x,|freq x-P x| := by
  let k := treeGridERM n freq loss
  have hc := tree_risk_uniform_approx P (loss k) (ideal k) hP hm e (happrox k)
  have hb := tree_risk_uniform_approx P (loss best) (ideal best) hP hm e (happrox best)
  have hn := tree_grid_erm_min n freq loss best
  have h1 := tree_empirical_risk_error P freq (loss k) M (hM k)
  have h2 := tree_empirical_risk_error P freq (loss best) M (hM best)
  unfold treeRisk at *
  change (∑ x,P x*ideal k x)≤_
  change (∑ x,freq x*loss k x)≤_ at hn
  linarith [(abs_le.mp hc).1,(abs_le.mp hb).2,(abs_le.mp h1).1,(abs_le.mp h2).2]

end FiniteERM

end

end LTIntRelease.LTInt.P05

