/- Formation and reuse of semantic structures.
Related numbered paper statements: 478, 479. -/
import LTIntRelease.Chapter06.Core.LegacyActualContrast

namespace LTIntRelease.LTInt.P05

open Finset

open scoped BigOperators RealInnerProductSpace InnerProductSpace

noncomputable section

variable {U V A : Type*} [Fintype U] [Fintype V] [DecidableEq A]

/- Paper statements 478 (partial), 479 (partial). -/
theorem pattern_role_residual (μ : U → ℝ) (ν : V → ℝ) (r : U → A) (t : V → A)
    (m : ℝ) (hm : 1 < m) (hu : ∑ i, μ i = 1) (hv : ∑ j, ν j = 1)
    (hr : ∀ a, ∑ i, μ i * (if r i = a then 1 else 0) = 1/m)
    (ht : ∀ a, ∑ j, ν j * (if t j = a then 1 else 0) = 1/m) :
    let F := fun p : U × V => (if r p.1 = t p.2 then (1 : ℝ) else 0) - 1/m
    let w := fun p : U × V => μ p.1 * ν p.2
    (∀ (a : U → ℝ) (b : V → ℝ), ∑ p, w p*F p*(a p.1+b p.2) = 0) ∧
    ∑ p, w p*(F p)^2 = (m-1)/m^2 := by
  intro F w
  have row (i : U) : ∑ j, ν j*F (i,j) = 0 := by
    simp only [F, mul_sub, sum_sub_distrib, ← sum_mul, hv, one_mul]
    rw [sub_eq_zero]
    simp_rw [show ∀ j, r i = t j ↔ t j = r i from fun _ => eq_comm]
    exact ht (r i)
  have col (j : V) : ∑ i, μ i*F (i,j) = 0 := by
    simp only [F, mul_sub, sum_sub_distrib, ← sum_mul, hu, one_mul, hr, sub_self]
  have ortho (a : U → ℝ) (b : V → ℝ) : ∑ p, w p*F p*(a p.1+b p.2) = 0 := by
    simp only [Fintype.sum_prod_type, mul_add, sum_add_distrib]
    suffices (∑ i, ∑ j, w (i,j)*F (i,j)*a i) = 0 ∧
        (∑ i, ∑ j, w (i,j)*F (i,j)*b j) = 0 by rw [this.1,this.2,add_zero]
    constructor
    · apply sum_eq_zero
      intro i _
      calc
        _ = μ i*a i*(∑ j, ν j*F (i,j)) := by
          rw [mul_sum]
          exact sum_congr rfl fun j _ => by dsimp [w]; ring
        _ = 0 := by rw [row, mul_zero]
    · rw [sum_comm]
      apply sum_eq_zero
      intro j _
      calc
        _ = ν j*b j*(∑ i, μ i*F (i,j)) := by
          rw [mul_sum]
          exact sum_congr rfl fun i _ => by dsimp [w]; ring
        _ = 0 := by rw [col, mul_zero]
  have hmean : ∑ p, w p*F p = 0 := by simpa using ortho (fun _ => 1) (fun _ => 0)
  have hmass : ∑ p, w p = 1 := by
    simp only [Fintype.sum_prod_type,w,← mul_sum,hv,mul_one,hu]
  refine ⟨ortho,?_⟩
  calc
    _ = ∑ p, (w p*F p*(1-2/m)+w p*((m-1)/m^2)) := by
      apply sum_congr rfl
      intro p _
      have hm' : m ≠ 0 := by linarith
      dsimp [F]
      split <;> field_simp <;> ring
    _ = _ := by rw [sum_add_distrib, ← sum_mul, ← sum_mul, hmean, hmass]; ring

/- Paper statements 478 (partial), 479 (partial). -/
theorem pattern_exact_role_distance {X : Type*} [Fintype X]
    (w : X → ℝ) (hw : ∀ p, 0 ≤ w p) (F : X → ℝ) (m c d : ℝ) (hm : 1 < m)
    (var : ∑ p, w p*(F p)^2 = (m-1)/m^2)
    (M : Submodule ℝ (PiLp 2 (fun _ : X => ℝ)))
    (constant : weightedL2 w (fun _ => c) ∈ M)
    (additive : ∀ y ∈ M, ∃ f : X → ℝ,
      y = weightedL2 w f ∧ ∑ p, w p*F p*f p = 0) :
    let f := weightedL2 w (fun _ => c) + d • weightedL2 w F
    Metric.infDist f (M : Set (PiLp 2 (fun _ : X => ℝ))) =
      |d| * Real.sqrt (m-1) / m := by
  intro f
  let a := weightedL2 w (fun _ => c)
  let b := d • weightedL2 w F
  have hn : ‖b‖ = |d| * Real.sqrt (m-1) / m := by
    have hs : ‖weightedL2 w F‖^2 = (m-1)/m^2 := by
      change weightedRMS w F ^ 2 = _
      rw [weightedRMS_sq w F hw]
      simpa only [Real.norm_eq_abs,sq_abs] using var
    unfold b
    rw [norm_smul,Real.norm_eq_abs,← Real.sqrt_sq (norm_nonneg (weightedL2 w F)),
      hs, Real.sqrt_div (by linarith : 0 ≤ m-1),Real.sqrt_sq (by linarith : 0 ≤ m)]
    ring
  rw [← hn]
  apply le_antisymm
  · apply (Metric.infDist_le_dist_of_mem constant).trans
    rw [dist_eq_norm,show f-a=b by dsimp [f,a,b]; abel]
  · apply (Metric.le_infDist ⟨a,constant⟩).mpr
    intro y hy
    have ho : ⟪b,a-y⟫_ℝ = 0 := by
      obtain ⟨g,hg,hzero⟩ := additive (a-y) (M.sub_mem constant hy)
      rw [hg,show b = d • weightedL2 w F by rfl,real_inner_smul_left,
        pattern_weighted_inner w hw,hzero,mul_zero]
    rw [dist_eq_norm,show f-y=b+(a-y) by dsimp [f,a,b]; abel]
    have hs := norm_add_sq_real b (a-y)
    rw [ho] at hs
    nlinarith [norm_nonneg b,norm_nonneg (b+(a-y)),sq_nonneg ‖a-y‖]

end

end LTIntRelease.LTInt.P05

