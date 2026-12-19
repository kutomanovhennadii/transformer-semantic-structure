/- Formation and reuse of semantic structures.
Related numbered paper statements: 478, 479. -/
import LTIntRelease.Chapter06.Core.LegacyDemandActualNLL

import LTIntRelease.Chapter06.Core.LegacyPosteriorActualRisk

namespace LTIntRelease.LTInt.P05

open Finset LTIntRelease.LTInt.P04 LTIntRelease.LTabs.A04

open scoped BigOperators RealInnerProductSpace InnerProductSpace

noncomputable section

variable {X T E : Type*} [Fintype X] [Fintype T] [DecidableEq T] [Nonempty T]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/- Paper statements 478 (partial), 479 (partial). -/
theorem pattern_actual_vocabulary_row (W : T → E →L[ℝ] ℝ) (b : T → ℝ)
    (x : E) (a c : T) :
    let q := soft univ (fun t => W t x + b t)
    Real.log (q a / q c) = (W a-W c) x + (b a-b c) := by
  dsimp only
  rw [index_soft_log_ratio, ContinuousLinearMap.sub_apply]
  ring

/- Paper statements 478 (partial), 479 (partial). -/
theorem pattern_weighted_contrast_risk (μ : X → ℝ) (p q : X → T → ℝ)
    (hp : ∀ x t, 0 ≤ p x t) (hq : ∀ x t, 0 < q x t)
    (mp : ∀ x, ∑ t, p x t = 1) (mq : ∀ x, ∑ t, q x t = 1)
    (c : T → ℝ) (k p₀ μ₀ : ℝ) (hc : ∑ t, |c t| ≤ k)
    (hμ : 0 < μ₀) (hm : ∀ x, μ₀ ≤ μ x) (h₀ : 0 < p₀)
    (supp : ∀ x t, c t ≠ 0 → p₀ ≤ p x t)
    (small : (∑ x, μ x*finiteKL (p x) (q x)) ≤ 2*μ₀*(p₀/2)^2) :
    let Δ := ∑ x, μ x*finiteKL (p x) (q x)
    let err := fun x => ∑ t, c t * (Real.log (q x t)-Real.log (p x t))
    weightedRMS μ err ≤ (2*k/p₀)*Real.sqrt (Δ/2) := by
  intro Δ err
  let V := fun x => totalVariation (p x) (q x)
  have hK (x) : 2*(V x)^2 ≤ finiteKL (p x) (q x) :=
    finite_pinsker _ _ (hp x) (hq x) (mp x) (mq x)
  have hk : 0 ≤ k := (sum_nonneg (fun t _ => abs_nonneg (c t))).trans hc
  have hw (x) := (hμ.trans_le (hm x)).le
  have hpos (x) : 0 ≤ μ x*finiteKL (p x) (q x) :=
    mul_nonneg (hw x) ((by positivity : 0 ≤ 2*(V x)^2).trans (hK x))
  have hd : 0 ≤ Δ := sum_nonneg (fun x _ => hpos x)
  have point (x) : |err x| ≤ (2*k/p₀)*V x := by
    have hl : μ₀*(2*(V x)^2) ≤ Δ :=
      (mul_le_mul (hm x) (hK x) (by positivity) (hw x)).trans
        (single_le_sum (f := fun x => μ x*finiteKL (p x) (q x))
          (fun y _ => hpos y) (mem_univ x))
    have hv : V x ≤ p₀/2 := by
      have hs : (V x)^2 ≤ (p₀/2)^2 := by
        apply le_of_mul_le_mul_left _ hμ
        change Δ ≤ _ at small
        linarith
      nlinarith
    have htv : 0 ≤ V x := totalVariation_nonneg _ _
    calc
      _ ≤ ∑ t, |c t * (Real.log (q x t)-Real.log (p x t))| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ t, |c t| * (V x/(p₀/2)) := by
        apply sum_le_sum
        intro t _
        by_cases h : c t = 0
        · simp [h]
        have hp' := supp x t h
        have ht : |p x t-q x t| ≤ V x :=
          posterior_coordinate_TV _ _ ((mp x).trans (mq x).symm) t
        have hq' : p₀/2 ≤ q x t := by linarith [le_abs_self (p x t-q x t)]
        rw [abs_mul]
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
        apply (semantic_log_interval_bound _ _ (p₀/2) (by positivity)
          hq' (by linarith : p₀/2 ≤ p x t)).trans
        rw [abs_sub_comm]
        exact div_le_div_of_nonneg_right ht (by positivity)
      _ ≤ k * (V x/(p₀/2)) := by
        rw [← sum_mul]
        exact mul_le_mul_of_nonneg_right hc (by positivity)
      _ = _ := by ring
  have hs : weightedRMS μ err ^ 2 ≤ ((2*k/p₀)*Real.sqrt (Δ/2))^2 := by
    rw [weightedRMS_sq _ _ hw, mul_pow, Real.sq_sqrt (by positivity : 0 ≤ Δ/2)]
    unfold Δ
    rw [Finset.sum_div, Finset.mul_sum]
    apply sum_le_sum
    intro x _
    rw [Real.norm_eq_abs]
    have aux := pow_le_pow_left₀ (abs_nonneg _) (point x) 2
    rw [mul_pow] at aux
    have h := mul_le_mul_of_nonneg_left (hK x) (sq_nonneg (2*k/p₀))
    nlinarith only [mul_le_mul_of_nonneg_left aux (hw x),
      mul_le_mul_of_nonneg_left h (hw x)]
  have hnn : 0 ≤ 2*k/p₀*Real.sqrt (Δ/2) := by positivity
  nlinarith

/- Paper statement 478 (partial). -/
theorem pattern_last_actual_boundary (M : ℕ → Submodule ℝ E)
    (f y : E) (m : ℕ) (t : ℝ) (hy : y ∈ M m) (herr : ‖y-f‖ ≤ t)
    (hinit : t < Metric.infDist f (M 0 : Set E)) :
    ∃ l : ℕ, 0 < l ∧ l ≤ m ∧ ¬ M l ≤ M (l-1) ∧
      t < Metric.infDist f (M (l-1) : Set E) ∧
      ∀ j, l ≤ j → j ≤ m → Metric.infDist f (M j : Set E) ≤ t := by
  have hd : Metric.infDist f (M m : Set E) ≤ t :=
    (Metric.infDist_le_dist_of_mem (s := (M m : Set E)) hy).trans
      (by rwa [dist_eq_norm, norm_sub_rev])
  obtain ⟨l,hl,hle,hprev,hlast⟩ := semantic_last_threshold
    (fun i => Metric.infDist f (M i : Set E)) m t hinit hd
  refine ⟨l,hl,hle,?_,hprev,hlast⟩
  intro hsub
  exact (not_lt_of_ge ((Metric.infDist_le_infDist_of_subset (x := f)
    (show (M l : Set E) ⊆ (M (l-1) : Set E) from hsub) ⟨0,(M l).zero_mem⟩).trans
    (hlast l le_rfl hle))) hprev

theorem pattern_weighted_inner (μ : X → ℝ) (hμ : ∀ x, 0 ≤ μ x) (g f : X → ℝ) :
    ⟪weightedL2 μ g, weightedL2 μ f⟫_ℝ = ∑ x, μ x*g x*f x := by
  rw [PiLp.inner_apply]
  apply sum_congr rfl
  intro x _
  rw [weightedL2_apply,weightedL2_apply,real_inner_smul_left,real_inner_smul_right,
    RCLike.inner_apply']
  simp only [conj_trivial]
  nlinarith only [congrArg (fun r : ℝ => r*g x*f x) (Real.sq_sqrt (hμ x))]

/- Paper statement 478 (partial). -/
theorem pattern_physical_direction (μ : X → ℝ) (hμ : ∀ x, 0 ≤ μ x)
    (f g : X → ℝ) (state : X → E) (w : E →L[ℝ] ℝ) (bias e : ℝ)
    (mean : ∑ x, μ x*g x = 0)
    (orth : ∑ x, μ x*g x*f x = weightedRMS μ g ^ 2)
    (err : weightedRMS μ (fun x => w (state x)+bias-f x) ≤ e)
    (gap : e < weightedRMS μ g) :
    0 < ‖w‖ ∧ weightedRMS μ g * (weightedRMS μ g-e) / ‖w‖ ≤
      ‖∑ x, (μ x*g x) • state x‖ := by
  let y := fun x => w (state x)+bias
  let v := ∑ x, (μ x*g x) • state x
  have herr : ‖weightedL2 μ y-weightedL2 μ f‖ ≤ e := by
    rw [← weightedL2_sub]
    exact err
  have h := semantic_contrast_projection_lower (weightedL2 μ f) (weightedL2 μ g)
    (weightedL2 μ y) e ((pattern_weighted_inner μ hμ g f).trans orth) herr
  have heq : ⟪weightedL2 μ g, weightedL2 μ y⟫_ℝ = w v := by
    rw [pattern_weighted_inner μ hμ]
    simp only [y, v, mul_add, sum_add_distrib, ← sum_mul, mean, zero_mul, add_zero,
      map_sum, map_smul, smul_eq_mul]
  rw [heq, ← Real.norm_eq_abs] at h
  have hb : weightedRMS μ g * (weightedRMS μ g-e) ≤ ‖w‖*‖v‖ := h.trans (w.le_opNorm v)
  have hg : 0 < weightedRMS μ g := lt_of_le_of_lt ((weightedRMS_nonneg _ _).trans err) gap
  have hw : 0 < ‖w‖ := pos_of_mul_pos_left
    ((mul_pos hg (sub_pos.mpr gap)).trans_le hb) (norm_nonneg _)
  exact ⟨hw,(div_le_iff₀ hw).mpr (hb.trans_eq (mul_comm _ _))⟩

end

end LTIntRelease.LTInt.P05

