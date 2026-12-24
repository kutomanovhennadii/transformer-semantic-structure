/- Helper lemmas of Section 3.5 "Regularity and the limits of classification" (Chapter 3): smoothness of
a parametric integral and Hadamard's lemma (Theorem 288). -/
import Mathlib
import LTIntRelease.Chapter03.Section05.Definitions

namespace LTIntRelease.LTInt.Ch3
noncomputable section
open scoped ContDiff
open MeasureTheory Set Metric Filter Topology

universe u

/-- Theorem 288, Hadamard's lemma, the smoothness step: a parametric integral over `[0, 1]` of a
jointly `C^n` integrand is `C^n` in the parameter (the parameter space is finite-dimensional). -/
theorem contDiff_integral01 {H : Type u} [NormedAddCommGroup H] [NormedSpace ℝ H] [ProperSpace H] :
    ∀ (n : ℕ) {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
      (F : H → ℝ → E), ContDiff ℝ (n : WithTop ℕ∞) (fun p : H × ℝ => F p.1 p.2) →
        ContDiff ℝ (n : WithTop ℕ∞) (fun x => ∫ t in (0 : ℝ)..1, F x t) := by
  intro n
  induction n with
  | zero =>
    intro E _ _ _ F hF
    rw [Nat.cast_zero, contDiff_zero] at hF ⊢
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hF 0 1
  | succ n ih =>
    intro E _ _ _ F hF
    set Φ : H × ℝ → E := fun p => F p.1 p.2 with hΦ
    let G : H → ℝ → (H →L[ℝ] E) := fun x t => (fderiv ℝ Φ (x, t)).comp (ContinuousLinearMap.inl ℝ H ℝ)
    have hn1 : ((n + 1 : ℕ) : WithTop ℕ∞) = (n : WithTop ℕ∞) + 1 := by push_cast; rfl
    rw [hn1] at hF ⊢
    have hGcd : ContDiff ℝ (n : WithTop ℕ∞) (fun p : H × ℝ => G p.1 p.2) :=
      (hF.fderiv_right (m := (n : WithTop ℕ∞)) le_rfl).clm_comp contDiff_const
    have hΦd : Differentiable ℝ Φ := hF.differentiable (by simp)
    have hdiffF : ∀ x t, HasFDerivAt (fun y => F y t) (G x t) x := by
      intro x t
      have h1 := (hΦd (x, t)).hasFDerivAt.comp x (hasFDerivAt_prodMk_left (𝕜 := ℝ) x t)
      exact h1
    have hFt : ∀ x, Continuous (F x) := fun x =>
      hF.continuous.comp (Continuous.prodMk continuous_const continuous_id)
    have hderiv : ∀ x₀, HasFDerivAt (fun x => ∫ t in (0 : ℝ)..1, F x t)
        (∫ t in (0 : ℝ)..1, G x₀ t) x₀ := by
      intro x₀
      have hGc : Continuous (fun p : H × ℝ => G p.1 p.2) := hGcd.continuous
      obtain ⟨B, hB⟩ := ((isCompact_closedBall x₀ 1).prod (isCompact_Icc (a := (0 : ℝ)) (b := 1))).exists_bound_of_continuousOn
        hGc.continuousOn
      refine intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le (bound := fun _ => B)
        (a := 0) (b := 1) (μ := volume) zero_lt_one ?_ ?_ ?_ ?_ ?_ ?_
      · exact Eventually.of_forall fun x => (hFt x).aestronglyMeasurable
      · exact (hFt x₀).intervalIntegrable _ _
      · exact (hGc.comp (Continuous.prodMk continuous_const continuous_id)).aestronglyMeasurable
      · refine Eventually.of_forall fun t ht x hx => ?_
        rw [Set.uIoc_of_le zero_le_one] at ht
        exact hB (x, t) ⟨Metric.ball_subset_closedBall hx, ⟨ht.1.le, ht.2⟩⟩
      · exact intervalIntegrable_const
      · exact Eventually.of_forall fun t _ x _ => hdiffF x t
    have hfd : fderiv ℝ (fun x => ∫ t in (0 : ℝ)..1, F x t) = fun x => ∫ t in (0 : ℝ)..1, G x t :=
      funext fun x => (hderiv x).fderiv
    rw [contDiff_succ_iff_fderiv]
    refine ⟨fun x => (hderiv x).differentiableAt, fun h => ?_, ?_⟩
    · exact absurd h (by simp)
    · rw [hfd]
      exact ih G hGcd

end

end LTIntRelease.LTInt.Ch3
