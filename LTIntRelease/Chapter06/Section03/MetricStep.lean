/- Section 6.3 of the paper: the estimate of Proposition 599 for a step of an arbitrary training
method, in the metric of the step. -/
import LTIntRelease.Chapter06.Section03

namespace LTIntRelease.LTInt.Ch6
open scoped InnerProductSpace Topology
open Finset Filter
noncomputable section

/-- One step `θ - δ` of an arbitrary method, `δ = Q* Q (g_Z + g_B) + n`: the decrease of the part `J`
of the risk with the gradient `g_Z` in the metric of the step `‖v‖_t = ‖Q v‖`. -/
theorem metric_step_decrease {Θ : Type*} [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ]
    [CompleteSpace Θ] {J : Θ → ℝ} (Q : Θ →L[ℝ] Θ) {θ gZ gB n δ : Θ} (hgZ : gZ = gradient J θ)
    {κ L ρ b M : ℝ} (h1 : κ * L ≤ ‖Q gZ‖ ^ 2) (hρ1 : ρ < 1)
    (hδ : δ = ContinuousLinearMap.adjoint Q (Q (gZ + gB)) + n)
    (hint : -ρ * ‖Q gZ‖ ^ 2 - b * ‖Q gZ‖ ≤ ⟪Q gZ, Q gB⟫_ℝ + ⟪gZ, n⟫_ℝ)
    (hstep : ∀ t ∈ Set.Icc (0 : ℝ) 1, DifferentiableAt ℝ J (θ + t • (-δ)) ∧
      ‖gradient J (θ + t • (-δ)) - gZ‖ ≤ M * ‖t • (-δ)‖) :
    J (θ - δ) ≤ J θ - (1 - ρ) * κ / 2 * L + b ^ 2 / (2 * (1 - ρ)) + M / 2 * ‖δ‖ ^ 2 := by
  have h2 := taylor_step (fun t h => (hstep t h).1) (fun t h => by
    rw [← hgZ]
    exact (hstep t h).2)
  have h3 := (abs_le.1 h2).2
  rw [← hgZ, ← sub_eq_add_neg, norm_neg, inner_neg_right] at h3
  have h6 : ⟪gZ, δ⟫_ℝ = ‖Q gZ‖ ^ 2 + (⟪Q gZ, Q gB⟫_ℝ + ⟪gZ, n⟫_ℝ) := by
    rw [hδ, inner_add_right, ContinuousLinearMap.adjoint_inner_right, map_add, inner_add_right,
      real_inner_self_eq_norm_sq]
    ring
  have hρ' : 0 < 1 - ρ := by linarith
  have h9 : b * ‖Q gZ‖ ≤ (1 - ρ) * ‖Q gZ‖ ^ 2 / 2 + b ^ 2 / (2 * (1 - ρ)) := by
    have h10 : (1 - ρ) * ‖Q gZ‖ ^ 2 / 2 + b ^ 2 / (2 * (1 - ρ)) - b * ‖Q gZ‖ =
        ((1 - ρ) * ‖Q gZ‖ - b) ^ 2 / (2 * (1 - ρ)) := by
      field_simp
      ring
    have h11 : 0 ≤ ((1 - ρ) * ‖Q gZ‖ - b) ^ 2 / (2 * (1 - ρ)) := by positivity
    linarith
  have h12 := mul_le_mul_of_nonneg_left h1 hρ'.le
  rw [h6] at h3
  nlinarith

section Natural
variable {Θ ι Word : Type*} [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [CompleteSpace Θ]
  [Fintype ι] [DecidableEq ι] [Fintype Word] [Nonempty Word] (N : NaturalRows ι Word) (Z : Finset ι)

/-- The estimate of Proposition 599 for a step of an arbitrary training method. The step is
`θ' = θ - δ` with `δ = P (g_Z + g_B) + n`, `P = Q* Q`; the lower bound `σ` on the adjoint Jacobian and the
condition on the interaction are taken in the metric of the step `‖v‖_t = ‖Q v‖`. -/
theorem acquisition_in_the_metric_of_the_step {l : Θ → ι → Word → ℝ} {θ : Θ}
    (hp : ∀ x ∈ Z, ∀ v, 0 < N.p x v) (hc : ∀ x ∈ Z, ∑ v, l θ x v = 0) {μ : ℝ} (hμ : 0 < μ)
    (hH : ∀ x ∈ Z, Ch5.HessianBound μ (Ch5.centeredLog (N.p x)) (l θ x))
    {A : Θ →L[ℝ] EuclideanSpace ℝ (ι × Word)} (hA : HasFDerivAt (fun θ => N.weighted (l θ)) A θ)
    (Q : Θ →L[ℝ] Θ) {σ : ℝ} (hσ : 0 < σ)
    (hlow : ∀ r : EuclideanSpace ℝ (ι × Word), (∀ x ∉ Z, ∀ v, r (x, v) = 0) →
      (∀ x, ∑ v, r (x, v) = 0) → σ * ‖r‖ ≤ ‖Q (ContinuousLinearMap.adjoint A r)‖) :
    let gZ := gradient (fun θ => N.nll Z (l θ)) θ
    let gB := gradient (fun θ => N.nll Zᶜ (l θ)) θ
    σ ^ 2 * μ * N.excess Z (l θ) ≤ ‖Q gZ‖ ^ 2 ∧
    ∀ ρ b M (n δ : Θ), 0 ≤ ρ → ρ < 1 → δ = ContinuousLinearMap.adjoint Q (Q (gZ + gB)) + n →
      -ρ * ‖Q gZ‖ ^ 2 - b * ‖Q gZ‖ ≤ ⟪Q gZ, Q gB⟫_ℝ + ⟪gZ, n⟫_ℝ →
      (∀ t ∈ Set.Icc (0 : ℝ) 1,
        DifferentiableAt ℝ (fun θ => N.nll Z (l θ)) (θ + t • (-δ)) ∧
        ‖gradient (fun θ => N.nll Z (l θ)) (θ + t • (-δ)) - gZ‖ ≤ M * ‖t • (-δ)‖) →
      N.excess Z (l (θ - δ)) ≤ (1 - (1 - ρ) * σ ^ 2 * μ / 2) * N.excess Z (l θ) +
        b ^ 2 / (2 * (1 - ρ)) + M / 2 * ‖δ‖ ^ 2 := by
  intro gZ gB
  have hgZ : gZ = ContinuousLinearMap.adjoint A (N.residual Z (l θ)) :=
    (N.nll_hasGradientAt hA Z).gradient
  have hL := N.excess_nonneg Z (l θ)
  have h1 : σ ^ 2 * μ * N.excess Z (l θ) ≤ ‖Q gZ‖ ^ 2 := by
    have h2 := hlow (N.residual Z (l θ))
      (fun x hx v => by
        show (if x ∈ Z then _ else (0 : ℝ)) = 0
        rw [if_neg hx])
      (fun x => by
        by_cases hx : x ∈ Z
        · have h3 : ∀ v, (N.residual Z (l θ)) (x, v) =
              Real.sqrt (N.w x) * (Ch5.softmax (l θ x) v - N.p x v) := fun v => by
            show (if x ∈ Z then _ else (0 : ℝ)) = _
            rw [if_pos hx]
          rw [Finset.sum_congr rfl fun v _ => h3 v, ← Finset.mul_sum, Finset.sum_sub_distrib,
            Ch5.natcanc_sum_softmax, N.p_sum, sub_self, mul_zero]
        · refine Finset.sum_eq_zero fun v _ => ?_
          show (if x ∈ Z then _ else (0 : ℝ)) = 0
          rw [if_neg hx])
    rw [← hgZ] at h2
    have h3 := pow_le_pow_left₀ (mul_nonneg hσ.le (norm_nonneg _)) h2 2
    rw [mul_pow] at h3
    have h4 := N.excess_le_residual hμ hc hp hH
    rw [le_div_iff₀ (by positivity)] at h4
    have h5 := mul_le_mul_of_nonneg_left h4 (sq_nonneg σ)
    have h6 : 0 ≤ σ ^ 2 * μ * N.excess Z (l θ) := by positivity
    nlinarith
  refine ⟨h1, fun ρ b M n δ _ hρ1 hδ hint hstep => ?_⟩
  have h2 := metric_step_decrease (J := fun θ => N.nll Z (l θ)) Q rfl h1 hρ1 hδ hint hstep
  have h3 := N.excess_eq Z (l θ)
  rw [N.excess_eq Z (l (θ - δ))]
  linarith

end Natural
end
end LTIntRelease.LTInt.Ch6
