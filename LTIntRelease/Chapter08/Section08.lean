/- Chapter 8, Section 8.8 of the paper: "Change of the Homomorphism Defect During Training".
Definition 773, Lemma 774, Proposition 775, Lemma 776. -/
import LTIntRelease.Chapter08.Section08.Lemmas

namespace LTIntRelease.LTInt.Ch8
open Finset P04 Ch5
noncomputable section
universe u v
variable {Ω : Type u} [Fintype Ω] {A : Type u} [Fintype A] [DecidableEq A]
  {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ### Definition 773. Natural and residual parts of the vector of trials -/

namespace NaturalReading
variable {L : PredictionSetting Ω A E} {U : SemanticHierarchy Ω} {C : TrialCatalog.{u}}
  {X : CatalogExecution C E} (N : NaturalReading L U X)

/- Definition 773: `naturalPart` in `Section08/Definitions.lean`. -/

/- Definition 773: `residualPart` in `Section08/Definitions.lean`. -/

/-! ### Lemma 774. Natural part of the defect -/

end NaturalReading

/-- Lemma 774. Natural part of the defect. -/
theorem natural_part_of_defect {L : PredictionSetting Ω A E} {U : SemanticHierarchy Ω}
    {C : TrialCatalog.{u}}
    {X : CatalogExecution C E} (N : NaturalReading L U X) :
    (0 ≤ N.kappa ∧ ∀ θ ∈ L.Θ, ‖N.naturalPart θ‖ ^ 2 ≤ N.kappa * L.excess θ) ∧
    -- if only next-symbol rows are present, `κ = max_x w_x / P(x)`
    ((∀ i r, N.row i = some r → ∃ x, r = .nextSymbol x) →
      N.kappa = ⨆ x : L.Ξ, N.nextWeight x / L.P x.1) ∧
    -- if the natural component is absent, `κ = 0`
    ((∀ i, N.row i = none) → N.kappa = 0) := by
  exact ⟨⟨N.natural_part_kappa_nonneg, fun θ hθ => N.natural_part_sq_le hθ⟩,
    N.natural_part_kappa_next, N.natural_part_kappa_none⟩

/-! ### Proposition 775. Estimate of the defect along the trajectory -/

/-- Proposition 775. Estimate of the defect along the trajectory. -/
theorem defect_along_trajectory {L : PredictionSetting Ω A E} {U : SemanticHierarchy Ω}
    {C : TrialCatalog.{u}}
    {X : CatalogExecution C E} (N : NaturalReading L U X) (η Λ : ℝ) (θ : ℕ → E)
    (hθ : L.SmoothTraining η Λ θ) (b j : ℕ → ℝ) (hb : ∀ t, 0 ≤ b t) (hj : ∀ t, 0 ≤ j t) :
    -- on a smooth segment it suffices that `‖DV‖ ≤ b_t` and `j_t = 0`
    (∀ t, (∀ z ∈ segment ℝ (θ t) (θ (t + 1)), ∃ D : E →L[ℝ] X.Space,
        HasFDerivAt N.residualPart D z ∧ ‖D‖ ≤ b t) →
      ‖N.residualPart (θ (t + 1)) - N.residualPart (θ t)‖ ≤ b t * ‖θ (t + 1) - θ t‖) ∧
    -- for a piecewise smooth change `j_t` includes the sum of the norms of the jumps
    (∀ t, Nonempty (PiecewiseSmoothChange N.residualPart (θ t) (θ (t + 1)) (b t) (j t)) →
      ‖N.residualPart (θ (t + 1)) - N.residualPart (θ t)‖ ≤
        b t * ‖θ (t + 1) - θ t‖ + j t) ∧
    ((∀ t, ‖N.residualPart (θ (t + 1)) - N.residualPart (θ t)‖ ≤
        b t * ‖θ (t + 1) - θ t‖ + j t) →
      ∀ l T, l < T →
        Real.sqrt (X.defect (θ T)) ≤ Real.sqrt (N.kappa * L.excess (θ T)) +
          ‖N.residualPart (θ l)‖ +
          Real.sqrt (2 * η * (L.excess (θ l) - L.excess (θ T)) * ∑ t ∈ Ico l T, b t ^ 2) +
          ∑ t ∈ Ico l T, j t) := by
  refine ⟨fun t h => ?_, fun t ⟨P⟩ => trajectory_piecewise_bound P, fun hstep l T hlT => ?_⟩
  · choose! D hD1 hD2 using h
    exact (convex_segment (θ t) (θ (t + 1))).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun z hz => (hD1 z hz).hasFDerivWithinAt) hD2 (left_mem_segment ℝ _ _)
      (right_mem_segment ℝ _ _)
  · have hη := hθ.step_pos
    have hdec := (risk_decrease L η Λ θ hθ).1
    have hd2 : ∀ t, ‖θ (t + 1) - θ t‖ ^ 2 ≤ 2 * η * (L.excess (θ t) - L.excess (θ (t + 1))) := by
      intro t
      have e : θ (t + 1) - θ t = -(η • gradient L.R (θ t)) := by rw [hθ.step t]; abel
      have h1 := hdec t
      have h3 : ‖θ (t + 1) - θ t‖ ^ 2 = η ^ 2 * ‖gradient L.R (θ t)‖ ^ 2 := by
        rw [e, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos hη, mul_pow]
      have h2 : 0 ≤ L.R (θ t) - η / 2 * ‖gradient L.R (θ t)‖ ^ 2 - L.R (θ (t + 1)) := by
        linarith
      unfold PredictionSetting.excess
      rw [h3]
      nlinarith [mul_nonneg hη.le h2]
    have hsumd : ∑ t ∈ Ico l T, ‖θ (t + 1) - θ t‖ ^ 2 ≤
        2 * η * (L.excess (θ l) - L.excess (θ T)) := by
      calc _ ≤ ∑ t ∈ Ico l T, 2 * η * (L.excess (θ t) - L.excess (θ (t + 1))) :=
            Finset.sum_le_sum fun t _ => hd2 t
        _ = 2 * η * (L.excess (θ l) - L.excess (θ T)) := by
            rw [← Finset.mul_sum, trajectory_telescope_Ico (fun t => L.excess (θ t)) hlT.le]
    have hA : 0 ≤ 2 * η * (L.excess (θ l) - L.excess (θ T)) :=
      le_trans (Finset.sum_nonneg fun t _ => sq_nonneg _) hsumd
    have hcs := Real.sum_mul_le_sqrt_mul_sqrt (Ico l T) b (fun t => ‖θ (t + 1) - θ t‖)
    have hV := trajectory_norm_telescope (fun t => N.residualPart (θ t)) hlT.le
    have hVsum : ∑ t ∈ Ico l T, ‖N.residualPart (θ (t + 1)) - N.residualPart (θ t)‖ ≤
        ∑ t ∈ Ico l T, b t * ‖θ (t + 1) - θ t‖ + ∑ t ∈ Ico l T, j t := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun t _ => hstep t
    have hsq : Real.sqrt (∑ t ∈ Ico l T, ‖θ (t + 1) - θ t‖ ^ 2) ≤
        Real.sqrt (2 * η * (L.excess (θ l) - L.excess (θ T))) := Real.sqrt_le_sqrt hsumd
    have hcs2 : ∑ t ∈ Ico l T, b t * ‖θ (t + 1) - θ t‖ ≤
        Real.sqrt (2 * η * (L.excess (θ l) - L.excess (θ T)) * ∑ t ∈ Ico l T, b t ^ 2) := by
      calc _ ≤ Real.sqrt (∑ t ∈ Ico l T, b t ^ 2) * Real.sqrt (∑ t ∈ Ico l T,
              ‖θ (t + 1) - θ t‖ ^ 2) := hcs
        _ ≤ Real.sqrt (∑ t ∈ Ico l T, b t ^ 2) *
              Real.sqrt (2 * η * (L.excess (θ l) - L.excess (θ T))) :=
            mul_le_mul_of_nonneg_left hsq (Real.sqrt_nonneg _)
        _ = _ := by rw [Real.sqrt_mul hA]; ring
    have hX : ‖N.naturalPart (θ T)‖ ≤ Real.sqrt (N.kappa * L.excess (θ T)) :=
      le_trans (le_abs_self _)
        (Real.abs_le_sqrt ((natural_part_of_defect N).1.2 (θ T) (hθ.mem T)))
    have hY : X.Y (θ T) = N.naturalPart (θ T) + N.residualPart (θ T) := by
      unfold NaturalReading.residualPart
      abel
    have hD : Real.sqrt (X.defect (θ T)) = ‖X.Y (θ T)‖ := by
      rw [(X.defect_eq_norm_sq (θ T)).1, Real.sqrt_sq (norm_nonneg _)]
    have hYn := norm_add_le (N.naturalPart (θ T)) (N.residualPart (θ T))
    rw [← hY] at hYn
    rw [hD]
    linarith

/-! ### Lemma 776. Sensitivity under several uses -/

/-- Lemma 776. Sensitivity under several uses. `S h` is the space of the parameter directions to
which the remaining computation of the history `h` is sensitive and `P_h` is the orthogonal
projector onto it. -/
theorem sensitivity_under_several_uses {C : TrialCatalog.{u}} {X : CatalogExecution C E}
    (V : E → X.Space) (z : E) (DV : E →L[ℝ] X.Space) (hV : HasFDerivAt V DV z)
    (S : C.History → Submodule ℝ E) (B ξ : ℝ) (hB : 0 ≤ B) (hξ : 0 ≤ ξ)
    (hS : ∀ h u, ‖historyBlock h (DV u)‖ ≤ B * ‖(S h).orthogonalProjection u‖ + ξ * ‖u‖) :
    ‖fderiv ℝ V z‖ ≤ B * Real.sqrt ‖∑ h, C.μ h •
      ((S h).subtypeL.comp (S h).orthogonalProjection)‖ + ξ := by
  rw [hV.fderiv]
  set T : E →L[ℝ] E := ∑ h, C.μ h • ((S h).subtypeL.comp (S h).orthogonalProjection) with hT
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u => ?_
  have hinner : ∑ h, C.μ h * ‖(S h).orthogonalProjection u‖ ^ 2 = @inner ℝ _ _ (T u) u := by
    rw [hT, ContinuousLinearMap.sum_apply, sum_inner]
    refine Finset.sum_congr rfl fun h _ => ?_
    simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply,
      real_inner_smul_left]
    rw [sensitivity_inner_projection]
  have hbound : ∑ h, C.μ h * ‖(S h).orthogonalProjection u‖ ^ 2 ≤ ‖T‖ * ‖u‖ ^ 2 := by
    rw [hinner]
    calc @inner ℝ _ _ (T u) u ≤ ‖T u‖ * ‖u‖ := real_inner_le_norm _ _
      _ ≤ ‖T‖ * ‖u‖ * ‖u‖ := mul_le_mul_of_nonneg_right (T.le_opNorm u) (norm_nonneg _)
      _ = ‖T‖ * ‖u‖ ^ 2 := by ring
  have h1 := sensitivity_weighted_triangle C.μ C.μ_pos C.μ_sum
    (fun h => ‖historyBlock h (DV u)‖) (fun h => ‖(S h).orthogonalProjection u‖) B (ξ * ‖u‖) hB
    (mul_nonneg hξ (norm_nonneg _)) (fun h => norm_nonneg _) (fun h => hS h u)
  have h2 : ‖DV u‖ = Real.sqrt (∑ h, C.μ h * ‖historyBlock h (DV u)‖ ^ 2) := by
    rw [← sensitivity_norm_sq, Real.sqrt_sq (norm_nonneg _)]
  have h3 : Real.sqrt (∑ h, C.μ h * ‖(S h).orthogonalProjection u‖ ^ 2) ≤
      Real.sqrt ‖T‖ * ‖u‖ := by
    calc _ ≤ Real.sqrt (‖T‖ * ‖u‖ ^ 2) := Real.sqrt_le_sqrt hbound
      _ = Real.sqrt ‖T‖ * ‖u‖ := by
          rw [Real.sqrt_mul (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)]
  rw [h2]
  calc _ ≤ B * Real.sqrt (∑ h, C.μ h * ‖(S h).orthogonalProjection u‖ ^ 2) + ξ * ‖u‖ := h1
    _ ≤ B * (Real.sqrt ‖T‖ * ‖u‖) + ξ * ‖u‖ := by gcongr
    _ = (B * Real.sqrt ‖T‖ + ξ) * ‖u‖ := by ring

end
end LTIntRelease.LTInt.Ch8
