/- Chapter 8, Section 8.6 of the paper: "Homomorphism Defect".
Definitions 763, 764, 765, Lemma 767, Definition 768, Lemma 770. -/
import LTIntRelease.Chapter08.Section06.Lemmas

namespace LTIntRelease.LTInt.Ch8
open Finset P04
noncomputable section
universe u v w x

/-! ### Definition 763. Trial catalog -/

/- Definition 763: `TrialCatalog` in `Section06/Definitions.lean`. -/

/-! ### Definition 764. Discrepancy vector -/

/- Definition 764: `TrialResult.discrepancy` in `Section06/Definitions.lean`. -/

namespace CatalogExecution
variable {C : TrialCatalog.{u}} {Θ : Type v} (X : CatalogExecution C Θ)

/-! ### Definition 765. Homomorphism defect -/

/- Definition 765: `defect` in `Section06/Definitions.lean`. -/

end CatalogExecution

/-! ### Lemma 767. Estimates by histories and trials -/

/-- Lemma 767. Estimates by histories and trials. -/
theorem estimates_by_histories {C : TrialCatalog.{u}} {Θ : Type v} (X : CatalogExecution C Θ)
    (θ : Θ) :
    (∀ t : ℝ, 0 < t → open Classical in
      ∑ h ∈ univ.filter (fun h => t ≤ X.e θ h), C.μ h ≤ X.defect θ / t) ∧
    ∀ h j, ‖X.y θ ⟨h, j⟩‖ ^ 2 ≤ X.defect θ / (C.μ h * C.lam h j) := by
  have hD := (CatalogExecution.defect_eq_norm_sq X θ).2.1
  have hnn : ∀ h, 0 ≤ C.μ h * X.e θ h := fun h =>
    mul_nonneg (C.μ_pos h).le (estimates_e_nonneg X θ h)
  refine ⟨fun t ht => ?_, fun h j => ?_⟩
  · have key : ∀ S : Finset C.History, (∀ h ∈ S, t ≤ X.e θ h) →
        (∑ h ∈ S, C.μ h) * t ≤ X.defect θ := by
      intro S hS
      calc (∑ h ∈ S, C.μ h) * t = ∑ h ∈ S, C.μ h * t := Finset.sum_mul _ _ _
        _ ≤ ∑ h ∈ S, C.μ h * X.e θ h :=
            Finset.sum_le_sum fun h hh => mul_le_mul_of_nonneg_left (hS h hh) (C.μ_pos h).le
        _ ≤ ∑ h, C.μ h * X.e θ h :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) fun h _ _ => hnn h
        _ = X.defect θ := hD.symm
    exact (le_div_iff₀ ht).2 (key _ fun h hh => (Finset.mem_filter.1 hh).2)
  · rw [le_div_iff₀ (mul_pos (C.μ_pos h) (C.lam_pos h j))]
    calc ‖X.y θ ⟨h, j⟩‖ ^ 2 * (C.μ h * C.lam h j) = C.μ h * (C.lam h j * ‖X.y θ ⟨h, j⟩‖ ^ 2) := by
          ring
      _ ≤ C.μ h * X.e θ h :=
          mul_le_mul_of_nonneg_left
            (Finset.single_le_sum (f := fun j => C.lam h j * ‖X.y θ ⟨h, j⟩‖ ^ 2)
              (fun j _ => mul_nonneg (C.lam_pos h j).le (sq_nonneg _)) (Finset.mem_univ j))
            (C.μ_pos h).le
      _ ≤ ∑ h, C.μ h * X.e θ h :=
          Finset.single_le_sum (f := fun h => C.μ h * X.e θ h) (fun h _ => hnn h)
            (Finset.mem_univ h)
      _ = X.defect θ := hD.symm

/-! ### Definition 768. Functional defect -/

/- Definition 768: `FunctionalReading.defect` in `Section06/Definitions.lean`. -/

/-! ### Lemma 770. Signature error through the natural risk -/

/-- Lemma 770. Signature error through the natural risk. `R h` are the responses on the actually
reached mixed input of the successful comparable rows of the history `h`, and `B h` bounds their
total deviation from the natural responses of the support. -/
theorem signature_error_by_risk {H : Type w} [Fintype H] (Z : H → NaturalSupport.{u, v})
    (m : ℕ) (wmin : ℝ) (hw : 0 < wmin) (hcard : ∀ h, Fintype.card (Z h).Obs ≤ m)
    (hweight : ∀ h d, wmin ≤ (Z h).ω d) :
    -- 1. the signature error on the support
    (∀ h, ∃ C : ℝ, 0 ≤ C ∧ C ≤ Real.sqrt (2 * m / wmin) ∧
      (Z h).signatureError (Z h).Q ≤ C * Real.sqrt (Z h).risk) ∧
    -- 2. the raw functional error on the actually reached mixed input
    ∀ (μ : H → ℝ), (∀ h, 0 ≤ μ h) → ∀ C : H → ℝ,
      (∀ h, 0 ≤ C h ∧ (Z h).signatureError (Z h).Q ≤ C h * Real.sqrt (Z h).risk) →
      ∀ (R : ∀ h d, (Z h).Outcome d → ℝ) (B : H → ℝ),
        (∀ h, ∑ d, ∑ a, |R h d a - (Z h).Q d a| ≤ B h) →
        ∑ h, μ h * (Z h).signatureError (R h) ^ 2 ≤
          2 * ∑ h, μ h * C h ^ 2 * (Z h).risk + 2 * ∑ h, μ h * B h ^ 2 := by
  have hrisk : ∀ h, 0 ≤ (Z h).risk := fun h =>
    signature_error_risk_nonneg (Z h) fun d => hw.le.trans (hweight h d)
  refine ⟨fun h => ⟨Real.sqrt (2 * m / wmin), Real.sqrt_nonneg _, le_rfl, ?_⟩, ?_⟩
  · exact signature_error_support_bound (Z h) m wmin hw (hcard h) (hweight h)
  · intro μ hμ C hC R B hB
    calc ∑ h, μ h * (Z h).signatureError (R h) ^ 2
        ≤ ∑ h, (2 * (μ h * C h ^ 2 * (Z h).risk) + 2 * (μ h * B h ^ 2)) :=
          Finset.sum_le_sum fun h _ => by
            have := signature_error_triangle (Z h) (R h) (B h) (C h) (hB h) (hC h).2 (hrisk h)
            nlinarith [mul_le_mul_of_nonneg_left this (hμ h)]
      _ = 2 * ∑ h, μ h * C h ^ 2 * (Z h).risk + 2 * ∑ h, μ h * B h ^ 2 := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]

end
end LTIntRelease.LTInt.Ch8
