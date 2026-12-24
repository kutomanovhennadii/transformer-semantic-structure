/- Auxiliary lemmas for the proofs of Section G.1 of the paper. They are not statements of the paper;
the statements are in `Section01.lean`. -/
import LTIntRelease.Chapter06.Core.LegacySemanticPhysicalInterpolation
import LTIntRelease.Chapter06.Core.LegacyAnalyticNull
import Mathlib.Data.Matrix.Rank

namespace LTIntRelease.LTInt.AppG
open Finset MeasureTheory P05
open LTIntRelease.Literature.ModernCausal.AnchorSimulation (siluValue scaledSiLU)
noncomputable section

/-! ### Lemma 815. Writing on a finite set -/

/-- The interpolation of Lemma 815 with the width equal to the number of nodes. -/
theorem writing_square {d N : ℕ} {O : Type*} (x : Fin N → Fin d → ℝ) (hx : Function.Injective x) (a : Fin d)
    {α : ℝ} (hα : α ≠ 0) (ha : ∀ i, x i a = α) (ρ : Fin N → ℝ) (hρ : ∀ i, 0 < ρ i) (Y : Fin N → O → ℝ) :
    ∃ (G V : Fin N → Fin d → ℝ) (W : O → Fin N → ℝ), ∀ i o,
      ∑ j, W o j * (siluValue (dotProduct (G j) ((ρ i)⁻¹ • x i)) * dotProduct (V j) ((ρ i)⁻¹ • x i)) = Y i o := by
  obtain ⟨b, -, hsep⟩ := LTabs.A11.bounded_projection x hx
  have hα' : 0 < |α| := abs_pos.2 hα
  obtain ⟨z, hz⟩ : ∃ z : Fin N → ℝ, ∀ i, z i = ∑ c, (b : ℝ) ^ c.val * x i c := ⟨fun i => _, fun _ => rfl⟩
  have hzi : Function.Injective z := fun i i' h => hsep (by
    show LTabs.A11.linearProjection (b : ℝ) (x i) = LTabs.A11.linearProjection (b : ℝ) (x i')
    have h1 : ∀ i, LTabs.A11.linearProjection (b : ℝ) (x i) = z i := fun i => (hz i).symm
    rw [h1, h1, h])
  have hsi : Function.Injective fun i => z i / |α| := fun i i' h => hzi ((div_left_inj' hα'.ne').1 h)
  obtain ⟨π, hπ⟩ := LTabs.A11.sort_nodes (fun i => z i / |α|) hsi
  obtain ⟨t, ht⟩ : ∃ t : Fin N → ℝ, t = (fun i => z i / |α|) ∘ π := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r : Fin N → ℝ, ∀ i, r i = |α| / ρ (π i) := ⟨fun i => _, fun _ => rfl⟩
  rw [← ht] at hπ
  have hr0 : ∀ i, 0 < r i := fun i => by rw [hr]; exact div_pos hα' (hρ _)
  obtain ⟨k, hk, hdet⟩ := semantic_smooth_matrix_exists t (semanticThreshold t) r hr0
    (semantic_threshold_diagonal t hπ) (semantic_threshold_triangle t hπ)
  obtain ⟨W, hW⟩ := semantic_smooth_matrix_fit t (semanticThreshold t) r k hdet (fun i => Y (π i))
  obtain ⟨u, hu⟩ : ∃ u : Fin d → ℝ, u = fun c => (b : ℝ) ^ c.val := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v : Fin d → ℝ, v = Pi.single a (|α| / α) := ⟨_, rfl⟩
  have hux : ∀ i, dotProduct u ((ρ (π i))⁻¹ • x (π i)) = r i * t i := by
    intro i
    have h1 : dotProduct u (x (π i)) = z (π i) := by rw [hz, hu]; rfl
    have h2 : t i = z (π i) / |α| := by rw [ht]; rfl
    rw [dotProduct_smul, h1, h2, hr, smul_eq_mul]
    have := (hρ (π i)).ne'
    field_simp
    ring
  have hvx : ∀ i, dotProduct v ((ρ (π i))⁻¹ • x (π i)) = r i := by
    intro i
    rw [dotProduct_smul, hv, single_dotProduct, ha, hr, smul_eq_mul]
    have := (hρ (π i)).ne'
    field_simp
  refine ⟨fun j => k • (u - semanticThreshold t j • v), fun j => k⁻¹ • v, W, fun i o => ?_⟩
  obtain ⟨i, rfl⟩ := π.surjective i
  rw [← hW i o]
  refine sum_congr rfl fun j _ => ?_
  have h1 : dotProduct (k • (u - semanticThreshold t j • v)) ((ρ (π i))⁻¹ • x (π i)) =
      k * (r i * (t i - semanticThreshold t j)) := by
    rw [smul_dotProduct, sub_dotProduct, smul_dotProduct, hux, hvx, smul_eq_mul, smul_eq_mul]
    ring
  have h2 : dotProduct (k⁻¹ • v) ((ρ (π i))⁻¹ • x (π i)) = k⁻¹ * r i := by
    rw [smul_dotProduct, hvx, smul_eq_mul]
  rw [h1, h2]
  show _ = r i * (siluValue (k * (r i * (t i - semanticThreshold t j))) / k) * W o j
  rw [div_eq_mul_inv]
  ring

/-! ### Proposition 817. What a nontrivial minor gives -/

/-- A nonzero minor of order `r` bounds the rank from below. -/
theorem rank_ge_of_minor {I J : Type*} [Fintype I] [Fintype J] {r : ℕ} (M : Matrix I J ℝ) (f : Fin r → I)
    (g : Fin r → J) (h : (M.submatrix f g).det ≠ 0) : r ≤ M.rank := by
  have h1 : LinearIndependent ℝ fun i => M (f i) :=
    LinearIndependent.of_comp (LinearMap.funLeft ℝ ℝ g) (Matrix.linearIndependent_rows_of_det_ne_zero h)
  have h2 := finrank_span_eq_card h1
  rw [Fintype.card_fin] at h2
  rw [Matrix.rank_eq_finrank_span_row]
  refine h2.symm.le.trans (Submodule.finrank_mono (Submodule.span_mono ?_))
  rintro _ ⟨i, rfl⟩
  exact ⟨f i, rfl⟩

end
end LTIntRelease.LTInt.AppG
