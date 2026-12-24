/- Section C.8 (Proof of the classifiability theorem): Lemma 812. -/
import LTIntRelease.AppendixC.Section08.Lemmas

namespace LTIntRelease.LTInt.AppC
open Matrix Ch3
noncomputable section

/-! ### Lemma 812. Reduction of vertices -/

/-- Lemma 812 (Reduction of vertices). `R`, `W` are the reader and the writer of a transport vertex, `P`, `Q` the two
readers of a pair vertex, `A` the fixed residual map, `C` the gauge of the vertex. -/
theorem reduction_of_vertices {d f : ℕ} (A : ResGL d) :
    -- transport vertices
    (∀ (R R' : Matrix (Fin f) (Fin d) ℝ) (W W' : Matrix (Fin d) (Fin f) ℝ),
      (∃ C : ResGL f, R' = C.1 * R * A⁻¹.1 ∧ W' = A.1 * W * C⁻¹.1) ↔
        LinearMap.ker R'.mulVecLin = (LinearMap.ker R.mulVecLin).map A.1.mulVecLin ∧
        LinearMap.range W'.mulVecLin = (LinearMap.range W.mulVecLin).map A.1.mulVecLin ∧
        W' * R' = A.1 * W * R * A⁻¹.1) ∧
    -- pair vertices
    ∀ P P' Q Q' : Matrix (Fin f) (Fin d) ℝ,
      (∃ C : ResGL f, P' = C.1 * P * A⁻¹.1 ∧ Q' = (C⁻¹.1)ᵀ * Q * A⁻¹.1) ↔
        LinearMap.ker P'.mulVecLin = (LinearMap.ker P.mulVecLin).map A.1.mulVecLin ∧
        LinearMap.ker Q'.mulVecLin = (LinearMap.ker Q.mulVecLin).map A.1.mulVecLin ∧
        P'ᵀ * Q' = (A⁻¹.1)ᵀ * Pᵀ * Q * A⁻¹.1 := by
  have hker : ∀ M M' : Matrix (Fin f) (Fin d) ℝ,
      LinearMap.ker M'.mulVecLin = (LinearMap.ker M.mulVecLin).map A.1.mulVecLin →
        ∀ x, (M * A⁻¹.1) *ᵥ x = 0 ↔ M' *ᵥ x = 0 := by
    intro M M' h x
    have h1 : x ∈ LinearMap.ker M'.mulVecLin ↔ A⁻¹.1 *ᵥ x ∈ LinearMap.ker M.mulVecLin := by
      rw [h, mem_map_gl]
    rw [LinearMap.mem_ker, LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVecLin_apply,
      Matrix.mulVec_mulVec] at h1
    exact h1.symm
  constructor
  · intro R R' W W'
    constructor
    · rintro ⟨C, rfl, rfl⟩
      refine ⟨?_, ?_, ?_⟩
      · ext x
        rw [mem_map_gl]
        exact ker_conj C R A x
      · ext x
        rw [mem_map_gl]
        exact range_conj C W A x
      · calc A.1 * W * C⁻¹.1 * (C.1 * R * A⁻¹.1) = A.1 * W * (C⁻¹.1 * C.1) * R * A⁻¹.1 := by
              simp only [Matrix.mul_assoc]
          _ = A.1 * W * R * A⁻¹.1 := by rw [Units.inv_mul, Matrix.mul_one]
    · rintro ⟨h1, h2, h3⟩
      obtain ⟨C, hC, hC'⟩ := gauge_exists (R * A⁻¹.1) R' (A.1 * W) W' (hker R R' h1) (by
        rw [h2]
        ext x
        have h4 := range_conj 1 W A x
        rw [inv_one, Units.val_one, Matrix.mul_one] at h4
        rw [h4, mem_map_gl]) (by rw [h3, Matrix.mul_assoc (A.1 * W)])
      exact ⟨C, by rw [hC, Matrix.mul_assoc], hC'⟩
  · intro P P' Q Q'
    constructor
    · rintro ⟨C, rfl, rfl⟩
      refine ⟨?_, ?_, ?_⟩
      · ext x
        rw [mem_map_gl]
        exact ker_conj C P A x
      · ext x
        rw [mem_map_gl]
        exact ker_conj (contra C) Q A x
      · calc (C.1 * P * A⁻¹.1)ᵀ * ((C⁻¹.1)ᵀ * Q * A⁻¹.1)
            = (A⁻¹.1)ᵀ * Pᵀ * (C.1ᵀ * (C⁻¹.1)ᵀ) * Q * A⁻¹.1 := by
              rw [Matrix.transpose_mul, Matrix.transpose_mul]
              simp only [Matrix.mul_assoc]
          _ = (A⁻¹.1)ᵀ * Pᵀ * Q * A⁻¹.1 := by
              rw [← Matrix.transpose_mul C⁻¹.1 C.1, Units.inv_mul, Matrix.transpose_one, Matrix.mul_one]
    · rintro ⟨h1, h2, h3⟩
      have hkP := hker P P' h1
      obtain ⟨C, hC, hC'⟩ := gauge_exists (Q * A⁻¹.1) Q' (P * A⁻¹.1)ᵀ P'ᵀ (hker Q Q' h2)
        (le_antisymm (range_transpose_le _ _ fun x hx => (hkP x).2 hx)
          (range_transpose_le _ _ fun x hx => (hkP x).1 hx))
        (by
          rw [h3, Matrix.transpose_mul]
          simp only [Matrix.mul_assoc])
      refine ⟨contra C, ?_, ?_⟩
      · have h4 := congrArg Matrix.transpose hC'
        rw [Matrix.transpose_transpose, Matrix.transpose_mul, Matrix.transpose_transpose] at h4
        rw [h4, ← Matrix.mul_assoc]
        rfl
      · rw [hC, ← Matrix.mul_assoc]
        show _ = (C.1ᵀ)ᵀ * Q * A⁻¹.1
        rw [Matrix.transpose_transpose]

end
end LTIntRelease.LTInt.AppC
