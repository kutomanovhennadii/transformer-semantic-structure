/- Auxiliary lemmas for the proofs of Section C.8 of the paper. They are not statements of the paper;
the statements are in `Section08.lean`. -/
import LTIntRelease.Chapter03.Section07.Lemmas.Compact

namespace LTIntRelease.LTInt.AppC
open Matrix Ch3
noncomputable section

/-- A point lies in the image of a subspace under an invertible map if and only if its preimage lies in the
subspace. -/
theorem mem_map_gl {d : ℕ} (A : ResGL d) (U : Submodule ℝ (Fin d → ℝ)) (x : Fin d → ℝ) :
    x ∈ U.map A.1.mulVecLin ↔ A⁻¹.1 *ᵥ x ∈ U := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    show A⁻¹.1 *ᵥ (A.1 *ᵥ y) ∈ U
    rw [gl_inv_mulVec]
    exact hy
  · intro h
    exact ⟨_, h, gl_mulVec_inv A x⟩

end
end LTIntRelease.LTInt.AppC
