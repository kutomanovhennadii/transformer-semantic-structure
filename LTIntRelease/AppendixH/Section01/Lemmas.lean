/- Auxiliary lemmas for the proofs of Section H.1 of the paper. They are not statements of the paper;
the statements are in `Section01.lean`. -/
import Mathlib

namespace LTIntRelease.LTInt.AppH
open Finset Matrix

/-! ### Helper lemmas -/

theorem sum_dot {ι n : Type*} [Fintype ι] [Fintype n] (c : ι → n → ℝ) (h : n → ℝ) :
    (∑ i, c i) ⬝ᵥ h = ∑ i, c i ⬝ᵥ h := by
  show ∑ j, (∑ i, c i) j * h j = ∑ i, ∑ j, c i j * h j
  rw [Finset.sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [Finset.sum_apply, Finset.sum_mul]

section Rows
variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

/-- A linear form belongs to the row space exactly when it vanishes on the kernel. -/
theorem mem_row_iff (B : Matrix m n ℝ) (l : n → ℝ) :
    l ∈ Submodule.span ℝ (Set.range fun i => B i) ↔ ∀ h, B *ᵥ h = 0 → l ⬝ᵥ h = 0 := by
  constructor
  · intro hl h hh
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hl
    rw [← hc, sum_dot]
    refine sum_eq_zero fun i _ => ?_
    have h1 : B i ⬝ᵥ h = 0 := congrFun hh i
    rw [smul_dotProduct, h1, smul_zero]
  · intro h
    let f : (n → ℝ) →ₗ[ℝ] ℝ := ∑ j, l j • LinearMap.proj j
    have hf : ∀ v, f v = l ⬝ᵥ v := fun v => by
      show (∑ j, l j • LinearMap.proj j : (n → ℝ) →ₗ[ℝ] ℝ) v = ∑ j, l j * v j
      rw [LinearMap.sum_apply]
      rfl
    have h1 : f ∈ (LinearMap.ker B.mulVecLin).dualAnnihilator := by
      rw [Submodule.mem_dualAnnihilator]
      intro w hw
      rw [hf]
      exact h w hw
    rw [← LinearMap.range_dualMap_eq_dualAnnihilator_ker] at h1
    obtain ⟨ψ, hψ⟩ := h1
    refine (Submodule.mem_span_range_iff_exists_fun ℝ).2 ⟨fun i => ψ (Pi.single i 1), ?_⟩
    funext j
    have h2 : l j = ψ (B *ᵥ Pi.single j 1) := by
      have h3 : ψ (B *ᵥ Pi.single j 1) = f (Pi.single j 1) := by
        rw [← hψ]
        rfl
      rw [h3, hf, dotProduct_single, mul_one]
    have h4 : B *ᵥ Pi.single j 1 = ∑ i, B i j • (Pi.single i 1 : m → ℝ) := by
      funext i
      rw [mulVec_single_one, Finset.sum_apply, sum_eq_single i]
      · rw [Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
        rfl
      · intro b _ hb
        rw [Pi.smul_apply, Pi.single_eq_of_ne hb.symm, smul_zero]
      · exact fun hi => (hi (mem_univ _)).elim
    rw [h2, h4, map_sum, Finset.sum_apply]
    refine sum_congr rfl fun i _ => ?_
    rw [map_smul, Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_comm]

/-- The difference of the quadratic function along a shift. -/
theorem quadratic_shift {M : Matrix n n ℝ} (hM : M.IsSymm) (b v h : n → ℝ) :
    (v + h) ⬝ᵥ M *ᵥ (v + h) + b ⬝ᵥ (v + h) =
      v ⬝ᵥ M *ᵥ v + b ⬝ᵥ v + (2 * (v ⬝ᵥ M *ᵥ h) + h ⬝ᵥ M *ᵥ h + b ⬝ᵥ h) := by
  have h1 : h ⬝ᵥ M *ᵥ v = v ⬝ᵥ M *ᵥ h := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hM.eq, dotProduct_comm]
  rw [mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add, dotProduct_add, h1]
  ring

end Rows
end LTIntRelease.LTInt.AppH
