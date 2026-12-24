/- Chapter 8, Section 8.4 of the paper: "A Single Learnable Witness". Helper statement for
Lemma 759. -/
import LTIntRelease.Chapter08.Section01

namespace LTIntRelease.LTInt.Ch8
open Finset
noncomputable section
universe u v

/-- Mass error: the matrix of a step operation does not increase the `ℓ₁` norm. -/
theorem mass_error_contraction {X : Type u} {Y : Type v} [Fintype X] [Fintype Y] [DecidableEq Y]
    (G : X → Y) (a : X → ℝ) : ∑ y, |∑ x, stepMatrix G y x * a x| ≤ ∑ x, |a x| := by
  calc ∑ y, |∑ x, stepMatrix G y x * a x| ≤ ∑ y, ∑ x, stepMatrix G y x * |a x| := by
        refine sum_le_sum fun y _ => (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => ?_)
        rw [abs_mul, abs_of_nonneg]
        unfold stepMatrix
        split <;> norm_num
    _ = ∑ x, |a x| := by
        rw [sum_comm]
        refine sum_congr rfl fun x _ => ?_
        have h1 : ∑ y, stepMatrix G y x = 1 := by simp [stepMatrix]
        rw [← sum_mul, h1, one_mul]

end
end LTIntRelease.LTInt.Ch8
