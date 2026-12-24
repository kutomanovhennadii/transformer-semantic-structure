/- Auxiliary lemmas for Section 5.5 of the paper: Lemma 490: norms and logarithms. -/
import LTIntRelease.Chapter05.Section05.Lemmas.Projectors
import LTIntRelease.Chapter05.Section03.Lemmas

namespace LTIntRelease.LTInt.Ch5
open scoped InnerProductSpace
open Finset
noncomputable section
universe u

/-! ### Lemma 490: auxiliary facts -/

theorem norm_sq_euclid_sub {O : Type*} [Fintype O] (a b : O → ℝ) :
    ‖((WithLp.equiv 2 (O → ℝ)).symm a - (WithLp.equiv 2 (O → ℝ)).symm b : EuclideanSpace ℝ O)‖ ^ 2 =
      ∑ y, (a y - b y) ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  simp [Real.norm_eq_abs, sq_abs]

theorem log_sub_log_le {s t a : ℝ} (ha : 0 < a) (hs : a ≤ s) (ht : a ≤ t) :
    Real.log s - Real.log t ≤ |s - t| / a := by
  have hs0 : 0 < s := ha.trans_le hs
  have ht0 : 0 < t := ha.trans_le ht
  have h1 := Real.log_le_sub_one_of_pos (div_pos hs0 ht0)
  rw [Real.log_div hs0.ne' ht0.ne'] at h1
  have e : (s - t) / t = s / t - 1 := by field_simp
  have h2 : (s - t) / t ≤ |s - t| / a := by
    rw [div_le_div_iff ht0 ha]
    nlinarith [mul_le_mul_of_nonneg_left ht (abs_nonneg (s - t)),
      mul_le_mul_of_nonneg_right (le_abs_self (s - t)) ha.le]
  linarith

theorem abs_log_sub_log_le {s t a : ℝ} (ha : 0 < a) (hs : a ≤ s) (ht : a ≤ t) :
    |Real.log s - Real.log t| ≤ |s - t| / a := by
  rw [abs_le]
  refine ⟨?_, log_sub_log_le ha hs ht⟩
  have := log_sub_log_le ha ht hs
  rw [abs_sub_comm] at this
  linarith

end
end LTIntRelease.LTInt.Ch5
