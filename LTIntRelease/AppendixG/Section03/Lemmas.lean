/- Auxiliary lemmas for the proofs of Section G.3 of the paper. They are not statements of the paper;
the statements are in `Section03.lean`. -/
import LTIntRelease.Chapter02.Section12
import LTIntRelease.Chapter02.Revised.Ident
import LTIntRelease.Chapter06.Core.LegacyRead
import LTIntRelease.Chapter06.Core.LegacyRecognition

namespace LTIntRelease.LTInt.AppG
open Finset P01R Ch2
noncomputable section
universe u v w

/-! ### Proposition 828. At which step the responses diverge -/

/-- The difference of the probabilities of an event does not exceed the total variation of the two laws. -/
theorem event_le_tvW {α : Type u} [Fintype α] (H : ℕ) (Q Q' : List α → ℝ) (h : wsum H Q = wsum H Q')
    (E : Set (List α)) [DecidablePred (· ∈ E)] :
    wsum H (fun w => if w ∈ E then Q w else 0) - wsum H (fun w => if w ∈ E then Q' w else 0) ≤ tvW H Q Q' := by
  have h1 : wsum H (fun w => (if w ∈ E then Q w else 0) + 1 / 2 * Q' w) ≤
      wsum H (fun w => (1 / 2 * |Q w - Q' w| + 1 / 2 * Q w) + if w ∈ E then Q' w else 0) := by
    refine wsum_mono H fun w => ?_
    by_cases hw : w ∈ E
    · rw [if_pos hw, if_pos hw]
      linarith [le_abs_self (Q w - Q' w)]
    · rw [if_neg hw, if_neg hw]
      linarith [neg_abs_le (Q w - Q' w)]
  rw [wsum_add, wsum_add, wsum_add, wsum_mul, wsum_mul, wsum_mul, h] at h1
  unfold tvW
  linarith

end
end LTIntRelease.LTInt.AppG
