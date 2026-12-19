/- Semantic invariants and carriers.
Related numbered paper statements: 399, 402, 403, 423. -/
import LTIntRelease.Chapter07.Core.Specializations

import LTIntRelease.Chapter07.Core.DuplicateWitness

import LTIntRelease.Chapter07.Core.CacheIdentification

namespace LTIntRelease.LTInt.P06

open Finset

-- An empty difference set is a real obstruction if it is required.

/- Paper statement 402 (partial). -/
theorem regression_empty_difference :
    ∀ g : Finset Bool, ¬ Covers ({∅} : Set (Finset Bool)) g := by
  intro g h
  obtain ⟨i,hi,_⟩ := h ∅ (by simp)
  simpa using hi

-- A defined language-undefined value is not physical refusal.

/- Paper statement 402 (partial). -/
theorem regression_undefined_not_refusal :
    (some (none : Option Bool) : Option (Option Bool)) ≠ none := by decide

-- If nothing changes at a row, the forbidden pattern is empty.

/- Paper statement 403 (full). -/
theorem regression_identical_row (a : Bool → Bool) (g : Finset Bool) :
    g ∩ differences a a = ∅ := by
  classical
  have he : differences a a = ∅ := by
    ext i
    simp [mem_differences]
  rw [he]
  simp

-- Joint code: each coordinate alone is insufficient.

/- Paper statement 423 (partial). -/
theorem regression_xor_not_left :
    ¬ ∀ x y : Bool × Bool, x.1 = y.1 →
      (x.1 != x.2) = (y.1 != y.2) := by
  intro h
  have he := h (false,false) (false,true) rfl
  simp at he

/- Paper statement 423 (partial). -/
theorem regression_xor_not_right :
    ¬ ∀ x y : Bool × Bool, x.2 = y.2 →
      (x.1 != x.2) = (y.1 != y.2) := by
  intro h
  have he := h (false,false) (true,false) rfl
  simp at he

-- Different labels may have the same decoded reaction only if
-- separation is absent; same sign and different record are possible.

/- Paper statement 399 (full). -/
theorem regression_record_vs_reaction :
    (-1 : ℝ) + (1-(-1))/4 < 0 ∧
      (-1 : ℝ) + (1-(-1))/4 ≠ -1 := by norm_num

-- A group passing a fixed trial need not pass after adding a port.
-- Reader uses the full physical tuple (no mask-specific answer).

end LTIntRelease.LTInt.P06

