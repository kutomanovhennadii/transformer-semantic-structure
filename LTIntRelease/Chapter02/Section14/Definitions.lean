/- Definitions of Section 2.14 of the paper: "Stability of Observation Classes".
The section has no numbered definition. The total variation distance `TV` and the distance
`d(a, b)` of Lemma 203 are the existing `P01R.tvO` and `P01R.dmax` of
`Chapter02/Revised/Stability.lean`; the only new notion is the auxiliary predicate that a function
on a finite outcome set is a law. -/
import LTIntRelease.Chapter02.Revised.Stability

namespace LTIntRelease.LTInt.Ch2
open Finset
noncomputable section

/-- A law on a finite set of outcomes: nonnegative weights with sum one. Used only in the
sharpness statement of Lemma 203, item 3. -/
def IsLawOn {Out : Type*} [Fintype Out] (p : Out → ℝ) : Prop :=
  (∀ o, 0 ≤ p o) ∧ ∑ o, p o = 1

end

end LTIntRelease.LTInt.Ch2
