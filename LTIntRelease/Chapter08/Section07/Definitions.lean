/- Definitions of Section 8.7 of the paper. The statements are in `Section07.lean`. -/
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.InnerProductSpace.Projection

namespace LTIntRelease.LTInt.Ch8
noncomputable section
universe u v

/-! ### Definition 771. Saving at execution -/

/-- The admissible ways of fulfilling one requirement of a history in the current model. The cost
of a way is the common expense, counted once, plus its own computation, connection, transfer
and preservation of the representation. -/
structure ExecutionWays where
  Way : Type u
  /-- the declared functions that a way preserves, and its quality. -/
  Functions : Type u
  Quality : Type u
  functions : Way → Functions
  quality : Way → Quality
  required : Functions
  consistent : Set Quality
  /-- the way reads a previously formed value. -/
  reads : Way → Prop
  /-- the way computes the value anew. -/
  computesAnew : Way → Prop
  common : ℝ
  computation : Way → ℝ
  connection : Way → ℝ
  transfer : Way → ℝ
  preservation : Way → ℝ

namespace ExecutionWays
variable (W : ExecutionWays.{u})

/-- The cost of a way. -/
def cost (w : W.Way) : ℝ :=
  W.common + W.computation w + W.connection w + W.transfer w + W.preservation w

/-- The ways that preserve the declared functions with a consistent quality. -/
def Admissible (w : W.Way) : Prop := W.functions w = W.required ∧ W.quality w ∈ W.consistent

/-- The admissible ways that read a previously formed value. -/
def readWays : Set W.Way := {w | W.Admissible w ∧ W.reads w}

/-- The admissible ways that compute the value anew. -/
def newWays : Set W.Way := {w | W.Admissible w ∧ W.computesAnew w}

/-- `K^read(h)`: the infimum of the cost over the ways that read. -/
def readCost : ℝ := sInf (W.cost '' W.readWays)

/-- `K^new(h)`: the infimum of the cost over the ways that compute anew. -/
def newCost : ℝ := sInf (W.cost '' W.newWays)

/-- Comparability: both admissible classes are nonempty and both infima are finite. -/
def Comparable : Prop :=
  W.readWays.Nonempty ∧ W.newWays.Nonempty ∧
    BddBelow (W.cost '' W.readWays) ∧ BddBelow (W.cost '' W.newWays)

open Classical in
/-- Definition 771. The saving at execution `G(h) = [K^new(h) - K^read(h)]₊`. When
comparability has not been established, the zero lower bound is taken. -/
def saving : ℝ := if W.Comparable then max (W.newCost - W.readCost) 0 else 0

end ExecutionWays
end
end LTIntRelease.LTInt.Ch8
