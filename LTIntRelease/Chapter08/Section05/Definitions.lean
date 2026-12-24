/- Definitions of Section 8.5 of the paper. The statements are in `Section05.lean`. -/
import LTIntRelease.Chapter08.Section03
import LTIntRelease.Chapter02.Revised.Law
import Mathlib.Data.Finsupp.Basic

namespace LTIntRelease.LTInt.Ch8
open Finset P01R
noncomputable section
universe u v w x y z

/-! ### Continuation laws and their refinement -/

/-- The mass of the complete continuations that begin with `a`. -/
def prefixMass {S : Type u} [DecidableEq S] (p : List S →₀ ℝ) (a : List S) : ℝ :=
  ∑ t ∈ p.support.filter (fun t => a <+: t), p t

/-- States with laws of the complete continuation on a finite horizon and the update after a
token. A complete continuation ends when the process stops (EOS or the horizon), so a law is
finitely supported on strings of tokens. For the external side `State` is the set of external
states, `law s = P_s` and `update s a = D_a s`; for the model `law z = Q_z` and
`update z a = U_a z`. The update is the refinement of the law on positive prefixes. -/
structure ContinuationProcess (S : Type u) [DecidableEq S] where
  State : Type v
  law : State → List S →₀ ℝ
  update : State → S → State
  nonneg : ∀ s t, 0 ≤ law s t
  total : ∀ s, prefixMass (law s) [] = 1
  refine : ∀ s a, 0 < prefixMass (law s) [a] →
    ∀ t, law (update s a) t = law s (a :: t) / prefixMass (law s) [a]

namespace ContinuationProcess
variable {S : Type u} [DecidableEq S] (P : ContinuationProcess.{u, v} S)

/-- The state after the successive updates by the tokens of a string. -/
def after (s : P.State) (t : List S) : P.State := t.foldl P.update s

/-- The probability with which the autoregressive process started in `s` generates the complete
text `t`: at each step the common decoder chooses the next token with its conditional probability
and the state is updated; at the end the process stops. -/
def generated : P.State → List S → ℝ
  | s, [] => P.law s []
  | s, a :: t => prefixMass (P.law s) [a] * generated (P.update s a) t

/-- The probability of a structural event `e` observed from the full generated text through the
stochastic kernel `B(e ∣ t)`. -/
def eventProbability {E : Type w} (s : P.State) (B : List S → E → ℝ) (e : E) : ℝ :=
  ∑ t ∈ (P.law s).support, P.generated s t * B t e

/-- The prefixes that have positive probability from `s`. -/
def Positive (s : P.State) (t : List S) : Prop := 0 < prefixMass (P.law s) t

end ContinuationProcess

/-! ### Lemma 762. Calibrated transitions -/

/-- A word of partial actions `f i : K i → K (i+1)` on classes and the relations of actual
transitions of these actions; `π` assigns to an actual state its class. -/
structure TransitionWord where
  State : ℕ → Type u
  Cls : ℕ → Type v
  π : ∀ i, State i → Cls i
  action : ∀ i, Cls i → Option (Cls (i + 1))
  Transition : ∀ i, State i → State (i + 1) → Prop

namespace TransitionWord
variable (W : TransitionWord.{u, v})

/-- Every actual transition `x → y` of the action `f` is calibrated: `π(y) = f(π(x))`. -/
def Calibrated : Prop :=
  ∀ i x y, W.Transition i x y → W.action i (W.π i x) = some (W.π (i + 1) y)

/-- The composition `f_n ∘ ⋯ ∘ f_1`. -/
def composite : ∀ n, W.Cls 0 → Option (W.Cls n)
  | 0, a => some a
  | n + 1, a => (composite n a).bind (W.action n)

/-- The relation of complete actual histories of the word of length `n`. -/
def History : ∀ n, W.State 0 → W.State n → Prop
  | 0, x, y => x = y
  | n + 1, x, y => ∃ z, History n x z ∧ W.Transition n z y

/-- The projection of the relation of actual histories onto the classes. -/
def Projection (n : ℕ) (a : W.Cls 0) (b : W.Cls n) : Prop :=
  ∃ x y, W.History n x y ∧ W.π 0 x = a ∧ W.π n y = b

end TransitionWord
end
end LTIntRelease.LTInt.Ch8
