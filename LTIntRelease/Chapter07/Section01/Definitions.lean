/- Chapter 7, Section 7.1: definitions (the live state with its continuation law). -/
import Mathlib

namespace LTIntRelease.LTInt.Ch7
open Finset
noncomputable section
universe u v

/-- The computation at a complete live boundary: `state p` is the live state after the text `p`, `step z a` is the
standard step `U_a(z)`, `read z` is the law of the next symbol read from the state, and `law p` is the law of the next
symbol that the transformer assigns after the text `p`. -/
structure LiveModel (A : Type u) (State : Type v) [Fintype A] where
  law : List A → A → ℝ
  state : List A → State
  step : State → A → State
  read : State → A → ℝ
  read_nonneg : ∀ z a, 0 ≤ read z a
  read_sum : ∀ z, ∑ a, read z a = 1
  law_eq : ∀ p, law p = read (state p)
  state_append : ∀ p a, state (p ++ [a]) = step (state p) a

/-- The probability of the word `w` as a continuation of the text `p`: the product of the laws of the next symbol. -/
def textLaw {A : Type u} (law : List A → A → ℝ) : List A → List A → ℝ
  | _, [] => 1
  | p, a :: w => law p a * textLaw law (p ++ [a]) w

/-- The admissible completions of the residual horizon `h`: a word ends with its first symbol `eos` or has the length
`h`. -/
def completions {A : Type u} [Fintype A] [DecidableEq A] (eos : A) : ℕ → Finset (List A)
  | 0 => {[]}
  | h + 1 => insert [eos] (((univ.erase eos) ×ˢ completions eos h).image fun p => p.1 :: p.2)

namespace LiveModel
variable {A : Type u} {State : Type v} [Fintype A] (M : LiveModel A State)

/-- `Q_z(w)`: the probability of the word `w` from the live state `z`. -/
def wordLaw : State → List A → ℝ
  | _, [] => 1
  | z, a :: w => M.read z a * wordLaw (M.step z a) w

/-- The state after the standard steps along the word `u`. -/
def run (z : State) (u : List A) : State := u.foldl M.step z

/-- `Q_z(a)`: the sum of the probabilities of all admissible completions after `a`, when `h` symbols remain after
`a`. -/
def firstMass [DecidableEq A] (eos : A) (h : ℕ) (z : State) (a : A) : ℝ :=
  ∑ v ∈ completions eos h, M.wordLaw z (a :: v)

end LiveModel
end
end LTIntRelease.LTInt.Ch7
