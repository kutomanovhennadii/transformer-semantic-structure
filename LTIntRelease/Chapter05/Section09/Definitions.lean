/- Definitions of Section 5.9 of the paper: "Two steps on a finite language". The statements are in
`Section09.lean`. -/
import LTIntRelease.Chapter05.Section01
import LTIntRelease.Chapter05.Section05.Definitions
import LTIntRelease.Chapter05.Section06.Lemmas

namespace LTIntRelease.LTInt.Ch5
open Finset P01R P04
noncomputable section

/-! ### Definition 542. Finite language of two steps -/

namespace TwoStep

/-- The words of the language. -/
inductive Word
  | zero | two | image | preimage | linked | along | back | and | statement | rest | eos
  deriving DecidableEq, Fintype

/-- The number `1` or `-1` of a sign. -/
def sgn (b : Bool) : ℝ := if b then 1 else -1

/-- The word of the first object: `0` for `u = 1` and `2` for `u = -1`. -/
def firstWord (u : Bool) : Word := if u then .zero else .two

/-- The word of the role: the direct image for `v = 1` and the inverse image for `v = -1`. -/
def roleWord (v : Bool) : Word := if v then .image else .preimage

/-- The word of the last object: `2` for `w = 1` and `0` for `w = -1`. -/
def lastWord (w : Bool) : Word := if w then .two else .zero

/-- The object of the four-element cycle named by a word. -/
def object : Word → ZMod 4
  | .two => 2
  | _ => 0

/-- The object named by the noun phrase: the relation `E` maps each object to the next one. -/
def named (u v : Bool) : ZMod 4 :=
  if v then object (firstWord u) + 1 else object (firstWord u) - 1

/-- The first prefix `x₁`. -/
def x₁ (s : Bool × Bool) : List Word := [firstWord s.1, roleWord s.2, .linked]

/-- The second prefix `x₂`. -/
def x₂ (s : (Bool × Bool) × Bool) : List Word := x₁ s.1 ++ [.along, lastWord s.2]

/-- The index of a text: the two roles and the branch (`none` is the branch "back", `some (w, t)` the direct
branch with the sign `w` and the continuation `t`: "and" or the end of the text). -/
abbrev Idx := (Bool × Bool) × Option (Bool × Bool)

/-- The texts of the language. -/
def text : Idx → List Word
  | (s, none) => x₁ s ++ [.back, .along, .rest, .eos]
  | (s, some (w, true)) => x₂ (s, w) ++ [.and, .statement, .eos]
  | (s, some (w, false)) => x₂ (s, w) ++ [.eos]

/-- The probability `3/4` for a positive sign and `1/4` for a negative one. -/
def pr (b : Bool) : ℝ := if b then 3 / 4 else 1 / 4

/-- The weights of the texts. -/
def weight : Idx → ℝ
  | (s, none) => 1 / 4 * (1 - pr (s.1 == s.2))
  | (s, some (w, t)) => 1 / 4 * pr (s.1 == s.2) * (1 / 2) *
      (if t then pr ((s.1 == s.2) == w) else 1 - pr ((s.1 == s.2) == w))

/-- The signs `χ = uv` and `τ = χ w`. -/
def χ (s : Bool × Bool) : ℝ := sgn s.1 * sgn s.2
def τ (s : (Bool × Bool) × Bool) : ℝ := χ s.1 * sgn s.2

/-- The language of a prediction setting is the language of two steps. -/
structure IsLanguage {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (L : PredictionSetting Idx Word E) : Prop where
  μ : L.μ = weight
  Y : L.Y = text
  eos : L.eos = .eos

/-! ### Lemma 543. The quantities of the two predictive contrasts -/

section Contrasts
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  (L : PredictionSetting Idx Word E) (θ : E)

/-- `Y₁`: the logarithm, divided by `log 3`, of the ratio of the probabilities of "along" and "back". -/
def Y₁ (s : Bool × Bool) : ℝ :=
  (Real.log (L.q θ (x₁ s) .along) - Real.log (L.q θ (x₁ s) .back)) / Real.log 3

/-- `Y₂`: the logarithm, divided by `log 3`, of the ratio of the probabilities of "and" and the end. -/
def Y₂ (s : (Bool × Bool) × Bool) : ℝ :=
  (Real.log (L.q θ (x₂ s) .and) - Real.log (L.q θ (x₂ s) .eos)) / Real.log 3

/-- `α₁ = E[χ Y₁]`. -/
def α₁ : ℝ := (∑ s, χ s * Y₁ L θ s) / 4

/-- `α = E[τ Y₂]`. -/
def α₂ : ℝ := (∑ s, τ s * Y₂ L θ s) / 8

/-- `Δ₁`: the mean conditional excess of the loss on the four first prefixes. -/
def Δ₁ : ℝ := (∑ s, finiteKL (L.p (x₁ s)) (L.q θ (x₁ s))) / 4

/-- `Δ₂`: the mean conditional excess of the loss on the eight second prefixes. -/
def Δ₂ : ℝ := (∑ s, finiteKL (L.p (x₂ s)) (L.q θ (x₂ s))) / 8

end Contrasts

/-- `ℓ(t) = log(1 + exp(k t)) - ¾ k t`, `k = log 3`. -/
def ell (t : ℝ) : ℝ := Real.log (1 + Real.exp (Real.log 3 * t)) - 3 / 4 * (Real.log 3 * t)

/-- `φ(t) = ℓ(t) - ℓ(1)`. -/
def phi (t : ℝ) : ℝ := ell t - ell 1

end TwoStep

/-! ### Definition 544. Half-difference of responses and coefficient of the result -/

section HalfDifference
variable {X : Type*} [Fintype X] (m : FinWeight X) (χ : X → ℝ)
  {S : Type*} [AddCommGroup S] [Module ℝ S]

/-- `g(W) = ½ (G₊(W) - G₋(W))`. -/
def halfDiff (G : Bool → S → ℝ) (z : S) : ℝ := (G true z - G false z) / 2

/-- `q = E[χ W]`, the coefficient of the first result in the complete state. -/
def coeffOf (W : X → S) : S := ∑ x, (m.mass x * χ x) • W x

/-- `W⁻ = W - q χ`, the complete state after the removal of the first result. -/
def removed (W : X → S) (x : X) : S := W x - χ x • coeffOf m χ W

/-- `E[χ g(W)]`: the contrast `α` for the natural state and `β` for the state after the removal. -/
def contrastOf (g : S → ℝ) (W : X → S) : ℝ := ∑ x, m.mass x * χ x * g (W x)

/-- The mean of the state. -/
def meanOf (W : X → S) : S := ∑ x, m.mass x • W x

open Classical in
/-- `E[W | χ]`, the mean of the state over the class of the sign. -/
def classMeanOf (W : X → S) (x : X) : S :=
  (∑ x', if χ x' = χ x then m.mass x' else 0)⁻¹ • ∑ x', if χ x' = χ x then m.mass x' • W x' else 0

/-- `χ` is an equiprobable sign. -/
structure IsSign : Prop where
  sq : ∀ x, χ x = 1 ∨ χ x = -1
  mean : ∑ x, m.mass x * χ x = 0

end HalfDifference

end
end LTIntRelease.LTInt.Ch5
