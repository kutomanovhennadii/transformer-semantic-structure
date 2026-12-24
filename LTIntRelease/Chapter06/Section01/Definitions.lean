/- Chapter 6, Section 6.1 of the paper: "From Text Continuation to the State of the Prefix".
Definitions 557, 559, 560, 564, the realizations of Lemma 562. The statements are in `Section01.lean`. -/
import Mathlib

namespace LTIntRelease.LTInt.Ch6
open scoped InnerProductSpace
open Finset
noncomputable section

/-! ### Definition 557. Risk and the final state -/

/-- The unfinished prefixes of positive mass with their masses `P` and the conditional laws `p` of the
next symbol. -/
structure Corpus (Ξ Word : Type*) [Fintype Ξ] [Fintype Word] where
  /-- the prefix as a string. -/
  text : Ξ → List Word
  text_injective : Function.Injective text
  /-- the mass of the texts with the prefix. -/
  P : Ξ → ℝ
  P_pos : ∀ ξ, 0 < P ξ
  /-- the conditional law of the next symbol. -/
  p : Ξ → Word → ℝ
  p_nonneg : ∀ ξ v, 0 ≤ p ξ v
  p_sum : ∀ ξ, ∑ v, p ξ v = 1

/-- The logarithmic loss `-∑_v p(v) ln Out(h)(v)` as a function of the final state `h`. -/
def logLoss {H Word : Type*} [Fintype Word] (Out : H → Word → ℝ) (p : Word → ℝ) (h : H) : ℝ :=
  -∑ v, p v * Real.log (Out h v)

section
variable {Ξ Word : Type*} [Fintype Ξ] [Fintype Word]

/-- Definition 559. The computation after a complete live boundary: the actual continuation `Φ` from the
table of states to the final state of each prefix, which reads only the positions of its own prefixes,
and the output readout. -/
structure Boundary (c : Corpus Ξ Word) (Y H : Type*) [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] where
  /-- the continuation of the computation from the boundary to the final state. -/
  Φ : Ξ → (Ξ → Y) → H
  /-- prefix consistency. -/
  causal : ∀ ξ y y', (∀ ξ', c.text ξ' <+: c.text ξ → y ξ' = y' ξ') → Φ ξ y = Φ ξ y'
  /-- the output readout. -/
  Out : H → Word → ℝ
  Out_pos : ∀ h v, 0 < Out h v
  Out_sum : ∀ h, ∑ v, Out h v = 1
  Out_smooth : ∀ v, ContDiff ℝ 1 fun h => Out h v

namespace Boundary
variable {c : Corpus Ξ Word} {Y H : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] (B : Boundary c Y H)

/-- The risk `R_ζ(y)` as a function of the table of states. -/
def risk (y : Ξ → Y) : ℝ := ∑ ξ, c.P ξ * logLoss B.Out (c.p ξ) (B.Φ ξ y)

/-- Definition 559: the risk sensitivity `δ_ζ(ξ')`, the gradient of the risk with respect to the state at
the position of the prefix `ξ'`. -/
def sensitivity [CompleteSpace Y] [DecidableEq Ξ] (y : Ξ → Y) (ξ' : Ξ) : Y :=
  gradient (fun w => B.risk (Function.update y ξ' w)) (y ξ')

/-- Definition 560: the undertraining vector `g(ξ)` of the prefix `ξ`. -/
def undertraining [CompleteSpace H] (y : Ξ → Y) (ξ : Ξ) : H :=
  c.P ξ • gradient (logLoss B.Out (c.p ξ)) (B.Φ ξ y)

/-- `D_{y(ξ')} Φ_{ζ,ξ}`: the derivative of the continuation with respect to the state at the position
of `ξ'`. -/
def stateDeriv [DecidableEq Ξ] (y : Ξ → Y) (ξ' ξ : Ξ) : Y →L[ℝ] H :=
  fderiv ℝ (fun w => B.Φ ξ (Function.update y ξ' w)) (y ξ')

end Boundary

/-! ### The realizations of the language (Lemma 562) -/

/-- The finite set of realizations `ω` of the language with their masses, their texts and the next
symbol `v(ω, ξ)` after a prefix. The masses of the prefixes and the conditional laws of the corpus are
those of the realizations. -/
structure Realizations (c : Corpus Ξ Word) (Ω : Type*) [Fintype Ω] where
  μ : Ω → ℝ
  μ_nonneg : ∀ ω, 0 ≤ μ ω
  /-- the text of the realization. -/
  full : Ω → List Word
  /-- the next symbol after the prefix. -/
  next : Ω → Ξ → Word
  next_spec : ∀ ω ξ, c.text ξ <+: full ω → c.text ξ ≠ full ω → c.text ξ ++ [next ω ξ] <+: full ω
  mass : ∀ ξ v, c.P ξ * c.p ξ v =
    open Classical in ∑ ω ∈ univ.filter (fun ω => c.text ξ ++ [v] <+: full ω), μ ω

namespace Realizations
variable {c : Corpus Ξ Word} {Ω : Type*} [Fintype Ω] (L : Realizations c Ω)

open Classical in
/-- `Ω_ξ`: the realizations passing through the prefix `ξ`. -/
def through (ξ : Ξ) : Finset Ω :=
  univ.filter (fun ω => c.text ξ <+: L.full ω ∧ c.text ξ ≠ L.full ω)

variable {T : Type*} (E : Ω → T)

open Classical in
/-- `m_ξ(τ)`: the mass of `Ω_ξ ∩ {E = τ}`. -/
def unitMass (ξ : Ξ) (τ : T) : ℝ := ∑ ω ∈ (L.through ξ).filter (fun ω => E ω = τ), L.μ ω

open Classical in
/-- `p_ξ^τ`: the law of the next symbol on the event `{E = τ}`. -/
def unitLaw (ξ : Ξ) (τ : T) (v : Word) : ℝ :=
  (∑ ω ∈ ((L.through ξ).filter (fun ω => E ω = τ)).filter (fun ω => L.next ω ξ = v), L.μ ω) /
    L.unitMass E ξ τ

/-- `g^τ(ξ)`: the contribution of the value `τ` to the undertraining vector. -/
def unitUndertraining {Y H : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] (B : Boundary c Y H)
    (y : Ξ → Y) (ξ : Ξ) (τ : T) : H :=
  L.unitMass E ξ τ • gradient (logLoss B.Out (L.unitLaw E ξ τ)) (B.Φ ξ y)

end Realizations

end

/-- The normalized exponential of a vector of logits. -/
def softmaxE {Word : Type*} [Fintype Word] (z : EuclideanSpace ℝ Word) (v : Word) : ℝ :=
  Real.exp (z v) / ∑ w, Real.exp (z w)

/-! ### Definition 564. Cost of acquisition to first order -/

/-- The smallest square of the norm of a change `d` from the admissible space `E` that fulfills the
requirement `A d = v`. -/
def acquisitionCost {Θ F : Type*} [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] (A : Θ →L[ℝ] F) (E : Submodule ℝ Θ) (v : F) : ℝ :=
  sInf {r | ∃ d ∈ E, A d = v ∧ r = ‖d‖ ^ 2}

/-- The maximal linear decrease `max {-⟨z, A d⟩ : d ∈ E, ‖d‖ ≤ 1}` for a residual `z`. -/
def linearDecrease {Θ F : Type*} [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] (A : Θ →L[ℝ] F) (E : Submodule ℝ Θ) (z : F) : ℝ :=
  sSup {r | ∃ d ∈ E, ‖d‖ ≤ 1 ∧ r = -⟪z, A d⟫_ℝ}

end
end LTIntRelease.LTInt.Ch6
