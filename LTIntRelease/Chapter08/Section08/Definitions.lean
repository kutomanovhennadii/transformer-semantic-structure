/- Definitions of Section 8.8 of the paper. The statements are in `Section08.lean`. -/
import LTIntRelease.Chapter05.Section02
import LTIntRelease.Chapter08.Section06
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Projection

namespace LTIntRelease.LTInt.Ch8
open Finset P04 Ch5
noncomputable section
universe u v
variable {Ω : Type u} [Fintype Ω] {A : Type u} [Fintype A] [DecidableEq A]
  {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ### Definition 773. Natural and residual parts of the vector of trials -/

/-- A natural row of a probabilistic trial: the law of the next symbol after a natural prefix, the
law of its complete continuations, or the variants of a level `k` of the semantic hierarchy, that
is, the interpretation of the law of complete continuations (Definition 454). -/
inductive NaturalRow (L : PredictionSetting Ω A E) (U : SemanticHierarchy Ω) : Type u where
  | nextSymbol (x : L.Ξ)
  | continuation (x : L.Ξ)
  | variant (k : ℕ) (x : L.Ξ)

namespace NaturalRow
variable {L : PredictionSetting Ω A E} {U : SemanticHierarchy Ω}

/-- The outcomes of a natural row. -/
def Outcome : NaturalRow L U → Type u
  | .nextSymbol _ => A
  | .continuation x => L.Terminal x.1
  | .variant k _ => Option (U.Unit k)

instance : ∀ r : NaturalRow L U, Fintype r.Outcome
  | .nextSymbol _ => inferInstanceAs (Fintype A)
  | .continuation x => inferInstanceAs (Fintype (L.Terminal x.1))
  | .variant k _ => inferInstanceAs (Fintype (Option (U.Unit k)))

/-- The law of the language on a natural row. -/
def languageLaw : ∀ r : NaturalRow L U, r.Outcome → ℝ
  | .nextSymbol x => L.p x.1
  | .continuation x => L.languageLaw x.1
  | .variant k x => L.languageVariant U k x.1

/-- The prediction of the model with the parameters `θ` on a natural row. -/
def modelLaw (θ : E) : ∀ r : NaturalRow L U, r.Outcome → ℝ
  | .nextSymbol x => L.q θ x.1
  | .continuation x => L.modelLaw θ x.1
  | .variant k x => L.modelVariant U θ k x.1

/-- The row is built from the law of the complete continuations of the prefix `x`: this law itself
or one of its interpretations. -/
def OverContinuations (x : L.Ξ) (r : NaturalRow L U) : Prop :=
  r = .continuation x ∨ ∃ k, r = .variant k x

end NaturalRow

/-- The assignment of natural rows to the trials of a catalog executed by the model.
`row i = some r` for a trial on the natural row `r` and for a trial of a mixed probabilistic law
whose independent target is the law of the donor row `r`; `row i = none` for the trials without
a natural row, including direct checks of representations. -/
structure NaturalReading (L : PredictionSetting Ω A E) (U : SemanticHierarchy Ω)
    {C : TrialCatalog.{u}} (X : CatalogExecution C E) where
  row : C.Index → Option (NaturalRow L U)
  outcome : ∀ i r, row i = some r → X.Outcome i ≃ r.Outcome
  /-- the trials on natural prefixes themselves; the others with a row are mixed. -/
  natural : Set C.Index
  natural_row : ∀ i ∈ natural, (row i).isSome
  /-- such a trial compares laws or ends in a failure. -/
  probabilistic : ∀ i, (row i).isSome → ∀ θ ∈ L.Θ,
    (∃ q p hq hp, X.result θ i = .law q p hq hp) ∨ X.result θ i = .failure
  /-- the independent target is the law of the language on the natural row. -/
  target : ∀ i r (h : row i = some r), ∀ θ ∈ L.Θ, ∀ q p hq hp,
    X.result θ i = .law q p hq hp → ∀ a, p a = r.languageLaw (outcome i r h a)
  /-- on a natural row the actual law is the prediction of the model. -/
  prediction : ∀ i ∈ natural, ∀ r (h : row i = some r), ∀ θ ∈ L.Θ, ∀ q p hq hp,
    X.result θ i = .law q p hq hp → ∀ a, q a = r.modelLaw θ (outcome i r h a)

namespace NaturalReading
variable {L : PredictionSetting Ω A E} {U : SemanticHierarchy Ω} {C : TrialCatalog.{u}}
  {X : CatalogExecution C E} (N : NaturalReading L U X)

/-- The block of the natural part: the normalized prediction error on the natural row with the
weight of the trial, whatever failure flag the trial has. -/
def naturalBlock (θ : E) (i : C.Index) : DiscrepancySpace (X.Outcome i) (X.Port i) :=
  match h : N.row i with
  | none => 0
  | some r => Real.sqrt (C.weight i) •
      lawVector (fun a => r.modelLaw θ (N.outcome i r h a))
        (fun a => r.languageLaw (N.outcome i r h a))

/-- Definition 773. The natural part `X(θ)` of the vector of trials. -/
def naturalPart (θ : E) : X.Space := (WithLp.equiv 2 _).symm (N.naturalBlock θ)

/-- Definition 773. The residual part `V = Y - X`. -/
def residualPart (θ : E) : X.Space := X.Y θ - N.naturalPart θ

/-! ### Lemma 774. Natural part of the defect -/

/-- `w_x`: the total weight of the next-symbol trials assigned to the prefix `x`. -/
def nextWeight (x : L.Ξ) : ℝ := open Classical in
  ∑ i ∈ univ.filter (fun i => N.row i = some (.nextSymbol x)), C.weight i

/-- The total weight of the trials with the law of complete continuations of `x` or with one of its
interpretations. -/
def continuationWeight (x : L.Ξ) : ℝ := open Classical in
  ∑ i ∈ univ.filter (fun i => ∃ r, N.row i = some r ∧ r.OverContinuations x), C.weight i

/-- The constant `κ`: at each prefix `x'` the weight of its next-symbol trials divided by `P(x')`
plus the coefficients of the continuation laws of all prefixes `x ⪯ x'`, for which `x'` is a
common descendant; the maximum over `x'`. -/
def kappa : ℝ := open Classical in
  ⨆ x' : L.Ξ, (N.nextWeight x' / L.P x'.1 +
    ∑ x ∈ univ.filter (fun x : L.Ξ => x.1 <+: x'.1), N.continuationWeight x / L.P x.1)

end NaturalReading

/-- The divergence that bounds the prediction error on a natural row: for the variants of a level
it is the divergence of the laws of complete continuations. -/
def NaturalRow.divergence {L : PredictionSetting Ω A E} {U : SemanticHierarchy Ω} (θ : E) :
    NaturalRow L U → ℝ
  | .nextSymbol x => finiteKL (L.p x.1) (L.q θ x.1)
  | .continuation x => finiteKL (L.languageLaw x.1) (L.modelLaw θ x.1)
  | .variant _ x => finiteKL (L.languageLaw x.1) (L.modelLaw θ x.1)

/-! ### Proposition 775. Estimate of the defect along the trajectory -/

/-- A bound of the change of `V` on the segment from `z` to `z'` for a piecewise smooth change:
`m` smooth pieces with the derivative at most `b ‖z' - z‖` in the parameter of the segment, and
jumps between them whose norms sum up to at most `j`. -/
structure PiecewiseSmoothChange {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (V : E → F) (z z' : E) (b j : ℝ) where
  m : ℕ
  m_pos : 0 < m
  s : ℕ → ℝ
  s_zero : s 0 = 0
  s_last : s m = 1
  s_mono : ∀ k < m, s k < s (k + 1)
  piece : ℕ → ℝ → F
  derivative : ℕ → ℝ → F
  on_segment : ∀ k < m, ∀ r ∈ Set.Ioo (s k) (s (k + 1)), piece k r = V (z + r • (z' - z))
  continuous : ∀ k < m, ContinuousOn (piece k) (Set.Icc (s k) (s (k + 1)))
  smooth : ∀ k < m, ∀ r ∈ Set.Ioo (s k) (s (k + 1)), HasDerivAt (piece k) (derivative k r) r
  bound : ∀ k < m, ∀ r ∈ Set.Ioo (s k) (s (k + 1)), ‖derivative k r‖ ≤ b * ‖z' - z‖
  jumps : ‖piece 0 0 - V z‖ + ∑ k ∈ range (m - 1), ‖piece (k + 1) (s (k + 1)) -
    piece k (s (k + 1))‖ + ‖V z' - piece (m - 1) 1‖ ≤ j

/-! ### Lemma 776. Sensitivity under several uses -/

/-- The block of a vector of trials that belongs to the history `h`, without the multiplier
`√μ_h`; the internal weights `λ_{hj}` are retained. -/
def historyBlock {C : TrialCatalog.{u}} {Θ : Type v} {X : CatalogExecution C Θ} (h : C.History)
    (y : X.Space) :
    PiLp 2 (fun j : C.Trial h => DiscrepancySpace (X.Outcome ⟨h, j⟩) (X.Port ⟨h, j⟩)) :=
  (WithLp.equiv 2 _).symm (fun j => (Real.sqrt (C.μ h))⁻¹ • y ⟨h, j⟩)

end
end LTIntRelease.LTInt.Ch8
