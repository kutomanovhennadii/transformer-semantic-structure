/- Definitions of Section 5.2 of the paper. The statements are in `Section02.lean`. -/
import LTIntRelease.Chapter05.Section01
import LTIntRelease.Chapter05.Core.LadderBridge

namespace LTIntRelease.LTInt.Ch5
open Finset P01R P04
noncomputable section
universe u v

/-! ### Definition 454. Model distribution and its variants -/

/-- A semantic hierarchy (Definition 196): `type ω k` is the type of the occurrence of the level
`k + 1` in the realization `ω`. -/
structure SemanticHierarchy (Ω : Type u) where
  Ty : Type u
  [typeFintype : Fintype Ty]
  [typeDecidable : DecidableEq Ty]
  type : Ω → ℕ → Ty

attribute [instance] SemanticHierarchy.typeFintype SemanticHierarchy.typeDecidable

namespace SemanticHierarchy
variable {Ω : Type u} (U : SemanticHierarchy Ω)

/-- The values of the accumulated unit of level `k`: tuples of the types of the first `k`
occurrences. -/
abbrev Unit (k : ℕ) : Type u := Fin k → U.Ty

/-- `E_k(ω)`: the accumulated unit of level `k`. -/
def unit (k : ℕ) (ω : Ω) : U.Unit k := ladderUnit U.type k ω

end SemanticHierarchy
namespace PredictionSetting
variable {Ω : Type u} [Fintype Ω] {A : Type u} [Fintype A] [DecidableEq A]
  {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  (L : PredictionSetting Ω A E)

/-- The complete continuations of the prefix `x`: the process stops at the first end symbol or
when the total length reaches `N`. -/
def Terminal (x : List A) : Type u :=
  {w : List A // stoppedContinuation L.eos (L.N - x.length) x w}

instance terminalFintype (x : List A) : Fintype (L.Terminal x) := by
  classical
  let t := continuationTree L.eos (fun _ _ => (0 : ℝ)) (fun _ _ => 0) (L.N - x.length) x
  let f : ContinuationTree.Leaf t → L.Terminal x := fun l =>
    ⟨ContinuationTree.leafWord t l, (continuationTree_words L.eos _ _ _ x _).1 ⟨l, rfl⟩⟩
  have hf : Function.Surjective f := by
    rintro ⟨w, hw⟩
    obtain ⟨l, hl⟩ :=
      (continuationTree_words L.eos (fun _ _ => (0 : ℝ)) (fun _ _ => 0) _ x w).2 hw
    exact ⟨l, Subtype.ext hl⟩
  haveI : Finite (L.Terminal x) := Finite.of_surjective f hf
  exact Fintype.ofFinite _

/-- `P_x`: the law of the language on the complete continuations of `x`; it vanishes on the
terminal strings that are not texts of the language. -/
def languageLaw (x : List A) (w : L.Terminal x) : ℝ := L.P (x ++ w.1) / L.P x

/-- `Q_θ^x`: the model distribution on the complete continuations of `x`. -/
def modelLaw (θ : E) (x : List A) (w : L.Terminal x) : ℝ :=
  ∏ i : Fin w.1.length, L.q θ (x ++ w.1.take i) (w.1.get i)

/-- `κ_k(τ ∣ xw)`: the interpretation of the complete string `xw` at the level `k`
(Definition 202); `none` is the value "outside the language". -/
def interpretationAt (U : SemanticHierarchy Ω) (k : ℕ) (x : List A) (w : L.Terminal x) :
    Option (U.Unit k) → ℝ :=
  interpretation L.μ L.Y (U.unit k) (x ++ w.1)

/-- The variants of the language at the level `k` after the prefix `x`: the interpretation of the
law of its complete continuations. -/
def languageVariant (U : SemanticHierarchy Ω) (k : ℕ) (x : List A) (τ : Option (U.Unit k)) : ℝ :=
  interpreted (L.interpretationAt U k x) (L.languageLaw x) τ

/-- `r_x^{θ,k}(τ)`: the variants of the model at the level `k` after the prefix `x`. -/
def modelVariant (U : SemanticHierarchy Ω) (θ : E) (k : ℕ) (x : List A)
    (τ : Option (U.Unit k)) : ℝ :=
  interpreted (L.interpretationAt U k x) (L.modelLaw θ x) τ

/-- `ρ_x^{θ,k}(a ∣ τ)`: the conditional law of the next symbol `a` given the interpretation `τ` in
the joint law of generation and interpretation, whose mass at `(w, τ)` is
`Q_θ^x(w) κ_k(τ ∣ xw)`. Where the interpretation has mass zero the quotient is `0`; such summands
are omitted in Lemma 455. -/
def nextGivenVariant (U : SemanticHierarchy Ω) (θ : E) (k : ℕ) (x : List A) (a : A)
    (τ : Option (U.Unit k)) : ℝ :=
  (∑ v ∈ univ.filter (fun v : L.Terminal x => v.1.head? = some a),
      L.modelLaw θ x v * L.interpretationAt U k x v τ) / L.modelVariant U θ k x τ

end PredictionSetting
section Statements
variable {Ω : Type u} [Fintype Ω] {A : Type u} [Fintype A] [DecidableEq A]
  {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! Helper lemmas of Lemma 455 and Theorem 456. -/

variable (L : PredictionSetting Ω A E)

/-- `J_x^{θ,k}(a, τ)`: the mass of the joint law of generation and interpretation on the
continuations that begin with `a`. -/
def recogJoint (U : SemanticHierarchy Ω) (θ : E) (k : ℕ) (x : List A) (a : A)
    (τ : Option (U.Unit k)) : ℝ :=
  ∑ v ∈ univ.filter (fun v : L.Terminal x => v.1.head? = some a),
    L.modelLaw θ x v * L.interpretationAt U k x v τ

end Statements
end
end LTIntRelease.LTInt.Ch5
