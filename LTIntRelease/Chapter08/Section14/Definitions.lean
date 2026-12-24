/- Definitions of Section 8.14 of the paper. The statements are in `Section14.lean`. -/
import LTIntRelease.Chapter08.Section11
import LTIntRelease.Chapter08.Section13
import LTIntRelease.Chapter08.Core.Asymptotic

namespace LTIntRelease.LTInt.Ch8
open Finset P04 Ch5 Filter Topology
noncomputable section
universe u v w x y z s r

/-! ### Definition 799. Data of the theorem on accommodation

The language is `A : LanguageAlgebra Q`, the expected risk is `L.R` for `L : PredictionSetting`,
the catalog fixed before training is `C : TrialCatalog`, the trajectory is `θ`, `W t h` are the
admissible ways of executing the history `h` at the step `t`, so that `(W t h).saving` is
`G_t(h)`; the defect is `X.defect (θ t)`, and `S_t` is `savingError X W θ t`. The acts of a
history and its actually reached states are given by `P : TracedExecution A X θ`, and the declared
domain by `K : P.DeclaredCovering`. -/

section Data
variable {Q : Type u} {A : LanguageAlgebra.{u, v, w, x, y} Q}
  {Ω : Type z} [Fintype Ω] {Tok : Type z} [Fintype Tok] [DecidableEq Tok]
  {E : Type s} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {C : TrialCatalog.{z}} {X : CatalogExecution C E} {θ : ℕ → E}

/-- The training step `t` changes the route: on the segment of the step the set of the discrete
choices, given by `route`, changes. -/
def RouteChange {Route : Type z} (route : E → Route) (θ : ℕ → E) (t : ℕ) : Prop :=
  ∃ z ∈ segment ℝ (θ t) (θ (t + 1)), route z ≠ route (θ t)

/-! ### Definition 800. Conditions of accommodation -/

namespace TracedExecution
variable (P : TracedExecution A X θ)

/-- A direct check in the ports of the recipient: the trial records the difference of the actual
reading of the role `r` before the act `i` and of the reference representation of its value `c`.
The absence of a required representation, a non-executed act or an inadmissible transfer is
accounted for as a failure. -/
def DirectCheck (h : C.History) (i : ℕ) (r : P.Role h)
    (c : A.SemClass ((P.history h).roleType r)) (j : C.Trial h) : Prop :=
  ∀ t, (∃ v w d, P.actual t h i r = some (some v) ∧ P.ref t _ (P.siteOf h i r) c = some w ∧
      X.result (θ t) ⟨h, j⟩ = .representation d ∧ ‖d‖ = ‖v - w‖) ∨
    X.result (θ t) ⟨h, j⟩ = .failure

/-- A check of an undefined value: the trial records whether the value "undefined" is
reproduced. -/
def UndefinedCheck (h : C.History) (i : ℕ) (r : P.Role h) (j : C.Trial h) : Prop :=
  ∀ t, (P.actual t h i r = some none ∧ X.result (θ t) ⟨h, j⟩ = .correctUndefined) ∨
    X.result (θ t) ⟨h, j⟩ = .failure

/-- A check by responses (Lemma 754): the catalog includes the probes of the actual and of the
reference representation at one reader with identical remaining live arguments and with one target
signature. On the admissible image the distance of two representations is at most `ψ` of the
distance of their signatures. -/
structure ResponseCheck (ψ : ℝ → ℝ) (h : C.History) (i : ℕ) (r : P.Role h)
    (c : A.SemClass ((P.history h).roleType r)) where
  Probe : Type z
  [probeFintype : Fintype Probe]
  actualTrial : Probe → C.Index
  refTrial : Probe → C.Index
  /-- the two probes have the same outcomes. -/
  outcome : ∀ k, X.Outcome (actualTrial k) ≃ X.Outcome (refTrial k)
  /-- the common reader at the step `t`. -/
  reader : ℕ → ∀ k, P.Port _ (P.siteOf h i r) → X.Outcome (actualTrial k) → ℝ
  target : ∀ k, X.Outcome (actualTrial k) → ℝ
  image : ℕ → Set (P.Port _ (P.siteOf h i r))
  stable : ∀ t, ∀ v ∈ image t, ∀ w ∈ image t,
    ‖v - w‖ ≤ ψ (Real.sqrt (∑ k, lawDist (reader t k v) (reader t k w) ^ 2))
  recorded : ∀ t,
    (∃ v w, P.actual t h i r = some (some v) ∧ P.ref t _ (P.siteOf h i r) c = some w ∧
      v ∈ image t ∧ w ∈ image t ∧ ∀ k,
        (∃ hq hp, X.result (θ t) (actualTrial k) = .law (reader t k v) (target k) hq hp) ∧
        ∃ hq hp, X.result (θ t) (refTrial k) =
          .law (reader t k w ∘ (outcome k).symm) (target k ∘ (outcome k).symm) hq hp) ∨
    ∃ k, X.result (θ t) (actualTrial k) = .failure ∨ X.result (θ t) (refTrial k) = .failure

attribute [instance] ResponseCheck.probeFintype

/-- A separating use of two classes at one site: a common receiving operator with identical other
arguments, whose target responses for the two classes are at a distance at least `gap`; the
reader has a modulus of continuity common in `t`. -/
structure SeparatingUse (q : Q) (i : P.Site q) (c c' : A.SemClass q) where
  first : C.Index
  second : C.Index
  outcome : X.Outcome first ≃ X.Outcome second
  reader : ℕ → P.Port q i → X.Outcome first → ℝ
  target : X.Outcome first → ℝ
  target' : X.Outcome first → ℝ
  gap : ℝ
  gap_pos : 0 < gap
  separated : gap ≤ lawDist target target'
  states : ℕ → Set (P.Port q i)
  modulus : ℝ → ℝ
  modulus_tendsto : Tendsto modulus (𝓝[≥] 0) (𝓝 0)
  continuous : ∀ t, ∀ v ∈ states t, ∀ w ∈ states t,
    lawDist (reader t v) (reader t w) ≤ modulus ‖v - w‖
  recorded : ∀ t,
    (∃ v w, P.ref t q i c = some v ∧ P.ref t q i c' = some w ∧ v ∈ states t ∧ w ∈ states t ∧
      (∃ hq hp, X.result (θ t) first = .law (reader t v) target hq hp) ∧
      ∃ hq hp, X.result (θ t) second =
        .law (reader t w ∘ outcome.symm) (target' ∘ outcome.symm) hq hp) ∨
    X.result (θ t) first = .failure ∨ X.result (θ t) second = .failure

end TracedExecution

/-- Definition 800. Conditions of accommodation. `K` is the declared domain, `W` gives the ways of
execution, `η` is the training step, `t₀` is the step from which the training is consistent, `χ`,
`ε` and `M` are the constants of the consistency, and `j` bounds the steps of change of route. -/
structure AccommodationConditions (L : PredictionSetting Ω Tok E) (P : TracedExecution A X θ)
    (K : P.DeclaredCovering) (W : ℕ → C.History → ExecutionWays.{r}) (η χ M : ℝ) (t₀ : ℕ)
    (ε j : ℕ → ℝ) where
  -- 1. coverage of operations
  /-- the result of each act is verified: it is needed after the act. -/
  result_live : ∀ h, ∀ i < (P.history h).length,
    (P.history h).result i ∈ (P.history h).live (i + 1)
  /-- each declared row, with its representatives of the operands, is executed by an act. -/
  rows_covered : ∀ row ∈ K.rows, ∃ h ∉ K.ambiguous, ∃ i < (P.history h).length,
    row = P.rowOf h i
  /-- in the case of ambiguity the joint law is verified on each actually reached state, with the
  representations of all live roles traced; otherwise the trial is a failure. -/
  joint_recorded : ∀ h (hh : h ∈ K.ambiguous) t, ∀ i ≤ (P.history h).length,
    ((∀ r ∈ (P.history h).live i, P.Traced t h i r) ∧
      ∃ p hq hp, P.reached t h i = some p ∧ X.result (θ t) ⟨h, (K.joint h hh).trial i⟩ =
        .law ((K.joint h hh).reader t i p) ((K.joint h hh).target i) hq hp) ∨
    X.result (θ t) ⟨h, (K.joint h hh).trial i⟩ = .failure
  -- 2. traceability of representations
  /-- when an act of a history is not executed, a mandatory link of the whole history is
  absent. -/
  link_absent : ∀ t h, P.reached t h (P.history h).length = none → h ∈ X.linkAbsent (θ t)
  ψ : ℝ → ℝ
  ψ_zero : ψ 0 = 0
  ψ_tendsto : Tendsto ψ (𝓝[>] 0) (𝓝 0)
  /-- on every actually reached state each live role is verified: the formation of the results,
  their transmission and the preservation of the other necessary data. -/
  defined_checked : ∀ h ∉ K.ambiguous, ∀ i ≤ (P.history h).length, ∀ r ∈ (P.history h).live i,
    ∀ c, P.semantic h i r = some c →
      (∃ k, P.DirectCheck h i r c k) ∨ Nonempty (P.ResponseCheck ψ h i r c)
  undefined_checked : ∀ h ∉ K.ambiguous, ∀ i ≤ (P.history h).length,
    ∀ r ∈ (P.history h).live i, P.semantic h i r = none → ∃ k, P.UndefinedCheck h i r k
  -- 3. separation of values
  separating : ∀ q i, ∀ c ∈ K.compared q i, ∀ c' ∈ K.compared q i, c ≠ c' →
    Nonempty (P.SeparatingUse q i c c')
  -- 4. consistency of training
  Route : Type z
  route : E → Route
  Λ : ℝ
  training : L.SmoothTraining η Λ θ
  χ_pos : 0 < χ
  M_nonneg : 0 ≤ M
  ε_nonneg : ∀ t, 0 ≤ ε t
  ε_summable : Summable ε
  j_nonneg : ∀ t, 0 ≤ j t
  j_summable : Summable j
  differentiable : ∀ t, t₀ ≤ t → ¬ RouteChange route θ t →
    ∀ z ∈ segment ℝ (θ t) (θ (t + 1)), DifferentiableAt ℝ (fun z => ‖X.Y z‖ ^ 2) z
  lipschitz : ∀ t, t₀ ≤ t → ¬ RouteChange route θ t →
    ∀ z ∈ segment ℝ (θ t) (θ (t + 1)), ∀ z' ∈ segment ℝ (θ t) (θ (t + 1)),
      ‖gradient (fun z => ‖X.Y z‖ ^ 2) z - gradient (fun z => ‖X.Y z‖ ^ 2) z'‖ ≤ M * ‖z - z'‖
  consistent : ∀ t, t₀ ≤ t → ¬ RouteChange route θ t →
    χ * savingError X W θ t - ε t ≤
      inner (gradient (fun z => ‖X.Y z‖ ^ 2) (θ t)) (gradient L.R (θ t))
  changed : ∀ t, t₀ ≤ t → RouteChange route θ t →
    X.defect (θ (t + 1)) ≤ X.defect (θ t) - η * χ * savingError X W θ t + j t

open Classical in
/-- `r_t`: `η ε_t + (M η²/2) ‖∇R(θ_t)‖²` for the steps without a change of route and `j_t` for the
steps of change of route. -/
def accommodationRemainder (L : PredictionSetting Ω Tok E) (θ : ℕ → E) {Route : Type z}
    (route : E → Route) (η M : ℝ) (ε j : ℕ → ℝ) (t : ℕ) : ℝ :=
  if RouteChange route θ t then j t
  else η * ε t + M * η ^ 2 / 2 * ‖gradient L.R (θ t)‖ ^ 2

/-- `D̂_t = D_t + Σ_{k ≥ t} r_k`. -/
def defectBound (X : CatalogExecution C E) (θ : ℕ → E) (ρ : ℕ → ℝ) (t : ℕ) : ℝ :=
  X.defect (θ t) + ∑' k, ρ (t + k)

end Data

/-! ### Lemma 804. Target concentrated on the stop symbol -/

open Classical in
/-- The output law with the fixed mask `S` of allowed tokens. -/
def maskedSoftmax {W : Type u} [Fintype W] (S : Finset W) (l : W → ℝ) (a : W) : ℝ :=
  if a ∈ S then Real.exp (l a) / ∑ b ∈ S, Real.exp (l b) else 0

end
end LTIntRelease.LTInt.Ch8
