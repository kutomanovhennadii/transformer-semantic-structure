/- Definitions of Section 8.14 of the paper. The statements are in `Section14.lean`. -/
import LTIntRelease.Chapter08.Section11
import LTIntRelease.Chapter08.Section13
import LTIntRelease.Chapter08.Core.Asymptotic
import LTIntRelease.Chapter05.Section01.Directed

namespace LTIntRelease.LTInt.Ch8
open Finset P04 Ch5 Filter Topology
noncomputable section
universe u v w x y z s r

/-! ### Definition 799. Data of the theorem on accommodation

The language is `A : LanguageAlgebra Q`, the model is `L : PredictionSetting`, the catalog fixed
before training is `C : TrialCatalog`, the trajectory `θ` is that of an arbitrary training method, which
enters only through its steps `θ t - θ (t + 1)` (Definition 450), `W t h` are the admissible ways of executing the
history `h` at the step `t`, so that `(W t h).saving` is `G_t(h)`; the defect is `X.defect (θ t)`,
and `S_t` is `savingError X W θ t`. The acts of a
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

/-- The conditions on the actual steps that the proof of Theorem 801 uses. The method enters only
through its steps `θ t - θ (t + 1)`. `a t` is the rate of the training at the step `t`, `t₀` is the step from
which the conditions hold, `e` is the systematic violation, `ν` is the noise, and `j` bounds the steps of
change of route. Item 4 of Definition 800 implies them (`AccommodationConditions.toSteps`). -/
structure StepConditions (X : CatalogExecution C E) (W : ℕ → C.History → ExecutionWays.{r})
    (θ : ℕ → E) (a : ℕ → ℝ) (M : ℝ) (t₀ : ℕ) (e ν j : ℕ → ℝ) where
  Route : Type z
  route : E → Route
  /-- the sum of the squared lengths of the steps is finite. -/
  energy : Summable (fun t => ‖θ (t + 1) - θ t‖ ^ 2)
  rate_nonneg : ∀ t, 0 ≤ a t
  M_nonneg : 0 ≤ M
  e_nonneg : ∀ t, 0 ≤ e t
  e_summable : Summable e
  /-- the sum of the series of the noise, which need not converge absolutely. -/
  noiseSum : ℝ
  noise_tendsto : Tendsto (fun n => ∑ t ∈ range n, ν t) atTop (𝓝 noiseSum)
  j_nonneg : ∀ t, 0 ≤ j t
  j_summable : Summable j
  differentiable : ∀ t, t₀ ≤ t → ¬ RouteChange route θ t →
    ∀ z ∈ segment ℝ (θ t) (θ (t + 1)), DifferentiableAt ℝ (fun z => ‖X.Y z‖ ^ 2) z
  lipschitz : ∀ t, t₀ ≤ t → ¬ RouteChange route θ t →
    ∀ z ∈ segment ℝ (θ t) (θ (t + 1)), ∀ z' ∈ segment ℝ (θ t) (θ (t + 1)),
      ‖gradient (fun z => ‖X.Y z‖ ^ 2) z - gradient (fun z => ‖X.Y z‖ ^ 2) z'‖ ≤ M * ‖z - z'‖
  /-- each step decreases the defect to the first order by at least `a_t S_t` up to `e_t + ν_t`. -/
  directed : ∀ t, t₀ ≤ t → ¬ RouteChange route θ t →
    a t * savingError X W θ t - e t - ν t ≤
      inner (gradient (fun z => ‖X.Y z‖ ^ 2) (θ t)) (θ t - θ (t + 1))
  changed : ∀ t, t₀ ≤ t → RouteChange route θ t →
    X.defect (θ (t + 1)) ≤ X.defect (θ t) - a t * savingError X W θ t + j t + ν t

/-- Definition 800, items 1-3. The conditions on the catalog of trials and on the internal
representations. `K` is the declared domain. -/
structure CatalogConditions (P : TracedExecution A X θ) (K : P.DeclaredCovering) where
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

/-- The conditions on the catalog together with the conditions on the actual steps of a training on the
expected risk of `L`. -/
structure StepAccommodation (L : PredictionSetting Ω Tok E) (P : TracedExecution A X θ)
    (K : P.DeclaredCovering) (W : ℕ → C.History → ExecutionWays.{r}) (a : ℕ → ℝ) (M : ℝ) (t₀ : ℕ)
    (e ν j : ℕ → ℝ) extends StepConditions X W θ a M t₀ e ν j, CatalogConditions P K where
  training : L.Training θ

/-- Definition 800, item 4. Consistency of the risk and of the defect along a directed training. The
step of the training is `P_t ∇R(θ_t) + λ_t θ_t + ξ_t + n_t` (Definition 450). The direction
`P_t ∇R(θ_t) + λ_t θ_t` decreases the defect to the first order by at least `a_t S_t` up to `e_t`; the series of
the noise `ν_t = -⟨∇D(θ_t), ξ_t⟩` converges, and the deviations `n_t` are summable with the weights
`‖∇D(θ_t)‖`. -/
structure ConsistentTraining (L : PredictionSetting Ω Tok E) (X : CatalogExecution C E)
    (W : ℕ → C.History → ExecutionWays.{r}) (θ : ℕ → E) (Pm : ℕ → E →L[ℝ] E) (lam : ℕ → ℝ)
    (ξ n : ℕ → E) (a : ℕ → ℝ) (M : ℝ) (t₀ : ℕ) (e ν j : ℕ → ℝ) where
  directed : L.DirectedTraining θ Pm lam ξ n
  Route : Type z
  route : E → Route
  rate_nonneg : ∀ t, 0 ≤ a t
  M_nonneg : 0 ≤ M
  e_nonneg : ∀ t, 0 ≤ e t
  e_summable : Summable e
  differentiable : ∀ t, t₀ ≤ t → ¬ RouteChange route θ t →
    ∀ z ∈ segment ℝ (θ t) (θ (t + 1)), DifferentiableAt ℝ (fun z => ‖X.Y z‖ ^ 2) z
  lipschitz : ∀ t, t₀ ≤ t → ¬ RouteChange route θ t →
    ∀ z ∈ segment ℝ (θ t) (θ (t + 1)), ∀ z' ∈ segment ℝ (θ t) (θ (t + 1)),
      ‖gradient (fun z => ‖X.Y z‖ ^ 2) z - gradient (fun z => ‖X.Y z‖ ^ 2) z'‖ ≤ M * ‖z - z'‖
  consistent : ∀ t, t₀ ≤ t → ¬ RouteChange route θ t →
    a t * savingError X W θ t - e t ≤
      inner (gradient (fun z => ‖X.Y z‖ ^ 2) (θ t)) (Pm t (gradient L.R (θ t)) + lam t • θ t)
  noise : ∀ t, t₀ ≤ t → ¬ RouteChange route θ t →
    ν t = -(inner (gradient (fun z => ‖X.Y z‖ ^ 2) (θ t)) (ξ t) : ℝ)
  /-- the sum of the series of the noise, which need not converge absolutely. -/
  noiseSum : ℝ
  noise_tendsto : Tendsto (fun n => ∑ t ∈ range n, ν t) atTop (𝓝 noiseSum)
  deviations : Summable (fun t => ‖gradient (fun z => ‖X.Y z‖ ^ 2) (θ t)‖ * ‖n t‖)
  j_nonneg : ∀ t, 0 ≤ j t
  j_summable : Summable j
  changed : ∀ t, t₀ ≤ t → RouteChange route θ t →
    X.defect (θ (t + 1)) ≤ X.defect (θ t) - a t * savingError X W θ t + j t + ν t

/-- Definition 800. Conditions of accommodation. `K` is the declared domain, `W` gives the ways of
execution; items 1-3 are the conditions on the catalog, item 4 is the consistency of a directed
training. -/
structure AccommodationConditions (L : PredictionSetting Ω Tok E) (P : TracedExecution A X θ)
    (K : P.DeclaredCovering) (W : ℕ → C.History → ExecutionWays.{r}) (Pm : ℕ → E →L[ℝ] E)
    (lam : ℕ → ℝ) (ξ n : ℕ → E) (a : ℕ → ℝ) (M : ℝ) (t₀ : ℕ) (e ν j : ℕ → ℝ) extends
    ConsistentTraining L X W θ Pm lam ξ n a M t₀ e ν j, CatalogConditions P K

/-- `ε_t + ‖∇D(θ_t)‖ ‖n_t‖`: the systematic violation at the actual step. -/
def stepViolation (X : CatalogExecution C E) (θ : ℕ → E) (n : ℕ → E) (e : ℕ → ℝ) (t : ℕ) : ℝ :=
  e t + ‖gradient (fun z => ‖X.Y z‖ ^ 2) (θ t)‖ * ‖n t‖

/-- The conditions of accommodation imply the conditions on the actual steps. -/
def AccommodationConditions.toSteps {L : PredictionSetting Ω Tok E} {P : TracedExecution A X θ}
    {K : P.DeclaredCovering} {W : ℕ → C.History → ExecutionWays.{r}} {Pm : ℕ → E →L[ℝ] E}
    {lam : ℕ → ℝ} {ξ n : ℕ → E} {a : ℕ → ℝ} {M : ℝ} {t₀ : ℕ} {e ν j : ℕ → ℝ}
    (H : AccommodationConditions L P K W Pm lam ξ n a M t₀ e ν j) :
    StepAccommodation L P K W a M t₀ (stepViolation X θ n e) ν j :=
  { toStepConditions :=
      { Route := H.Route
        route := H.route
        energy := H.directed.energy
        rate_nonneg := H.rate_nonneg
        M_nonneg := H.M_nonneg
        e_nonneg := fun t => add_nonneg (H.e_nonneg t) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
        e_summable := H.e_summable.add H.deviations
        noiseSum := H.noiseSum
        noise_tendsto := H.noise_tendsto
        j_nonneg := H.j_nonneg
        j_summable := H.j_summable
        differentiable := H.differentiable
        lipschitz := H.lipschitz
        directed := fun t ht hR => by
          have h1 := H.consistent t ht hR
          have h2 := H.noise t ht hR
          have h3 := neg_le_of_abs_le (abs_real_inner_le_norm
            (gradient (fun z => ‖X.Y z‖ ^ 2) (θ t)) (n t))
          rw [H.directed.step t, inner_add_right, inner_add_right]
          unfold stepViolation
          linarith
        changed := H.changed }
    toCatalogConditions := H.toCatalogConditions
    training := H.directed.toTraining }

open Classical in
/-- `r_t`: `e_t + (M/2) ‖θ_{t+1} - θ_t‖²` for the steps without a change of route and `j_t` for the
steps of change of route. -/
def accommodationRemainder (θ : ℕ → E) {Route : Type z} (route : E → Route) (M : ℝ) (e j : ℕ → ℝ)
    (t : ℕ) : ℝ :=
  if RouteChange route θ t then j t else e t + M / 2 * ‖θ (t + 1) - θ t‖ ^ 2

/-- `D̂_t = D_t + Σ_{k ≥ t} r_k + Σ_{k ≥ t} ν_k`; the last tail is written through the sum `N` of
the series of the noise. -/
def defectBound (X : CatalogExecution C E) (θ : ℕ → E) (ρ ν : ℕ → ℝ) (N : ℝ) (t : ℕ) : ℝ :=
  X.defect (θ t) + ∑' k, ρ (t + k) + (N - ∑ k ∈ range t, ν k)

end Data

/-! ### Lemma 804. Target concentrated on the stop symbol -/

open Classical in
/-- The output law with the fixed mask `S` of allowed tokens. -/
def maskedSoftmax {W : Type u} [Fintype W] (S : Finset W) (l : W → ℝ) (a : W) : ℝ :=
  if a ∈ S then Real.exp (l a) / ∑ b ∈ S, Real.exp (l b) else 0

end
end LTIntRelease.LTInt.Ch8
