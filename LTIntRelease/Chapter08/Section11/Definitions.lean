/- Definitions of Section 8.11 of the paper. The statements are in `Section11.lean`. -/
import LTIntRelease.Chapter08.Section07
import LTIntRelease.Chapter08.Section08
import LTIntRelease.Chapter08.Core.AsymptoticConnections
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

namespace LTIntRelease.LTInt.Ch8
open Finset P04 Ch5 Filter Topology MeasureTheory
noncomputable section
universe u v w

/-! ### The error weighted by the saving and the directed estimate -/

/-- `G_t(h)` is the saving at execution of the history `h` at step `t`; `S_t = Σ μ_h G_t(h) e_t(h)`
is the error of the catalog weighted by the saving. -/
def savingError {C : TrialCatalog.{u}} {Θ : Type v} (X : CatalogExecution C Θ)
    (W : ℕ → C.History → ExecutionWays.{w}) (θ : ℕ → Θ) (t : ℕ) : ℝ :=
  ∑ h, C.μ h * (W t h).saving * X.e (θ t) h

/-- The directed estimate: `𝒞_{t+1} - 𝒞_t ≥ a S_t - r_t` with `a > 0`, `r_t ≥ 0`, `Σ r_t < ∞`. -/
structure DirectedDecrease {C : TrialCatalog.{u}} {Θ : Type v} (X : CatalogExecution C Θ)
    (W : ℕ → C.History → ExecutionWays.{w}) (θ : ℕ → Θ) (a : ℝ) (r : ℕ → ℝ) : Prop where
  a_pos : 0 < a
  r_nonneg : ∀ t, 0 ≤ r t
  r_summable : Summable r
  step : ∀ t, a * savingError X W θ t - r t ≤ X.complement (θ (t + 1)) - X.complement (θ t)

/-! ### Theorem 788. Differential condition for the decrease of the defect -/

variable {Ω : Type u} [Fintype Ω] {A : Type u} [Fintype A] [DecidableEq A]
  {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The space of discrepancy vectors is complete when the space of the ports is. -/
instance discrepancyComplete {W : Type u} [Fintype W] {E : Type v} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] : CompleteSpace (DiscrepancySpace W E) := by
  haveI h1 : CompleteSpace (EuclideanSpace ℝ W) := FiniteDimensional.complete ℝ _
  haveI h2 : CompleteSpace (WithLp 2 (EuclideanSpace ℝ W × E)) :=
    WithLp.instProdCompleteSpace 2 _ _
  exact WithLp.instProdCompleteSpace 2 _ _

/-- The space of all discrepancies is complete when the spaces of the ports are. -/
instance CatalogExecution.spaceComplete {C : TrialCatalog.{u}} {Θ : Type v}
    (X : CatalogExecution C Θ) [∀ i, CompleteSpace (X.Port i)] : CompleteSpace X.Space := by
  haveI h : ∀ i, CompleteSpace (DiscrepancySpace (X.Outcome i) (X.Port i)) :=
    fun i => discrepancyComplete
  exact inferInstanceAs (CompleteSpace (∀ i, DiscrepancySpace (X.Outcome i) (X.Port i)))

/-- The space of natural tables: one vector over the symbols for each natural prefix. -/
abbrev NaturalSpace (L : PredictionSetting Ω A E) : Type u :=
  PiLp 2 (fun _ : L.Ξ => EuclideanSpace ℝ A)

/-- `z = (√P(x) (q_x - p_x))_x`: the table of natural errors. -/
def naturalError (L : PredictionSetting Ω A E) (θ : E) : NaturalSpace L :=
  (WithLp.equiv 2 _).symm (fun x => (WithLp.equiv 2 _).symm
    (fun a => Real.sqrt (L.P x.1) * (L.q θ x.1 a - L.p x.1 a)))

/-- `Z = (√P(x) ℓ_x)_x`: the weighted table of the natural logits. -/
def logitTable (L : PredictionSetting Ω A E) (logit : E → L.Ξ → A → ℝ) (θ : E) :
    NaturalSpace L :=
  (WithLp.equiv 2 _).symm (fun x => (WithLp.equiv 2 _).symm
    (fun a => Real.sqrt (L.P x.1) * logit θ x a))

/-- The differentials along the training trajectory `θ`: `Aₜ = DZ`, `Uₜ = DY` at
the step `t`, a fixed linear map `T` from the space of weighted trials to the space of natural
errors, and the smoothness of the segments of the steps. `I` is the set of the steps under
consideration, whose segments are smooth; at the other steps the route changes. -/
structure TrialGeometry (L : PredictionSetting Ω A E) {C : TrialCatalog.{u}}
    (X : CatalogExecution C E) (θ : ℕ → E) (I : Set ℕ) where
  /-- `ℓ_x`: the natural logits. -/
  logit : E → L.Ξ → A → ℝ
  softmax : ∀ z ∈ L.Θ, ∀ x a,
    L.q z x.1 a = Real.exp (logit z x a) / ∑ b, Real.exp (logit z x b)
  Az : ℕ → E →L[ℝ] NaturalSpace L
  hAz : ∀ t ∈ I, HasFDerivAt (logitTable L logit) (Az t) (θ t)
  U : ℕ → E →L[ℝ] X.Space
  hU : ∀ t ∈ I, HasFDerivAt X.Y (U t) (θ t)
  T : X.Space →L[ℝ] NaturalSpace L
  /-- the common Lipschitz constant of the gradient of `D = ‖Y‖²` on the segments. -/
  M : ℝ
  M_nonneg : 0 ≤ M
  smooth : ∀ t ∈ I, ∀ z ∈ segment ℝ (θ t) (θ (t + 1)), DifferentiableAt ℝ (fun z => ‖X.Y z‖ ^ 2) z
  lipschitz : ∀ t ∈ I, ∀ z ∈ segment ℝ (θ t) (θ (t + 1)), ∀ z' ∈ segment ℝ (θ t) (θ (t + 1)),
    ‖gradient (fun z => ‖X.Y z‖ ^ 2) z - gradient (fun z => ‖X.Y z‖ ^ 2) z'‖ ≤ M * ‖z - z'‖

/-- The step of the training method in its own metric: at the steps `t ∈ I`
`θ_t - θ_{t+1} = P_t ∇R(θ_t) + n_t`, where `P_t = Q_t* Q_t` is the step matrix and `n_t` is the remaining
part of the step; the sum of the squared lengths of the steps is finite. For full gradient descent
`P_t = η` and `n_t = 0` (`descent_step_metric` in `Section11/Lemmas.lean`). -/
structure StepMetric (L : PredictionSetting Ω A E) (θ : ℕ → E) (I : Set ℕ) (Q : ℕ → E →L[ℝ] E)
    (n : ℕ → E) : Prop where
  training : L.Training θ
  energy : Summable (fun t => ‖θ (t + 1) - θ t‖ ^ 2)
  step : ∀ t ∈ I, θ t - θ (t + 1) =
    ContinuousLinearMap.adjoint (Q t) (Q t (gradient L.R (θ t))) + n t

/-- `Σ_h G(h) ‖u_h‖²`, where `u_h` is the weighted block of the history `h`. -/
def weightedBlocks {C : TrialCatalog.{u}} {Θ : Type v} {X : CatalogExecution C Θ}
    (G : C.History → ℝ) (u : X.Space) : ℝ := ∑ h, G h * ∑ j, ‖u ⟨h, j⟩‖ ^ 2

/-- Separately proved losses at the changes of route: from the step `t₀` on, the defect grows at a
step outside `I` by at most `j t` relative to the directed decrease, and `Σ j_t < ∞`. -/
structure RouteLosses {C : TrialCatalog.{u}} {Θ : Type v} (X : CatalogExecution C Θ)
    (W : ℕ → C.History → ExecutionWays.{w}) (θ : ℕ → Θ) (I : Set ℕ) (t₀ : ℕ) (a : ℝ)
    (j : ℕ → ℝ) : Prop where
  nonneg : ∀ t, 0 ≤ j t
  summable : Summable j
  step : ∀ t, t₀ ≤ t → t ∉ I →
    X.defect (θ (t + 1)) ≤ X.defect (θ t) - a * savingError X W θ t + j t

open Classical in
/-- The remainder of a piecewise smooth route: `r t` at the smooth steps and the loss `j t` at the
changes of route. -/
def routedRemainder (I : Set ℕ) (r j : ℕ → ℝ) (t : ℕ) : ℝ := if t ∈ I then r t else j t

section Adjoint
variable {L : PredictionSetting Ω A E} {C : TrialCatalog.{u}} {X : CatalogExecution C E}
  [∀ i, CompleteSpace (X.Port i)] {θ : ℕ → E} {I : Set ℕ}
open ContinuousLinearMap (adjoint)

/-- The derivative of the natural logit of one row and one symbol. -/
def gradeq_dlogit (L₁ : PredictionSetting Ω A E) (t : E →L[ℝ] NaturalSpace L₁) (x : L₁.Ξ)
    (a : A) : E →L[ℝ] ℝ :=
  (Real.sqrt (L₁.P x.1))⁻¹ •
    (((EuclideanSpace.proj a).comp (PiLp.proj 2 (fun _ : L₁.Ξ => EuclideanSpace ℝ A) x)).comp t)

end Adjoint

/-! ### Corollary 789. Limiting defect under directed decrease -/

/-- The conclusions of items 1-6 of Corollary 789 for one trajectory. -/
def LimitingConclusions {C : TrialCatalog.{u}} {Θ : Type v} (X : CatalogExecution C Θ)
    (W : ℕ → C.History → ExecutionWays.{w}) (θ : ℕ → Θ) (a : ℝ) (r : ℕ → ℝ) : Prop :=
  ∃ cInf : ℝ,
    -- 1. the limit and the sum of the weighted errors
    (Tendsto (fun t => X.complement (θ t)) atTop (𝓝 cInf) ∧ Summable (savingError X W θ) ∧
      ∑' t, savingError X W θ t ≤ (1 - X.complement (θ 0) + ∑' t, r t) / a) ∧
    -- 2. histories with a stably positive saving
    (∀ h, 0 < liminf (fun t => ((W t h).saving : EReal)) atTop →
      Tendsto (fun t => X.e (θ t) h) atTop (𝓝 0)) ∧
    -- 3. the total weight of such histories
    (open Classical in ∑ h ∈ univ.filter
      (fun h => 0 < liminf (fun t => ((W t h).saving : EReal)) atTop), C.μ h ≤ cInf) ∧
    -- 4. all histories
    ((∀ h, 0 < liminf (fun t => ((W t h).saving : EReal)) atTop) → cInf = 1) ∧
    -- 5. a strict decrease relative to the start
    (∑' t, r t < a * ∑' t, savingError X W θ t → 1 - cInf < X.defect (θ 0)) ∧
    -- 6. a uniform lower bound of the saving
    ∀ g₀ : ℝ, 0 < g₀ → (∀ t h, g₀ ≤ (W t h).saving) →
      ∀ a' : ℝ, 0 < a' → a' ≤ a → a' * g₀ ≤ 1 →
        (∀ t, X.defect (θ t) ≤ (1 - a' * g₀) ^ t * X.defect (θ 0) +
          ∑ j ∈ range t, (1 - a' * g₀) ^ (t - 1 - j) * r j) ∧
        Tendsto (fun t => (1 - a' * g₀) ^ t * X.defect (θ 0) +
          ∑ j ∈ range t, (1 - a' * g₀) ^ (t - 1 - j) * r j) atTop (𝓝 0)

/-! ### Proposition 790. Directed contract -/

section Contract
variable {L : PredictionSetting Ω A E} {C : TrialCatalog.{u}} {X : CatalogExecution C E}
  [∀ i, CompleteSpace (X.Port i)] {θ : ℕ → E} {I : Set ℕ}
open ContinuousLinearMap (adjoint)

/-- `C_t = A* T`. -/
def TrialGeometry.contractMap (g : TrialGeometry L X θ I) (t : ℕ) : X.Space →L[ℝ] E :=
  (adjoint (g.Az t)).comp g.T

/-- `e_t = A* (z - T Y)`. -/
def TrialGeometry.remainder (g : TrialGeometry L X θ I) (t : ℕ) : E :=
  adjoint (g.Az t) (naturalError L (θ t) - g.T (X.Y (θ t)))

/-- The conditions of the directed contract at `u = Y_t` for the steps `t ∈ I`, in the metric of the
step `‖v‖_t = ‖Q_t v‖`. -/
structure DirectedContract (g : TrialGeometry L X θ I) (Q : ℕ → E →L[ℝ] E) (n : ℕ → E)
    (W : ℕ → C.History → ExecutionWays.{w}) (c m : ℝ) (b : ℕ → ℝ) : Prop where
  c_pos : 0 < c
  m_pos : 0 < m
  consistent : ∀ t ∈ I, c * ‖Q t (adjoint (g.U t) (X.Y (θ t)))‖ ^ 2 ≤
    inner (Q t (adjoint (g.U t) (X.Y (θ t)))) (Q t (g.contractMap t (X.Y (θ t))))
  changeable : ∀ t ∈ I, m * weightedBlocks (fun h => (W t h).saving) (X.Y (θ t)) ≤
    ‖Q t (adjoint (g.U t) (X.Y (θ t)))‖ ^ 2
  scalar : ∀ t ∈ I, |(inner (Q t (adjoint (g.U t) (X.Y (θ t)))) (Q t (g.remainder t)) : ℝ) +
    inner (adjoint (g.U t) (X.Y (θ t))) (n t)| ≤ b t * ‖Q t (adjoint (g.U t) (X.Y (θ t)))‖
  summable : Summable (fun t => b t ^ 2)

/-- The blocks of the softmax Hessian `diag(q_x) - q_x q_xᵀ` on the natural tables. -/
def softmaxHessian (L : PredictionSetting Ω A E) (θ : E) :
    NaturalSpace L →ₗ[ℝ] NaturalSpace L where
  toFun v := (WithLp.equiv 2 _).symm (fun x => (WithLp.equiv 2 _).symm
    (fun a => L.q θ x.1 a * (v x a - ∑ b, L.q θ x.1 b * v x b)))
  map_add' v v' := by
    ext x a
    simp only [PiLp.add_apply, WithLp.equiv_symm_pi_apply, mul_add, sum_add_distrib]
    ring
  map_smul' k v := by
    ext x a
    simp only [PiLp.smul_apply, WithLp.equiv_symm_pi_apply, smul_eq_mul, RingHom.id_apply,
      mul_sub, mul_sum]
    refine congrArg₂ _ (by ring) (sum_congr rfl fun b _ => by ring)

/-- The centered tables supported on the natural rows `Z` of a block. -/
def centeredBlock (L : PredictionSetting Ω A E) (Z : Set L.Ξ) :
    Submodule ℝ (NaturalSpace L) where
  carrier := {v | (∀ x ∉ Z, v x = 0) ∧ ∀ x, ∑ a, v x a = 0}
  add_mem' := by
    rintro v v' ⟨h1, h2⟩ ⟨h1', h2'⟩
    refine ⟨fun x hx => ?_, fun x => ?_⟩
    · rw [PiLp.add_apply, h1 x hx, h1' x hx, add_zero]
    · simp only [PiLp.add_apply, sum_add_distrib, h2 x, h2' x, add_zero]
  zero_mem' := ⟨fun _ _ => rfl, fun _ => by simp⟩
  smul_mem' := by
    rintro k v ⟨h1, h2⟩
    refine ⟨fun x hx => ?_, fun x => ?_⟩
    · rw [PiLp.smul_apply, h1 x hx, smul_zero]
    · simp only [PiLp.smul_apply, smul_eq_mul, ← mul_sum, h2 x, mul_zero]

/-- `z_Z`: the natural errors on the rows of the block `Z`. -/
def blockError (L : PredictionSetting Ω A E) (Z : Set L.Ξ) (θ : E) : NaturalSpace L :=
  open Classical in
  (WithLp.equiv 2 _).symm (fun x => if x ∈ Z then naturalError L θ x else 0)

/-- The derivative of the natural logit of one row and one symbol. -/
def contract_dlogit (L₁ : PredictionSetting Ω A E) (t : E →L[ℝ] NaturalSpace L₁) (x : L₁.Ξ)
    (a : A) : E →L[ℝ] ℝ :=
  (Real.sqrt (L₁.P x.1))⁻¹ •
    (((EuclideanSpace.proj a).comp (PiLp.proj 2 (fun _ : L₁.Ξ => EuclideanSpace ℝ A) x)).comp t)

open Classical in
/-- The restriction of a natural table to the rows of a block. -/
def contract_restrict (L₁ : PredictionSetting Ω A E) (Z : Set L₁.Ξ) :
    NaturalSpace L₁ →ₗ[ℝ] NaturalSpace L₁ where
  toFun v := (WithLp.equiv 2 _).symm (fun x => if x ∈ Z then v x else 0)
  map_add' v w := by
    ext x a
    by_cases hx : x ∈ Z <;> simp [hx]
  map_smul' k v := by
    ext x a
    by_cases hx : x ∈ Z <;> simp [hx]

end Contract
end
end LTIntRelease.LTInt.Ch8
