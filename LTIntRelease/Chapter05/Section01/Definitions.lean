/- Definitions of Section 5.1 of the paper. The statements are in `Section01.lean`. -/
import LTIntRelease.Chapter05.Core.LadderBridge
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.ContDiff.Basic

namespace LTIntRelease.LTInt.Ch5
open Finset P01R P04 Filter Topology
noncomputable section
universe u v

/-! ### Definition 446. Prediction of the next symbol -/

/-- Definition 446. A finite language and one finite causal profile. The language is given by a
finite set `Ω` of realizations with weights `μ` and texts `Y`; `E` is the space of independent
parameters, `Θ` is the open admissible domain and `q θ x` is the prediction of the model with
the parameters `θ` after the prefix `x`. That the prediction depends only on the prefix is
causality together with prefix consistency. -/
structure PredictionSetting (Ω : Type u) [Fintype Ω] (A : Type u) [Fintype A] [DecidableEq A]
    (E : Type v) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] where
  μ : Ω → ℝ
  μ_nonneg : ∀ ω, 0 ≤ μ ω
  μ_sum : ∑ ω, μ ω = 1
  Y : Ω → List A
  /-- the end symbol. -/
  eos : A
  /-- the maximal length of a text. -/
  N : ℕ
  text_end : ∀ ω, ∃ w, Y ω = w ++ [eos] ∧ eos ∉ w
  text_length : ∀ ω, (Y ω).length ≤ N
  Θ : Set E
  Θ_open : IsOpen Θ
  q : E → List A → A → ℝ
  q_pos : ∀ θ ∈ Θ, ∀ x a, 0 < q θ x a
  q_sum : ∀ θ ∈ Θ, ∀ x, ∑ a, q θ x a = 1
  q_smooth : ∀ x a, ContDiffOn ℝ 1 (fun θ => q θ x a) Θ

namespace PredictionSetting
variable {Ω : Type u} [Fintype Ω] {A : Type u} [Fintype A] [DecidableEq A]
  {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  (L : PredictionSetting Ω A E)

/-- `P(x)`: the probability that a text begins with `x`. -/
def P (x : List A) : ℝ := cylP L.μ L.Y x

/-- `Ξ`: the prefixes of positive probability without the end symbol, the empty one included. -/
def Ξ : Finset (List A) := open Classical in
  (univ.biUnion fun ω => (L.Y ω).inits.toFinset).filter fun x => 0 < L.P x ∧ L.eos ∉ x

/-! ### Definition 447. Expected risk and excess risk -/

/-- `ℓ(θ; y)`: the total logarithmic loss on a text. -/
def textLoss (θ : E) (y : List A) : ℝ :=
  ∑ i : Fin y.length, -Real.log (L.q θ (y.take i) (y.get i))

/-- `R(θ)`: the expected risk per text. -/
def R (θ : E) : ℝ := ∑ ω, L.μ ω * L.textLoss θ (L.Y ω)

/-- `p_x(a) = P(xa)/P(x)`: the law of the language for the next symbol. -/
def p (x : List A) (a : A) : ℝ := L.P (x ++ [a]) / L.P x

/-- `R_B`: the Bayes lower bound of the risk. -/
def RB : ℝ := ∑ x ∈ L.Ξ, L.P x * entropy (L.p x)

/-- `Δ_lang(θ) = R(θ) - R_B`: the excess risk. -/
def excess (θ : E) : ℝ := L.R θ - L.RB

/-- `Δ_x(θ)`: the excess risk over the prefix `x`. -/
def excessOver (θ : E) (x : List A) : ℝ := open Classical in
  ∑ x' ∈ L.Ξ.filter (fun x' => x <+: x'), L.P x' * finiteKL (L.p x') (L.q θ x')

/-! ### Definition 450. Training -/

/-- Definition 450. Training: the sequence of the parameters produced by a training method. The
method enters only through its steps `θ t - θ (t + 1)`; the iterates remain in the admissible
domain. -/
structure Training (θ : ℕ → E) : Prop where
  mem : ∀ t, θ t ∈ L.Θ

/-- Definition 450. Sufficient decrease of the risk with the constant `η`: at each step the risk
falls by at least the squared length of the step divided by `2η`. -/
structure SufficientDecrease (η : ℝ) (θ : ℕ → E) : Prop extends L.Training θ where
  step_pos : 0 < η
  decrease : ∀ t, L.R (θ (t + 1)) ≤ L.R (θ t) - ‖θ (t + 1) - θ t‖ ^ 2 / (2 * η)

/-- Definition 450. Full gradient descent on the expected risk with the step `η`. -/
structure GradientDescent (η : ℝ) (θ : ℕ → E) : Prop extends L.Training θ where
  step_pos : 0 < η
  step : ∀ t, θ (t + 1) = θ t - η • gradient L.R (θ t)

/-- The conditions of item 3 of Lemma 452: the gradient of the risk is Lipschitz with the constant `Λ` on
a convex set containing the segments of the steps, and `0 < η ≤ 1/Λ`. -/
structure SmoothTraining (η Λ : ℝ) (θ : ℕ → E) : Prop extends L.GradientDescent η θ where
  Λ_pos : 0 < Λ
  step_le : η ≤ 1 / Λ
  lipschitz : ∃ D : Set E, Convex ℝ D ∧ D ⊆ L.Θ ∧ (∀ t, segment ℝ (θ t) (θ (t + 1)) ⊆ D) ∧
    ∀ z ∈ D, ∀ z' ∈ D, ‖gradient L.R z - gradient L.R z'‖ ≤ Λ * ‖z - z'‖

/-! ### Definition 453. Trained transformer -/

/-- Definition 453. A trained transformer: a configuration at which training has stopped, including
in the limit, and which is a local minimum of the expected risk. -/
structure IsTrained (θ' : E) : Prop where
  mem : θ' ∈ L.Θ
  stopped : ∃ θ : ℕ → E, L.Training θ ∧ Tendsto θ atTop (𝓝 θ')
  local_min : IsLocalMin L.R θ'

end PredictionSetting
variable {Ω : Type u} [Fintype Ω] {A : Type u} [Fintype A] [DecidableEq A]
  {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
end
end LTIntRelease.LTInt.Ch5
