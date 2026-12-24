/- Definitions of Section 8.9 of the paper. The statements are in `Section09.lean`. -/
import LTIntRelease.Chapter08.Section08

namespace LTIntRelease.LTInt.Ch8
open Finset P04 Ch5 Filter Topology
noncomputable section
universe u v
variable {Ω : Type u} [Fintype Ω] {A : Type u} [Fintype A] [DecidableEq A]
  {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {U : SemanticHierarchy Ω}

/-! ### Theorem 777. Gradient training under a comparison of the cost of acquisition -/

/-- The conditions of Theorem 777 for the gradient descent `θ` counted from the step `l`. `D` is
the convex domain of independent weights on which the estimates hold, `d` is the attainable level
of the excess risk, `1/√J` is the Lipschitz constant of the residual part `V` and `K` is the
constant of the cost of an accessible improvement. -/
structure AcquisitionComparison {L : PredictionSetting Ω A E} {C : TrialCatalog.{u}}
    {X : CatalogExecution C E} (N : NaturalReading L U X) (η Λ d J K : ℝ) (D : Set E)
    (θ : ℕ → E) (l : ℕ) : Prop where
  -- the conditions of Lemma 452 on the convex domain
  step_pos : 0 < η
  Λ_pos : 0 < Λ
  step_le : η ≤ 1 / Λ
  convex : Convex ℝ D
  admissible : D ⊆ L.Θ
  lipschitz : ∀ z ∈ D, ∀ z' ∈ D, ‖gradient L.R z - gradient L.R z'‖ ≤ Λ * ‖z - z'‖
  -- full gradient descent from the step `l`
  step : ∀ t, l ≤ t → θ (t + 1) = θ t - η • gradient L.R (θ t)
  -- the level `d` of the excess risk
  d_nonneg : 0 ≤ d
  level : ∀ z ∈ D, d ≤ L.excess z
  -- the residual part is Lipschitz with the constant `1/√J`
  J_pos : 0 < J
  residual : ∀ z ∈ D, ∀ z' ∈ D,
    ‖N.residualPart z - N.residualPart z'‖ ≤ 1 / Real.sqrt J * ‖z - z'‖
  -- an admissible correction of cost at most `K L` at every point with `L > 0`
  K_pos : 0 < K
  progress : ∀ z ∈ D, 0 < L.excess z - d →
    ∃ u : E, fderiv ℝ L.R z u ≤ -(L.excess z - d) ∧ ‖u‖ ^ 2 ≤ K * (L.excess z - d)
  -- the closed ball lies inside the domain with a margin for the full next step
  ball : Metric.closedBall (θ l) (4 * Real.sqrt (K * (L.excess (θ l) - d))) ⊆ interior D
  margin : ∀ z ∈ Metric.closedBall (θ l) (4 * Real.sqrt (K * (L.excess (θ l) - d))),
    z - η • gradient L.R z ∈ D
  -- `q = 1 - η/(2K) ∈ [0,1)`
  rate : η ≤ 2 * K

/-- The bound `F = √(κ d) + ‖V_l‖ + s √L_l` of Theorem 777, where `s = 4 √(K/J)`. -/
def acquisitionBound {L : PredictionSetting Ω A E} {C : TrialCatalog.{u}}
    {X : CatalogExecution C E} (N : NaturalReading L U X) (d J K : ℝ) (z : E) : ℝ :=
  Real.sqrt (N.kappa * d) + ‖N.residualPart z‖ +
    4 * Real.sqrt (K / J) * Real.sqrt (L.excess z - d)

end
end LTIntRelease.LTInt.Ch8
