/- Definitions of Section 8.9 of the paper. The statements are in `Section09.lean`. -/
import LTIntRelease.Chapter08.Section08

namespace LTIntRelease.LTInt.Ch8
open Finset P04 Ch5 Filter Topology
noncomputable section
universe u v
variable {Ω : Type u} [Fintype Ω] {A : Type u} [Fintype A] [DecidableEq A]
  {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {U : SemanticHierarchy Ω}

/-! ### Theorem 777. Training under a comparison of the cost of acquisition -/

/-- The conditions of Theorem 777 for the training `θ` counted from the step `l`. `D` is the convex
domain of independent weights on which the estimates hold, `η` is the constant of the sufficient
decrease of the risk, `c` bounds the gradient of the risk by the length of the step, `d` is the
attainable level of the excess risk, `1/√J` is the Lipschitz constant of the residual part `V` and
`K` is the constant of the cost of an accessible improvement. The conditions on the steps are
required while the iterate is in the closed ball. -/
structure AcquisitionComparison {L : PredictionSetting Ω A E} {C : TrialCatalog.{u}}
    {X : CatalogExecution C E} (N : NaturalReading L U X) (η c d J K : ℝ) (D : Set E)
    (θ : ℕ → E) (l : ℕ) : Prop where
  step_pos : 0 < η
  admissible : D ⊆ L.Θ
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
    ∃ u : E, fderiv ℝ L.R z u ≤ -(L.excess z - d) ∧ c ^ 2 * ‖u‖ ^ 2 ≤ K * (L.excess z - d)
  -- the closed ball lies inside the domain with a margin for the full next step
  ball : Metric.closedBall (θ l) (4 * Real.sqrt (K * (L.excess (θ l) - d))) ⊆ interior D
  margin : ∀ t, l ≤ t → θ t ∈ Metric.closedBall (θ l) (4 * Real.sqrt (K * (L.excess (θ l) - d))) →
    θ (t + 1) ∈ D
  -- the training sufficiently decreases the risk from the step `l`
  decrease : ∀ t, l ≤ t →
    θ t ∈ Metric.closedBall (θ l) (4 * Real.sqrt (K * (L.excess (θ l) - d))) →
      L.R (θ (t + 1)) ≤ L.R (θ t) - ‖θ (t + 1) - θ t‖ ^ 2 / (2 * η)
  -- the gradient of the risk is bounded by the length of the step
  gradient_le : ∀ t, l ≤ t →
    θ t ∈ Metric.closedBall (θ l) (4 * Real.sqrt (K * (L.excess (θ l) - d))) →
      η * ‖gradient L.R (θ t)‖ ≤ c * ‖θ (t + 1) - θ t‖
  -- `q = 1 - η/(2K) ∈ [0,1)`
  rate : η ≤ 2 * K

/-- The bound `F = √(κ d) + ‖V_l‖ + s √L_l` of Theorem 777, where `s = 4 √(K/J)`. -/
def acquisitionBound {L : PredictionSetting Ω A E} {C : TrialCatalog.{u}}
    {X : CatalogExecution C E} (N : NaturalReading L U X) (d J K : ℝ) (z : E) : ℝ :=
  Real.sqrt (N.kappa * d) + ‖N.residualPart z‖ +
    4 * Real.sqrt (K / J) * Real.sqrt (L.excess z - d)

end
end LTIntRelease.LTInt.Ch8
