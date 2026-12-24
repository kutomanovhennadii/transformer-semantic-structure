/- Definitions of Section 5.6 of the paper. The statements are in `Section06.lean`. -/
import LTIntRelease.Chapter05.Core.LadderInformation
import LTIntRelease.Support.Pseudoinverse

namespace LTIntRelease.LTInt.Ch5
open Finset P04 Support
noncomputable section
universe u

/-! ### Softmax and the Hessian of logsumexp -/

/-- `softmax(ℓ)`. -/
def softmax {A : Type u} [Fintype A] (l : A → ℝ) (a : A) : ℝ :=
  Real.exp (l a) / ∑ b, Real.exp (l b)

/-- The quadratic form of the Hessian of logsumexp at the logits `l`. -/
def logsumexpHessian {A : Type u} [Fintype A] (l v : A → ℝ) : ℝ :=
  ∑ a, softmax l a * v a ^ 2 - (∑ a, softmax l a * v a) ^ 2

/-- `μ` is a lower bound of the Hessian of logsumexp on the centered subspace along the segment
from the logits `l` to the logits `l'`. -/
def HessianBound {A : Type u} [Fintype A] (μ : ℝ) (l l' : A → ℝ) : Prop :=
  ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ v : A → ℝ, ∑ α, v α = 0 →
    μ * ∑ α, v α ^ 2 ≤ logsumexpHessian (fun α => l α + t * (l' α - l α)) v

/-- The centered logarithms of a law. -/
def centeredLog {A : Type u} [Fintype A] (p : A → ℝ) (α : A) : ℝ :=
  Real.log (p α) - (∑ β, Real.log (p β)) / Fintype.card A

/-! ### Proposition 515. Natural cancellation of the remaining arguments -/

/-- The actual complete reader `ℓ(a,b) = W_A a + W_B b` of two groups `A` and `B` of its input
ports on the natural rows. The data of `B` include the unit coordinate `one` for the bias, so that
`W_B` contains the bias `b₀` as a column. -/
structure TwoGroupTables where
  Row : Type u
  [rowFintype : Fintype Row]
  [rowDecidable : DecidableEq Row]
  FA : Type u
  [faFintype : Fintype FA]
  [faDecidable : DecidableEq FA]
  FB : Type u
  [fbFintype : Fintype FB]
  [fbDecidable : DecidableEq FB]
  A : Type u
  [outputFintype : Fintype A]
  [outputNonempty : Nonempty A]
  a : Row → FA → ℝ
  b : Row → FB → ℝ
  one : FB
  unit : ∀ x, b x one = 1
  /-- the positive natural weights. -/
  w : Row → ℝ
  w_pos : ∀ x, 0 < w x
  WA : Matrix A FA ℝ
  WB : Matrix A FB ℝ
  WA_centered : ∀ f, ∑ α, WA α f = 0
  WB_centered : ∀ f, ∑ α, WB α f = 0
  /-- the positive target laws. -/
  p : Row → A → ℝ
  p_pos : ∀ x α, 0 < p x α
  p_sum : ∀ x, ∑ α, p x α = 1

attribute [instance] TwoGroupTables.rowFintype TwoGroupTables.rowDecidable
  TwoGroupTables.faFintype TwoGroupTables.faDecidable TwoGroupTables.fbFintype
  TwoGroupTables.fbDecidable TwoGroupTables.outputFintype TwoGroupTables.outputNonempty

namespace TwoGroupTables
variable (T : TwoGroupTables.{u})

/-- `ℓ_x = W_A a_x + W_B b_x`: the actual centered logits of a natural row. -/
def logits (x : T.Row) (α : T.A) : ℝ := T.WA.mulVec (T.a x) α + T.WB.mulVec (T.b x) α

/-- `H_A = (√w_x a_x)_x`. -/
def HA : Matrix T.FA T.Row ℝ := Matrix.of (fun f x => Real.sqrt (T.w x) * T.a x f)

/-- `H_B = (√w_x b_x)_x`. -/
def HB : Matrix T.FB T.Row ℝ := Matrix.of (fun f x => Real.sqrt (T.w x) * T.b x f)

/-- `L = W_A H_A + W_B H_B`. -/
def Ltab : Matrix T.A T.Row ℝ := T.WA * T.HA + T.WB * T.HB

/-- `L* = (√w_x ℓ*_x)_x`: the weighted table of the centered logits of the target laws. -/
def Lstar : Matrix T.A T.Row ℝ :=
  Matrix.of (fun α x => Real.sqrt (T.w x) * centeredLog (T.p x) α)

/-- `L_N`: the natural excess risk. -/
def LN : ℝ := ∑ x, T.w x * finiteKL (T.p x) (softmax (T.logits x))

/-- `P_B = I - H_B⁺ H_B`: the projector that annihilates everything explained by `B`. -/
def PB : Matrix T.Row T.Row ℝ := 1 - pinv T.HB * T.HB

/-- `J = H_A P_B`: the part of the table `A` that `B` does not explain. -/
def J : Matrix T.FA T.Row ℝ := T.HA * T.PB

end TwoGroupTables
end
end LTIntRelease.LTInt.Ch5
