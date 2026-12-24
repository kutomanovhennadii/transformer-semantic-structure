/- Definitions of Section 6.8 of the paper. The statements are in `Section08.lean`. -/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.CStarAlgebra.Matrix
import LTIntRelease.Chapter06.Section04.Definitions
import LTIntRelease.Chapter06.Core.LegacyResourceRegularizedReader

namespace LTIntRelease.LTInt.Ch6
open Finset
noncomputable section
universe u v w

/-! ### Definition 663. Price of the joint response -/

/-- The complete actual state on a finite natural catalog and its complete response. `G j r` is
the response, over the contexts, to the input `z₀ + j + r`. -/
structure JointState (X : Type u) [Fintype X] (C : Type u) [Fintype C]
    (V : Type v) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (W : Type w) [NormedAddCommGroup W] [InnerProductSpace ℝ W] where
  μ : X → ℝ
  μ_pos : ∀ x, 0 < μ x
  μ_sum : ∑ x, μ x = 1
  ν : C → ℝ
  ν_pos : ∀ c, 0 < ν c
  ν_sum : ∑ c, ν c = 1
  /-- the independently given joint meaning. -/
  Label : Type u
  S : X → Label
  r : ℕ
  H : SemanticSpace μ S r
  /-- the complete actual state. -/
  Z : X → V
  G : V → V → C → W

namespace JointState
variable {X : Type u} [Fintype X] {C : Type u} [Fintype C]
  {V : Type v} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {W : Type w} [NormedAddCommGroup W] [InnerProductSpace ℝ W] (T : JointState X C V W)

/-- `z₀ = E_μ Z`. -/
def z₀ : V := ∑ x, T.μ x • T.Z x

/-- `J = P_H Z`: the record. -/
def J (x : X) : V := T.H.proj T.Z x

/-- `R = Z - z₀ - J`: the residual. -/
def R (x : X) : V := T.Z x - T.z₀ - T.J x

/-- The norm of a response over the contexts. -/
def ctxNorm (g : C → W) : ℝ := Real.sqrt (∑ c, T.ν c * ‖g c‖ ^ 2)

/-- `Y = G(J, R)`: the natural response. -/
def Y (x : X) : C → W := T.G (T.J x) (T.R x)

/-- `Y⁻ = G(0, R)`: the neutral response. -/
def Yneg (x : X) : C → W := T.G 0 (T.R x)

/-- `a = ‖Q Y‖`. -/
def a : ℝ := tableNorm T.μ T.ν (T.H.Q T.ν T.Y)

end JointState

/-- Definition 663. The price of the joint response: pairwise bounds of the whole response on all
necessary comparisons. -/
structure JointPrice (X : Type u) [Fintype X] (C : Type u) [Fintype C]
    (V : Type v) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (W : Type w) [NormedAddCommGroup W] [InnerProductSpace ℝ W] extends JointState X C V W where
  LJ : ℝ
  LR : ℝ
  LJ_nonneg : 0 ≤ LJ
  LR_nonneg : 0 ≤ LR
  read_bound : ∀ x, toJointState.ctxNorm (toJointState.Y x - toJointState.Yneg x) ≤
    LJ * ‖toJointState.J x‖
  residual_bound : ∀ x y, toJointState.ctxNorm (toJointState.Yneg x - toJointState.Yneg y) ≤
    LR * ‖toJointState.R x - toJointState.R y‖

namespace JointPrice
variable {X : Type u} [Fintype X] {C : Type u} [Fintype C]
  {V : Type v} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {W : Type w} [NormedAddCommGroup W] [InnerProductSpace ℝ W] (T : JointPrice X C V W)

/-- `b = L_J ‖J‖_μ`: the cost of reading the record. -/
def b : ℝ := T.LJ * rowNorm T.μ T.J

/-- `B = L_R ‖R‖_μ`: the cost of the residual. -/
def B : ℝ := T.LR * rowNorm T.μ T.R

/-- `𝒞 = b + B`: the price. -/
def cost : ℝ := T.b + T.B

end JointPrice

/-! ### Proposition 666. Spectral budget of dependent donors -/

section Spectral
variable {X : Type u} [Fintype X] [DecidableEq X]

/-- `L_λ = diag(λ1 + λ*1) - (λ + λ*)`: the Laplacian of the graph of pairs. -/
def pairLaplacian (lam : X → X → ℝ) : Matrix X X ℝ :=
  Matrix.diagonal (fun x => ∑ y, lam x y + ∑ y, lam y x) -
    Matrix.of (fun x y => lam x y + lam y x)

/-- `D_μ^{-1/2} L_λ D_μ^{-1/2}`: the Laplacian in weighted coordinates. -/
def weightedLaplacian (μ : X → ℝ) (lam : X → X → ℝ) : Matrix X X ℝ :=
  Matrix.diagonal (fun x => (Real.sqrt (μ x))⁻¹) * pairLaplacian lam *
    Matrix.diagonal (fun x => (Real.sqrt (μ x))⁻¹)

/-- `P_⊥`: in weighted coordinates, the projector onto the complement of the constant and of the
semantic space `H`. -/
def complementProjector {μ : X → ℝ} {S₀ : Type u} {S : X → S₀} {r : ℕ}
    (H : SemanticSpace μ S r) : Matrix X X ℝ :=
  1 - Matrix.of (fun x y => Real.sqrt (μ x) * Real.sqrt (μ y) * (1 + H.kernel x y))

/-- `κ = ‖P_⊥ L̃_λ P_⊥‖`: the spectral constant of the measure of pairs `λ`. -/
def spectralConstant {μ : X → ℝ} {S₀ : Type u} {S : X → S₀} {r : ℕ}
    (H : SemanticSpace μ S r) (lam : X → X → ℝ) : ℝ :=
  ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (complementProjector H * weightedLaplacian μ lam *
    complementProjector H)‖

/-! ### Proposition 667. Assembly from several donors -/

/-- The sources of the assemblies: the assembly `h` has the weight `μ_h`, `y(h)` is the donor of
the record and `x_e(h)` is the recipient whose residual stands in the block `e`. -/
structure Assembly (X : Type u) (Block : Type u) where
  Idx : Type u
  [idxFintype : Fintype Idx]
  weight : Idx → ℝ
  weight_nonneg : ∀ h, 0 ≤ weight h
  donor : Idx → X
  recipient : Idx → Block → X

attribute [instance] Assembly.idxFintype

/-- `λ^e_{xy} = Σ_{h : x_e(h) = x, y(h) = y} μ_h`. -/
def Assembly.pairMeasure {Block : Type u} (A : Assembly X Block) (e : Block) (x y : X) : ℝ :=
  ∑ h ∈ univ.filter (fun h => A.recipient h e = x ∧ A.donor h = y), A.weight h

/-- `κ = max_e κ_⊥(λ^e)`. -/
def Assembly.spectralConstant {Block : Type u} (A : Assembly X Block)
    {μ : X → ℝ} {S₀ : Type u} {S : X → S₀} {r : ℕ} (H : SemanticSpace μ S r) : ℝ :=
  ⨆ e, Ch6.spectralConstant H (A.pairMeasure e)

/-- `R^h`: the residual assembled from the blocks `R_e(x_e(h))`. -/
def Assembly.residual {Block : Type u} [Fintype Block] {V : Block → Type v}
    [∀ e, NormedAddCommGroup (V e)] [∀ e, InnerProductSpace ℝ (V e)] {C : Type u} [Fintype C]
    {W : Type w} [NormedAddCommGroup W] [InnerProductSpace ℝ W] (A : Assembly X Block)
    (T : JointState X C (PiLp 2 V) W) (h : A.Idx) : PiLp 2 V :=
  (WithLp.equiv 2 _).symm (fun e => T.R (A.recipient h e) e)

end Spectral
end
end LTIntRelease.LTInt.Ch6

namespace LTIntRelease.LTInt.Ch6
open Finset
noncomputable section
universe u v w z

/-! ### Definition 650. Price on a complete live boundary -/

/-- The states of the ports `i : I` of a complete live boundary on a finite natural catalog and the
continuation that reads them. `G j r` is the response, over the contexts, when every port `i` holds
`z₀ i + j i + r i`; it is defined on the pairs of `region`. A group of consistent arguments that
repeat one message is one port. -/
structure PortState (X : Type u) [Fintype X] (C : Type u) [Fintype C] (I : Type u) [Fintype I]
    (K : I → Type v) [∀ i, NormedAddCommGroup (K i)] [∀ i, InnerProductSpace ℝ (K i)]
    (W : Type w) [NormedAddCommGroup W] [InnerProductSpace ℝ W] where
  μ : X → ℝ
  μ_pos : ∀ x, 0 < μ x
  μ_sum : ∑ x, μ x = 1
  ν : C → ℝ
  ν_pos : ∀ c, 0 < ν c
  ν_sum : ∑ c, ν c = 1
  /-- the value of the lower unit. -/
  Label : Type u
  S : X → Label
  r : ℕ
  H : SemanticSpace μ S r
  /-- `Z_e`: the state of the port. -/
  Z : ∀ i, X → K i
  region : Set ((∀ i, K i) × (∀ i, K i))
  G : (∀ i, K i) → (∀ i, K i) → C → W

namespace PortState
variable {X : Type u} [Fintype X] {C : Type u} [Fintype C] {I : Type u} [Fintype I]
  {K : I → Type v} [∀ i, NormedAddCommGroup (K i)] [∀ i, InnerProductSpace ℝ (K i)]
  {W : Type w} [NormedAddCommGroup W] [InnerProductSpace ℝ W] (T : PortState X C I K W)

/-- `z_{0,e}`: the mean state of the port. -/
def z₀ (i : I) : K i := ∑ x, T.μ x • T.Z i x

/-- `J_e = P_H Z_e`: the record at the port. -/
def J (i : I) (x : X) : K i := T.H.proj (T.Z i) x

/-- `R_e = Z_e - z_{0,e} - J_e`: the residual of the port. -/
def R (i : I) (x : X) : K i := T.Z i x - T.z₀ i - T.J i x

/-- The records of all ports for the prefix `x`. -/
def records (x : X) : ∀ i, K i := fun i => T.J i x

/-- The residuals of all ports for the prefix `x`. -/
def residuals (x : X) : ∀ i, K i := fun i => T.R i x

/-- The norm `L²(ν)` of a response over the contexts. -/
def ctxNorm (g : C → W) : ℝ := Real.sqrt (∑ c, T.ν c * ‖g c‖ ^ 2)

/-- `Y`: the natural response. -/
def Y (x : X) : C → W := T.G (T.records x) (T.residuals x)

/-- `Y⁻`: the response when all `J_e = 0`. -/
def Yneg (x : X) : C → W := T.G 0 (T.residuals x)

/-- `a = ‖Q Y‖`, where `Q = Q_H`. -/
def a : ℝ := tableNorm T.μ T.ν (T.H.Q T.ν T.Y)

/-- `j_Y = ⟨d, Q Y - Q Y⁻⟩` with `d = Q Y / a`: the participation of the record (Definition 618). -/
def participation : ℝ :=
  tableInner T.μ T.ν (T.a⁻¹ • T.H.Q T.ν T.Y) (T.H.Q T.ν T.Y - T.H.Q T.ν T.Yneg)

/-- Each argument can be varied independently: the region contains every combination in which each
record is a natural record of its port or zero and each residual is a natural residual of its
port. -/
def Independent : Prop :=
  ∀ j r : ∀ i, K i, (∀ i, j i = 0 ∨ ∃ x, j i = T.J i x) → (∀ i, ∃ x, r i = T.R i x) →
    (j, r) ∈ T.region

end PortState

/-- Definition 650. The price on a complete live boundary: `LJ i` and `LR i` bound the sensitivity
of the reader in the norm `L²(ν)` to the replacement of one argument with all the others fixed. -/
structure PortPrice (X : Type u) [Fintype X] (C : Type u) [Fintype C] (I : Type u) [Fintype I]
    (K : I → Type v) [∀ i, NormedAddCommGroup (K i)] [∀ i, InnerProductSpace ℝ (K i)]
    (W : Type w) [NormedAddCommGroup W] [InnerProductSpace ℝ W] extends PortState X C I K W where
  LJ : I → ℝ
  LR : I → ℝ
  LJ_nonneg : ∀ i, 0 ≤ LJ i
  LR_nonneg : ∀ i, 0 ≤ LR i
  natural_mem : ∀ x, (toPortState.records x, toPortState.residuals x) ∈ region
  record_bound : ∀ (j j' r : ∀ i, K i) (i : I), (j, r) ∈ region → (j', r) ∈ region →
    (∀ k, k ≠ i → j k = j' k) → toPortState.ctxNorm (G j r - G j' r) ≤ LJ i * ‖j i - j' i‖
  residual_bound : ∀ (j r r' : ∀ i, K i) (i : I), (j, r) ∈ region → (j, r') ∈ region →
    (∀ k, k ≠ i → r k = r' k) → toPortState.ctxNorm (G j r - G j r') ≤ LR i * ‖r i - r' i‖

namespace PortPrice
variable {X : Type u} [Fintype X] {C : Type u} [Fintype C] {I : Type u} [Fintype I]
  {K : I → Type v} [∀ i, NormedAddCommGroup (K i)] [∀ i, InnerProductSpace ℝ (K i)]
  {W : Type w} [NormedAddCommGroup W] [InnerProductSpace ℝ W] (T : PortPrice X C I K W)

/-- `b = Σ_e L_e^J ‖J_e‖_μ`: the cost of reading the record. -/
def b : ℝ := ∑ i, T.LJ i * rowNorm T.μ (T.J i)

/-- `B = Σ_e L_e^R ‖R_e‖_μ`: the cost of the residual. -/
def B : ℝ := ∑ i, T.LR i * rowNorm T.μ (T.R i)

/-- `𝒞 = b + B`: the price. -/
def cost : ℝ := T.b + T.B

end PortPrice
section Statements
variable {X : Type u} [Fintype X] {C : Type u} [Fintype C] {I : Type u} [Fintype I]
  {K : I → Type v} [∀ i, NormedAddCommGroup (K i)] [∀ i, InnerProductSpace ℝ (K i)]
  {W : Type w} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

/-! ### Lemma 655. Comparison with a natural donor -/

/-- `E_{xy}`: the norm over the contexts of the difference between the response to the records of the
donor `y` with the residuals of the recipient `x` and the natural response of the donor. -/
def PortState.swapError (T : PortState X C I K W) (x y : X) : ℝ :=
  T.ctxNorm (T.G (T.records y) (T.residuals x) - T.Y y)

open Classical in
/-- A compatible pair: the state with the records of `y` and the residuals of `x` is admissible, and
so are the intermediate states of the replacement of the residuals one at a time. -/
def PortState.Compatible (T : PortState X C I K W) (x y : X) : Prop :=
  ∀ s : Finset I, (T.records y, fun i => if i ∈ s then T.R i y else T.R i x) ∈ T.region

end Statements

/-! ### Proposition 654. Following the record and repeated recognition -/

section Reading
variable {X : Type u} [Fintype X] {C : Type u} [Fintype C] {I : Type u} [Fintype I]
  {K : I → Type v} [∀ i, NormedAddCommGroup (K i)] [∀ i, InnerProductSpace ℝ (K i)]
  {W : Type w} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

/-- The prefixes, the contexts and the values of the lower unit in the form of Definition 602. -/
abbrev PortState.contrasts (T : PortState X C I K W) [Fintype T.Label] (hS : Function.Surjective T.S)
    (hn : 2 ≤ Fintype.card T.Label) : Contrasts X C T.Label where
  μ := T.μ
  μ_pos := T.μ_pos
  μ_sum := T.μ_sum
  ν := T.ν
  ν_pos := T.ν_pos
  ν_sum := T.ν_sum
  S := T.S
  onto := hS
  two := hn

/-- `j(t)`: the records of all ports for the value `t`; the empty record is zero. -/
def PortState.recordOf (T : PortState X C I K W) [Fintype T.Label] (hS : Function.Surjective T.S)
    (hn : 2 ≤ Fintype.card T.Label) (t : Option T.Label) (i : I) : K i :=
  (T.contrasts hS hn).record (T.Z i) t

/-- `W_O(t, x, c)`: the response of the group `O`, computed by the continuation `cont`, when the record of the
value `t` stands at all ports with the residuals of the recipient `x`. -/
def PortState.response (T : PortState X C I K W) [Fintype T.Label] (hS : Function.Surjective T.S)
    (hn : 2 ≤ Fintype.card T.Label) {E : Type*} (cont : (∀ i, K i) → (∀ i, K i) → C → E)
    (t : Option T.Label) (x : X) (c : C) : E := cont (T.recordOf hS hn t) (T.residuals x) c

end Reading

/-! ### Definition 656. Cost minimum -/

/-- A class of admissible configurations, the exactly preserved functions, a price rule and the
remaining resources. -/
structure CostProblem where
  Config : Type z
  Functions : Type z
  Resource : Type z
  [resourceOrder : Preorder Resource]
  admissible : Config → Prop
  preserved : Config → Functions
  resources : Config → Resource
  cost : Config → ℝ

attribute [instance] CostProblem.resourceOrder

namespace CostProblem
variable (P : CostProblem.{z})

/-- `φ` is an admissible configuration that preserves the functions of `θ` and does not increase
the remaining resources. -/
def Competitor (θ φ : P.Config) : Prop :=
  P.admissible φ ∧ P.preserved φ = P.preserved θ ∧ P.resources φ ≤ P.resources θ

/-- Definition 656. The configuration `θ` attains the cost minimum: within the class, while
preserving the functions and without increasing the remaining resources, its price cannot be
strictly reduced. Equality of prices is allowed. -/
def AttainsMinimum (θ : P.Config) : Prop :=
  P.admissible θ ∧ ∀ φ, P.Competitor θ φ → ¬ P.cost φ < P.cost θ

end CostProblem
section Exchange
variable {X : Type u} [Fintype X] {C : Type u} [Fintype C] {I : Type u} [Fintype I]
  {K : I → Type v} [∀ i, NormedAddCommGroup (K i)] [∀ i, InnerProductSpace ℝ (K i)]

/-! ### Theorem 661. Sufficient reserve for positive participation -/

/-- The matrix assembled from the rows of the blocks `√ν(c) A_c`. -/
def assembled {O : Type w} [Fintype O] {r : ℕ} (ν : C → ℝ) (A : C → Matrix O (Fin r) ℝ) :
    Matrix (C × O) (Fin r) ℝ := fun p j => Real.sqrt (ν p.1) * A p.1 p.2 j

/-- `K = (Aᵀ A + τ² I)^{1/2}`: the matrix of the new record. -/
def recordMatrix {P : Type*} [Fintype P] {r : ℕ} (A : Matrix P (Fin r) ℝ) (τ : ℝ) :
    Matrix (Fin r) (Fin r) ℝ := P05.resourceGramRoot A τ

/-- `D = A K⁻¹`: the reader of the new record. -/
def recordReader {P : Type*} [Fintype P] {r : ℕ} (A : Matrix P (Fin r) ℝ) (τ : ℝ) :
    Matrix P (Fin r) ℝ := A * (recordMatrix A τ)⁻¹

end Exchange
end
end LTIntRelease.LTInt.Ch6
