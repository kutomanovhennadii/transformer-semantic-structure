/- Definitions of Section 6.4 of the paper: "Where a New Distinction Arises". The statements are in
`Section04.lean`. -/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection
import Mathlib.Logic.Relation
import LTIntRelease.Support.Pseudoinverse

namespace LTIntRelease.LTInt.Ch6
open Finset
noncomputable section
universe u v w

/-! ### The semantic space and the root-mean-square norms -/

/-- The root-mean-square norm of a table of rows with the weights `μ`. -/
def rowNorm {X : Type u} [Fintype X] {V : Type v} [NormedAddCommGroup V] (μ : X → ℝ)
    (Z : X → V) : ℝ := Real.sqrt (∑ x, μ x * ‖Z x‖ ^ 2)

/-- The root-mean-square norm of a table over prefixes and contexts. -/
def tableNorm {X : Type u} [Fintype X] {C : Type u} [Fintype C] {W : Type v}
    [NormedAddCommGroup W] (μ : X → ℝ) (ν : C → ℝ) (Z : X → C → W) : ℝ :=
  Real.sqrt (∑ x, ∑ c, μ x * ν c * ‖Z x c‖ ^ 2)

/-- A space `H` of centered semantic contrasts: the span of the functions `h_1, …, h_r` of the
value `S(x)`, orthonormal and centered with respect to `μ`. -/
structure SemanticSpace {X : Type u} [Fintype X] (μ : X → ℝ) {S₀ : Type u} (S : X → S₀)
    (r : ℕ) where
  h : Fin r → X → ℝ
  semantic : ∀ j x x', S x = S x' → h j x = h j x'
  centered : ∀ j, ∑ x, μ x * h j x = 0
  orthonormal : ∀ i j, ∑ x, μ x * (h i x * h j x) = if i = j then 1 else 0

namespace SemanticSpace
variable {X : Type u} [Fintype X] {μ : X → ℝ} {S₀ : Type u} {S : X → S₀} {r : ℕ}
  (H : SemanticSpace μ S r)

/-- `P_H Z`: the orthogonal projection of a table onto `H`. -/
def proj {V : Type v} [AddCommGroup V] [Module ℝ V] (Z : X → V) (x : X) : V :=
  ∑ j, H.h j x • ∑ y, (μ y * H.h j y) • Z y

/-- `k(x,y) = Σ_j h_j(x) h_j(y)`: the kernel of the projector onto `H`. -/
def kernel (x y : X) : ℝ := ∑ j, H.h j x * H.h j y

/-- `M = max(0, max_{x ≠ y} k(x,y))`; in the absence of pairs `M = 0`. -/
def offDiagonal : ℝ := max 0 (⨆ p : {p : X × X // p.1 ≠ p.2}, H.kernel p.1.1 p.1.2)

/-- `α = √(M/(1+M))`. -/
def α : ℝ := Real.sqrt (H.offDiagonal / (1 + H.offDiagonal))

/-- `Q Z`: the semantic and contextual orthogonal projection of a table, `Q = P_H ⊗ P_C⁰`. -/
def Q {C : Type u} [Fintype C] {W : Type v} [AddCommGroup W] [Module ℝ W] (ν : C → ℝ)
    (Z : X → C → W) (x : X) (c : C) : W :=
  H.proj Z x c - ∑ c', ν c' • H.proj Z x c'

end SemanticSpace

/-- `π_s`: the mass of the value `s`. -/
def valueMass {X : Type u} [Fintype X] (μ : X → ℝ) {S₀ : Type u} (S : X → S₀) (s : S₀) : ℝ :=
  open Classical in ∑ x ∈ univ.filter (fun x => S x = s), μ x

/-- The scalar product of two tables with the weights `μ ⊗ ν`. -/
def tableInner {X : Type u} [Fintype X] {C : Type u} [Fintype C] {W : Type v}
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] (μ : X → ℝ) (ν : C → ℝ) (Z Z' : X → C → W) : ℝ :=
  ∑ x, ∑ c, μ x * ν c * inner (Z x c) (Z' x c)

/-- `H = U`: the space contains every centered function of the value `S(x)`. -/
def SemanticSpace.Full {X : Type u} [Fintype X] {μ : X → ℝ} {S₀ : Type u} {S : X → S₀} {r : ℕ}
    (H : SemanticSpace μ S r) : Prop :=
  ∀ u : X → ℝ, (∀ x x', S x = S x' → u x = u x') → ∑ x, μ x * u x = 0 → H.proj u = u

/-! ### Definition 602. Two differences -/

/-- The data of Definition 602: the masses `μ` of the prefixes, the weights `ν` of the contexts and the
value `S` of the lower unit, which takes at least two values. -/
structure Contrasts (X C S₀ : Type u) [Fintype X] [Fintype C] [Fintype S₀] where
  μ : X → ℝ
  μ_pos : ∀ x, 0 < μ x
  μ_sum : ∑ x, μ x = 1
  ν : C → ℝ
  ν_pos : ∀ c, 0 < ν c
  ν_sum : ∑ c, ν c = 1
  S : X → S₀
  onto : Function.Surjective S
  two : 2 ≤ Fintype.card S₀

/-- The three spaces of differences of Definition 602. -/
inductive Difference
  | U
  | C
  | Q

namespace Contrasts
variable {X C S₀ : Type u} [Fintype X] [Fintype C] [Fintype S₀] (D : Contrasts X C S₀)

/-- `π_s`: the mass of the class `s`. -/
def mass (s : S₀) : ℝ := valueMass D.μ D.S s

section Projections
variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- `E g`. -/
def mean (g : X → E) : E := ∑ x, D.μ x • g x

open Classical in
/-- `E[g | S = s]`. -/
def classMean (g : X → E) (s : S₀) : E :=
  (D.mass s)⁻¹ • ∑ x ∈ univ.filter (fun x => D.S x = s), D.μ x • g x

/-- `P_U g = E[g | S] - E g`: the difference of the means over the values. -/
def PU (g : X → E) (x : X) : E := D.classMean g (D.S x) - D.mean g

/-- `P_C⁰ h = h - E_ν h`: the change under a change of context. -/
def PC (h : C → E) (c : C) : E := h c - ∑ c', D.ν c' • h c'

/-- `Q = P_U ⊗ P_C⁰`: the difference of values that changes with the context. -/
def Q (Z : X → C → E) (x : X) (c : C) : E := D.PU (fun y => D.PC (Z y) c) x

/-- The projection of a table onto the chosen space of differences. -/
def project : Difference → (X → C → E) → X → C → E
  | .U => fun Z x c => D.PU (fun y => Z y c) x
  | .C => fun Z x => D.PC (Z x)
  | .Q => D.Q

end Projections

/-- The root-mean-square norm of a table with respect to `μ ⊗ ν`. -/
def tnorm {E : Type v} [NormedAddCommGroup E] (Z : X → C → E) : ℝ := tableNorm D.μ D.ν Z

/-- `‖h‖_ν`: the root-mean-square norm over the contexts. -/
def cnorm {E : Type v} [NormedAddCommGroup E] (h : C → E) : ℝ := rowNorm D.ν h

/-- The table `F_*(x, c) = f(S(x), c)` of an external target. -/
def target {E : Type v} (f : S₀ → C → E) (x : X) (c : C) : E := f (D.S x) c

end Contrasts

/-! ### Definition 604. Events and ports -/

/-- A finite computation in a topological order. The number of a port is its place in the order; the
values of the initial ports are given, and every other port is the output group of an event, which reads
its `parents`. -/
structure EventGraph (n : ℕ) (V : Fin n → Type v) where
  initial : Finset (Fin n)
  parents : Fin n → Finset (Fin n)
  parents_lt : ∀ k, ∀ j ∈ parents k, j < k
  op : ∀ k, (∀ j, V j) → V k
  op_local : ∀ k v v', (∀ j ∈ parents k, v j = v' j) → op k v = op k v'

namespace EventGraph
variable {n : ℕ} {V : Fin n → Type v} (G : EventGraph n V)

/-- The values of all ports for the values `u` of the initial ports. -/
def eval (u : ∀ k, V k) (k : Fin n) : V k :=
  if k ∈ G.initial then u k else G.op k (fun j => if _h : j < k then eval u j else u j)
termination_by k.val
decreasing_by exact _h

/-- There is a path along message passing from the port `a` to the port `b`; the path may be empty. -/
def Path (a b : Fin n) : Prop :=
  Relation.ReflTransGen (fun j k => k ∉ G.initial ∧ j ∈ G.parents k) a b

/-- The table of a port on natural data. -/
def table {X C : Type*} (u : X → C → ∀ k, V k) (k : Fin n) (x : X) (c : C) : V k := G.eval (u x c) k

/-- On the region of the rows `T` the output of the event `k` is an affine function of its inputs. -/
def AffineEvent [∀ k, AddCommGroup (V k)] [∀ k, Module ℝ (V k)] {T : Type*} (Z : ∀ k, T → V k)
    (k : Fin n) : Prop :=
  ∃ (b : V k) (L : ∀ j, V j →ₗ[ℝ] V k), ∀ t, Z k t = b + ∑ j ∈ G.parents k, L j (Z j t)

end EventGraph

/-! ### Definitions 607 and 608. The record of the value, its substitution and deletion -/

namespace Contrasts
variable {X C S₀ : Type u} [Fintype X] [Fintype C] [Fintype S₀] (D : Contrasts X C S₀)
  {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- `j(t)`: the record of the class `t`; the empty record is zero. -/
def record (Z : X → E) : Option S₀ → E
  | none => 0
  | some s => D.classMean Z s - D.mean Z

/-- `R(x) = Z_A(x) - z₀ - j(S(x))`: the residual of the recipient. -/
def residual (Z : X → E) (x : X) : E := Z x - D.mean Z - D.record Z (some (D.S x))

/-- `Z^t(x) = z₀ + j(t) + R(x)`: the state after the substitution. -/
def substituted (Z : X → E) (t : Option S₀) (x : X) : E :=
  D.mean Z + D.record Z t + D.residual Z x

end Contrasts

/-- Definition 607. The early boundary of the subgraph of the prefix and the continuation of the
computation from it. The initial ports of the graph `G` are the ports of the boundary, whose values
depend on the prefix only, and the ports through which the context arrives. The port `A` is the output
group of the first event with a nonzero `U`-component, and this component is located on `A` only. -/
structure EarlyBoundary {X C S₀ : Type u} [Fintype X] [Fintype C] [Fintype S₀] (D : Contrasts X C S₀)
    {n : ℕ} {V : Fin n → Type v} [∀ k, NormedAddCommGroup (V k)] [∀ k, InnerProductSpace ℝ (V k)]
    (G : EventGraph n V) where
  ports : Finset (Fin n)
  ports_initial : ports ⊆ G.initial
  A : Fin n
  A_mem : A ∈ ports
  /-- `Z_A`: the full state of the boundary. -/
  state : X → PiLp 2 V
  context : C → ∀ k, V k
  formed : D.PU (fun x => state x A) ≠ 0
  only_A : ∀ k ∈ ports, k ≠ A → D.PU (fun x => state x k) = 0

namespace EarlyBoundary
variable {X C S₀ : Type u} [Fintype X] [Fintype C] [Fintype S₀] {D : Contrasts X C S₀}
  {n : ℕ} {V : Fin n → Type v} [∀ k, NormedAddCommGroup (V k)] [∀ k, InnerProductSpace ℝ (V k)]
  {G : EventGraph n V} (B : EarlyBoundary D G)

/-- The values of the initial ports for a state of the boundary and a context. -/
def input (z : PiLp 2 V) (c : C) (k : Fin n) : V k := if k ∈ B.ports then z k else B.context c k

/-- `G_{k,c}`: the composition of the computation from the boundary to the port `k`. -/
def continuation (k : Fin n) (c : C) (z : PiLp 2 V) : V k := G.eval (B.input z c) k

/-- `G_{O,c}`: the same for a group `O` of ports. -/
def groupContinuation (O : Finset (Fin n)) (c : C) (z : PiLp 2 V) : PiLp 2 (fun k : O => V k) :=
  (WithLp.equiv 2 _).symm fun k => B.continuation k c z

end EarlyBoundary

/-! ### Definition 610. Accessibility of a semantic subspace -/

/-- `a_S = tr(P_E P_S)`: the accessibility of the subspace `S` to linear reading from the row space `E`. -/
def accessibility {P : Type*} [Fintype P] [DecidableEq P] (PE PS : Matrix P P ℝ) : ℝ := (PE * PS).trace

/-! ### The row and column spaces of a table and the normal block (Proposition 612) -/

section Spaces
variable {F G : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]

/-- The orthogonal projector onto a subspace, as an operator of the whole space. -/
def projOn (U : Submodule ℝ F) : F →L[ℝ] F := U.subtypeL.comp U.orthogonalProjection

/-- `L = im H`: the column space of a table, regarded as an operator on the functions of the prefix. -/
def colSpace (H : F →L[ℝ] G) : Submodule ℝ G := LinearMap.range (H : F →ₗ[ℝ] G)

/-- `E = row H`: the row space, that is, the orthogonal complement of the kernel. -/
def rowSpace (H : F →L[ℝ] G) : Submodule ℝ F := (LinearMap.ker (H : F →ₗ[ℝ] G))ᗮ

/-- `N = Q_L B Q_E`: the normal block of the change `B` of the table `H`. -/
def normalBlock (H B : F →L[ℝ] G) : F →L[ℝ] G :=
  (ContinuousLinearMap.id ℝ G - projOn (colSpace H)).comp
    (B.comp (ContinuousLinearMap.id ℝ F - projOn (rowSpace H)))

end Spaces

/-- `P_E` for `E = row H`, as a matrix: `H⁺ H`. -/
def rowProjector {I J : Type*} [Fintype I] [Fintype J] (H : Matrix I J ℝ) : Matrix J J ℝ :=
  Support.pinv H * H

/-! ### Products of tables and the steps of descent (Proposition 615) -/

/-- The product `A B` of two tables. -/
def tableMul {I J K : Type*} [Fintype J] (A : EuclideanSpace ℝ (I × J)) (B : EuclideanSpace ℝ (J × K)) :
    EuclideanSpace ℝ (I × K) :=
  (WithLp.equiv 2 (I × K → ℝ)).symm fun p => ∑ j, A (p.1, j) * B (j, p.2)

/-- `A*`: the transposed table. -/
def tableTranspose {I J : Type*} (A : EuclideanSpace ℝ (I × J)) : EuclideanSpace ℝ (J × I) :=
  (WithLp.equiv 2 (J × I → ℝ)).symm fun p => A (p.2, p.1)

/-- A table of class type: its columns, divided by the roots of the weights, depend only on the class. -/
def ClassTable {J N S : Type*} (w : N → ℝ) (S' : N → S) (T : J × N → ℝ) : Prop :=
  ∃ v : J → S → ℝ, ∀ j x, T (j, x) = Real.sqrt (w x) * v j (S' x)

/-- The steps of ordinary gradient descent with the gradient `g` and the constant step `η`. -/
def descent {Θ : Type*} [AddCommGroup Θ] [Module ℝ Θ] (g : Θ → Θ) (η : ℝ) (θ₀ : Θ) : ℕ → Θ
  | 0 => θ₀
  | n + 1 => descent g η θ₀ n - η • g (descent g η θ₀ n)

end
end LTIntRelease.LTInt.Ch6
