/- Definitions of Section 4.4 of the paper "Structural Interaction and the Formation of
Functional Classes": Definitions 367, 371, 375, 378 (the polynomial graph of items 4, 5 and the
contract graph of items 6-8 of Theorem 379), 389 (and the centered components of item 5 of
Theorem 373, used by Theorem 379). The statements are in `Section04.lean`. -/
import LTIntRelease.Chapter04.Core.OperationalTransfer
import LTIntRelease.Chapter04.Core.RelativeCompletion
import LTIntRelease.Chapter04.Section03.Definitions
import Mathlib

namespace LTIntRelease.LTInt.Ch4
noncomputable section
universe u v

/-! ### Definition 367. Formation module -/

section Formation

variable {N : Type*} {H : Type*} [AddCommGroup H] [Module ℝ H]

/-- Definition 367. The hull `V_v` of the coordinates of a table: the linear span of its rows. -/
def coordinateHull {κ : Type*} (X : κ → H) : Submodule ℝ H :=
  Submodule.span ℝ (Set.range X)

/-- Definition 367. The ancestral hull `U_v = D₀ + ∑_{u ≺ v} V_u`. The relation `edge p v`
means that node `p` feeds an input to node `v`; `u ≺ v` is the existence of a directed path of
positive length, that is `Relation.TransGen edge u v`. -/
def ancestralHull (edge : N → N → Prop) (D₀ : Submodule ℝ H) (V : N → Submodule ℝ H)
    (v : N) : Submodule ℝ H :=
  D₀ ⊔ ⨆ (u : N) (_ : Relation.TransGen edge u v), V u

/-- Definition 367. The formation module `B_v = (U_v + V_v)/U_v`, represented, as in the
former code, by the image of `U_v + V_v` in the quotient `H/U_v`. -/
def formationModule (edge : N → N → Prop) (D₀ : Submodule ℝ H) (V : N → Submodule ℝ H)
    (v : N) : Submodule ℝ (H ⧸ ancestralHull edge D₀ V v) :=
  (ancestralHull edge D₀ V v ⊔ V v).map (ancestralHull edge D₀ V v).mkQ

end Formation

/-! ### Definition 371. Filtration by order of interaction -/

section Order

variable {ι : Type*} {X : ι → Type*}

/-- Definition 371. `F_S`: the functions on the attained set `D` that are determined by the
coordinates from `S`. -/
def coordSpace (D : Set (∀ i, X i)) (S : Finset ι) : Submodule ℝ (D → ℝ) where
  carrier := {h | ∀ x y : D, (∀ i ∈ S, (x : ∀ i, X i) i = (y : ∀ i, X i) i) → h x = h y}
  add_mem' := by
    intro f g hf hg x y hxy
    simp only [Pi.add_apply, hf x y hxy, hg x y hxy]
  zero_mem' := by
    intro x y _
    rfl
  smul_mem' := by
    intro c f hf x y hxy
    simp only [Pi.smul_apply, hf x y hxy]

/-- Definition 371. `F_{≤k} = ∑_{|S| ≤ k} F_S`, with `F_{≤-1} = 0` (the index `k` is an integer,
so that for `k < 0` the sum is empty). -/
def orderSpace (D : Set (∀ i, X i)) (k : ℤ) : Submodule ℝ (D → ℝ) :=
  ⨆ (S : Finset ι) (_ : (S.card : ℤ) ≤ k), coordSpace D S

/-- Definition 371. `B_{≤k} = (W ∩ (U + F_{≤k}))/U`, represented by an image in `H/U`. -/
def relativeOrder (D : Set (∀ i, X i)) (U W : Submodule ℝ (D → ℝ)) (k : ℤ) :
    Submodule ℝ ((D → ℝ) ⧸ U) :=
  (W ⊓ (U ⊔ orderSpace D k)).map U.mkQ

/-- Definition 371. The graded component `Gr_k B = B_{≤k}/B_{≤k-1}`. -/
abbrev gradedOrder (D : Set (∀ i, X i)) (U W : Submodule ℝ (D → ℝ)) (k : ℤ) : Type _ :=
  ↥(relativeOrder D U W k) ⧸
    (relativeOrder D U W (k - 1)).comap (relativeOrder D U W k).subtype

variable [DecidableEq ι] [∀ i, Fintype (X i)]

/-- The weighted mean `f ↦ ∑_a w_i(a) f(x[x_i := a])` in the coordinate `i` on the complete
product (a function on `Set.univ`). -/
def weightedMean (w : ∀ i, X i → ℝ) (i : ι) :
    (↥(Set.univ : Set (∀ i, X i)) → ℝ) →ₗ[ℝ] (↥(Set.univ : Set (∀ i, X i)) → ℝ) :=
  ∑ a : X i, w i a • LinearMap.funLeft ℝ ℝ
    (fun x : ↥(Set.univ : Set (∀ i, X i)) =>
      (⟨Function.update (x : ∀ i, X i) i a, Set.mem_univ _⟩ : ↥(Set.univ : Set (∀ i, X i))))

/-- Item 5 of Theorem 373: `H_S`, the functions on the complete product that depend only on
`S` and have zero `w`-mean in each coordinate of `S` for fixed remaining coordinates; `w` is the
family of the weights of a positive product measure. -/
def centeredComponent (w : ∀ i, X i → ℝ) (S : Finset ι) :
    Submodule ℝ (↥(Set.univ : Set (∀ i, X i)) → ℝ) :=
  coordSpace (Set.univ : Set (∀ i, X i)) S ⊓ ⨅ i ∈ S, LinearMap.ker (weightedMean w i)

end Order

/-- The character `χ_I(x) = ∏_{i ∈ I} x_i` of the binary sign product `{-1, 1}^ι`, used in
item 3 of Theorem 379. -/
def signChar {ι : Type*} (I : Finset ι) : (ι → ℤˣ) → ℝ :=
  fun x => ∏ i ∈ I, (((x i : ℤˣ) : ℤ) : ℝ)

/-! ### Definition 375. Pure and mixed coordinate supports -/

section Support

variable {H : Type*} [AddCommGroup H] [Module ℝ H] {κ : Type*}

/-- Definition 375. `K_S = q(H_S)`, where `q` is the quotient map by the denominator `U`. -/
def supportImage (U : Submodule ℝ H) (Hs : κ → Submodule ℝ H) (S : κ) :
    Submodule ℝ (H ⧸ U) :=
  (Hs S).map U.mkQ

/-- Definition 375. The pure coordinate support `S` in `B`: the subspace `B ∩ K_S`. -/
def pureSupport (U : Submodule ℝ H) (Hs : κ → Submodule ℝ H) (B : Submodule ℝ (H ⧸ U))
    (S : κ) : Submodule ℝ (H ⧸ U) :=
  B ⊓ supportImage U Hs S

/-- Definition 375. The class `f` is independently accessible in the linear class of the
classes `g_a`: it belongs to their linear span. -/
def IndepAccessible {U : Submodule ℝ H} {α : Type*} (g : α → H ⧸ U) (f : H ⧸ U) : Prop :=
  f ∈ Submodule.span ℝ (Set.range g)

/-- The original projectors of the direct decomposition `H = ⊕_S H_S`: the projector of `H`
onto `H_S` along the other components. -/
def decompProj [DecidableEq κ] (Hs : κ → Submodule ℝ H) (h : DirectSum.IsInternal Hs) (S : κ) :
    H →ₗ[ℝ] H :=
  (Hs S).subtype ∘ₗ DirectSum.component ℝ κ (fun i => Hs i) S ∘ₗ
    (LinearEquiv.ofBijective (DirectSum.coeLinearMap Hs) h).symm.toLinearMap

end Support

/-! ### Definition 378. Degree of composition -/

/-- Definition 378. A finite computation graph on the nodes `0, …, n-1`, numbered so that every
node is fed only by nodes with smaller numbers (`pred_lt`; every finite acyclic graph admits such
a numbering). The output of the node `v` has the coordinates `κ v`; it is a primary input
(`isInput`, no predecessors) or it is computed from the coordinates of the outputs of its
predecessors by the actual operator `F v`, which the polynomial approximant `P v` (one
polynomial of degree at most `d v` for every output coordinate) approximates. A constant is a
node with no predecessors that is not a primary input. -/
structure PolyGraph (n : ℕ) where
  /-- the coordinates of the output of a node -/
  κ : Fin n → Type
  /-- the coordinates of the output of a node are finite in number -/
  [fintype : ∀ v, Fintype (κ v)]
  /-- the nodes that feed an input to a node -/
  pred : Fin n → Finset (Fin n)
  pred_lt : ∀ v, ∀ p ∈ pred v, p < v
  /-- the primary inputs -/
  isInput : Fin n → Bool
  input_pred : ∀ v, isInput v = true → pred v = ∅
  /-- the actual operator of a node -/
  F : ∀ v, ((∀ p : pred v, κ p.1 → ℝ) → κ v → ℝ)
  /-- the bound `d_v` of the degree of the approximant -/
  d : Fin n → ℕ
  /-- the polynomial approximant, in the coordinates of the outputs of the predecessors -/
  P : ∀ v, κ v → MvPolynomial (Σ p : pred v, κ p.1) ℝ
  P_deg : ∀ v c, (P v c).totalDegree ≤ d v

attribute [instance] PolyGraph.fintype

namespace PolyGraph

variable {n : ℕ} (G : PolyGraph n)

/-- Definition 378. The degree of composition `D_v = d_v · max_{p → v} D_p`; the primary inputs
have degree `1`, and a node without predecessors that is not a primary input (a constant) gets
degree `0`, because the maximum over the empty set is `0`. -/
def compositionDegree : Fin n → ℕ
  | v => if G.isInput v = true then 1 else
      G.d v * (G.pred v).attach.sup (fun p => compositionDegree p.1)
termination_by v => v.val
decreasing_by exact G.pred_lt v p.1 p.2

/-- The composition of the approximants as polynomials in the coordinates of the primary
inputs (the variable `⟨v, c⟩` is the coordinate `c` of the node `v`). -/
def compPoly : (v : Fin n) → G.κ v → MvPolynomial (Σ v, G.κ v) ℝ
  | v, c => if G.isInput v = true then MvPolynomial.X ⟨v, c⟩ else
      MvPolynomial.aeval (fun pi : (Σ p : G.pred v, G.κ p.1) => compPoly pi.1.1 pi.2) (G.P v c)
termination_by v => v.val
decreasing_by exact G.pred_lt v pi.1.1 pi.1.2

/-- The approximant `P_v` applied to values of the coordinates of its inputs. -/
def applyP (v : Fin n) (a : ∀ p : G.pred v, G.κ p.1 → ℝ) : G.κ v → ℝ :=
  fun c => MvPolynomial.eval (fun pi : (Σ p : G.pred v, G.κ p.1) => a pi.1 pi.2) (G.P v c)

/-- The actual values at the nodes for the values `x` of the primary inputs. -/
def actual (x : ∀ v, G.κ v → ℝ) : (v : Fin n) → G.κ v → ℝ
  | v => if G.isInput v = true then x v else G.F v (fun p => actual x p.1)
termination_by v => v.val
decreasing_by exact G.pred_lt v p.1 p.2

/-- The values at the nodes computed by the composition of the approximants. -/
def approx (x : ∀ v, G.κ v → ℝ) : (v : Fin n) → G.κ v → ℝ
  | v => if G.isInput v = true then x v else G.applyP v (fun p => approx x p.1)
termination_by v => v.val
decreasing_by exact G.pred_lt v p.1 p.2

end PolyGraph

/-! ### Definition 378 (continued). Declared contracts and order multipliers -/

section Contracts

/-- A finite graph of tables for items 6-8 of Theorem 379: nodes `0, …, n-1`, every node fed only
by nodes with smaller numbers (`pred_lt`), with the space `V v` of the table of the node `v`.
The nodes with `isInput v = true` form the boundary (the primary inputs, or a complete live
boundary); the tables of the other nodes are governed by the declared contracts. -/
structure CGraph (n : ℕ) where
  /-- the space of the values of the table of a node -/
  V : Fin n → Type
  [addCommGroup : ∀ v, AddCommGroup (V v)]
  [module : ∀ v, Module ℝ (V v)]
  /-- the nodes that feed an input to a node -/
  pred : Fin n → Finset (Fin n)
  pred_lt : ∀ v, ∀ p ∈ pred v, p < v
  /-- the boundary nodes -/
  isInput : Fin n → Bool

attribute [instance] CGraph.addCommGroup CGraph.module

namespace CGraph

variable {n : ℕ} (G : CGraph n) (N : ℕ)

/-- Definition 378. The declared equivariant contracts of Theorem 366 at the node `v`, with the
order multiplier `r`: `1` for transport (a fixed affine map of the tuple of the input tables,
which contains a linear map, a sum with constant coefficients, an aggregation whose weights are
constant in `g`, and a concatenation; or a normalization by an invariant scalar), `2` for a
bilinear map of two input tables, and `max (1, max_O r_O)` for an identical pointwise
nonlinearity on channels with a permutation action, where the orbit `O` has `2 ^ r_O` elements. -/
inductive Contract (W : ∀ v, SignGroup N → G.V v) : Fin n → ℕ → Prop
  | affine (v : Fin n) (L : (∀ p : G.pred v, G.V p.1) →ₗ[ℝ] G.V v) (b : G.V v)
      (h : ∀ g, W v g = L (fun p => W p.1 g) + b) : Contract W v 1
  | normalize (v p : Fin n) (hp : p ∈ G.pred v) (ρ : Representation ℝ (SignGroup N) (G.V p))
      (s : G.V p → ℝ) (a : ℝ → ℝ) (L : G.V p →ₗ[ℝ] G.V v) (hs : ∀ g x, s (ρ g x) = s x)
      (hW : ∀ g, W p g = ρ g (W p 1)) (h : ∀ g, W v g = a (s (W p g)) • L (W p g)) :
      Contract W v 1
  | bilinear (v p q : Fin n) (hp : p ∈ G.pred v) (hq : q ∈ G.pred v)
      (B : G.V p →ₗ[ℝ] G.V q →ₗ[ℝ] G.V v) (h : ∀ g, W v g = B (W p g) (W q g)) : Contract W v 2
  | pointwise (v p : Fin n) (hp : p ∈ G.pred v) (Chan : Type) [Fintype Chan]
      [MulAction (SignGroup N) Chan] (eIn : G.V p ≃ₗ[ℝ] (Chan → ℝ))
      (eOut : G.V v ≃ₗ[ℝ] (Chan → ℝ)) (φ : ℝ → ℝ)
      (hW : ∀ g, eIn (W p g) = permRep N Chan g (eIn (W p 1)))
      (horb : ∀ c : Chan, ∃ ro : ℕ, Nat.card (MulAction.orbit (SignGroup N) c) = 2 ^ ro)
      (h : ∀ g, W v g = eOut.symm (fun c => φ (eIn (W p g) c))) :
      Contract W v (max 1 (Finset.univ.sup fun c : Chan =>
        Nat.log 2 (Nat.card (MulAction.orbit (SignGroup N) c))))

/-- Definition 378. The bound of the order along the graph, `M_v = r_v · max_{p → v} M_p`, with
`M_v = tableOrder (W v)` on the boundary. -/
def orderBound (r : Fin n → ℕ) (W : ∀ v, SignGroup N → G.V v) : Fin n → ℕ
  | v => if G.isInput v = true then tableOrder (W v) else
      r v * (G.pred v).attach.sup (fun p => orderBound r W p.1)
termination_by v => v.val
decreasing_by exact G.pred_lt v p.1 p.2

/-- Definition 378. `PathProd r v m`: there is a path from a boundary node to `v` such that the
product of the multipliers of the nodes after the boundary node is `m`. -/
inductive PathProd (r : Fin n → ℕ) : Fin n → ℕ → Prop
  | start (u : Fin n) (hu : G.isInput u = true) : PathProd r u 1
  | step (p v : Fin n) (hp : p ∈ G.pred v) (hv : G.isInput v = false) (m : ℕ) :
      PathProd r p m → PathProd r v (r v * m)

end CGraph

/-- The sum of the components of order less than `c` of a table: the removal of the components
of order at least `c` (item 8 of Theorem 379). -/
def truncTable {N : ℕ} {V : Type*} [AddCommGroup V] [Module ℝ V] (W : SignGroup N → V)
    (c : ℕ) : SignGroup N → V :=
  fun g => ∑ I ∈ Finset.univ.filter (fun I : Finset (Fin N) => I.card < c),
    character I g • coefficient W I

end Contracts

/-! ### Definition 389. Lines, profiles, and dictionary of pairs of lines -/

/-- Definition 389. A family of `s` quadratic forms on `B`, each a linear combination of the
products `α_j(v) β_j(v)`, `j = 1, …, r`, with the profiles `c_j = (c_{lj})_l`. The fields
`lin_indep`, `profile_ne_zero`, `profile_not_prop` are the conditions of item 3 of Theorem 390:
all `2r` covectors are independent, and the profiles are nonzero and pairwise nonproportional. -/
structure QuadDecomp (B : Type u) [AddCommGroup B] [Module ℝ B] (s : ℕ) where
  /-- the number of summands -/
  r : ℕ
  α : Fin r → Module.Dual ℝ B
  β : Fin r → Module.Dual ℝ B
  /-- the profile `c_j` of the `j`-th summand -/
  c : Fin r → (Fin s → ℝ)
  lin_indep : LinearIndependent ℝ (Sum.elim α β)
  profile_ne_zero : ∀ j, c j ≠ 0
  profile_not_prop : ∀ j k, j ≠ k → ∀ κ : ℝ, c j ≠ κ • c k

namespace QuadDecomp

variable {B : Type u} [AddCommGroup B] [Module ℝ B] {s : ℕ} (D : QuadDecomp B s)

/-- Definition 389. The `l`-th quadratic form `q_l(v) = ∑_j c_{lj} α_j(v) β_j(v)`. -/
def form (l : Fin s) (v : B) : ℝ := ∑ j, D.c j l * (D.α j v * D.β j v)

/-- Definition 389. The pair of lines (linear spans) of the covectors `α_j` and `β_j`; the
dictionary of pairs of lines is the set of these unordered pairs, and its correspondence assigns
to the pair `D.pair j` the profile `D.c j`. -/
def pair (j : Fin D.r) : Set (Submodule ℝ (Module.Dual ℝ B)) :=
  {Submodule.span ℝ {D.α j}, Submodule.span ℝ {D.β j}}

end QuadDecomp

end
end LTIntRelease.LTInt.Ch4
