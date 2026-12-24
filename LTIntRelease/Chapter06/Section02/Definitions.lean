/- Chapter 6, Section 6.2 of the paper: "What Part of the Signal Is Available to an Element".
Definitions 570, 572, 574, 577, 580. The statements are in `Section02.lean`.

The output matrix `A` of an element is a vector of `EuclideanSpace ℝ (I × J)`, so that its norm is the
Frobenius norm and the gradient with respect to `A` is a matrix. -/
import LTIntRelease.Chapter06.Section01.Lemmas

namespace LTIntRelease.LTInt.Ch6
open scoped InnerProductSpace
open Finset
noncomputable section

section Matrices
variable {I J : Type*} [Fintype I] [Fintype J]

/-- `A a`: the action of a matrix on a feature. -/
def act (A : EuclideanSpace ℝ (I × J)) (a : EuclideanSpace ℝ J) : EuclideanSpace ℝ I :=
  (WithLp.equiv 2 (I → ℝ)).symm fun i => ∑ j, A (i, j) * a j

/-- `Aᵀ x`: the action of the transposed matrix. -/
def actT (A : EuclideanSpace ℝ (I × J)) (x : EuclideanSpace ℝ I) : EuclideanSpace ℝ J :=
  (WithLp.equiv 2 (J → ℝ)).symm fun j => ∑ i, A (i, j) * x i

/-- `x aᵀ`: the matrix with the entries `x_i a_j`. -/
def outer (x : EuclideanSpace ℝ I) (a : EuclideanSpace ℝ J) : EuclideanSpace ℝ (I × J) :=
  (WithLp.equiv 2 (I × J → ℝ)).symm fun p => x p.1 * a p.2

end Matrices

section
variable {Ξ Word : Type*} [Fintype Ξ] [Fintype Word]

/-- Definition 570. An element on the complete live boundary: the remaining parameters `ϑ : V` determine
the contribution `b` of the other paths, the input `u` of the element, the continuation and the readout;
the element adds `A a(ω; u)` to the state, where the setting `ω` ranges over the open set `Ω`. -/
structure Element (c : Corpus Ξ Word) (V : Type*) (W : Type*) [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] (U : Type*) (I J : Type*) [Fintype I] [Fintype J] (H : Type*)
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] where
  /-- the contribution of the remaining paths. -/
  b : V → Ξ → EuclideanSpace ℝ I
  /-- the input of the element. -/
  u : V → Ξ → U
  /-- the feature. -/
  a : W → U → EuclideanSpace ℝ J
  /-- the open set of the settings. -/
  Ω : Set W
  Ω_open : IsOpen Ω
  a_smooth : ∀ x, ContDiffOn ℝ 1 (fun ω => a ω x) Ω
  /-- the continuation and the readout. -/
  rest : V → Boundary c (EuclideanSpace ℝ I) H

namespace Element
variable {c : Corpus Ξ Word} {V W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  {U I J : Type*} [Fintype I] [Fintype J] {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  (e : Element c V W U I J H)

/-- `y_ζ(ξ) = b_ζ(ξ) + A a(ω; u(ξ))`: the table of states. -/
def table (ϑ : V) (A : EuclideanSpace ℝ (I × J)) (ω : W) (ξ : Ξ) : EuclideanSpace ℝ I :=
  e.b ϑ ξ + act A (e.a ω (e.u ϑ ξ))

/-- The risk as a function of the parameters `(ϑ, A, ω)`. -/
def risk (ϑ : V) (A : EuclideanSpace ℝ (I × J)) (ω : W) : ℝ := (e.rest ϑ).risk (e.table ϑ A ω)

/-- The prediction `q(ξ)` at the parameters `(ϑ, A, ω)`. -/
def prediction (ϑ : V) (A : EuclideanSpace ℝ (I × J)) (ω : W) (ξ : Ξ) : Word → ℝ :=
  (e.rest ϑ).Out ((e.rest ϑ).Φ ξ (e.table ϑ A ω))

/-- The continuation is differentiable at the current table of states. -/
def Regular (ϑ : V) (A : EuclideanSpace ℝ (I × J)) (ω : W) : Prop :=
  ∀ ξ, DifferentiableAt ℝ ((e.rest ϑ).Φ ξ) (e.table ϑ A ω)

section Signal
variable [CompleteSpace H] [DecidableEq Ξ]

/-- The sensitivities `δ_ζ(ξ)` at the parameters `(ϑ, A, ω)`. -/
def δ (ϑ : V) (A : EuclideanSpace ℝ (I × J)) (ω : W) (ξ : Ξ) : EuclideanSpace ℝ I :=
  (e.rest ϑ).sensitivity (e.table ϑ A ω) ξ

/-- The undertraining vectors `g(ξ)` at the parameters `(ϑ, A, ω)`. -/
def g (ϑ : V) (A : EuclideanSpace ℝ (I × J)) (ω : W) (ξ : Ξ) : H :=
  (e.rest ϑ).undertraining (e.table ϑ A ω) ξ

open Classical in
/-- `U_e`: the set of the attained inputs. -/
def inputs (ϑ : V) : Finset U := univ.image (e.u ϑ)

open Classical in
/-- `G_e(u)`: the total sensitivity of the prefixes with the input `u`. -/
def G (ϑ : V) (A : EuclideanSpace ℝ (I × J)) (ω : W) (x : U) : EuclideanSpace ℝ I :=
  ∑ ξ ∈ univ.filter (fun ξ => e.u ϑ ξ = x), e.δ ϑ A ω ξ

/-- The sensitivities of the switched-off element (Definition 572: `A = 0`); they do not depend on the
setting. -/
def δ₀ (ϑ : V) (ξ : Ξ) : EuclideanSpace ℝ I := (e.rest ϑ).sensitivity (e.b ϑ) ξ

/-- Definition 574: `M_e(ω) = ∑_ξ δ_ζ(ξ) a_e(ω; u_e(ξ))ᵀ` for the switched-off element. -/
def M (ϑ : V) (ω : W) : EuclideanSpace ℝ (I × J) :=
  ∑ ξ, outer (e.δ₀ ϑ ξ) (e.a ω (e.u ϑ ξ))

/-- Definition 574: the switched-off element sees undertraining. -/
def Sees (ϑ : V) : Prop := ∃ ω ∈ e.Ω, e.M ϑ ω ≠ 0

/-- The first condition of trainability: the tables of the coordinates of the feature over the attained
inputs span all functions on them. -/
def SpanCondition (ϑ : V) : Prop :=
  Submodule.span ℝ (Set.range fun q : e.Ω × J => fun x : e.inputs ϑ => e.a q.1.1 x.1 q.2) = ⊤

/-- The second condition of trainability: distinct prefixes give distinct inputs. -/
def InputCondition (ϑ : V) : Prop := Function.Injective (e.u ϑ)

/-- The third condition of trainability: the undertraining of a prefix reaches its own state. -/
def ReachCondition (ϑ : V) : Prop :=
  ∀ ξ, (e.rest ϑ).undertraining (e.b ϑ) ξ ≠ 0 →
    ContinuousLinearMap.adjoint ((e.rest ϑ).stateDeriv (e.b ϑ) ξ ξ)
      ((e.rest ϑ).undertraining (e.b ϑ) ξ) ≠ 0

/-- Definition 577: the element is trainable when switched off at the remaining parameters `ϑ`. -/
def Trainable (ϑ : V) : Prop := e.SpanCondition ϑ ∧ e.InputCondition ϑ ∧ e.ReachCondition ϑ

/-- Definition 580: the deficit at the level `Rbar`: every configuration with risk at most `Rbar` has an
undertrained prefix. -/
def Deficit (Rbar : ℝ) : Prop :=
  ∀ ϑ A, ∀ ω ∈ e.Ω, e.risk ϑ A ω ≤ Rbar → ∃ ξ, e.g ϑ A ω ξ ≠ 0

end Signal
end Element
end

end
end LTIntRelease.LTInt.Ch6
