/- Chapter 7, Section 7.2: definitions (replay of a trace, change of coordinates, behavioral realization, matrices of
differences, informational roles). -/
import LTIntRelease.Chapter04.Section02.Definitions
import LTIntRelease.Chapter06.Section04.Definitions

namespace LTIntRelease.LTInt.Ch7
open Finset
noncomputable section
universe u v w

section Replay
variable {n : ℕ} {V V' : Fin n → Type v}

/-- The computation in which the marked ports `M` receive the recorded values `w`, the initial ports the arguments `u`,
and every other port computes its value. For `M = ∅` this is the natural computation. -/
def runWith (G : Ch6.EventGraph n V) (M : Finset (Fin n)) (w u : ∀ k, V k) (k : Fin n) : V k :=
  if k ∈ M then w k
  else if k ∈ G.initial then u k
  else G.op k (fun j => if _h : j < k then runWith G M w u j else u j)
termination_by k.val
decreasing_by exact _h

/-- A bijective change of coordinates `T k` of the value of each port, with the transported operators of the nodes. -/
def changeCoordinates (G : Ch6.EventGraph n V) (T : ∀ k, V k ≃ V' k) : Ch6.EventGraph n V' where
  initial := G.initial
  parents := G.parents
  parents_lt := G.parents_lt
  op k v := T k (G.op k fun j => (T j).symm (v j))
  op_local k _ _ h := congrArg (T k) (G.op_local k _ _ fun j hj => congrArg (T j).symm (h j hj))

end Replay

/-- The behavioral realization of a partial constructor `f` on classes by the actual segment `F`: `z t` is the input
state of the declared tuple `t`, `πin` the class of the arguments recovered from it; the class `πout` of an attained
output is recovered from the responses `respM d` through the observations `obs d` of the language, and it equals the
value of `f` with coincidence of the domains. -/
def Realizes {Tup In Out Arg Cls Ctx Val : Type*} (z : Tup → In) (F : In → Option Out) (πin : In → Arg)
    (f : Arg → Option Cls) (respM : Ctx → Out → Val) (obs : Ctx → Cls → Val) : Prop :=
  ∃ πout : {o // ∃ t, F (z t) = some o} → Cls, (∀ o d, respM d o.1 = obs d (πout o)) ∧
    (∀ t o (h : F (z t) = some o), f (πin (z t)) = some (πout ⟨o, t, h⟩)) ∧
    ∀ t, F (z t) = none → f (πin (z t)) = none

/-- `D_H`: the matrix of coefficients of the projection of the record `Z` as a linear map (Definition 686). -/
def recordMap {X : Type u} [Fintype X] {μ : X → ℝ} {S₀ : Type u} {S : X → S₀} {r : ℕ} (H : Ch6.SemanticSpace μ S r)
    {V : Type v} [AddCommGroup V] [Module ℝ V] (Z : X → V) : (Fin r → ℝ) →ₗ[ℝ] V :=
  ∑ j, (LinearMap.proj j : (Fin r → ℝ) →ₗ[ℝ] ℝ).smulRight (∑ y, (μ y * H.h j y) • Z y)

/-- `C_X`: the matrix of differences over the pairs with equal `X`. -/
def diffMatrix {D : Type u} [DecidableEq D] {Y : Type v} (X : D → Y) : Matrix {q : D × D // X q.1 = X q.2} D ℝ :=
  Matrix.of fun q e => (if e = q.1.1 then 1 else 0) - if e = q.1.2 then 1 else 0

/-- `Δ_i`: the pairs from `Δ_P` separated by the component `i`. -/
def separates {D : Type u} {T : Type v} {Y : Type w} (P : D → T) (I : D → Y) : Set (D × D) :=
  Ch4.targetPairs P ∩ Ch4.separatedPairs I

/-- The four informational roles of Proposition 695, item 4. -/
inductive Role
  | selfSufficient
  | participant
  | redundant
  | empty

/-- The component `i` of the catalog `I` has the given role for the signature `P`. -/
def HasRole {D : Type u} {ι : Type*} {Y : ι → Type v} {T : Type w} (I : ∀ i, D → Y i) (P : D → T) (i : ι) : Role → Prop
  | .selfSufficient => separates P (I i) = Ch4.targetPairs P
  | .participant => ∃ J : Set ι, Ch4.MinimalCoalition I P J ∧ i ∈ J ∧ J.Nontrivial
  | .redundant => (separates P (I i)).Nonempty ∧ ∀ J : Set ι, Ch4.MinimalCoalition I P J → i ∉ J
  | .empty => separates P (I i) = ∅

end
end LTIntRelease.LTInt.Ch7
