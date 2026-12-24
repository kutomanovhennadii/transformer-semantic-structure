/- Chapter 4, Section 4.2 "Joint Invariant Systems": definitions used by the numbered results of the
section. The statements are in `Section02.lean`. -/
import LTIntRelease.Chapter04.Section01.Definitions

namespace LTIntRelease.LTInt.Ch4
noncomputable section
universe u v w z

variable {D : Type u}

/-! ### Definitions 318, 320, 321: contract, joint type of states, standard action -/

/- Definitions 318, 320 and 321 declare the conditions and the types of the instance under which the
statements apply. No Lean object is needed for them: the statements below are made for observations
on an arbitrary label set. Definitions 331 (relative space), 334 (forbidden coefficients) and 340
(eight operator contracts) are not used by the results of this file and are not formalized here. -/

/-! ### Definition 322. Signature and joint observation -/

/-- Definition 322. The joint observation `R_J = (R_j)_{j ∈ J}` of a family of observations; for
empty `J` it is the constant observation. -/
def jointObs {ι : Type z} {Y : ι → Type v} (R : ∀ j, D → Y j) (J : Set ι) :
    D → ∀ j : J, Y j :=
  fun d j => R j d

/-! ### Definition 325. Accessibility, sufficiency, and invariance of a carrier -/

/-- Definition 325. A carrier `J` is sufficient for the target signature `P` if `P = p ∘ J` for some
map `p`. -/
def SufficientFor {T : Type v} {Z : Type w} (P : D → T) (J : D → Z) : Prop :=
  AccessibleThrough J P

/-- Definition 325. A carrier `J` that is accessible through `R` and sufficient for `P`; the
abstract carriers of this kind form the interval of sufficient carriers. -/
def IsCarrier {Y : Type v} {T : Type w} {Z : Type z} (R : D → Y) (P : D → T) (J : D → Z) : Prop :=
  AccessibleThrough R J ∧ SufficientFor P J

/-- Definition 325. A carrier is invariant with respect to `I` if, in addition, it is accessible
through `I`. -/
def IsInvariantCarrier {X : Type v} {Y : Type w} {T : Type z} {Q : Type*} (I : D → X) (R : D → Y)
    (P : D → T) (J : D → Q) : Prop :=
  IsCarrier R P J ∧ AccessibleThrough I J

/-- The Bell number `Bell(n)`: the number of partitions, that is of equivalence relations, of a set
of `n` elements (Theorem 326, Item 5). -/
def bell (n : ℕ) : ℕ := Nat.card (Setoid (Fin n))

/-! ### Definition 329. Separable pairs and coalitions -/

/-- Definition 329. The set `Δ_P` of target pairs. -/
def targetPairs {T : Type v} (P : D → T) : Set (D × D) := {p | P p.1 ≠ P p.2}

/-- Definition 329. The set `Δ_j` of pairs distinguished by the observation `R_j`. -/
def separatedPairs {Y : Type v} (R : D → Y) : Set (D × D) := {p | R p.1 ≠ R p.2}

/-- Definition 329. A coalition `J` of indices of the observation catalog is sufficient if the joint
observation `R_J` is sufficient for `P`. -/
def SufficientCoalition {ι : Type z} {Y : ι → Type v} {T : Type w} (R : ∀ j, D → Y j) (P : D → T)
    (J : Set ι) : Prop :=
  SufficientFor P (jointObs R J)

/-- Definition 329. A coalition is inclusion-minimal if it is sufficient and no proper part of it is
sufficient. -/
def MinimalCoalition {ι : Type z} {Y : ι → Type v} {T : Type w} (R : ∀ j, D → Y j) (P : D → T)
    (J : Set ι) : Prop :=
  SufficientCoalition R P J ∧ ∀ J' : Set ι, J' ⊂ J → ¬ SufficientCoalition R P J'

/-! ### Definition 336. Induced action and orbit factor -/

/-- Definition 336. The formula `g · R(d) = R(g d)` holds for the given action of `G` on `R(D)`. -/
def InducesAction (G : Type z) [Group G] [MulAction G D] {Y : Type v} (R : D → Y)
    [MulAction G (Set.range R)] : Prop :=
  ∀ (g : G) (d : D), g • (⟨R d, d, rfl⟩ : Set.range R) = ⟨R (g • d), g • d, rfl⟩

/-- Definition 336. The action of `G` is induced on `R(D)`: the formula `g · R(d) = R(g d)` defines
an action of `G` on `R(D)`. -/
def HasInducedAction (G : Type z) [Group G] [MulAction G D] {Y : Type v} (R : D → Y) : Prop :=
  ∃ _ : MulAction G (Set.range R), InducesAction G R

/-- The saturation `W = span_{g ∈ G} L_g N` of the kernel `N = ker A` (Theorem 337, Item 3). -/
def kernelSaturation {G : Type z} {V : Type u} {U : Type v} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup U] [Module ℝ U] (A : V →ₗ[ℝ] U) (L : G → V →ₗ[ℝ] V) : Submodule ℝ V :=
  Submodule.span ℝ {y | ∃ g n, n ∈ LinearMap.ker A ∧ y = L g n}

end
end LTIntRelease.LTInt.Ch4
