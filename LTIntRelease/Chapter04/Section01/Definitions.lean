/- Chapter 4, Section 4.1 "Algebra of Operational Factors": definitions used by the numbered results
of the section. The statements are in `Section01.lean`.

Convention. A label set `D` is a type; an observation on `D` is any map `f : D → Y`, and its attained
image `f(D)` is `Set.range f`. -/
import LTIntRelease.Chapter04.Core.OperationalFactor
import Mathlib

namespace LTIntRelease.LTInt.Ch4
noncomputable section
universe u v w z

variable {D : Type u}

/-! ### Definition 306. Domain of probes, observation, and response -/

/- Definition 306 only fixes the convention above; no Lean object is needed for it. -/

/-! ### Definition 307. Observation factor -/

/-- Definition 307. The equality relation `E_f` of the values of the observation `f`; its classes
are the fibers of `f`. -/
def eqRel {Y : Type v} (f : D → Y) : Setoid D := Setoid.ker f

/-- Definition 307. The factor algebra `𝒜(f)`: the real functions on `D` that are constant on the
classes of `E_f`. Reuses `P03.fiberAlgebra`. -/
def factorAlgebra {Y : Type v} (f : D → Y) : Subalgebra ℝ (D → ℝ) := P03.fiberAlgebra f

/-- Definition 307. The map `h` is accessible through `f` if `h = j ∘ f` for some map `j` on the
attained image `f(D)`. -/
def AccessibleThrough {Y : Type v} {Z : Type w} (f : D → Y) (h : D → Z) : Prop :=
  ∃ j : Set.range f → Z, ∀ d, j ⟨f d, d, rfl⟩ = h d

/-! ### Definition 309. Operations on equivalence relations -/

/- Definition 309: `E ∧ H` is `E ⊓ H` and `E ∨ H` is `E ⊔ H` in the lattice `Setoid D` of Mathlib;
the order `E ⊆ H` is `E ≤ H`. -/

/-! ### Definition 310. Complete classifier -/

/- Definition 310: a complete classifier is an observation `I`; no property of it is used, so the
statements of this section are made for an arbitrary observation `I`. -/

/-! ### Definition 311. Common factor -/

/-- Definition 311. An observation `H` is a common factor of `I` and `R` if `H = a ∘ I = b ∘ R`. -/
def IsCommonFactor {X : Type v} {Y : Type w} {Z : Type z} (I : D → X) (R : D → Y) (H : D → Z) :
    Prop :=
  AccessibleThrough I H ∧ AccessibleThrough R H

/-- Definition 311. The relation `E_I ∨ E_R`. Reuses `P03.operationalCommonSetoid`. -/
def commonSetoid {X : Type v} {Y : Type w} (I : D → X) (R : D → Y) : Setoid D :=
  P03.operationalCommonSetoid I R

/-- Definition 311. The maximal common factor `K(I,R) = D/(E_I ∨ E_R)`. -/
def CommonFactor {X : Type v} {Y : Type w} (I : D → X) (R : D → Y) : Type u :=
  Quotient (commonSetoid I R)

/-- Definition 311. The natural map `k : D → K(I,R)`. Reuses `P03.operationalCommon`. -/
def commonMap {X : Type v} {Y : Type w} (I : D → X) (R : D → Y) : D → CommonFactor I R :=
  P03.operationalCommon I R

/-- Definition 311. Two observations coincide up to a consistent bijection if `H' = β ∘ H` for a
bijection `β : H(D) → H'(D)`. -/
def CoincideUpToBijection {X : Type v} {Y : Type w} (H : D → X) (H' : D → Y) : Prop :=
  ∃ β : Set.range H ≃ Set.range H', ∀ d, (β ⟨H d, d, rfl⟩ : Y) = H' d

/-! ### Definition 314. Bipartite graph of probes and selection in a class of candidates -/

/-- Definition 314, item 1. The bipartite graph of probes of `I` and `R`: its vertices are the
disjoint union of `I(D)` and `R(D)`, and every label `d` gives an edge between `I d` and `R d`. -/
def probeGraph {X : Type v} {Y : Type w} (I : D → X) (R : D → Y) :
    SimpleGraph (Set.range I ⊕ Set.range R) :=
  SimpleGraph.fromRel fun a b => ∃ d, a = Sum.inl ⟨I d, d, rfl⟩ ∧ b = Sum.inr ⟨R d, d, rfl⟩

/-- Definition 314, item 2. The matrix `B` with rows indexed by `D` and columns `B.col j` is a basis
matrix of the candidate space `V` if its columns form a basis of `V`. -/
def IsBasisMatrix {p : ℕ} (V : Submodule ℝ (D → ℝ)) (B : Matrix D (Fin p) ℝ) : Prop :=
  LinearIndependent ℝ B.col ∧ Submodule.span ℝ (Set.range B.col) = V

/-- Definition 314, item 3. `ρ` chooses in each fiber of `R` a root: `ρ d` lies in the fiber of `d`
and is the same for all labels of that fiber. -/
def IsRootChoice {Y : Type v} (R : D → Y) (ρ : D → D) : Prop :=
  (∀ d, R (ρ d) = R d) ∧ ∀ d d', R d = R d' → ρ d = ρ d'

/-- Definition 314, item 3. The contrast matrix: for each label `d` that is not a root the row
`e_d - e_{ρ d}`. -/
def contrastMatrix [DecidableEq D] (ρ : D → D) : Matrix {d : D // d ≠ ρ d} D ℝ :=
  fun d e => (if e = d.1 then 1 else 0) - (if e = ρ d.1 then 1 else 0)

/-- Definition 314, item 4. The selected class `V^R = V ∩ 𝒜(R)`. -/
def selectedClass {Y : Type v} (V : Submodule ℝ (D → ℝ)) (R : D → Y) : Submodule ℝ (D → ℝ) :=
  V ⊓ Subalgebra.toSubmodule (factorAlgebra R)

/-- Definition 314, item 5. The preimage map `R^* w = w ∘ R` from functions on `R(D)` to functions
on `D`. -/
def pullbackMap {Y : Type v} (R : D → Y) : (Set.range R → ℝ) →ₗ[ℝ] (D → ℝ) :=
  LinearMap.funLeft ℝ ℝ fun d => (⟨R d, d, rfl⟩ : Set.range R)

end
end LTIntRelease.LTInt.Ch4
