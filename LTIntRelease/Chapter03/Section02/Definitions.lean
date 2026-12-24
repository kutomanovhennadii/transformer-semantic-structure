/- Definitions of Section 3.2 "Functional invariants" of the paper (Chapter 3).
Numbered definitions: 244, 247. The statements are in `Section02.lean`.
Besides the numbered definitions the file contains the classes of recodings that the statements of
Theorem 246 and Lemma 251 name in words (block lower-triangular linear and affine maps, reached
bijections) and the notion of a primitive idempotent used in Lemma 250. -/
import Mathlib
import LTIntRelease.Chapter03.Section01.Definitions

namespace LTIntRelease.LTInt.Ch3
noncomputable section
universe u v w

/-! ### Definition 244. Function spaces and the distinguishability relation -/

section FunctionSpaces
variable {Ω : Type u} {n : ℕ} {E : Fin n → Type v}
  [∀ j, AddCommGroup (E j)] [∀ j, Module ℝ (E j)]

namespace Representation
variable (X : Representation Ω E)

/-- Definition 244. The coordinate function `ω ↦ λ(X_i(ω))` of the prefix of length `i` for a linear
functional `λ` on the state space of the prefix. The span over all linear functionals is the span
over the coordinate functionals of any basis (`linearReadings_eq_span_flat` in
`Section02/Lemmas/Distinction.lean`). -/
def coordinateFunction (i : ℕ) (φ : Module.Dual ℝ (PrefixState E i)) : Ω → ℝ :=
  fun ω => φ (X.prefixMap i ω)

/-- Definition 244. `L_i`: the span of the coordinate functions of `X_i` in `H = ℝ^Ω`, the linear
readings of the prefix. -/
def linearReadings (i : ℕ) : Submodule ℝ (Ω → ℝ) :=
  Submodule.span ℝ (Set.range (X.coordinateFunction i))

/-- Definition 244. `M_i = span({1} ∪ L_i)`: the affine readings of the prefix. -/
def affineReadings (i : ℕ) : Submodule ℝ (Ω → ℝ) :=
  Submodule.span ℝ ({1} ∪ (X.linearReadings i : Set (Ω → ℝ)))

/-- Definition 244. `K_i`: the distinguishability relation, the pairs of texts with equal states of
the prefix of length `i`. -/
def distinguishability (i : ℕ) : Set (Ω × Ω) :=
  {p | X.prefixMap i p.1 = X.prefixMap i p.2}

/-- Definition 244. `A_i`: the functions on texts that take equal values on every pair of `K_i`,
the algebra of distinctions. It is a subalgebra of `H = ℝ^Ω` with pointwise operations. -/
def distinctionAlgebra (i : ℕ) : Subalgebra ℝ (Ω → ℝ) where
  carrier := {f | ∀ p ∈ X.distinguishability i, f p.1 = f p.2}
  mul_mem' := fun {f g} hf hg p hp => by
    show f p.1 * g p.1 = f p.2 * g p.2
    rw [hf p hp, hg p hp]
  one_mem' := fun p _ => rfl
  add_mem' := fun {f g} hf hg p hp => by
    show f p.1 + g p.1 = f p.2 + g p.2
    rw [hf p hp, hg p hp]
  zero_mem' := fun p _ => rfl
  algebraMap_mem' := fun r p _ => rfl

end Representation

end FunctionSpaces

/-! ### Definition 247. Suffix kernels and the causal flag -/

section CausalFlagSection
variable {n : ℕ} (E : Fin n → Type v) [∀ j, AddCommGroup (E j)] [∀ j, Module ℝ (E j)]

/-- Definition 247. The map that keeps the first `i` positions (the restriction of Definition 8) of
the sequences in `X_{ℓ,n} = ∏_j E_j`, as a linear map. -/
def prefixRestriction (i : ℕ) : ((j : Fin n) → E j) →ₗ[ℝ] PrefixState E i :=
  LinearMap.pi fun j => LinearMap.proj j.1

/-- Definition 247. The suffix kernel of order `i`: the kernel of the map that keeps the first `i`
positions, that is, the subspace of sequences whose first `i` blocks are equal to zero. -/
def suffixKernel (i : ℕ) : Submodule ℝ ((j : Fin n) → E j) :=
  LinearMap.ker (prefixRestriction E i)

/-- Definition 247. The causal flag: the suffix kernels taken in decreasing order of the order. Its
member number `k` is the suffix kernel of order `n - k`; it increases from the zero subspace at
`k = 0` to the whole space at `k = n`. -/
def causalFlag (k : ℕ) : Submodule ℝ ((j : Fin n) → E j) :=
  suffixKernel E (n - k)

end CausalFlagSection

/-! ### Classes of recodings named in Theorem 246 and Lemma 251 -/

section Recodings
variable {Ω : Type u} {n : ℕ} {E : Fin n → Type v}
  [∀ j, AddCommGroup (E j)] [∀ j, Module ℝ (E j)]

/-- The block `(j, k)` of a linear map of the sequences `∏_j E_j`: the map from the space of the
position `k` to the space of the position `j`. -/
def blockOf (C : ((j : Fin n) → E j) →ₗ[ℝ] ((j : Fin n) → E j)) (j k : Fin n) :
    E k →ₗ[ℝ] E j :=
  (LinearMap.proj j).comp (C.comp (LinearMap.single ℝ E k))

/-- A linear map of the sequences has a block lower-triangular matrix: the blocks above the
diagonal are zero, so the new state of the position `j` is composed of the states of the positions
`k ≤ j`. Together with its inverse such a map is causal for the full prefix dependence (Definition
6; see `isBlockLowerTriangular_iff_causal` in `Section02/Lemmas/Basic.lean`). -/
def IsBlockLowerTriangular (C : ((j : Fin n) → E j) →ₗ[ℝ] ((j : Fin n) → E j)) : Prop :=
  ∀ j k : Fin n, j < k → blockOf C j k = 0

variable (Ω E)

/-- Theorem 246, item 1. The class of invertible linear transformations of the sequence with a
block lower-triangular matrix. A transformation `C` aligns the representations `X` and `X'` if it
carries the state of every text to the state of the same text: `C X_n(ω) = X'_n(ω)`. One map `C`
acts on all texts. -/
def linearRecodings : TransformationClass (Representation Ω E) where
  Transformation := ((j : Fin n) → E j) ≃ₗ[ℝ] ((j : Fin n) → E j)
  admissible C _ _ := IsBlockLowerTriangular C.toLinearMap
  aligns C X X' := ∀ ω, C (X.fullState ω) = X'.fullState ω

/-- Theorem 246, item 2. The class of invertible affine transformations of the same type: `x ↦ A x + b`
with `A` an invertible linear map with a block lower-triangular matrix and `b` a fixed sequence. -/
def affineRecodings : TransformationClass (Representation Ω E) where
  Transformation := (((j : Fin n) → E j) ≃ₗ[ℝ] ((j : Fin n) → E j)) × ((j : Fin n) → E j)
  admissible t _ _ := IsBlockLowerTriangular t.1.toLinearMap
  aligns t X X' := ∀ ω, t.1 (X.fullState ω) + t.2 = X'.fullState ω

/-- Lemma 251. The class of the families of bijections `C_i : S_i → S'_i` of the reached sets
(`i = 0, …, n`) that are consistent with the prefix restrictions and with the labels of the texts.
A transformation is a family of maps `C_i` of the prefix state spaces; only their values on the
reached sets matter. It is admissible if each `C_i` is a bijection of `S_i` onto `S'_i` that commutes
with the restrictions to the shorter prefixes, and it aligns `X` with `X'` if `C_i(X_i(ω)) = X'_i(ω)`
for all texts. -/
def reachedBijections : TransformationClass (Representation Ω E) where
  Transformation := ∀ i : ℕ, PrefixState E i → PrefixState E i
  admissible t X X' := ∀ i ≤ n, Set.BijOn (t i) (X.reached i) (X'.reached i) ∧
    ∀ (m : ℕ) (h : m ≤ i), ∀ s ∈ X.reached i,
      PrefixState.restrict h (t i s) = t m (PrefixState.restrict h s)
  aligns t X X' := ∀ i ≤ n, ∀ ω, t i (X.prefixMap i ω) = X'.prefixMap i ω

end Recodings

/-! ### Primitive idempotents (Lemma 250) -/

/-- A primitive idempotent of a ring: a nonzero idempotent `e` that is not a sum of two nonzero
orthogonal idempotents. -/
def IsPrimitiveIdempotent {R : Type w} [Semiring R] (e : R) : Prop :=
  IsIdempotentElem e ∧ e ≠ 0 ∧
    ∀ f g : R, IsIdempotentElem f → IsIdempotentElem g → f * g = 0 → g * f = 0 → f + g = e →
      f = 0 ∨ g = 0

end

end LTIntRelease.LTInt.Ch3
