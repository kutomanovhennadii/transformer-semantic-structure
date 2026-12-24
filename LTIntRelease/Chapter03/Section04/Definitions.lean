/- Definitions of Section 3.4 "Families of admissible transformations" of the paper (Chapter 3).
Numbered definitions: 257, 262, 265, 272. The statements are in `Section04.lean`.
Besides the numbered definitions the file contains the objects that the statements name in words:
the causal shifts of Theorem 269, the saturation objects of
Proposition 274, and the word bounds with the published theorems of other authors that Theorem 266
cites (they are `Prop`-valued definitions, used as explicit hypotheses). -/
import Mathlib
import LTIntRelease.Chapter03.Section01.Definitions
import LTIntRelease.Chapter03.Section02.Definitions
import LTIntRelease.Chapter03.Section03.Definitions

namespace LTIntRelease.LTInt.Ch3
open LTIntRelease.LTInt.Ch1
open LTIntRelease.LTabs
open Matrix
noncomputable section
universe u v w

/-! ### Definition 257. Relative affine structure of adjacent boundaries -/

section Relative
variable {Ω : Type u} {n : ℕ} {E₀ E₁ : Fin n → Type v}
  [∀ j, AddCommGroup (E₀ j)] [∀ j, Module ℝ (E₀ j)]
  [∀ j, AddCommGroup (E₁ j)] [∀ j, Module ℝ (E₁ j)]

namespace Representation

/-- Definition 257. `W_i = U_i + V_i`, the sum of the affine readings `U_i = M_{ℓ-1,i}` of the
previous boundary (the representation `X₀`) and `V_i = M_{ℓ,i}` of the next boundary (the
representation `X₁`) in the common space `H = ℝ^Ω`. -/
def relativeSum (X₀ : Representation Ω E₀) (X₁ : Representation Ω E₁) (i : ℕ) :
    Submodule ℝ (Ω → ℝ) :=
  X₀.affineReadings i ⊔ X₁.affineReadings i

/-- Definition 257. `Q_i = W_i / U_i`, the relative space: the classes of the affine readings of the
next boundary up to the readings accessible on the previous one. -/
abbrev RelativeSpace (X₀ : Representation Ω E₀) (X₁ : Representation Ω E₁) (i : ℕ) : Type _ :=
  ↥(X₀.relativeSum X₁ i) ⧸ (X₀.affineReadings i).comap (X₀.relativeSum X₁ i).subtype

/-- Definition 257 (used in Proposition 258). The transition `Q_i → Q_j`, `w + U_i ↦ w + U_j`, that
the inclusions `W_i ⊆ W_j` and `U_i ⊆ U_j` induce. -/
def relativeTransition (X₀ : Representation Ω E₀) (X₁ : Representation Ω E₁) (i j : ℕ)
    (hW : X₀.relativeSum X₁ i ≤ X₀.relativeSum X₁ j)
    (hU : X₀.affineReadings i ≤ X₀.affineReadings j) :
    X₀.RelativeSpace X₁ i →ₗ[ℝ] X₀.RelativeSpace X₁ j :=
  Submodule.mapQ _ _ (Submodule.inclusion hW) (fun _ hw => hU hw)

end Representation

end Relative

section RelativeBoundary
variable {σ : ArchitectureProfile}

/-- Definition 257. The previous boundary `ℓ - 1` of the boundary `ℓ ≥ 1` of the same instance, with
the same division, external data and length. -/
def Boundary.pred (B : Boundary σ) (h : 1 ≤ B.ell) : Boundary σ :=
  { B with ell := B.ell - 1, ell_le := by have := B.ell_le; omega }

/-- Definition 257. The same family of texts, regarded at the previous boundary (the admissibility
of the texts depends on the instance and not on the boundary). -/
def Boundary.TextFamily.pred {B : Boundary σ} (Ω : B.TextFamily) (h : 1 ≤ B.ell) :
    (B.pred h).TextFamily :=
  ⟨Ω.texts, Ω.nonempty, Ω.admissible⟩

/-- Definition 257. `W_i = U_i + V_i` for the adjacent boundaries `ℓ - 1` and `ℓ` (Definition 238)
on a family `Ω` of texts. Both boundaries are complete (`Boundary.isComplete`). -/
def Boundary.relativeSum (B : Boundary σ) (h : 1 ≤ B.ell) (Ω : B.TextFamily) (i : ℕ) :
    Submodule ℝ (Ω.Label → ℝ) :=
  ((B.pred h).representation (Ω.pred h)).relativeSum (B.representation Ω) i

/-- Definition 257. `Q_i = W_i / U_i` for the adjacent boundaries `ℓ - 1` and `ℓ`. -/
abbrev Boundary.RelativeSpace (B : Boundary σ) (h : 1 ≤ B.ell) (Ω : B.TextFamily) (i : ℕ) :
    Type _ :=
  ((B.pred h).representation (Ω.pred h)).RelativeSpace (B.representation Ω) i

end RelativeBoundary

/-- Independent admissible causal affine changes of coordinates on both boundaries (the class of
Proposition 258, item 1): a pair of invertible affine maps with block lower-triangular linear parts
(Theorem 246, item 2), one for each of the two representations, acting independently. -/
def independentAffineRecodings (Ω : Type u) {n : ℕ} (E₀ E₁ : Fin n → Type v)
    [∀ j, AddCommGroup (E₀ j)] [∀ j, Module ℝ (E₀ j)]
    [∀ j, AddCommGroup (E₁ j)] [∀ j, Module ℝ (E₁ j)] :
    TransformationClass (Representation Ω E₀ × Representation Ω E₁) where
  Transformation := (affineRecodings Ω E₀).Transformation × (affineRecodings Ω E₁).Transformation
  admissible t p p' := (affineRecodings Ω E₀).admissible t.1 p.1 p'.1 ∧
    (affineRecodings Ω E₁).admissible t.2 p.2 p'.2
  aligns t p p' := (affineRecodings Ω E₀).aligns t.1 p.1 p'.1 ∧
    (affineRecodings Ω E₁).aligns t.2 p.2 p'.2

/-- The set of the orthogonal `d × d` matrices, the orthogonal group `O(d)`. -/
def orthogonalMatrices (d : ℕ) : Set (Matrix (Fin d) (Fin d) ℝ) := {Q | Qᵀ * Q = 1}

/-! ### Definition 262. Scalar causal mixing -/

section ScalarMixing
variable {ρ : Type u} {n : ℕ}

/-- Definition 262. The group `B_n` of the invertible upper triangular matrices of order `n`: the
new column of the position `i` is composed of the columns of the positions `j ≤ i`. -/
def upperTriangularInvertible (n : ℕ) : Set (Matrix (Fin n) (Fin n) ℝ) :=
  {T | T.BlockTriangular id ∧ IsUnit T.det}

/-- Definition 262. The vector-valued flag `ℒ_i(M) = span(M_{:1}, …, M_{:i})` of the table `M`: the
span of the columns of the first `i` positions, as a subspace of `ℝ^ρ` (in the paper `ρ` has `m d`
elements: the states on all `m` texts). -/
def vectorFlag (M : Matrix ρ (Fin n) ℝ) (i : ℕ) : Submodule ℝ (ρ → ℝ) :=
  Submodule.span ℝ (Set.range fun j : {j : Fin n // j.val < i} => fun r => M r j.1)

variable (ρ n)

/-- Definition 262. Scalar causal mixing: the action `M ↦ M T` of the invertible upper triangular
matrices `T` on the tables `M ∈ ℝ^{ρ × n}`, in the column convention. -/
def scalarMixing : TransformationClass (Matrix ρ (Fin n) ℝ) where
  Transformation := Matrix (Fin n) (Fin n) ℝ
  admissible T _ _ := T ∈ upperTriangularInvertible n
  aligns T M M' := M' = M * T

end ScalarMixing

/-! ### Definition 265. Joint channel-positional action -/

section Joint
variable (m d n : ℕ)

/-- Definition 265. The joint channel-positional action `M' = (I_m ⊗ C) M T` on the tables
`M ∈ ℝ^{md × n}` of Definition 262; the rows of `M` are indexed by the pairs (text, channel). All
pairs `C ∈ G ∩ GL(d)`, `T ∈ B_n` are permitted. -/
def jointAction (G : Set (Matrix (Fin d) (Fin d) ℝ)) :
    TransformationClass (Matrix (Fin m × Fin d) (Fin n) ℝ) where
  Transformation := Matrix (Fin d) (Fin d) ℝ × Matrix (Fin n) (Fin n) ℝ
  admissible t _ _ := t.1 ∈ G ∧ IsUnit t.1.det ∧ t.2 ∈ upperTriangularInvertible n
  aligns t M M' := M' = Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin m) (Fin m) ℝ) t.1 * M * t.2

/-- Definition 265, in the presence of supports. A table is a pair `(M, E)`; `E ∈ ℝ^{d × s}` has the
reference vectors `e_a` as its columns, and the channel map acts on them: `E' = C E`. -/
def jointActionWithSupports (s : ℕ) (G : Set (Matrix (Fin d) (Fin d) ℝ)) :
    TransformationClass (Matrix (Fin m × Fin d) (Fin n) ℝ × Matrix (Fin d) (Fin s) ℝ) where
  Transformation := Matrix (Fin d) (Fin d) ℝ × Matrix (Fin n) (Fin n) ℝ
  admissible t _ _ := t.1 ∈ G ∧ IsUnit t.1.det ∧ t.2 ∈ upperTriangularInvertible n
  aligns t p p' :=
    p'.1 = Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin m) (Fin m) ℝ) t.1 * p.1 * t.2 ∧
      p'.2 = t.1 * p.2

variable {m d n}

/-- The channel map `I_m ⊗ C`, as a matrix indexed by the pairs (text, channel). -/
def channelKron (C : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin m × Fin d) (Fin m × Fin d) ℝ :=
  Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin m) (Fin m) ℝ) C

/-- The orthogonal projector onto a subspace `K` of `ℝ^ι`, as a linear map: it takes its values in
`K`, it is the identity on `K`, and it is symmetric. -/
def IsOrthogonalProjectorOnto {ι : Type u} [Fintype ι] (K : Submodule ℝ (ι → ℝ))
    (P : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)) : Prop :=
  (∀ u, P u ∈ K) ∧ (∀ u ∈ K, P u = u) ∧ ∀ u w, dotProduct (P u) w = dotProduct u (P w)

/-- The same notion for a matrix `P`: the orthogonal projector onto `K`. -/
def IsOrthogonalProjectorMatrix {ι : Type u} [Fintype ι] [DecidableEq ι]
    (K : Submodule ℝ (ι → ℝ)) (P : Matrix ι ι ℝ) : Prop :=
  IsOrthogonalProjectorOnto K (Matrix.toLin' P)

/-- Theorem 266. The block `P^{ab}` of a matrix `P` indexed by (text, channel): the `d × d` block
that corresponds to the texts `a` and `b`. -/
def projectionBlock (P : Matrix (Fin m × Fin d) (Fin m × Fin d) ℝ) (a b : Fin m) :
    Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun c c' => P (a, c) (b, c')

/-- Theorem 266. The ordered family of the blocks `P_i^{ab}` of the projectors `P_i`, `i = 1, …, n`,
`a, b = 1, …, m`. -/
def blockFamily (P : Fin n → Matrix (Fin m × Fin d) (Fin m × Fin d) ℝ) :
    Fin n × Fin m × Fin m → Matrix (Fin d) (Fin d) ℝ :=
  fun x => projectionBlock (P x.1) x.2.1 x.2.2

/-- Theorem 266, in the presence of supports. The family of the blocks `P_i^{ab}` together with the
matrices `e_a e_bᵀ` of the reference vectors (the columns of `E`). -/
def blockFamilyWithSupports {s : ℕ} (P : Fin n → Matrix (Fin m × Fin d) (Fin m × Fin d) ℝ)
    (E : Matrix (Fin d) (Fin s) ℝ) :
    (Fin n × Fin m × Fin m) ⊕ (Fin s × Fin s) → Matrix (Fin d) (Fin d) ℝ
  | Sum.inl x => blockFamily P x
  | Sum.inr y => Matrix.vecMulVec (fun c => E c y.1) (fun c => E c y.2)

end Joint

/-! ### Words, the word bounds and the published theorems of Theorem 266 -/

section Words
variable {κ : Type u} {N : Type} [Fintype N] [DecidableEq N]

/-- The matrix of a letter: a matrix of the family, or its transpose (the second component of the
letter is `true` for the transpose). -/
def letterMatrix (F : κ → Matrix N N ℝ) : κ × Bool → Matrix N N ℝ
  | (a, false) => F a
  | (a, true) => (F a)ᵀ

/-- A word in a family of matrices: the product of the matrices of its letters, in the given order,
with repetitions allowed. The empty word is the identity. -/
def wordProduct {κ' : Type u} (F : κ' → Matrix N N ℝ) (w : List κ') : Matrix N N ℝ :=
  (w.map F).prod

/-- The span of the words of length at most `K` in a family of matrices. -/
def wordSpan {κ' : Type u} (F : κ' → Matrix N N ℝ) (K : ℕ) : Submodule ℝ (Matrix N N ℝ) :=
  Submodule.span ℝ {Z | ∃ w : List κ', w.length ≤ K ∧ Z = wordProduct F w}

/-- Theorem 266. The traces of all words of length at most `K` in the families `F`, `F'` and their
transposes coincide. -/
def WordTracesAgree (F F' : κ → Matrix N N ℝ) (K : ℕ) : Prop :=
  ∀ w : List (κ × Bool), w.length ≤ K →
    (wordProduct (letterMatrix F) w).trace = (wordProduct (letterMatrix F') w).trace

end Words

/-- Theorem 266. The estimate `L(d)` of the length of words: the minimum of the quadratic bound
`2d² - 1` and of the three estimates for the matrices of order `m_d = 2d`. -/
def wordLengthBound (d : ℕ) : ℕ :=
  min (2 * d ^ 2 - 1)
    (min ⌊2 * (2 * d : ℝ) * Real.logb 2 (2 * d) + 4 * (2 * d)⌋₊
      (min ⌊2 * (2 * d : ℝ) * Real.logb 2 (2 * d) + 2 * (2 * d) - 4⌋₊
        ⌊2 * (2 * d : ℝ) * Real.logb 2 (2 * d)
          - 2 * (2 * d) * Real.logb 2 (Real.logb 2 (2 * d)) + 5 * (2 * d)⌋₊))

/-- Theorem 266, a published theorem of other authors that is used as a hypothesis: the criterion of
simultaneous orthogonal similarity of Jing (N. Jing, "Unitary and orthogonal equivalence of sets of
matrices", Linear Algebra Appl. 481 (2015), Corollary 2.3), which develops the criteria of Specht and
Wiegmann. Two finite families `A`, `B` of real matrices of order `N` are simultaneously orthogonally
similar, `Q A_a Qᵀ = B_a` for one `Q ∈ O(N)`, if and only if the traces of all words in the family
and its transposes coincide. (Only the direction from the traces to the matrix `Q` is not trivial.) -/
def OrthogonalSimilarityCriterion : Prop :=
  ∀ (N : ℕ) (κ : Type) [Fintype κ] (A B : κ → Matrix (Fin N) (Fin N) ℝ),
    (∀ w : List (κ × Bool), (wordProduct (letterMatrix A) w).trace =
      (wordProduct (letterMatrix B) w).trace) →
    ∃ Q ∈ orthogonalMatrices N, ∀ a, Q * A a * Qᵀ = B a

/-- Theorem 266, a published theorem of other authors that is used as a hypothesis: the estimate of
Shitov (Y. Shitov, "An improved bound for the lengths of matrix algebras", Algebra Number Theory 13
(2019)): for matrices of order `N` the words of length at most `2 N log₂ N + 4 N` in any finite set of
matrices span the algebra generated by the set. -/
def ShitovWordLength : Prop :=
  ∀ (N : Type) [Fintype N] [DecidableEq N] (κ : Type) [Fintype κ] (F : κ → Matrix N N ℝ),
    wordSpan F ⌊2 * (Fintype.card N : ℝ) * Real.logb 2 (Fintype.card N) +
      4 * (Fintype.card N : ℝ)⌋₊ = Subalgebra.toSubmodule (Algebra.adjoin ℝ (Set.range F))

/-- Theorem 266, a published theorem of other authors that is used as a hypothesis: the estimate of
Sprung (the paper cites Theorem A and Theorem 2.6 of F. Sprung, 2026, without saying which of the two
gives which term; the first of the two terms): the words of length at most `2 N log₂ N + 2 N - 4` in
any finite set of matrices of order `N` span the algebra generated by the set. -/
def SprungWordLengthFirst : Prop :=
  ∀ (N : Type) [Fintype N] [DecidableEq N] (κ : Type) [Fintype κ] (F : κ → Matrix N N ℝ),
    wordSpan F ⌊2 * (Fintype.card N : ℝ) * Real.logb 2 (Fintype.card N) +
      2 * (Fintype.card N : ℝ) - 4⌋₊ = Subalgebra.toSubmodule (Algebra.adjoin ℝ (Set.range F))

/-- Theorem 266, a published theorem of other authors that is used as a hypothesis: the second
estimate of Sprung (see `SprungWordLengthFirst`): the words of length at most
`2 N log₂ N - 2 N log₂ log₂ N + 5 N` in any finite set of matrices of order `N` span the algebra
generated by the set. -/
def SprungWordLengthSecond : Prop :=
  ∀ (N : Type) [Fintype N] [DecidableEq N] (κ : Type) [Fintype κ] (F : κ → Matrix N N ℝ),
    wordSpan F ⌊2 * (Fintype.card N : ℝ) * Real.logb 2 (Fintype.card N) -
      2 * (Fintype.card N : ℝ) * Real.logb 2 (Real.logb 2 (Fintype.card N)) +
      5 * (Fintype.card N : ℝ)⌋₊ = Subalgebra.toSubmodule (Algebra.adjoin ℝ (Set.range F))

/-! ### Graded pieces of a flag (Proposition 264) -/

section Graded
variable {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Proposition 264. The `i`-th graded piece `G_i = F_i ∩ F_{i-1}^⊥` of a flag `(F_i)`: the
orthogonal complement of `F_{i-1}` in `F_i` (for `i ≥ 1`). -/
def gradedPiece (F : ℕ → Submodule ℝ V) (i : ℕ) : Submodule ℝ V :=
  F i ⊓ (F (i - 1))ᗮ

/-- Proposition 264. The orthogonal projector `Π_i` onto the graded piece `G_i`, as a map of `V`. -/
def gradedProjection [FiniteDimensional ℝ V] (F : ℕ → Submodule ℝ V) (i : ℕ) (x : V) : V :=
  ((gradedPiece F i).orthogonalProjection x : V)

end Graded

/-! ### The data of Corollary 270 -/

section ThreePoints
variable {E : Type v} [AddCommGroup E] [Module ℝ E]

/-- Corollary 270. The original representation: the texts of length `3` with the states
`t₁ e, t₂ e, t₃ e`, `t_j ∈ {0, 1, 2}` (the position `j` of Lean is the position `j + 1` of the paper;
the text is the function `ω : Fin 3 → Fin 3` with `ω j = t_{j+1}`), in a fixed direction `e ∈ E`. -/
def threePointRep (e : E) : Representation (Fin 3 → Fin 3) (fun _ : Fin 3 => E) where
  state j ω := ((ω j : ℕ) : ℝ) • e

/-- Corollary 270. The representation after the admissible shift of the late position in the
independent direction `u`: `x'_3 = t₃ e + u (f(t₂) - f(t₁))`, with the first two positions
unchanged. -/
def threePointShifted (f : ℝ → ℝ) (e u : E) :
    Representation (Fin 3 → Fin 3) (fun _ : Fin 3 => E) where
  state j ω :=
    if j = 2 then ((ω 2 : ℕ) : ℝ) • e + (f ((ω 1 : ℕ) : ℝ) - f ((ω 0 : ℕ) : ℝ)) • u
    else ((ω j : ℕ) : ℝ) • e

/-- Corollary 270. The space of the admissible reference shifts that do not depend on `t₃`: the
functions on the texts spanned by `f(t₂) - f(t₁)`. -/
def threePointShiftSpace (f : ℝ → ℝ) : Submodule ℝ ((Fin 3 → Fin 3) → ℝ) :=
  Submodule.span ℝ {fun ω => f ((ω 1 : ℕ) : ℝ) - f ((ω 0 : ℕ) : ℝ)}

end ThreePoints

/-! ### Definition 272. Probe -/

/-- Definition 272. A family of `d` probes: the inputs (labeled texts of `Ω`) on which the values of
readers are compared (Definition 253). -/
abbrev Probes (Ω : Type u) (d : ℕ) : Type u := Fin d → Ω

/-- Definition 272. The values of a one-dimensional reader on `d` probes form a row of length `d`. -/
def Representation.Reader.probeRow {Ω : Type u} {n : ℕ} {E : Fin n → Type v}
    {X : Representation Ω E} {i : ℕ} (r : X.Reader i ℝ) {d : ℕ} (P : Probes Ω d) : Fin d → ℝ :=
  fun a => r.observable (P a)

/-! ### Causal shifts of Theorem 269 -/

section Shifts
variable {n : ℕ} [NeZero n] {E : Type v} [AddCommGroup E] [Module ℝ E]
variable (n E)

/-- Theorem 269. The coefficients `B = (B_{ij})` of the correction, `i > k`, `2 ≤ j ≤ k`
(`k ≤ i.val` and `1 ≤ j.val < k` for the positions numbered from `0`): linear maps
`B_{ij} : ℝ^r → E`. -/
abbrev ShiftCoefficients (k r : ℕ) : Type v :=
  {i : Fin n // k ≤ i.val} → {j : Fin n // 1 ≤ j.val ∧ j.val < k} → (Fin r → ℝ) →ₗ[ℝ] E

variable {n E}

/-- Theorem 269. The correction `p_B` of the state `x = (x_1, …, x_n)` of the sequence:
`p_i(x) = ∑_{j=2}^{k} B_{ij} (v(x_j) - v(x_1))` for `i > k` and `p_i = 0` for `i ≤ k`. -/
def shiftCorrection {k r : ℕ} (v : E → (Fin r → ℝ)) (B : ShiftCoefficients n E k r)
    (x : Fin n → E) (i : Fin n) : E :=
  open scoped Classical in
  if h : k ≤ i.val then ∑ j, B ⟨i, h⟩ j (v (x j.1) - v (x 0)) else 0

/-- Theorem 269. The map `g_B(x) = x + p_B(x)` of the states of the sequence. -/
def shiftMap {k r : ℕ} (v : E → (Fin r → ℝ)) (B : ShiftCoefficients n E k r)
    (x : Fin n → E) : Fin n → E :=
  fun i => x i + shiftCorrection v B x i

variable {Ω : Type u} [Fintype Ω]

/-- Theorem 269. The table `Z_i` of the states of the position `i`, as a linear map `ℝ^Ω → E`
(the column of the text `ω` is `x_i(ω)`). -/
def Representation.stateTable (X : Representation Ω (fun _ : Fin n => E)) (i : Fin n) :
    (Ω → ℝ) →ₗ[ℝ] E :=
  Fintype.linearCombination ℝ (fun ω => X.state i ω)

/-- Theorem 269. The table `H_*` of the reference differences `v(x_j) - v(x_1)`, `2 ≤ j ≤ k`, over
all labels, as a linear map from `ℝ^Ω`. -/
def Representation.referenceTable {k r : ℕ} (v : E → (Fin r → ℝ))
    (X : Representation Ω (fun _ : Fin n => E)) :
    (Ω → ℝ) →ₗ[ℝ] ({j : Fin n // 1 ≤ j.val ∧ j.val < k} → Fin r → ℝ) :=
  LinearMap.pi fun j => Fintype.linearCombination ℝ (fun ω => v (X.state j.1 ω) - v (X.state 0 ω))

end Shifts

/-! ### Reader shifts of Theorem 273 -/

/-- Theorem 273. The relation on the late tables `Z ∈ ℝ^{q × d}` (`q` output directions, `d` probes):
"there exist one aligned one-dimensional reader and one admissible shift". The reader is one of the
permitted rows `ρ` of length `d`; the compensable shift of Theorem 269 with this single reader changes
the table by `u ρ` for a free output direction `u ∈ ℝ^q`. -/
def readerShiftRelation (q d : ℕ) (rows : Set (Fin d → ℝ)) :
    Matrix (Fin q) (Fin d) ℝ → Matrix (Fin q) (Fin d) ℝ → Prop :=
  fun Z Z' => ∃ ρ ∈ rows, ∃ u : Fin q → ℝ, Z' = Z + Matrix.vecMulVec u ρ

/-! ### Saturation objects of Proposition 274 -/

section Saturation
variable {n : ℕ} {H : Type u} [AddCommGroup H] [Module ℝ H]

/-- Proposition 274. The group `B` of all invertible lower triangular matrices of order `n`. -/
def lowerTriangularGroup (n : ℕ) : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℝ) where
  carrier := {B | (B : Matrix (Fin n) (Fin n) ℝ).BlockTriangular OrderDual.toDual}
  mul_mem' := fun {a b} ha hb => by
    have := Matrix.BlockTriangular.mul ha hb
    simpa using this
  one_mem' := by
    show (1 : Matrix (Fin n) (Fin n) ℝ).BlockTriangular OrderDual.toDual
    exact Matrix.blockTriangular_one
  inv_mem' := fun {a} ha => by
    have : Invertible (a : Matrix (Fin n) (Fin n) ℝ) := (Units.isUnit a).invertible
    have h := Matrix.blockTriangular_inv_of_blockTriangular ha
    have h2 : ((a⁻¹ : Matrix.GeneralLinearGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) =
        (a : Matrix (Fin n) (Fin n) ℝ)⁻¹ := by
      rw [Matrix.coe_units_inv]
    show ((a⁻¹ : Matrix.GeneralLinearGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ).BlockTriangular
      OrderDual.toDual
    rw [h2]
    exact h

/-- Proposition 274. The action of an invertible matrix `B` on the tuples `m = (m_1, …, m_n)` by
positions: `(B m)_i = ∑_j B_{ij} m_j`. -/
def tupleAction (B : Matrix.GeneralLinearGroup (Fin n) ℝ) : Equiv.Perm (Fin n → H) where
  toFun m := fun i => ∑ j, (B : Matrix (Fin n) (Fin n) ℝ) i j • m j
  invFun m := fun i => ∑ j, ((B⁻¹ : Matrix.GeneralLinearGroup (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ) i j • m j
  left_inv m := by
    funext i
    have h := congrArg Units.val (inv_mul_cancel B)
    rw [Units.val_mul, Units.val_one] at h
    have key : ∀ k, ∑ j, ((B⁻¹ : Matrix.GeneralLinearGroup (Fin n) ℝ) :
        Matrix (Fin n) (Fin n) ℝ) i j * (B : Matrix (Fin n) (Fin n) ℝ) j k =
        if i = k then 1 else 0 := by
      intro k
      have := congrFun (congrFun h i) k
      rwa [Matrix.mul_apply, Matrix.one_apply] at this
    simp only [Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_smul]
    simp_rw [key]
    simp
  right_inv m := by
    funext i
    have h := congrArg Units.val (mul_inv_cancel B)
    rw [Units.val_mul, Units.val_one] at h
    have key : ∀ k, ∑ j, (B : Matrix (Fin n) (Fin n) ℝ) i j *
        ((B⁻¹ : Matrix.GeneralLinearGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) j k =
        if i = k then 1 else 0 := by
      intro k
      have := congrFun (congrFun h i) k
      rwa [Matrix.mul_apply, Matrix.one_apply] at this
    simp only [Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_smul]
    simp_rw [key]
    simp

/-- Proposition 274. The shift (translation) `τ_a(m) = m + a` of the tuples. -/
def translation (a : Fin n → H) : Equiv.Perm (Fin n → H) := Equiv.addRight a

/-- Proposition 274. The group generated by the permitted group `G` of matrices acting on the
tuples by positions and by the shifts `τ_a`, `a ∈ A`. -/
def generatedShiftGroup (G : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℝ))
    (A : Submodule ℝ (Fin n → H)) : Subgroup (Equiv.Perm (Fin n → H)) :=
  Subgroup.closure ({σ | ∃ B ∈ G, σ = tupleAction B} ∪ {σ | ∃ a ∈ A, σ = translation a})

/-- Proposition 274. The space of translations `A_sat = span{B a : B ∈ G, a ∈ A}`. -/
def saturationSpace (G : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℝ))
    (A : Submodule ℝ (Fin n → H)) : Submodule ℝ (Fin n → H) :=
  Submodule.span ℝ {t | ∃ B ∈ G, ∃ a ∈ A, t = tupleAction B a}

/-- Proposition 274. `D_i = ∑_{j ≤ i} pr_j A`, where `pr_j` is the projection of a tuple onto its
`j`-th component. -/
def pastProjections (A : Submodule ℝ (Fin n → H)) (i : Fin n) : Submodule ℝ H :=
  ⨆ j : {j : Fin n // j ≤ i}, A.map (LinearMap.proj j.1)

end Saturation

end

end LTIntRelease.LTInt.Ch3
