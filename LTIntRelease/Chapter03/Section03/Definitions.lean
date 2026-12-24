/- Definitions of Section 3.3 "Marked reading interfaces" of the paper (Chapter 3).
Numbered definition: 253. The statements are in `Section03.lean`.
The file also contains the class of the recodings of Theorem 256 (invertible maps that preserve a
flag, acting on the table of states and on the reader) and the table of states of a representation as
a linear map (`Representation.table`), which is the map `V` of Theorem 256. -/
import Mathlib
import LTIntRelease.Chapter03.Section01.Definitions

namespace LTIntRelease.LTInt.Ch3
noncomputable section
universe u v w

/-! ### Definition 253. Marking of the reading -/

section Reading
variable {Ω : Type u} {n : ℕ} {E : Fin n → Type v}

/-- Definition 253. An actual reading operator `r : S_i → Y` of the prefix of length `i` of a
representation `X`, briefly a reader: it is defined on the reached arguments `S_i = X.reached i`, and
`Y` is the space of its result with fixed coordinates. If the operator uses several live interfaces
(Definitions 1 and 3), `S_i` includes their joint state: in the representation of the computation
`Boundary.representation` the space of a position `E_{ℓ,j}` is the product of the spaces of all
the live vertices. -/
structure Representation.Reader (X : Representation Ω E) (i : ℕ) (Y : Type w) where
  /-- the reader `r : S_i → Y`. -/
  read : X.reached i → Y

namespace Representation.Reader
variable {X X' : Representation Ω E} {i : ℕ} {Y : Type w}

/-- Definition 253. The function of the reader observable on texts: `y = r ∘ X_i`. -/
def observable (r : X.Reader i Y) : Ω → Y :=
  fun ω => r.read ⟨X.prefixMap i ω, ω, rfl⟩

/-- Definition 253. The marking of the reading: the reader `r` is fixed together with the
coordinates of its result in `Y`, so that when representations are aligned by a map
`C : S_i → S'_i`, the reader is carried along with them and the coordinates of the result in `Y` do
not change: `r' ∘ C = r` on `S_i`. The data that the admissible transformations do not change in
this way (here the reader with its result coordinates) are called marked. -/
def IsCarried (r : X.Reader i Y) (r' : X'.Reader i Y) (C : X.reached i → X'.reached i) : Prop :=
  ∀ s : X.reached i, r'.read (C s) = r.read s

end Representation.Reader

end Reading

/-! ### The class of recodings of Theorem 256 -/

section MarkedFlag
variable (U : Type u) (W : Type v) (Y : Type w)
  [AddCommGroup U] [Module ℝ U] [AddCommGroup W] [Module ℝ W] [AddCommGroup Y] [Module ℝ Y]

/-- Theorem 256. The class of the admissible maps of a table of states `V : U → W` and a joint
linear reader `R : W → Y` with a flag `F_0 ⊆ ⋯ ⊆ F_n` on `W`: all invertible maps `C` with
`C F_i = F_i` (`i = 0, …, n`), acting by `(V, R) ↦ (C V, R C⁻¹)`. The spaces `U` and `Y` are fixed. -/
def markedFlagActions (n : ℕ) (F : ℕ → Submodule ℝ W) :
    TransformationClass ((U →ₗ[ℝ] W) × (W →ₗ[ℝ] Y)) where
  Transformation := W ≃ₗ[ℝ] W
  admissible C _ _ := ∀ i ≤ n, (F i).map C.toLinearMap = F i
  aligns C p p' := p'.1 = C.toLinearMap.comp p.1 ∧ p'.2 = p.2.comp C.symm.toLinearMap

end MarkedFlag

/-! ### The table of states as a linear map (Definition 241, used with Theorem 256) -/

section Table
variable {Ω : Type u} {n : ℕ} {E : Fin n → Type v}
  [∀ j, AddCommGroup (E j)] [∀ j, Module ℝ (E j)]

/-- Definition 241. The table of states of a representation as a linear map `V : ℝ^Ω → ∏_j E_j`:
the column of the label `ω` is the state `X_n(ω)` of the whole sequence on the text `ω`. This is the
map `V` of Theorem 256 for a representation of labeled texts. -/
def Representation.table [Fintype Ω] (X : Representation Ω E) :
    (Ω → ℝ) →ₗ[ℝ] ((j : Fin n) → E j) :=
  ∑ ω, (LinearMap.proj ω : (Ω → ℝ) →ₗ[ℝ] ℝ).smulRight (X.fullState ω)

end Table

end

end LTIntRelease.LTInt.Ch3
