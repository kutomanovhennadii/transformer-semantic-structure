/- Definitions of Section 3.6 "Quotient spaces and nontriviality" of the paper (Chapter 3).
Numbered definition: 292. The statements are in `Section06.lean`.
Besides the numbered definition the file contains the objects that the statements of Proposition 294
and Corollary 295 name in words: the class support of an external observation, the contrast matrix, the
first `i` symbols of a text, and prefix consistency of the input map of a division. -/
import Mathlib
import LTIntRelease.Chapter03.Section01.Definitions
import LTIntRelease.Chapter03.Section02.Definitions
import LTIntRelease.Chapter03.Section03.Definitions
import LTIntRelease.Chapter04.Core.FunctionalCompletion
import LTIntRelease.Chapter04.Revised.Contrast

namespace LTIntRelease.LTInt.Ch3
open LTIntRelease.LTInt.Ch1
open LTIntRelease.LTabs
noncomputable section
universe u v w

/-! ### Definition 292. Quotient spaces -/

section Quotients
variable {Ω : Type u} {n : ℕ} {E : Fin n → Type v}
  [∀ j, AddCommGroup (E j)] [∀ j, Module ℝ (E j)] {Y : Type w}

/-- Definition 292. `B_i = A(Y_i)`: the algebra of the functions on the texts that are constant on the
equality classes of the observation `Y_i`. -/
def observationAlgebra (obs : Ω → Y) : Subalgebra ℝ (Ω → ℝ) := P03.fiberAlgebra obs

namespace Representation
variable (X : Representation Ω E)

/-- Definition 292. The external observation `Y_i : Ω → Y` factors through the complete live
boundary `X_i`: the value of `Y_i` on a text is determined by the state `X_i` on it. -/
def ObservationFactors (i : ℕ) (obs : Ω → Y) : Prop :=
  ∀ ω ω', X.prefixMap i ω = X.prefixMap i ω' → obs ω = obs ω'

/-- Definition 292. `𝒟_i = A_i / B_i`, the full remainder: the image of the algebra of distinctions
`A_i` in the vector quotient `H / B_i`, `H = ℝ^Ω`. -/
def fullRemainder (i : ℕ) (obs : Ω → Y) :
    Submodule ℝ ((Ω → ℝ) ⧸ (observationAlgebra obs).toSubmodule) :=
  (X.distinctionAlgebra i).toSubmodule.map (observationAlgebra obs).toSubmodule.mkQ

/-- Definition 292. `ℰ_i = (M_i + B_i) / B_i`, the affinely accessible remainder: the image of the
sum `M_i + B_i` in the vector quotient `H / B_i`. -/
def affineRemainder (i : ℕ) (obs : Ω → Y) :
    Submodule ℝ ((Ω → ℝ) ⧸ (observationAlgebra obs).toSubmodule) :=
  (X.affineReadings i ⊔ (observationAlgebra obs).toSubmodule).map
    (observationAlgebra obs).toSubmodule.mkQ

end Representation

/-- Proposition 294. The map `o : Ω → Ω` chooses a reference text in each equality class of the
observation `Y_i`: `o(ω)` belongs to the class of `ω`, and two texts of one class have the same
support. -/
def IsClassSupport (obs : Ω → Y) (o : Ω → Ω) : Prop :=
  (∀ ω, obs (o ω) = obs ω) ∧ ∀ ω ω', obs ω = obs ω' → o ω = o ω'

/-- Proposition 294. The contrast matrix of the prefix of length `i` for a basis `b` of the space of
the states of the prefix: its columns, indexed by the texts `ω`, are the coordinates of the differences
`X_i(ω) - X_i(o(ω))`. -/
def Representation.contrastMatrix {ι : Type*} (X : Representation Ω E) (i : ℕ)
    (b : Basis ι ℝ (PrefixState E i)) (o : Ω → Ω) : Matrix ι Ω ℝ :=
  Matrix.of fun r ω => b.repr (X.prefixMap i ω - X.prefixMap i (o ω)) r

end Quotients

/-! ### Objects of Corollary 295 -/

/-- The first `i` symbols of a text of length `n`: the symbols at the positions `j < i`. -/
def textPrefix {τ : Type*} {n : ℕ} (i : ℕ) (a : Fin n → τ) : {j : Fin n // j.val < i} → τ :=
  fun j => a j.1

/-- Definition 8, the input map. The input map `a ↦ X_{0,n}(a)` of a division is prefix consistent:
for `1 ≤ m ≤ n ≤ C_σ` and every admissible text the restriction of the input state to the first `m`
positions is the input state of the first `m` symbols of the text. Definition 8 states prefix
consistency for the steps `F_{ℓ,n}`; the input map is the step `0` of the computation. -/
def Division.InputPrefixConsistent {σ : ArchitectureProfile} (D : Division σ) : Prop :=
  ∀ (m n : ℕ), 0 < m → ∀ (h : m ≤ n), n ≤ σ.maxLength →
    ∀ (a : Fin n → σ.Token) (z : σ.ParamSpace × σ.Ext), σ.Admissible a z →
      A01.restrictPrefix (E := fun _ => D.LiveSpace 0) h (D.inputState a z) =
        D.inputState (fun k : Fin m => a (Fin.castLE h k)) z

/-! ### Objects of Theorem 296 and Corollary 297: the models of the collision -/

section Collision
variable {E : Type v} {P : Type} {n : ℕ}

/-- The text of the states `x (ω j)` at the positions `j`: the texts of Corollary 297 are the
sequences over the three states `a, b, c`, that is, `x = ![a, b, c]`, indexed by `Fin 3`. -/
def collisionText (x : Fin 3 → E) (ω : Fin n → Fin 3) : Fin n → E := fun j => x (ω j)

/-- Corollary 297, model B. The table of the intermediate states of a chain of steps with the
parameter `p` on the texts over the three states `x`: the state `x_j(ω)` is the component at the
position `j` of the state after the first step, run on the text `ω`. For the model B of Theorem 296
(the first step is the identity) it is the text itself. -/
def intermediateStates (step : A01.ParamStep (fun _ : ℕ => Fin n → E) P) (p : P)
    (x : Fin 3 → E) : Representation (Fin n → Fin 3) (fun _ : Fin n => E) where
  state j ω := (A01.runOn step 1 (collisionText x ω, p)).1 j

/-- Corollary 297, model B. The external observation of the prefix of length `i`: the positional
readings `ρ` of the final state of the two steps, at the positions `j < i`. -/
def positionalReadings {Y : Type w} (ρ : E → Y)
    (step : A01.ParamStep (fun _ : ℕ => Fin n → E) P) (p : P) (x : Fin 3 → E) (i : ℕ) :
    (Fin n → Fin 3) → ({j : Fin n // j.val < i} → Y) :=
  fun ω j => ρ ((A01.runOn step 2 (collisionText x ω, p)).1 j.1)

end Collision

end

end LTIntRelease.LTInt.Ch3
