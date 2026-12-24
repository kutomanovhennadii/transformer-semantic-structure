/- Definitions of Section 2.11 of the paper: "Identification and the Predictive Factor".
Definition 182. The statements are in `Section11.lean`.

The kernels of Theorem 181 are the `FragmentKernel`s of Definition 172 (`Section10/Definitions.lean`) and
their operators are `P01R.fragOp`. The norms, the smallest singular value and the Moore--Penrose
pseudoinverse needed for Proposition 186 are written for the plain function spaces `𝒮 → ℝ` and
`𝒞 → Fin m → ℝ` (the weighted space `L²(ν; ℝ^m)`). -/
import LTIntRelease.Chapter02.Section10.Definitions
import LTIntRelease.Chapter02.Section09.Definitions

namespace LTIntRelease.LTInt.Ch2
open Finset P01R
noncomputable section
universe u v w

/-! ### Definition 182. Predictive factor -/

namespace FiniteLanguage
variable {Sym : Type u} [Fintype Sym] [DecidableEq Sym] {eos : Sym} {N : ℕ} {Cfg : Type w}
  {PT : Type w} {Fill : PT → Type w} (L : FiniteLanguage.{u, v, w} Sym eos N Cfg PT Fill)

/-- Definition 182 (the data). A finite set `X` of prefixes with positive masses and a finite family `𝒞` of
text contexts admissible for `X`. -/
structure PredictiveSetting where
  /-- the finite set `X` of prefixes. -/
  X : Finset (List Sym)
  /-- the finite family `𝒞` of text contexts. -/
  𝒞 : Finset (List Sym)
  /-- every prefix of `X` has a positive mass. -/
  pos : ∀ x ∈ X, 0 < L.P x
  /-- the family `𝒞` is admissible for `X`. -/
  adm : L.IsAdmissibleFamily (X : Set (List Sym)) (𝒞 : Set (List Sym))

namespace PredictiveSetting
variable {L} (T : PredictiveSetting L)

/-- Definition 182. The predictive factor `𝖲(x) = (p^c_x)_{c ∈ 𝒞}` of a prefix `x ∈ X`: the tuple of its
contextual continuation laws (Definition 161). -/
def S (x : T.X) : T.𝒞 → (List Sym → ℝ) := fun c => L.ctxLaw x.1 c.1

end PredictiveSetting
end FiniteLanguage

/-! ### Notation of Proposition 186 -/

section Identifiability
variable {𝒮 : Type u} [Fintype 𝒮] {ι : Type v} [Fintype ι] {m : ℕ}

/-- The Euclidean norm `‖v‖₂` on `ℝ^𝒮`. -/
def eucl (v : 𝒮 → ℝ) : ℝ := Real.sqrt (∑ s, v s ^ 2)

/-- The Euclidean inner product on `ℝ^𝒮`. -/
def einner (v w : 𝒮 → ℝ) : ℝ := ∑ s, v s * w s

/-- The norm of `L²(ν; ℝ^m)`: `‖(z_c)_c‖² = ∑_c ν(c) ‖z_c‖₂²`. -/
def wnorm (ν : ι → ℝ) (z : ι → Fin m → ℝ) : ℝ := Real.sqrt (∑ c, ν c * ∑ i, z c i ^ 2)

/-- The inner product of `L²(ν; ℝ^m)`. -/
def winner (ν : ι → ℝ) (z w : ι → Fin m → ℝ) : ℝ := ∑ c, ν c * ∑ i, z c i * w c i

/-- The map `𝖪 : v ↦ (K_c v)_{c∈𝒞}` into `L²(ν; ℝ^m)`. -/
def kmap (K : ι → Matrix (Fin m) 𝒮 ℝ) (v : 𝒮 → ℝ) : ι → Fin m → ℝ := fun c => (K c).mulVec v

/-- The smallest singular value `σ_min(𝖪|_V)`: the infimum of `‖𝖪 v‖` over the unit vectors `v ∈ V`. -/
def smin (ν : ι → ℝ) (K : ι → Matrix (Fin m) 𝒮 ℝ) (V : Submodule ℝ (𝒮 → ℝ)) : ℝ :=
  sInf {t | ∃ v ∈ V, eucl v = 1 ∧ t = wnorm ν (kmap K v)}

/-- `P` is the Moore--Penrose pseudoinverse of the restriction `A = 𝖪|_V : V → L²(ν; ℝ^m)`: a linear map
`P : L²(ν; ℝ^m) → V` with the four Penrose conditions `A P A = A`, `P A P = P`, `(A P)* = A P`,
`(P A)* = P A` (the adjoints with respect to the inner products of `L²(ν; ℝ^m)` and of `V ⊆ ℝ^𝒮`). -/
def IsMoorePenrose (ν : ι → ℝ) (K : ι → Matrix (Fin m) 𝒮 ℝ) (V : Submodule ℝ (𝒮 → ℝ))
    (P : (ι → Fin m → ℝ) →ₗ[ℝ] (𝒮 → ℝ)) : Prop :=
  (∀ z, P z ∈ V) ∧
  (∀ v ∈ V, kmap K (P (kmap K v)) = kmap K v) ∧
  (∀ z, P (kmap K (P z)) = P z) ∧
  (∀ z w, winner ν (kmap K (P z)) w = winner ν z (kmap K (P w))) ∧
  (∀ v ∈ V, ∀ v' ∈ V, einner (P (kmap K v)) v' = einner v (P (kmap K v')))

end Identifiability

end

end LTIntRelease.LTInt.Ch2
