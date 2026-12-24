/- Definitions of Section 1.4 of the paper "Differential Properties and Transfer of Changes".
Numbered definitions: 45 (in `Support`), 49, 53. The file also holds the notation that the statements
of the section use without a number: the product of derivatives `J_{b:a}` (Theorem 47, Proposition 48),
the sum over paths (Proposition 48), the mean derivatives `B_x`, `B_θ` of Theorem 51, and the sharing
map `C_share` of Theorem 59. The statements are in `Section04.lean`. -/
import LTIntRelease.Support.LTabs.A01

namespace LTIntRelease.LTInt.Ch1
open LTIntRelease.LTabs.A01
open Set MeasureTheory
open scoped BigOperators Topology
noncomputable section

/-! ### Definition 45. Partial derivatives -/

/- Definition 45: `A01.jacobianState` (the derivative `J = D_x F`), `A01.jacobianParam`
(`K = D_θ F`) and `A01.derivativeBlock` (the block `J_{ij} = π_i J ι_j`, built from `A01.block`,
`A01.coord` for `π_i` and `A01.injectCoord` for `ι_j`) in `Support/LTabs/A01/Differential.lean`
and `Support/LTabs/A01/Spaces.lean`. -/

/-! ### Product of derivatives and paths (notation of Theorem 47 and Proposition 48) -/

section Products
variable {X : ℕ → Type*} [∀ l, NormedAddCommGroup (X l)] [∀ l, NormedSpace ℝ (X l)]

/-- The composition `J_{b:a} = J_{b-1} ⋯ J_a` of the derivatives from boundary `a` to boundary `b`
(`a ≤ b`), with `J_{a:a} = id`. Here `J l : X l →L X (l+1)` is the derivative of step `l`. -/
def derivProduct (J : (l : ℕ) → X l →L[ℝ] X (l + 1)) (a : ℕ) {b : ℕ} (h : a ≤ b) :
    X a →L[ℝ] X b :=
  Nat.leRec (motive := fun m _ => X a →L[ℝ] X m) (ContinuousLinearMap.id ℝ (X a))
    (fun k _ ih => (J k).comp ih) h

end Products

section Paths
variable {n : ℕ} {E : ℕ → Fin n → Type*}
  [∀ l i, NormedAddCommGroup (E l i)] [∀ l i, NormedSpace ℝ (E l i)]

/-- The term of the sum over paths in Proposition 48. The path starts at position `j` of boundary `a`
and ends at position `i` of boundary `a + k + 1`; `m r` is its position at boundary `a + 1 + r`.
The term is the product `(J_{b-1})_{i_b i_{b-1}} ⋯ (J_a)_{i_{a+1} i_a}` of blocks. -/
def pathTerm (J : (l : ℕ) → State (E l) →L[ℝ] State (E (l + 1))) (a : ℕ) (j : Fin n) :
    (k : ℕ) → (m : Fin k → Fin n) → (i : Fin n) → (E a j →L[ℝ] E (a + k + 1) i)
  | 0, _, i => block (J a) i j
  | k + 1, m, i =>
      (block (J (a + k + 1)) i (m (Fin.last k))).comp
        (pathTerm J a j k (fun r => m r.castSucc) (m (Fin.last k)))

/-- A permitted path of the dependence graph (Definition 9) from the vertex `(a, j)` to the vertex
`(a + k + 1, i)`. The edge `(ℓ, j) → (ℓ + 1, i)` exists when `R ℓ i j` holds, that is, when
`j ∈ 𝒥_ℓ(i)`. The intermediate positions are `m`, as in `pathTerm`. -/
def PermittedVia (R : ℕ → Fin n → Fin n → Prop) (a : ℕ) (j : Fin n) :
    (k : ℕ) → (m : Fin k → Fin n) → (i : Fin n) → Prop
  | 0, _, i => R a i j
  | k + 1, m, i =>
      PermittedVia R a j k (fun r => m r.castSucc) (m (Fin.last k)) ∧
        R (a + k + 1) i (m (Fin.last k))

end Paths

/-! ### Definition 49. Mean Jacobian -/

section MeanJacobian
variable {X Θ Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

/-- Definition 49. The mean Jacobian `B_x(x, y; θ) = ∫₀¹ D_x F(x + t h; θ) dt`, `h = y - x`, as an
element of the space `X →L Y` of linear maps; the integral is taken in this space and not only for
an individual vector `h`. The conditions of the definition (`F` of class `C¹` on an open set that
contains the segment) are conditions of the theorems that use it. -/
def meanJacobian (F : X × Θ → Y) (x y : X) (θ : Θ) : X →L[ℝ] Y :=
  ∫ t in (0 : ℝ)..1, partialState F (x + t • (y - x), θ)

/-- The operators `B_x` and `B_θ` of Theorem 51: the integrals of the partial derivatives along the
joint segment `z(t) = (x + t h, θ + t η)`, `h = y - x`, `η = ϑ - θ`. -/
def jointMeanState (F : X × Θ → Y) (x y : X) (θ ϑ : Θ) : X →L[ℝ] Y :=
  ∫ t in (0 : ℝ)..1, partialState F (x + t • (y - x), θ + t • (ϑ - θ))

/-- See `jointMeanState`. -/
def jointMeanParam (F : X × Θ → Y) (x y : X) (θ ϑ : Θ) : Θ →L[ℝ] Y :=
  ∫ t in (0 : ℝ)..1, partialParam F (x + t • (y - x), θ + t • (ϑ - θ))

/-- The operator norm of `T : X →L Y` for the norms `‖eX ·‖` on `X` and `‖eY ·‖` on `Y`. Any norm that
gives the topology of a space has this form, so the bounds of Theorems 50 and 51 that use `opNormIn`
hold for every choice of the norms on the spaces of states. For `eX = refl`, `eY = refl` this is the
usual norm `‖T‖`. -/
def opNormIn {X' Y' : Type*} [NormedAddCommGroup X'] [NormedSpace ℝ X'] [NormedAddCommGroup Y']
    [NormedSpace ℝ Y'] (eX : X ≃L[ℝ] X') (eY : Y ≃L[ℝ] Y') (T : X →L[ℝ] Y) : ℝ :=
  ‖(eY : Y →L[ℝ] Y').comp (T.comp (eX.symm : X' →L[ℝ] X))‖

end MeanJacobian

/-! ### Definition 53. Mixed finite difference -/

section Mixed
variable {X Θ Y : Type*} [Add X] [Add Θ] [AddCommGroup Y]

/-- Definition 53. The mixed finite difference
`Δ_{x,θ} F = F(x + h; θ + η) - F(x + h; θ) - F(x; θ + η) + F(x; θ)`. -/
def mixedDifference (F : X × Θ → Y) (x h : X) (θ η : Θ) : Y :=
  F (x + h, θ + η) - F (x + h, θ) - F (x, θ + η) + F (x, θ)

end Mixed

/-! ### Sharing map (notation of Theorem 59) -/

section Sharing
variable {H G : Type*} [Fintype H] [Fintype G] {P : G → Type*}
  [∀ p, NormedAddCommGroup (P p)] [∀ p, NormedSpace ℝ (P p)]
  {R : Type*} [NormedAddCommGroup R] [NormedSpace ℝ R]

/-- The linear map `C_share` of Theorem 59. The space `∀ p, P p` holds one parameter for each group
`p`; the space `∀ h, P (g h)` holds a separate copy for each head `h`, of the group `g h` of this
head; the remaining parameters in `R` are included identically. `C_share` repeats the parameter of a
group at all heads that use it. -/
def cShare (g : H → G) : ((∀ p, P p) × R) →L[ℝ] ((∀ h, P (g h)) × R) :=
  (ContinuousLinearMap.pi (φ := fun h => P (g h)) fun h =>
      (ContinuousLinearMap.proj (R := ℝ) (φ := P) (g h)).comp
        (ContinuousLinearMap.fst ℝ (∀ p, P p) R)).prod
    (ContinuousLinearMap.snd ℝ (∀ p, P p) R)

/-- A parameter `ξ` of the group `p`, read as the parameter of the copy at a head `h` with
`g h = p`. -/
def copyAt (g : H → G) {p : G} (ξ : P p) (h : {h : H // g h = p}) : P (g h.val) :=
  cast (congrArg P h.property.symm) ξ

end Sharing

end
end LTIntRelease.LTInt.Ch1
