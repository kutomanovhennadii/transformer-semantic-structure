/- Chapter 6, Section 6.7 of the paper: "What Can Be Estimated before the Substitution". Definitions 636,
637 and 646. The statements are in `Section07.lean`. -/
import LTIntRelease.Chapter06.Section05.Definitions
import LTIntRelease.Chapter06.Core.SignedKR
import Mathlib.Analysis.Convex.Hull
import Mathlib.LinearAlgebra.PiTensorProduct
import Mathlib.LinearAlgebra.TensorProduct.Basic

namespace LTIntRelease.LTInt.Ch6
open Finset
open scoped TensorProduct
open LTIntRelease.LTInt.P05 (FiniteCoupling)
noncomputable section
universe u v w

/-! ### Laws of a function of the prefix and the distances between them -/

section Laws
variable {X : Type u} [Fintype X] {𝒵 : Type w}

open Classical in
/-- `supp P`: the finite set of the values of `R`. -/
def lawSupport (R : X → 𝒵) : Finset 𝒵 := univ.image R

open Classical in
/-- The mass `∑_{x : R(x) = r} p(x)` of the point `r` for the weights `p` of the prefixes. -/
def law (p : X → ℝ) (R : X → 𝒵) (r : lawSupport R) : ℝ := ∑ x ∈ univ.filter (fun x => R x = r), p x

variable [NormedAddCommGroup 𝒵]

/-- `(E ‖r - r'‖^p)^{1/p}` for a joint law of the pair `(r, r')`, that is, for a coupling. -/
def transportCost (p : ℕ) {R : X → 𝒵} {P P' : lawSupport R → ℝ} (γ : FiniteCoupling P P') : ℝ :=
  (∑ i, ∑ j, γ.mass i j * ‖(i : 𝒵) - j‖ ^ p) ^ (1 / (p : ℝ))

/-- `W_p(P, P')`: the least cost over the couplings. The minimum is attained (`wasserstein_attained`). -/
def wasserstein (p : ℕ) {R : X → 𝒵} (P P' : lawSupport R → ℝ) : ℝ :=
  sInf (Set.range fun γ : FiniteCoupling P P' => transportCost p γ)

open Classical in
/-- The least cost of the transport of the positive part of the signed measure `η` to the negative one with
the price `‖r - r'‖`. -/
def signedCost {R : X → 𝒵} (η : lawSupport R → ℝ) : ℝ :=
  P05.signedKR η fun d => (d : 𝒵)

end Laws

/-! ### Definition 637. Nonaffinity of the continuation -/

section Lipschitz
variable {𝒵 : Type w} [NormedAddCommGroup 𝒵] {E : Type v} [NormedAddCommGroup E]

/-- `L` is a Lipschitz constant of `f` on the region `Ω`. -/
def LipOn (Ω : Set 𝒵) (f : 𝒵 → E) (L : ℝ) : Prop :=
  0 ≤ L ∧ ∀ x ∈ Ω, ∀ y ∈ Ω, ‖f x - f y‖ ≤ L * ‖x - y‖

end Lipschitz

namespace Contrasts
variable {X C S₀ : Type u} [Fintype X] [Fintype C] [Fintype S₀] (D : Contrasts X C S₀)
  {𝒵 : Type w} [NormedAddCommGroup 𝒵] [InnerProductSpace ℝ 𝒵]
  {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The numbers `(E_ν Lip_Ω(G_c - A_c - b)²)^{1/2}` over the affine maps `A_c(z) = a_c + T_c z` and the
functions `b` common to all contexts. -/
def affineBudgets (Ω : Set 𝒵) (G : C → 𝒵 → E) : Set ℝ :=
  {B | ∃ (a : C → E) (T : C → 𝒵 →ₗ[ℝ] E) (b : 𝒵 → E) (L : C → ℝ),
    (∀ c, LipOn Ω (fun z => G c z - (a c + T c z) - b z) (L c)) ∧ B = D.cnorm L}

/-- `ω_Ω(G)`: the nonaffinity of the family of continuations. It is finite when the set
`affineBudgets` is nonempty. -/
def nonaffinity (Ω : Set 𝒵) (G : C → 𝒵 → E) : ℝ := sInf (D.affineBudgets Ω G)

/-! ### Definition 636. Difference of the laws of the residual -/

/-- `R_H = (I - P_H)(Z_A - z₀)`: the residual outside the singled-out subspace. -/
def residualOutside {r : ℕ} (H : SemanticSpace D.μ D.S r) (Z : X → 𝒵) (x : X) : 𝒵 :=
  Z x - D.mean Z - H.proj (fun y => Z y - D.mean Z) x

open Classical in
/-- The conditional probability of the prefix `x` for `S = s`. -/
def classWeight (s : S₀) (x : X) : ℝ := if D.S x = s then (D.mass s)⁻¹ * D.μ x else 0

/-- `P_s`: the law of `R` for `S = s`. The unconditional law `P` is `law D.μ R`. -/
def classLaw (R : X → 𝒵) (s : S₀) : lawSupport R → ℝ := law (D.classWeight s) R

/-- `W̄_p`: the difference of the laws of the residual. -/
def lawDifference (p : ℕ) (R : X → 𝒵) : ℝ :=
  Real.sqrt (∑ s, D.mass s * wasserstein p (D.classLaw R s) (law D.μ R) ^ 2)

/-- The residual and the class are independent: all conditional laws coincide with the unconditional one. -/
def IndependentOfClass (R : X → 𝒵) : Prop := ∀ s, D.classLaw R s = law D.μ R

/-- `ρ_H⁻ = ‖Q_H G_c(z₀ + R_H)‖`: the difference of the classes along `H` that is left in the response after
the deletion of the `H`-component of the record. -/
def deletedRecognition {r : ℕ} (H : SemanticSpace D.μ D.S r) (Z : X → 𝒵) (G : C → 𝒵 → E) : ℝ :=
  D.tnorm (H.Q D.ν fun x c => G c (D.mean Z + D.residualOutside H Z x))

/-- `η_u(r) = E[u(x) 1{R(x) = r}]`: the signed measure on the support of the residual. -/
def signedLaw (u : X → ℝ) (R : X → 𝒵) : lawSupport R → ℝ := law (fun x => D.μ x * u x) R

/-! ### Definition 646. Substitution error for an individual recipient -/

/-- `z₀ + j(S(y)) + R(x)`: the mixed state of the recipient `x` and the donor `y`. -/
def mixedState (Z : X → 𝒵) (x y : X) : 𝒵 := D.substituted Z (some (D.S y)) x

/-- The union of the regions `z₀ + j(s) + conv supp P` over the classes `s` (Theorem 649). -/
def recordRegion (Z : X → 𝒵) : Set 𝒵 :=
  ⋃ s : S₀, (fun r => D.mean Z + D.record Z (some s) + r) '' convexHull ℝ (Set.range (D.residual Z))

/-- The root-mean-square norm over the independent recipient, donor and context. -/
def pairNorm (F : X → X → C → E) : ℝ :=
  rowNorm (fun q : X × X × C => D.μ q.1 * D.μ q.2.1 * D.ν q.2.2) fun q => F q.1 q.2.1 q.2.2

/-- `E_ind`: the substitution error for an individual recipient. -/
def individualError (G : C → 𝒵 → E) (Z : X → 𝒵) (f : S₀ → C → E) : ℝ :=
  D.pairNorm fun x y c => G c (D.mixedState Z x y) - f (D.S y) c

end Contrasts

/-! ### Tensor powers and polynomial maps -/

/-- The value of a bilinear form on a tensor of order two. -/
def onTensor {𝒵 : Type w} [NormedAddCommGroup 𝒵] [InnerProductSpace ℝ 𝒵] {E : Type v}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (B : 𝒵 →L[ℝ] 𝒵 →L[ℝ] E) : 𝒵 ⊗[ℝ] 𝒵 →ₗ[ℝ] E :=
  TensorProduct.lift (LinearMap.mk₂ ℝ (fun a b => B a b)
    (fun a a' b => congrArg (fun f : 𝒵 →L[ℝ] E => f b) (map_add B a a'))
    (fun t a b => congrArg (fun f : 𝒵 →L[ℝ] E => f b) (map_smul B t a))
    (fun a b b' => map_add (B a) b b') (fun t a b => map_smul (B a) t b))

/-- `R(x)^{⊗k}`. -/
def tensorPower {X : Type u} {𝒵 : Type w} [AddCommGroup 𝒵] [Module ℝ 𝒵] (R : X → 𝒵) (k : ℕ) (x : X) :
    PiTensorProduct ℝ (fun _ : Fin k => 𝒵) := PiTensorProduct.tprod ℝ fun _ => R x

/-- The polynomial maps of degree at most `m`: the span of the maps `z ↦ B(z, …, z)` with multilinear `B` of
order at most `m`. -/
def polynomialMaps (𝒵 : Type w) [AddCommGroup 𝒵] [Module ℝ 𝒵] (E : Type v) [AddCommGroup E] [Module ℝ E]
    (m : ℕ) : Submodule ℝ (𝒵 → E) :=
  Submodule.span ℝ {g | ∃ k ≤ m, ∃ B : MultilinearMap ℝ (fun _ : Fin k => 𝒵) E, g = fun z => B fun _ => z}

/-! ### Blocks of the state and compositions of operators (Lemma 648) -/

/-- The state whose block `i` is `a` and whose other blocks are zero. -/
def blockEmbed {ι : Type*} [DecidableEq ι] {V : ι → Type*} [∀ i, NormedAddCommGroup (V i)] (i : ι)
    (a : V i) : PiLp 2 V := (WithLp.equiv 2 _).symm (Pi.single i a)

section Tangent
variable {X C S₀ : Type u} [Fintype X] [Fintype C] [Fintype S₀] (D : Contrasts X C S₀) {ι : Type*} [Fintype ι]
  {V : ι → Type*} [∀ i, NormedAddCommGroup (V i)] [∀ i, InnerProductSpace ℝ (V i)]

/-- `S_i = (E ‖Z_{A,i} - z_{0,i}‖²)^{1/2}`. -/
def Contrasts.blockSpread (Z : X → PiLp 2 V) (i : ι) : ℝ :=
  Real.sqrt (∑ x, D.μ x * ‖(Z x - D.mean Z) i‖ ^ 2)

/-- `B₀ = (2 √μ₀)⁻¹ ‖∑_{i,j} K_{ij}(c) S_i S_j‖_ν` with the least mass `μ₀ = min_x μ(x)`. -/
def Contrasts.tangentBound (Z : X → PiLp 2 V) (K : ι → ι → C → ℝ) : ℝ :=
  1 / (2 * Real.sqrt (⨅ x, D.μ x)) *
    D.cnorm fun c => ∑ i, ∑ j, K i j c * (D.blockSpread Z i * D.blockSpread Z j)

end Tangent

/-- The composition of the first `k` operators. -/
def composed {𝒴 : ℕ → Type w} (F : ∀ k, 𝒴 k → 𝒴 (k + 1)) : ∀ k, 𝒴 0 → 𝒴 k
  | 0 => fun z => z
  | k + 1 => fun z => F k (composed F k z)

/-- `L_k = l_k L_{k-1}`, `L_0 = 1`. -/
def firstBound (l : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1
  | k + 1 => l k * firstBound l k

/-- `K_k = h_k L_{k-1}² + l_k K_{k-1}`, `K_0 = 0`. -/
def secondBound (l h : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | k + 1 => h k * firstBound l k ^ 2 + l k * secondBound l h k

end
end LTIntRelease.LTInt.Ch6
