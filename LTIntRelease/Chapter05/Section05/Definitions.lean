/- Chapter 5, Section 5.5 of the paper: "When a preserved difference affects the response".
Definitions 482, 484, 485, 486, 487, 492, 494, 497.

Representation (one for the whole section; Section 5.6 uses the same objects).
* The ensemble is finite: `FinWeight X` is a law with positive masses on a finite set; `X` is the set of
  inputs `x` with the law `μ`, `C` is the set of contexts `c` with the law `ν`.
* `WL2 m E` is the space of functions `X → E` with the weighted inner product `∑ x, m x * ⟪f x, g x⟫`
  (the space `L²(m; E)`); tables `T(x,c)` are the elements of `WL2 (μ.prod ν) E`, so that the norm of a
  table is its norm in `L²(μ ⊗ ν)`.
* `P_U` is `projU`, `P_C^0` is `centerC`, `Q_U = P_U ⊗ P_C^0` is `Qop`; they act coordinatewise, that is,
  on functions with values in any real vector space.
* `JointReader` bundles the data of Definitions 482 and 484 (the laws, the complete state `Z`, the
  context arguments `B`, the reading `G`, the target `F_*`, the contrast space `H`). `MessageDomains`
  is the data of Definition 486. The effect operators of Definitions 492 and 494 are linear maps
  between the finite-dimensional Hilbert spaces `H` and `V = L²₀(ν; E)`. -/
import Mathlib
import LTIntRelease.Chapter05.Section03.Definitions

namespace LTIntRelease.LTInt.Ch5
open scoped InnerProductSpace
open Finset
noncomputable section

/-! ### The finite ensemble and the weighted spaces -/

/-- A law with positive masses on a finite set. -/
structure FinWeight (X : Type*) [Fintype X] where
  /-- the mass of a point. -/
  mass : X → ℝ
  /-- the masses are positive. -/
  pos : ∀ x, 0 < mass x
  /-- the law is normalized. -/
  sum_one : ∑ x, mass x = 1

namespace FinWeight
variable {X C : Type*} [Fintype X] [Fintype C]

/-- The product law of two independent variables. -/
def prod (μ : FinWeight X) (ν : FinWeight C) : FinWeight (X × C) where
  mass p := μ.mass p.1 * ν.mass p.2
  pos p := mul_pos (μ.pos _) (ν.pos _)
  sum_one := by
    rw [Fintype.sum_prod_type]
    simp only [← Finset.mul_sum, ← Finset.sum_mul, μ.sum_one, ν.sum_one, mul_one]

/-- `μ_0 = min_x μ(x)`, the smallest mass of an input. -/
def minMass (μ : FinWeight X) : ℝ := ⨅ x, μ.mass x

end FinWeight

/-- `L²(m; E)`: the functions `X → E` with the inner product `∑ x, m x * ⟪f x, g x⟫`. -/
def WL2 {X : Type*} [Fintype X] (_ : FinWeight X) (E : Type*) : Type _ := X → E

namespace WL2
variable {X : Type*} [Fintype X] {m : FinWeight X} {E : Type*}

instance [AddCommGroup E] : AddCommGroup (WL2 m E) := inferInstanceAs (AddCommGroup (X → E))
instance [AddCommGroup E] [Module ℝ E] : Module ℝ (WL2 m E) :=
  inferInstanceAs (Module ℝ (X → E))
instance : CoeFun (WL2 m E) (fun _ => X → E) := ⟨fun f => f⟩

/-- The element of `WL2 m E` given by a function. -/
def mk (m : FinWeight X) (f : X → E) : WL2 m E := f

@[simp] theorem mk_apply (f : X → E) (x : X) : (mk m f) x = f x := rfl
@[simp] theorem add_apply [AddCommGroup E] (f g : WL2 m E) (x : X) : (f + g) x = f x + g x := rfl
@[simp] theorem sub_apply [AddCommGroup E] (f g : WL2 m E) (x : X) : (f - g) x = f x - g x := rfl
@[simp] theorem neg_apply [AddCommGroup E] (f : WL2 m E) (x : X) : (-f) x = - f x := rfl
@[simp] theorem zero_apply [AddCommGroup E] (x : X) : (0 : WL2 m E) x = 0 := rfl
@[simp] theorem smul_apply [AddCommGroup E] [Module ℝ E] (a : ℝ) (f : WL2 m E) (x : X) :
    (a • f) x = a • f x := rfl

section
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The inner product core of `L²(m; E)`. -/
def core (m : FinWeight X) (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    InnerProductSpace.Core ℝ (WL2 m E) where
  inner f g := ∑ x, m.mass x * ⟪f x, g x⟫_ℝ
  conj_inner_symm f g := by
    simp only [conj_trivial]
    exact Finset.sum_congr rfl (fun x _ => by rw [real_inner_comm])
  re_inner_nonneg f := by
    simp only [RCLike.re_to_real]
    exact Finset.sum_nonneg (fun x _ => mul_nonneg (m.pos x).le real_inner_self_nonneg)
  add_left f g h := by
    show ∑ x, m.mass x * ⟪f x + g x, h x⟫_ℝ = _
    simp only [inner_add_left, mul_add, Finset.sum_add_distrib]
  smul_left f g r := by
    show ∑ x, m.mass x * ⟪r • f x, g x⟫_ℝ = _
    simp only [real_inner_smul_left, conj_trivial, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun x _ => by ring)
  definite f hf := by
    have h0 : ∑ x, m.mass x * ⟪f x, f x⟫_ℝ = 0 := hf
    have hnn : ∀ x ∈ Finset.univ, 0 ≤ m.mass x * ⟪f x, f x⟫_ℝ :=
      fun x _ => mul_nonneg (m.pos x).le real_inner_self_nonneg
    have hz := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 h0
    funext x
    have := hz x (Finset.mem_univ x)
    have hx : ⟪f x, f x⟫_ℝ = 0 := by
      rcases mul_eq_zero.1 this with h | h
      · exact absurd h (m.pos x).ne'
      · exact h
    exact inner_self_eq_zero.1 hx

instance : NormedAddCommGroup (WL2 m E) :=
  @InnerProductSpace.Core.toNormedAddCommGroup ℝ _ _ _ _ (core m E)
instance : InnerProductSpace ℝ (WL2 m E) := InnerProductSpace.ofCore (core m E)

end

instance [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E] : FiniteDimensional ℝ (WL2 m E) :=
  inferInstanceAs (FiniteDimensional ℝ (X → E))

end WL2

/-! ### Definition 482. The projectors `P_U`, `P_C^0`, `Q_U` -/

section Projectors
variable {X C : Type*} [Fintype X] [Fintype C]

/-- The map `g ↦ (x ↦ ∑_k b_k(x) E_μ[b_k g])` for a family `b` of real functions; it is linear for
every family, and `P_U` is the case of an orthonormal basis of `U`. -/
def projGen (μ : FinWeight X) {κ : Type*} [Fintype κ] (b : κ → X → ℝ) {V : Type*}
    [AddCommGroup V] [Module ℝ V] : WL2 μ V →ₗ[ℝ] WL2 μ V where
  toFun g := WL2.mk μ fun x => ∑ k, b k x • ∑ y, (μ.mass y * b k y) • g y
  map_add' g h := by
    funext x
    simp only [WL2.mk_apply, WL2.add_apply, smul_add, Finset.sum_add_distrib]
  map_smul' a g := by
    funext x
    simp only [WL2.mk_apply, WL2.smul_apply, RingHom.id_apply]
    rw [Finset.smul_sum (r := a)]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [smul_comm a (b k x), Finset.smul_sum (r := a)]
    refine congrArg (fun v => b k x • v) (Finset.sum_congr rfl (fun y _ => ?_))
    exact smul_comm _ _ _

/-- The same map acting on the first variable of tables. -/
def projTabGen (μ : FinWeight X) (ν : FinWeight C) {κ : Type*} [Fintype κ] (b : κ → X → ℝ)
    {V : Type*} [AddCommGroup V] [Module ℝ V] : WL2 (μ.prod ν) V →ₗ[ℝ] WL2 (μ.prod ν) V where
  toFun T := WL2.mk (μ.prod ν) fun p => ∑ k, b k p.1 • ∑ y, (μ.mass y * b k y) • T (y, p.2)
  map_add' S T := by
    funext p
    simp only [WL2.mk_apply, WL2.add_apply, smul_add, Finset.sum_add_distrib]
  map_smul' a T := by
    funext p
    simp only [WL2.mk_apply, WL2.smul_apply, RingHom.id_apply]
    rw [Finset.smul_sum (r := a)]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [smul_comm a (b k p.1), Finset.smul_sum (r := a)]
    refine congrArg (fun v => b k p.1 • v) (Finset.sum_congr rfl (fun y _ => ?_))
    exact smul_comm _ _ _

/-- Definition 482: `P_U`, the orthogonal projector onto `U` in the variable `x`, given by the orthonormal
basis `b_k` of `U` as `(P_U g)(x) = ∑_k b_k(x) E_μ[b_k g]`; on vector-valued functions it acts
coordinatewise. -/
def projU (μ : FinWeight X) (U : Submodule ℝ (WL2 μ ℝ)) {V : Type*} [AddCommGroup V] [Module ℝ V] :
    WL2 μ V →ₗ[ℝ] WL2 μ V :=
  projGen μ (fun k => (stdOrthonormalBasis ℝ U k : WL2 μ ℝ))

/-- Definition 482: `P_C^0`, the subtraction of the mean over the context, on tables. -/
def centerC (μ : FinWeight X) (ν : FinWeight C) {V : Type*} [AddCommGroup V] [Module ℝ V] :
    WL2 (μ.prod ν) V →ₗ[ℝ] WL2 (μ.prod ν) V where
  toFun T := WL2.mk (μ.prod ν) fun p => T p - ∑ c, ν.mass c • T (p.1, c)
  map_add' S T := by
    funext p
    simp only [WL2.mk_apply, WL2.add_apply, smul_add, Finset.sum_add_distrib]
    abel
  map_smul' a T := by
    funext p
    simp only [WL2.mk_apply, WL2.smul_apply, RingHom.id_apply, smul_sub, Finset.smul_sum]
    congr 1
    exact Finset.sum_congr rfl (fun c _ => smul_comm _ _ _)

/-- Definition 482: `P_U` acting on the first variable of tables. -/
def projTab (μ : FinWeight X) (ν : FinWeight C) (U : Submodule ℝ (WL2 μ ℝ))
    {V : Type*} [AddCommGroup V] [Module ℝ V] :
    WL2 (μ.prod ν) V →ₗ[ℝ] WL2 (μ.prod ν) V :=
  projTabGen μ ν (fun k => (stdOrthonormalBasis ℝ U k : WL2 μ ℝ))

/-- Definition 482: `Q_U = P_U ⊗ P_C^0`, the interaction projector. -/
def Qop (μ : FinWeight X) (ν : FinWeight C) (U : Submodule ℝ (WL2 μ ℝ))
    {V : Type*} [AddCommGroup V] [Module ℝ V] :
    WL2 (μ.prod ν) V →ₗ[ℝ] WL2 (μ.prod ν) V :=
  projTab μ ν U ∘ₗ centerC μ ν

end Projectors

/-! ### Definitions 482 and 484. The data: laws, complete state, reader, target -/

/-- Definitions 482 and 484: independent `x ∈ X` and `c ∈ 𝒞` with positive laws `μ`, `ν`; the complete
state `Z(x) = (Z_i(x))_i` in the direct sum of the Euclidean ports (`PiLp 2 Zi`); the arguments `B(c)` of
the reader that depend on the context only; the reading `G` (so `G_c(z) = G(z, B(c))`); the external
target `F_*(x, c)`; the space `H ⊂ L²₀(μ)` of centered contrasts of the first result, given
externally (the independent contrast space of Definition 204, `H ≤ centeredSpace μ` of
`Chapter02/Section15/Definitions.lean`, here for an arbitrary finite set of inputs). -/
structure JointReader (X C ι : Type*) [Fintype X] [Fintype C] [Fintype ι]
    (Zi : ι → Type*) [∀ i, NormedAddCommGroup (Zi i)] [∀ i, InnerProductSpace ℝ (Zi i)]
    (Bs E : Type*) [AddCommGroup Bs] [Module ℝ Bs]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  /-- the law `μ` of the input. -/
  μ : FinWeight X
  /-- the law `ν` of the context. -/
  ν : FinWeight C
  /-- the complete state `Z(x)`. -/
  Z : X → PiLp 2 Zi
  /-- the arguments `B(c)` of the reader that depend on the context only. -/
  B : C → Bs
  /-- the reading `G(z, b)`. -/
  G : PiLp 2 Zi → Bs → E
  /-- the external target `F_*(x, c)`. -/
  Fstar : X × C → E
  /-- the space `H` of centered contrasts, as a space of functions of the input. -/
  contrasts : Submodule ℝ (X → ℝ)
  /-- `H ⊂ L²₀(μ)`. -/
  contrasts_centered : ∀ f ∈ contrasts, ∑ x, μ.mass x * f x = 0

namespace JointReader
variable {X C ι : Type*} [Fintype X] [Fintype C] [Fintype ι]
  {Zi : ι → Type*} [∀ i, NormedAddCommGroup (Zi i)] [∀ i, InnerProductSpace ℝ (Zi i)]
  {Bs E : Type*} [AddCommGroup Bs] [Module ℝ Bs] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (R : JointReader X C ι Zi Bs E)

/-- Definition 482: the space `H` of centered contrasts as a subspace of `L²(μ)`. -/
def H : Submodule ℝ (WL2 R.μ ℝ) := R.contrasts

theorem H_centered : ∀ f ∈ R.H, ∑ x, R.μ.mass x * f x = 0 := R.contrasts_centered

/-- Definition 484: the reading `G_c(z) = G(z, B(c))` at the context `c`. -/
def Gc (c : C) (z : PiLp 2 Zi) : E := R.G z (R.B c)

/-- The complete state `Z` as an element of `L²(μ; ⊕ ports)`. -/
def Zt : WL2 R.μ (PiLp 2 Zi) := WL2.mk R.μ fun x => R.Z x

/-- The reading applied to a state table: `(x, c) ↦ G_c(z(x))`. -/
def readTab (zt : WL2 R.μ (PiLp 2 Zi)) : WL2 (R.μ.prod R.ν) E :=
  WL2.mk (R.μ.prod R.ν) fun p => R.Gc p.2 (zt p.1)

/-- Definition 484: the observation table `Y(x, c) = G_c(Z(x))`. -/
def Y : WL2 (R.μ.prod R.ν) E := R.readTab R.Zt

/-- Definition 484: the external target table `F_*`. -/
def Fs : WL2 (R.μ.prod R.ν) E := WL2.mk (R.μ.prod R.ν) R.Fstar

/-! ### Definition 485. The directional effect -/

/-- Definition 485: `Z^- = (I - P_U) Z`, the complete state after the removal of `U`. -/
def Zminus (U : Submodule ℝ (WL2 R.μ ℝ)) : WL2 R.μ (PiLp 2 Zi) := R.Zt - projU R.μ U R.Zt

/-- Definition 485: `Y_U^- = G_c(Z^-)`, the observation table after the removal. -/
def Yminus (U : Submodule ℝ (WL2 R.μ ℝ)) : WL2 (R.μ.prod R.ν) E := R.readTab (R.Zminus U)

/-- Definition 485: `B̄ = E_ν B`. -/
def barB : Bs := ∑ c, R.ν.mass c • R.B c

/-- Definition 485: the mixed difference `C_U(x, c)` of the four computations. -/
def Cu (U : Submodule ℝ (WL2 R.μ ℝ)) : WL2 (R.μ.prod R.ν) E :=
  WL2.mk (R.μ.prod R.ν) fun p =>
    R.G (R.Z p.1) (R.B p.2) - R.G (R.Zminus U p.1) (R.B p.2)
      - R.G (R.Z p.1) R.barB + R.G (R.Zminus U p.1) R.barB

/-- Definition 485: `a_U = ‖Q_U Y‖`. -/
def a (U : Submodule ℝ (WL2 R.μ ℝ)) : ℝ := ‖Qop R.μ R.ν U R.Y‖

/-- Definition 485: `a_{*U} = ‖Q_U F_*‖`. -/
def astar (U : Submodule ℝ (WL2 R.μ ℝ)) : ℝ := ‖Qop R.μ R.ν U R.Fs‖

/-- Definition 485: `e = ‖Y - F_*‖`, the prediction error. -/
def e : ℝ := ‖R.Y - R.Fs‖

/-- Definition 485: the directional effect `j_U = ⟨Q_U Y / a_U, Q_U C_U⟩` (for `a_U > 0`). -/
def jU (U : Submodule ℝ (WL2 R.μ ℝ)) : ℝ :=
  ⟪(R.a U)⁻¹ • Qop R.μ R.ν U R.Y, Qop R.μ R.ν U (R.Cu U)⟫_ℝ

/-! ### Definition 486. Message domain and derivative bounds -/

/-- Definition 486: `z_{i0} = E_μ Z_i`, the mean message of the port `i`. -/
def zi0 (i : ι) : Zi i := ∑ x, R.μ.mass x • R.Z x i

/-- Definition 486: `z_0 = (z_{i0})_i`. -/
def z0 : PiLp 2 Zi := (WithLp.equiv 2 (∀ i, Zi i)).symm fun i => R.zi0 i

/-- Definition 486: `S_i = (E_μ ‖Z_i - z_{i0}‖²)^{1/2}`. -/
def S (i : ι) : ℝ := Real.sqrt (∑ x, R.μ.mass x * ‖R.Z x i - R.zi0 i‖ ^ 2)

/-- Definition 486: `R_{i,U} = (I - P_U)(Z_i - z_{i0})`. -/
def Rport (U : Submodule ℝ (WL2 R.μ ℝ)) (i : ι) : WL2 R.μ (Zi i) :=
  WL2.mk R.μ (fun x => R.Z x i - R.zi0 i) - projU R.μ U (WL2.mk R.μ fun x => R.Z x i - R.zi0 i)

/-- Definition 486: `R_U = (R_{i,U})_i`, the collection of the deviations at the input `x`. -/
def Rvec (U : Submodule ℝ (WL2 R.μ ℝ)) (x : X) : PiLp 2 Zi :=
  (WithLp.equiv 2 (∀ i, Zi i)).symm fun i => R.Rport U i x

end JointReader

open JointReader in
/-- Definition 486: the data of the message domains and of the derivative bounds. `D i` is the message
domain `𝒟_i` of the port `i`: a convex set containing the closed ball with center `z_{i0}` and radius
`S_i / √μ_0`. `DG c` is the derivative `DG_c(z_0)` (only its linearity is used, so any linear map for
which the remainder estimate holds is allowed), `M i k c` are the derivative bounds, and `remainder` is
the estimate (c4:remainder) on the product of the domains. -/
structure MessageDomains {X C ι : Type*} [Fintype X] [Fintype C] [Fintype ι]
    {Zi : ι → Type*} [∀ i, NormedAddCommGroup (Zi i)] [∀ i, InnerProductSpace ℝ (Zi i)]
    {Bs E : Type*} [AddCommGroup Bs] [Module ℝ Bs] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (R : JointReader X C ι Zi Bs E) where
  /-- the message domains `𝒟_i`. -/
  D : ∀ i, Set (Zi i)
  /-- the domains are convex. -/
  convex : ∀ i, Convex ℝ (D i)
  /-- the domain contains the closed ball with center `z_{i0}` and radius `S_i/√μ_0`. -/
  ball : ∀ i, Metric.closedBall (R.zi0 i) (R.S i / Real.sqrt R.μ.minMass) ⊆ D i
  /-- the derivative `DG_c(z_0)`. -/
  DG : C → (PiLp 2 Zi →L[ℝ] E)
  /-- the derivative bounds `M_{ik}(c)`. -/
  M : ι → ι → C → ℝ
  /-- the numbers `M_{ik}(c)` are nonnegative. -/
  M_nonneg : ∀ i k c, 0 ≤ M i k c
  /-- the remainder estimate `‖G_c(z_0 + r) - G_c(z_0) - DG_c(z_0) r‖ ≤ ½ ∑ M_{ik}(c) ‖r_i‖ ‖r_k‖`
  for `z_0 + r` in the product of the domains. -/
  remainder : ∀ (c : C) (r : PiLp 2 Zi), (∀ i, R.zi0 i + r i ∈ D i) →
    ‖R.Gc c (R.z0 + r) - R.Gc c R.z0 - DG c r‖ ≤ (1 / 2) * ∑ i, ∑ k, M i k c * (‖r i‖ * ‖r k‖)

/-! ### Definition 487. Remainder estimates -/

namespace JointReader
variable {X C ι : Type*} [Fintype X] [Fintype C] [Fintype ι]
  {Zi : ι → Type*} [∀ i, NormedAddCommGroup (Zi i)] [∀ i, InnerProductSpace ℝ (Zi i)]
  {Bs E : Type*} [AddCommGroup Bs] [Module ℝ Bs] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (R : JointReader X C ι Zi Bs E)

/-- Definition 487: `T_{ik}(U) = (E_μ ‖R_{i,U}‖² ‖R_{k,U}‖²)^{1/2}`. -/
def Tik (U : Submodule ℝ (WL2 R.μ ℝ)) (i k : ι) : ℝ :=
  Real.sqrt (∑ x, R.μ.mass x * (‖R.Rport U i x‖ ^ 2 * ‖R.Rport U k x‖ ^ 2))

/-- Definition 487: `B_U = ½ ‖∑_{i,k} M_{ik}(c) T_{ik}(U)‖_{L²(ν)}`. -/
def BU (Dm : MessageDomains R) (U : Submodule ℝ (WL2 R.μ ℝ)) : ℝ :=
  (1 / 2) * Real.sqrt (∑ c, R.ν.mass c * (∑ i, ∑ k, Dm.M i k c * R.Tik U i k) ^ 2)

/-- Definition 487: `B_0 = (2√μ_0)⁻¹ ‖∑_{i,k} M_{ik}(c) S_i S_k‖_{L²(ν)}`. -/
def B0 (Dm : MessageDomains R) : ℝ :=
  (1 / (2 * Real.sqrt R.μ.minMass)) *
    Real.sqrt (∑ c, R.ν.mass c * (∑ i, ∑ k, Dm.M i k c * (R.S i * R.S k)) ^ 2)

end JointReader

/-! ### Definition 492. Operators of tables -/

section Operators
variable {X C : Type*} [Fintype X] [Fintype C]

/-- Definition 492: `V = L²₀(ν; E)`, the functions of the context with values in `E` and zero mean. -/
def zeroMean (ν : FinWeight C) (E : Type*) [AddCommGroup E] [Module ℝ E] :
    Submodule ℝ (WL2 ν E) where
  carrier := {v | ∑ c, ν.mass c • v c = 0}
  add_mem' := by
    intro a b ha hb
    show ∑ c, ν.mass c • (a c + b c) = 0
    simp only [smul_add, Finset.sum_add_distrib]
    rw [show ∑ c, ν.mass c • a c = 0 from ha, show ∑ c, ν.mass c • b c = 0 from hb, add_zero]
  zero_mem' := by
    show ∑ c, ν.mass c • (0 : E) = 0
    simp
  smul_mem' := by
    intro r a ha
    show ∑ c, ν.mass c • (r • a c) = 0
    simp only [smul_comm (ν.mass _) r]
    rw [← Finset.smul_sum, show ∑ c, ν.mass c • a c = 0 from ha, smul_zero]

/-- The formula `f ↦ P_C^0 E_x[f(x) T(x, ·)]` for every function `f` of `x`; Definition 492 restricts it to
`H` (`tabOp`). -/
def tabOpRaw (μ : FinWeight X) (ν : FinWeight C) {E : Type*} [AddCommGroup E] [Module ℝ E]
    (T : WL2 (μ.prod ν) E) : WL2 μ ℝ →ₗ[ℝ] WL2 ν E where
  toFun f := WL2.mk ν fun c => (∑ y, (μ.mass y * f y) • T (y, c)) -
      ∑ c', ν.mass c' • ∑ y, (μ.mass y * f y) • T (y, c')
  map_add' f g := by
    funext c
    simp only [WL2.mk_apply, WL2.add_apply, mul_add, add_smul, Finset.sum_add_distrib, smul_add]
    abel
  map_smul' a f := by
    have hG : ∀ c, ∑ y, (μ.mass y * (a • f y)) • T (y, c) =
        a • ∑ y, (μ.mass y * f y) • T (y, c) := by
      intro c
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl (fun y _ => ?_)
      rw [smul_smul]
      congr 1
      simp only [smul_eq_mul]
      ring
    funext c
    simp only [WL2.mk_apply, WL2.smul_apply, RingHom.id_apply, hG, smul_sub, Finset.smul_sum]
    congr 1
    exact Finset.sum_congr rfl fun c' _ => Finset.sum_congr rfl fun _ _ => smul_comm _ _ _

theorem tabOpRaw_mem (μ : FinWeight X) (ν : FinWeight C) {E : Type*} [AddCommGroup E] [Module ℝ E]
    (T : WL2 (μ.prod ν) E) (f : WL2 μ ℝ) : tabOpRaw μ ν T f ∈ zeroMean ν E := by
  show ∑ c, ν.mass c • ((∑ y, (μ.mass y * f y) • T (y, c)) -
      ∑ c', ν.mass c' • ∑ y, (μ.mass y * f y) • T (y, c')) = 0
  simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, ν.sum_one, one_smul, sub_self]

/-- Definition 492: the operator `K_T f = P_C^0 E_x[f(x) T(x, ·)]` of a table `T`, from `H` to
`V = L²₀(ν; E)`. -/
def tabOp (μ : FinWeight X) (ν : FinWeight C) (H : Submodule ℝ (WL2 μ ℝ))
    {E : Type*} [AddCommGroup E] [Module ℝ E] (T : WL2 (μ.prod ν) E) :
    H →ₗ[ℝ] zeroMean ν E :=
  ((tabOpRaw μ ν T).domRestrict H).codRestrict (zeroMean ν E) (fun f => tabOpRaw_mem μ ν T f)

/-- Definition 492: the Hilbert--Schmidt norm `‖T‖_HS = (∑_k ‖T b_k‖²)^{1/2}` of an operator on a finite
dimensional Hilbert space. -/
def hsNorm {F G : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] (T : F →ₗ[ℝ] G) : ℝ :=
  Real.sqrt (∑ k, ‖T (stdOrthonormalBasis ℝ F k)‖ ^ 2)

/-- Definition 492: the operator norm. -/
def linOpNorm {F G : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] (T : F →ₗ[ℝ] G) : ℝ :=
  ‖LinearMap.toContinuousLinearMap T‖

end Operators

namespace JointReader
variable {X C ι : Type*} [Fintype X] [Fintype C] [Fintype ι]
  {Zi : ι → Type*} [∀ i, NormedAddCommGroup (Zi i)] [∀ i, InnerProductSpace ℝ (Zi i)]
  {Bs E : Type*} [AddCommGroup Bs] [Module ℝ Bs] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (R : JointReader X C ι Zi Bs E)

/-- Definition 492: the operator of the complete state `J f = E_x[f(x) Z(x)]` on `H`. -/
def Jop : R.H →ₗ[ℝ] PiLp 2 Zi where
  toFun f := ∑ x, (R.μ.mass x * (f : WL2 R.μ ℝ) x) • R.Z x
  map_add' f g := by
    simp only [Submodule.coe_add, WL2.add_apply, mul_add, add_smul, Finset.sum_add_distrib]
  map_smul' a f := by
    simp only [Submodule.coe_smul, WL2.smul_apply, RingHom.id_apply, Finset.smul_sum, smul_smul,
      smul_eq_mul]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    congr 1
    ring

end JointReader

/-! ### Definition 494. Removal operators -/

/-- Definition 494: the symmetrized effect operator `½ (A^* D + D^* A)`. -/
def symEffect {F G : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G] (A D : F →ₗ[ℝ] G) :
    F →ₗ[ℝ] F :=
  (1 / 2 : ℝ) • (LinearMap.adjoint A ∘ₗ D + LinearMap.adjoint D ∘ₗ A)

/-- Definition 494 (`λ_max`): the largest eigenvalue of an operator (`0` if there are none). -/
def lamMax {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] (T : F →ₗ[ℝ] F) : ℝ :=
  sSup {l : ℝ | Module.End.HasEigenvalue T l}

/-- Definition 494 (`λ_min`): the smallest eigenvalue of an operator (`0` if there are none). -/
def lamMin {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] (T : F →ₗ[ℝ] F) : ℝ :=
  sInf {l : ℝ | Module.End.HasEigenvalue T l}

namespace JointReader
variable {X C ι : Type*} [Fintype X] [Fintype C] [Fintype ι]
  {Zi : ι → Type*} [∀ i, NormedAddCommGroup (Zi i)] [∀ i, InnerProductSpace ℝ (Zi i)]
  {Bs E : Type*} [AddCommGroup Bs] [Module ℝ Bs] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] (R : JointReader X C ι Zi Bs E)

/-- Definition 494: `A = K_Y`. -/
def opA : R.H →ₗ[ℝ] zeroMean R.ν E := tabOp R.μ R.ν R.H R.Y

/-- Definition 494: `A^- = K_{Y_H^-}`, the operator of the table after the removal of all of `H`. -/
def opAminus : R.H →ₗ[ℝ] zeroMean R.ν E := tabOp R.μ R.ν R.H (R.Yminus R.H)

/-- Definition 494: `D = A - A^-`. -/
def opD : R.H →ₗ[ℝ] zeroMean R.ν E := R.opA - R.opAminus

/-- Definition 494: `A_* = K_{F_*}`. -/
def opAstar : R.H →ₗ[ℝ] zeroMean R.ν E := tabOp R.μ R.ν R.H R.Fs

/-- Definition 494: `M = ½ (A^* D + D^* A)`. -/
def opM : R.H →ₗ[ℝ] R.H := symEffect R.opA R.opD

/-- Definition 494: `M_* = ½ (A_*^* D + D^* A_*)`. -/
def opMstar : R.H →ₗ[ℝ] R.H := symEffect R.opAstar R.opD

/-- Definition 494: `s_* = inf_{‖f‖=1} ‖A_* f‖`, the smallest singular value of the target operator. -/
def sstar : ℝ := ⨅ f : {f : R.H // ‖f‖ = 1}, ‖R.opAstar f.1‖

/-- Theorem 495: the directional effect `j_{H,f} = ⟨A f, D f⟩ / ‖A f‖` of the removal of all of `H` in
the direction `f`. -/
def jHf (f : R.H) : ℝ := ⟪R.opA f, R.opD f⟫_ℝ / ‖R.opA f‖

end JointReader

/-! ### Theorem 489. The directional estimate (the quantities of the statement) -/

namespace JointReader
variable {X C ι : Type*} [Fintype X] [Fintype C] [Fintype ι]
  {Zi : ι → Type*} [∀ i, NormedAddCommGroup (Zi i)] [∀ i, InnerProductSpace ℝ (Zi i)]
  {Bs E : Type*} [AddCommGroup Bs] [Module ℝ Bs] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (R : JointReader X C ι Zi Bs E)

/-- The second derivative `D²G_c(z)[r, r]`. -/
def hess (c : C) (z r : PiLp 2 Zi) : E := fderiv ℝ (fderiv ℝ (R.Gc c)) z r r

/-- Theorem 489: `K(t,x,c) = D²G_c(z_0 + t R_U(x))[R_U(x), R_U(x)]`. -/
def Kt (U : Submodule ℝ (WL2 R.μ ℝ)) (t : ℝ) (x : X) (c : C) : E :=
  R.hess c (R.z0 + t • R.Rvec U x) (R.Rvec U x)

/-- Theorem 489: `K°(t,x,c) = K(t,x,c) - E_x K(t,x,c)`. -/
def Kcent (U : Submodule ℝ (WL2 R.μ ℝ)) (t : ℝ) (x : X) (c : C) : E :=
  R.Kt U t x c - ∑ y, R.μ.mass y • R.Kt U t y c

/-- Theorem 489: `B_dir(U) = ½ (E_{t,x,c} ‖K°(t,x,c)‖²)^{1/2}`, where `t` has the density `2(1-t)` on
`[0,1]` and is independent of `x`, `c`. -/
def Bdir (U : Submodule ℝ (WL2 R.μ ℝ)) : ℝ :=
  (1 / 2) * Real.sqrt (∑ x, ∑ c, R.μ.mass x * R.ν.mass c *
    ∫ t in (0 : ℝ)..1, 2 * (1 - t) * ‖R.Kcent U t x c‖ ^ 2)

end JointReader

/-- The embedding of the port `i` into the direct sum of the ports (used for the blocks of the Hessian
in Theorem 489). -/
def portEmb {ι : Type*} [Fintype ι] [DecidableEq ι] {Zi : ι → Type*}
    [∀ i, NormedAddCommGroup (Zi i)] [∀ i, InnerProductSpace ℝ (Zi i)] (i : ι) (u : Zi i) :
    PiLp 2 Zi :=
  (WithLp.equiv 2 (∀ i, Zi i)).symm (Pi.single i u)

/-! ### Definition 497. The joint group and the remaining arguments of the reader -/

/-- Definition 497: a finite natural catalog `Row` with normalized weights `w`; `S` is the independent
joint semantic object, `U` the remaining essential semantic roles and the context, `A` the complete
joint group of previously formed data, `B` all the remaining live arguments of the actual reader;
`Out` is the finite set of outcomes `Y`; `p x = P(Y | x) = P(Y | S(x), U(x))` is the true law on the
complete natural catalog (`suff`: it depends on the row only through `(S, U)`), and
`q x = G(A_x, B_x)` is the complete response of the actual reader, a probability vector with finite
logits (`q_pos`). The states of all rows have one format; this plays no role in the statements. -/
structure NaturalCatalog (Row Sv Uv TA TB Out : Type*) [Fintype Row] [Fintype Out] where
  /-- the normalized natural weights. -/
  w : FiniteLaw Row
  /-- the independent joint semantic object. -/
  S : Row → Sv
  /-- the remaining essential semantic roles and the context. -/
  U : Row → Uv
  /-- the complete joint group. -/
  A : Row → TA
  /-- all the remaining live arguments of the reader. -/
  B : Row → TB
  /-- the true law of the outcome at the row. -/
  p : Row → Out → ℝ
  /-- `p x` is nonnegative. -/
  p_nonneg : ∀ x y, 0 ≤ p x y
  /-- `p x` is normalized. -/
  p_sum : ∀ x, ∑ y, p x y = 1
  /-- `P(Y | x) = P(Y | S(x), U(x))`. -/
  suff : ∀ x x', S x = S x' → U x = U x' → p x = p x'
  /-- the reading `G(A, B)`, the response of the actual reader. -/
  G : TA → TB → Out → ℝ
  /-- the response has finite logits. -/
  q_pos : ∀ x y, 0 < G (A x) (B x) y
  /-- the response is normalized. -/
  q_sum : ∀ x, ∑ y, G (A x) (B x) y = 1

namespace NaturalCatalog
variable {Row Sv Uv TA TB Out : Type*} [Fintype Row] [Fintype Out]
  (c : NaturalCatalog Row Sv Uv TA TB Out)

/-- Definition 497: `q_x = G(A_x, B_x)`. -/
def q (x : Row) : Out → ℝ := fun y => c.G (c.A x) (c.B x) y

/-- The joint law of a row and the outcome: the mass of `(x, y)` is `w_x p_x(y)`. -/
def law : FiniteLaw (Row × Out) where
  mass ω := c.w.mass ω.1 * c.p ω.1 ω.2
  nonneg ω := mul_nonneg (c.w.nonneg _) (c.p_nonneg _ _)
  sum_one := by
    rw [Fintype.sum_prod_type]
    simp only [← Finset.mul_sum, c.p_sum, mul_one, c.w.sum_one]

/-- The random variable `S` on the joint law. -/
def Sr (ω : Row × Out) : Sv := c.S ω.1

/-- The random variable `U` on the joint law. -/
def Ur (ω : Row × Out) : Uv := c.U ω.1

/-- The random variable `B` on the joint law. -/
def Br (ω : Row × Out) : TB := c.B ω.1

/-- The observed outcome `Y` on the joint law. -/
def Yr (_c : NaturalCatalog Row Sv Uv TA TB Out) (ω : Row × Out) : Out := ω.2

/-- Definition 497: `K = I(S; Y | U)`. -/
def K : ℝ := c.law.condMutualInfo c.Sr c.Yr c.Ur

/-- Definition 497: `K_A = I(S; Y | B, U)`. -/
def KA : ℝ := c.law.condMutualInfo c.Sr c.Yr (fun ω => (c.Br ω, c.Ur ω))

/-- Definition 497: `L = E_w D_KL(p_x ‖ q_x)`. -/
def L : ℝ := ∑ x, c.w.mass x * relEntropy (c.p x) (c.q x)

/-- Theorem 499: the class of the pair `Z = (B, U)` of a row. -/
def Zc (x : Row) : TB × Uv := (c.B x, c.U x)

open Classical in
/-- Theorem 499: the natural mass `P(Z = Z(x))` of the class of the row `x`. -/
def wZ (x : Row) : ℝ := ∑ x' ∈ Finset.univ.filter (fun x' => c.Zc x' = c.Zc x), c.w.mass x'

open Classical in
/-- Theorem 499: `m_Z = E[p_{x'} | Z = Z(x)] = P(Y | Z)` at the row `x`. -/
def mZ (x : Row) : Out → ℝ := fun y =>
  (∑ x' ∈ Finset.univ.filter (fun x' => c.Zc x' = c.Zc x), c.w.mass x' * c.p x' y) / c.wZ x

open Classical in
/-- Theorem 499: the mass of the pair `(x, x')` of two conditionally independent natural rows at one
`Z`, with `Z` drawn from the natural measure: `P(Z) P(x | Z) P(x' | Z)`. -/
def pairMass (x x' : Row) : ℝ :=
  if c.Zc x = c.Zc x' then c.w.mass x * c.w.mass x' / c.wZ x else 0

/-- Theorem 499: the expectation `E f(x, x')` over the pair of two conditionally independent natural
rows at one `Z`. -/
def pairExpect (f : Row → Row → ℝ) : ℝ := ∑ x, ∑ x', c.pairMass x x' * f x x'

/-- Theorem 499: `V_p = E ‖p_x - E[p_x | Z]‖²`, the spread of the true laws at fixed `Z`. -/
def Vp : ℝ := ∑ x, c.w.mass x * sqDist (c.p x) (c.mZ x)

end NaturalCatalog

end
end LTIntRelease.LTInt.Ch5
