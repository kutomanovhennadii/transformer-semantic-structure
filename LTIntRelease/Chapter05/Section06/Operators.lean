/- Chapter 5, Section 5.6 of the paper: "Which differences the network must transmit".
Definitions 502, 507, 511 and the objects that the statements of Theorems 503, 509, 512, 513, Corollary 514
and Lemma 516 use: singular systems, the Eckart-Young hypothesis, transport plans and the
Kantorovich-Rubinstein norm, the last boundary, the parameter space of Theorem 513 and the entropy
hypotheses of Corollary 514. The statements are in `Section06.lean`. -/
import LTIntRelease.Chapter05.Section05.Definitions
import LTIntRelease.Chapter05.Section06.Definitions

namespace LTIntRelease.LTInt.Ch5
open scoped InnerProductSpace
open Finset
noncomputable section

/-! ### Helpers for the weighted spaces -/

/-- The value of a finite sum in `WL2 m E` at a point. -/
theorem wl2_sum_apply {X E : Type*} [Fintype X] {m : FinWeight X} [AddCommGroup E] {κ : Type*}
    (s : Finset κ) (f : κ → WL2 m E) (x : X) : (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x := by
  let φ : WL2 m E →+ E := { toFun := fun g => g x, map_zero' := rfl, map_add' := fun _ _ => rfl }
  exact map_sum φ f s

section Projectors
variable {X : Type*} [Fintype X]

/-- `P_U g` lies in `U`. -/
theorem projU_mem (μ : FinWeight X) (U : Submodule ℝ (WL2 μ ℝ)) (g : WL2 μ ℝ) :
    projU μ U g ∈ U := by
  have h : projU μ U g = ∑ k, (∑ y, (μ.mass y * (stdOrthonormalBasis ℝ U k : WL2 μ ℝ) y) • g y) •
      (stdOrthonormalBasis ℝ U k : WL2 μ ℝ) := by
    funext x
    refine Eq.trans ?_ (wl2_sum_apply (m := μ) (E := ℝ) Finset.univ _ x).symm
    show ∑ k, (stdOrthonormalBasis ℝ U k : WL2 μ ℝ) x *
        ∑ y, (μ.mass y * (stdOrthonormalBasis ℝ U k : WL2 μ ℝ) y) • g y =
      ∑ k, (∑ y, (μ.mass y * (stdOrthonormalBasis ℝ U k : WL2 μ ℝ) y) • g y) *
        (stdOrthonormalBasis ℝ U k : WL2 μ ℝ) x
    exact Finset.sum_congr rfl (fun k _ => mul_comm _ _)
  rw [h]
  exact Submodule.sum_mem U (fun k _ => U.smul_mem _ (stdOrthonormalBasis ℝ U k).2)

/-- The orthogonal projector `P_U` of `L²(μ)` onto `U ≤ H`, restricted to `H`: an operator `H → H`. -/
def projSub (μ : FinWeight X) (H U : Submodule ℝ (WL2 μ ℝ)) (hUH : U ≤ H) : H →ₗ[ℝ] H :=
  LinearMap.codRestrict H ((projU μ U : WL2 μ ℝ →ₗ[ℝ] WL2 μ ℝ) ∘ₗ H.subtype)
    (fun f => hUH (projU_mem μ U f.1))

end Projectors

/-! ### Operators on finite-dimensional Hilbert spaces -/

section Operators06

/-- An orthogonal projector: a symmetric idempotent operator. -/
def IsOrthProjector {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] (P : F →ₗ[ℝ] F) :
    Prop :=
  P.IsSymmetric ∧ P ∘ₗ P = P

/-- `P` is the spectral projector of the symmetric operator `K` onto the eigenvalues at most `c`:
an orthogonal projector commuting with `K`, on whose range `K ≤ c` and on whose kernel `K > c`. -/
def IsSpectralProjLE {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] (K : F →ₗ[ℝ] F)
    (c : ℝ) (P : F →ₗ[ℝ] F) : Prop :=
  IsOrthProjector P ∧ P ∘ₗ K = K ∘ₗ P ∧ (∀ f, ⟪K (P f), P f⟫_ℝ ≤ c * ‖P f‖ ^ 2) ∧
    (∀ g, P g = 0 → g ≠ 0 → c * ‖g‖ ^ 2 < ⟪K g, g⟫_ℝ)

/-- A singular value decomposition of `A : F → G` (`F` of dimension `n`): the singular values `σ` are
nonnegative and decreasing, `v` is an orthonormal basis of right singular vectors, and `u i` are the left
singular vectors, `A v_i = σ_i u_i`, orthonormal for `σ_i > 0`. -/
structure SingularSystem {F G : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] (A : F →ₗ[ℝ] G) (n : ℕ) where
  /-- the singular values. -/
  σ : Fin n → ℝ
  /-- the right singular vectors. -/
  v : OrthonormalBasis (Fin n) ℝ F
  /-- the left singular vectors. -/
  u : Fin n → G
  σ_nonneg : ∀ i, 0 ≤ σ i
  σ_anti : Antitone σ
  apply_v : ∀ i, A (v i) = σ i • u i
  u_orthonormal : ∀ i j, (0 < σ i ∨ 0 < σ j) → ⟪u i, u j⟫_ℝ = if i = j then 1 else 0

namespace SingularSystem
variable {F G : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] {A : F →ₗ[ℝ] G} {n : ℕ} (S : SingularSystem A n)

/-- `σ_k` with the numbering of the paper (from `1`); `0` outside `1 ≤ k ≤ n`. -/
def sv (k : ℕ) : ℝ := if h : 1 ≤ k ∧ k ≤ n then S.σ ⟨k - 1, by omega⟩ else 0

/-- `V_k`: the span of the first `k` right singular vectors. -/
def rightSpan (k : ℕ) : Submodule ℝ F := Submodule.span ℝ (S.v '' {i | i.val < k})

/-- `W_k`: the span of the first `k` left singular vectors. -/
def leftSpan (k : ℕ) : Submodule ℝ G := Submodule.span ℝ (S.u '' {i | i.val < k})

/-- `P_{V_k}`: the orthogonal projector onto `V_k`, `g ↦ ∑_{i ≤ k} ⟨v_i, g⟩ v_i`. -/
def projRight (k : ℕ) : F →ₗ[ℝ] F where
  toFun g := ∑ i ∈ univ.filter (fun i : Fin n => i.val < k), ⟪S.v i, g⟫_ℝ • S.v i
  map_add' f g := by
    simp only [inner_add_right, add_smul, Finset.sum_add_distrib]
  map_smul' c f := by
    simp only [inner_smul_right, mul_smul, Finset.smul_sum, RingHom.id_apply, smul_eq_mul]

end SingularSystem

/-- The Eckart--Young theorem on the tail of singular values (Eckart and Young, Psychometrika 1 (1936),
211--218): if `B` has rank at most `h`, then `‖A - B‖_HS² ≥ ∑_{i > h} σ_i²`. It is not proved here and
enters the theorems as a hypothesis (Mathlib has no singular value decomposition). -/
def EckartYoungTail (F G : Type*) [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] [NormedAddCommGroup G] [InnerProductSpace ℝ G] : Prop :=
  ∀ (A B : F →ₗ[ℝ] G) (n : ℕ) (S : SingularSystem A n) (h : ℕ),
    Module.finrank ℝ (LinearMap.range B) ≤ h →
      ∑ i ∈ univ.filter (fun i : Fin n => h ≤ i.val), S.σ i ^ 2 ≤ hsNorm (A - B) ^ 2

/-- The operator `f ↦ E[f τ] = ∑_ξ π(ξ) f(ξ) τ(ξ)` of a table `τ` on a subspace `U₀` of `L²(π)`. -/
def meanOp {Ξ : Type*} [Fintype Ξ] (π : FinWeight Ξ) (U₀ : Submodule ℝ (WL2 π ℝ))
    {V : Type*} [AddCommGroup V] [Module ℝ V] (τ : WL2 π V) : U₀ →ₗ[ℝ] V where
  toFun f := ∑ ξ, (π.mass ξ * (f : WL2 π ℝ) ξ) • τ ξ
  map_add' f g := by
    simp only [Submodule.coe_add, WL2.add_apply, mul_add, add_smul, Finset.sum_add_distrib]
  map_smul' a f := by
    simp only [Submodule.coe_smul, WL2.smul_apply, RingHom.id_apply, Finset.smul_sum, smul_smul,
      smul_eq_mul]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    congr 1
    ring

end Operators06

/-! ### Definition 507. Kantorovich--Rubinstein norm -/

section KR
variable {S : Type*} [Fintype S]

/-- A metric on a set (the axioms). -/
structure IsMetricFn (d : S → S → ℝ) : Prop where
  self_eq_zero : ∀ x, d x x = 0
  pos : ∀ x y, x ≠ y → 0 < d x y
  symm : ∀ x y, d x y = d y x
  triangle : ∀ x y z, d x z ≤ d x y + d y z

/-- A transport plan `π(s, s')` from the positive part of a signed measure `m` on a finite set to its
negative part. -/
def IsTransportPlan (m : S → ℝ) (π : S → S → ℝ) : Prop :=
  (∀ s s', 0 ≤ π s s') ∧ (∀ s, ∑ s', π s s' = max (m s) 0) ∧
    (∀ s', ∑ s, π s s' = max (-(m s')) 0)

/-- Definition 507: the Kantorovich--Rubinstein norm of a signed measure `m` of zero mass on the finite
metric space `(S, d)`: the minimal cost `∑ π(s, s') d(s, s')` of transporting the positive part to the
negative one. -/
def krNorm (d : S → S → ℝ) (m : S → ℝ) : ℝ :=
  sInf {c | ∃ π, IsTransportPlan m π ∧ c = ∑ s, ∑ s', π s s' * d s s'}

end KR

/-! ### Definition 502. Linear part of the reading (the boundary `l` is the reader `R`) -/

namespace JointReader
variable {X C ι : Type*} [Fintype X] [Fintype C] [Fintype ι]
  {Zi : ι → Type*} [∀ i, NormedAddCommGroup (Zi i)] [∀ i, InnerProductSpace ℝ (Zi i)]
  {Bs E : Type*} [AddCommGroup Bs] [Module ℝ Bs] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (R : JointReader X C ι Zi Bs E)

/-- Definition 502: the remainder table of the first-order expansion of `G_{l,c}(Z_l)` at the point
`z_l = E Z_l`, with a linear map `DG c` in place of the derivative `DG_{l,c}(z_l)`. The number `b_l`
of the definition is a bound of its norm in `L²(μ ⊗ ν)`. -/
def remTab (DG : C → (PiLp 2 Zi →ₗ[ℝ] E)) : WL2 (R.μ.prod R.ν) E :=
  WL2.mk (R.μ.prod R.ν) fun p => R.Gc p.2 (R.Z p.1) - R.Gc p.2 R.z0 - DG p.2 (R.Z p.1 - R.z0)

/-- The map `w ↦ DG_{l,c}(z_l) w - E_ν DG_{l,c'}(z_l) w` (before the restriction to `V`). -/
def opDlRaw (DG : C → (PiLp 2 Zi →ₗ[ℝ] E)) : PiLp 2 Zi →ₗ[ℝ] WL2 R.ν E where
  toFun w := WL2.mk R.ν fun c => DG c w - ∑ c', R.ν.mass c' • DG c' w
  map_add' w w' := by
    funext c
    simp only [WL2.mk_apply, WL2.add_apply, map_add, smul_add, Finset.sum_add_distrib]
    abel
  map_smul' a w := by
    funext c
    simp only [WL2.mk_apply, WL2.smul_apply, RingHom.id_apply, map_smul, smul_sub, Finset.smul_sum]
    congr 1
    exact Finset.sum_congr rfl (fun c' _ => smul_comm _ _ _)

theorem opDlRaw_mem (DG : C → (PiLp 2 Zi →ₗ[ℝ] E)) (w : PiLp 2 Zi) :
    R.opDlRaw DG w ∈ zeroMean R.ν E := by
  show ∑ c, R.ν.mass c • (DG c w - ∑ c', R.ν.mass c' • DG c' w) = 0
  simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, R.ν.sum_one, one_smul, sub_self]

/-- Definition 502: `D_l w = P_C^0 [DG_{l,c}(z_l) w]`, the linear part of the reading over the contexts. -/
def opDl (DG : C → (PiLp 2 Zi →ₗ[ℝ] E)) : PiLp 2 Zi →ₗ[ℝ] zeroMean R.ν E :=
  (R.opDlRaw DG).codRestrict (zeroMean R.ν E) (R.opDlRaw_mem DG)

/-- Definition 502: `M_l = D_l J_l`. -/
def opMl (DG : C → (PiLp 2 Zi →ₗ[ℝ] E)) : R.H →ₗ[ℝ] zeroMean R.ν E := R.opDl DG ∘ₗ R.Jop

/-! ### Definition 507 and Theorem 509: the measure `Λ_l f` on the actual states -/

/-- The set of actual states of the boundary, `{Z(x)}`. -/
abbrev States : Type _ := ↥(Set.range R.Z)

noncomputable instance instFintypeStates : Fintype R.States :=
  @Fintype.ofFinite _ (Set.finite_range R.Z).to_subtype

/-- `g_l(z) = P_C^0 [G_{l,c}(z)]` before the restriction to `V`. -/
def glRaw (z : PiLp 2 Zi) : WL2 R.ν E :=
  WL2.mk R.ν fun c => R.Gc c z - ∑ c', R.ν.mass c' • R.Gc c' z

theorem glRaw_mem (z : PiLp 2 Zi) : R.glRaw z ∈ zeroMean R.ν E := by
  show ∑ c, R.ν.mass c • (R.Gc c z - ∑ c', R.ν.mass c' • R.Gc c' z) = 0
  simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, R.ν.sum_one, one_smul, sub_self]

/-- Theorem 509: `g_l(z) = P_C^0 [G_{l,c}(z)]`, the reading centered over the context, an element of
`V = L²₀(ν; E)`. -/
def gl (z : PiLp 2 Zi) : zeroMean R.ν E := ⟨R.glRaw z, R.glRaw_mem z⟩

open Classical in
/-- Theorem 509: `Λ_l f = ∑_x μ(x) f(x) δ_{Z_l(x)}`, the signed measure that the contrast `f` defines on the
set of actual states (the mass of the state `s` is the sum of `μ(x) f(x)` over the inputs `x` with
`Z_l(x) = s`). -/
def stateMeasure (f : R.H) : R.States → ℝ := fun s =>
  ∑ x ∈ univ.filter (fun x => R.Z x = s.1), R.μ.mass x * (f : WL2 R.μ ℝ) x

/-- Theorem 509: the integral `∫ g_l dm` of the function `g_l` over a signed measure `m` on the set of
actual states. -/
def integralOver (m : R.States → ℝ) : zeroMean R.ν E := ∑ s, m s • R.gl s.1

/-- The metric `d` of the complete states, restricted to the set of actual states. -/
def dStates (d : PiLp 2 Zi → PiLp 2 Zi → ℝ) : R.States → R.States → ℝ := fun s s' => d s.1 s'.1

end JointReader

/-! ### Definition 511. Operators of the last boundary -/

/-- The target data of the last boundary (Definition 511): the finite set `Ξ` of complete prefixes `ξ`
with the law `law` (in the paper `Ξ = X × C` with the law `μ ⊗ ν`), the set `S` of tokens with positive
target probabilities, the target laws `p ξ`, and the subspace `U₀ ⊆ L²₀(law)` given in advance. -/
structure LastTarget (Ξ A : Type*) [Fintype Ξ] [Fintype A] where
  /-- the law of the prefix. -/
  law : FinWeight Ξ
  /-- the tokens with positive target probabilities. -/
  S : Finset A
  /-- the target laws. -/
  p : Ξ → A → ℝ
  p_nonneg : ∀ ξ a, 0 ≤ p ξ a
  p_sum : ∀ ξ, ∑ a, p ξ a = 1
  p_pos : ∀ ξ, ∀ a ∈ S, 0 < p ξ a
  /-- the subspace `U₀`, as a space of functions of the prefix. -/
  contrasts : Submodule ℝ (Ξ → ℝ)
  /-- `U₀ ⊆ L²₀(law)`. -/
  contrasts_centered : ∀ f ∈ contrasts, ∑ ξ, law.mass ξ * f ξ = 0

/-- Definition 511: the subspace `U₀` as a subspace of `L²(law)`. -/
def LastTarget.U0 {Ξ A : Type*} [Fintype Ξ] [Fintype A] (T : LastTarget Ξ A) :
    Submodule ℝ (WL2 T.law ℝ) := T.contrasts

theorem LastTarget.U0_mean {Ξ A : Type*} [Fintype Ξ] [Fintype A] (T : LastTarget Ξ A) :
    ∀ f ∈ T.U0, ∑ ξ, T.law.mass ξ * f ξ = 0 := T.contrasts_centered

/-- The subspace `E` of zero-sum contrasts on the tokens `S`, extended by zero. -/
def zeroSumSpace {A : Type*} [Fintype A] (S : Finset A) : Submodule ℝ (EuclideanSpace ℝ A) where
  carrier := {v | (∀ i, i ∉ S → v i = 0) ∧ ∑ i ∈ S, v i = 0}
  add_mem' := by
    intro a b ha hb
    refine ⟨fun i hi => ?_, ?_⟩
    · show a i + b i = 0
      rw [ha.1 i hi, hb.1 i hi, add_zero]
    · show ∑ i ∈ S, (a i + b i) = 0
      rw [Finset.sum_add_distrib, ha.2, hb.2, add_zero]
  zero_mem' := by
    refine ⟨fun i _ => rfl, ?_⟩
    show ∑ i ∈ S, (0 : ℝ) = 0
    simp
  smul_mem' := by
    intro c a ha
    refine ⟨fun i hi => ?_, ?_⟩
    · show c * a i = 0
      rw [ha.1 i hi, mul_zero]
    · show ∑ i ∈ S, c * a i = 0
      rw [← Finset.mul_sum, ha.2, mul_zero]

/-- `P_E`: the orthogonal projector onto `E`, `v ↦ (v_i - mean_S v)_{i ∈ S}` extended by zero. -/
def projE {A : Type*} [Fintype A] [DecidableEq A] (S : Finset A) :
    EuclideanSpace ℝ A →ₗ[ℝ] EuclideanSpace ℝ A where
  toFun v := (WithLp.equiv 2 (A → ℝ)).symm
    fun i => if i ∈ S then v i - (∑ j ∈ S, v j) / (S.card : ℝ) else 0
  map_add' a b := by
    ext i
    by_cases hi : i ∈ S
    · simp only [hi, if_true, WithLp.equiv_symm_pi_apply, PiLp.add_apply, Finset.sum_add_distrib]
      ring
    · simp [hi]
  map_smul' c a := by
    ext i
    by_cases hi : i ∈ S
    · simp only [hi, if_true, WithLp.equiv_symm_pi_apply, PiLp.smul_apply, smul_eq_mul,
        RingHom.id_apply, ← Finset.mul_sum]
      ring
    · simp [hi]

/-- The vector of the logarithms `log f_i`, `i ∈ S`, extended by zero. -/
def logOn {A : Type*} [Fintype A] [DecidableEq A] (S : Finset A) (f : A → ℝ) :
    EuclideanSpace ℝ A :=
  (WithLp.equiv 2 (A → ℝ)).symm fun i => if i ∈ S then Real.log (f i) else 0

namespace LastTarget
variable {Ξ A : Type*} [Fintype Ξ] [Fintype A] [DecidableEq A] (T : LastTarget Ξ A)

/-- Definition 511: `m = dim E`. -/
def m : ℕ := Module.finrank ℝ (zeroSumSpace T.S)

/-- Definition 511: `F_* = P_E log p`. -/
def Fstab : WL2 T.law (EuclideanSpace ℝ A) :=
  WL2.mk T.law fun ξ => projE T.S (logOn T.S (T.p ξ))

/-- Definition 511: `T_* f = E[f F_*]` on `U₀`. -/
def Tstar : T.U0 →ₗ[ℝ] EuclideanSpace ℝ A := meanOp T.law T.U0 T.Fstab

end LastTarget

/-- Definition 511: the last boundary: the target data, the last complete state `z(ξ)` (an element of a
Euclidean space `Zs`), the output matrix `W` and the bias `b`, so that the logits equal `W z + b`. -/
structure LastBoundary (Ξ A Zs : Type*) [Fintype Ξ] [Fintype A] [NormedAddCommGroup Zs]
    [InnerProductSpace ℝ Zs] extends LastTarget Ξ A where
  /-- the last complete state after the prefix `ξ`. -/
  z : Ξ → Zs
  /-- the matrix of the output. -/
  W : Zs →ₗ[ℝ] EuclideanSpace ℝ A
  /-- the bias of the output. -/
  b : EuclideanSpace ℝ A

namespace LastBoundary
variable {Ξ A Zs : Type*} [Fintype Ξ] [Fintype A] [DecidableEq A] [NormedAddCommGroup Zs]
  [InnerProductSpace ℝ Zs] (L : LastBoundary Ξ A Zs)

/-- The logits `W z(ξ) + b`. -/
def logits (ξ : Ξ) : A → ℝ := fun a => (L.W (L.z ξ) + L.b) a

/-- The actual laws `q(ξ) = softmax(W z(ξ) + b)`. -/
def q (ξ : Ξ) : A → ℝ := softmax (L.logits ξ)

/-- Definition 511: `Y = P_E log q`. -/
def Ytab : WL2 L.law (EuclideanSpace ℝ A) :=
  WL2.mk L.law fun ξ => projE L.S (logOn L.S (L.q ξ))

/-- Definition 511: `e = ‖Y - F_*‖`. -/
def eErr : ℝ := ‖L.Ytab - L.toLastTarget.Fstab‖

/-- Definition 511: `W_E = P_E W`. -/
def WE : Zs →ₗ[ℝ] EuclideanSpace ℝ A := projE L.S ∘ₗ L.W

/-- Definition 511: `w = ‖W_E‖`. -/
def wNorm [FiniteDimensional ℝ Zs] : ℝ := linOpNorm L.WE

/-- Definition 511: `T f = E[f Y]` on `U₀`. -/
def Tact : L.U0 →ₗ[ℝ] EuclideanSpace ℝ A := meanOp L.law L.U0 L.Ytab

/-- Definition 511: `J f = E[f z]` on `U₀`. -/
def Jop : L.U0 →ₗ[ℝ] Zs := meanOp L.law L.U0 (WL2.mk L.law L.z)

/-- The complete state after the removal of `U`: `z - P_U z`. -/
def Zminus (U : Submodule ℝ (WL2 L.law ℝ)) : WL2 L.law Zs :=
  WL2.mk L.law L.z - projU L.law U (WL2.mk L.law L.z)

/-- The table after the removal of `U`: `Y_U^- = P_E log softmax(W (z - P_U z) + b)`. -/
def Yminus (U : Submodule ℝ (WL2 L.law ℝ)) : WL2 L.law (EuclideanSpace ℝ A) :=
  WL2.mk L.law fun ξ =>
    projE L.S (logOn L.S (softmax fun a => (L.W (L.Zminus U ξ) + L.b) a))

/-- The directional effect `j_U = a_U - ⟨P_U Y / a_U, P_U Y_U^-⟩`, `a_U = ‖P_U Y‖` (formula (c4:effect)
with `P_U` over the complete prefix in place of `Q_U`). -/
def lastEffect (U : Submodule ℝ (WL2 L.law ℝ)) : ℝ :=
  ‖projU L.law U L.Ytab‖ -
    ⟪(‖projU L.law U L.Ytab‖)⁻¹ • projU L.law U L.Ytab, projU L.law U (L.Yminus U)⟫_ℝ

end LastBoundary

/-! ### The parameter space of Theorem 513 -/

/-- The matrix `W_m ∈ ℝ^{A × D}` as a map `ℝ^D → ℝ^A`. -/
def matLin {A D : Type*} [Fintype A] [Fintype D] (Wm : EuclideanSpace ℝ (A × D)) :
    EuclideanSpace ℝ D →ₗ[ℝ] EuclideanSpace ℝ A where
  toFun z := (WithLp.equiv 2 (A → ℝ)).symm fun a => ∑ d, Wm (a, d) * z d
  map_add' x y := by
    ext a
    simp [mul_add, Finset.sum_add_distrib]
  map_smul' c x := by
    ext a
    simp [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun d _ => by ring)

/-- The logarithmic loss `-∑ p_a log softmax(ℓ)_a`. -/
def crossEnt {A : Type*} [Fintype A] (p ℓ : A → ℝ) : ℝ := -∑ a, p a * Real.log (softmax ℓ a)

/-- The Euclidean parameter space of Theorem 513: the matrix `W` of the output (coordinates `A × D`)
and the remaining parameters `φ`, in the `L²`-sum. -/
abbrev ParamSpace (A D Φ : Type*) [Fintype A] [Fintype D] [NormedAddCommGroup Φ]
    [InnerProductSpace ℝ Φ] : Type _ :=
  WithLp 2 (EuclideanSpace ℝ (A × D) × Φ)

instance instFiniteParamSpace (A D Φ : Type*) [Fintype A] [Fintype D] [NormedAddCommGroup Φ]
    [InnerProductSpace ℝ Φ] [FiniteDimensional ℝ Φ] : FiniteDimensional ℝ (ParamSpace A D Φ) :=
  inferInstanceAs (FiniteDimensional ℝ (EuclideanSpace ℝ (A × D) × Φ))

instance instCompleteParamSpace (A D Φ : Type*) [Fintype A] [Fintype D] [NormedAddCommGroup Φ]
    [InnerProductSpace ℝ Φ] [FiniteDimensional ℝ Φ] : CompleteSpace (ParamSpace A D Φ) :=
  FiniteDimensional.complete ℝ _

/-- The model of Theorem 513: the target data, the training law of the prefix, and the dependence of the
last state `z(φ, ξ) ∈ ℝ^D` and of the bias `b(φ)` on the remaining parameters `φ`; the logits are
`W z(φ, ξ) + b(φ)` with the output matrix `W` varying independently. -/
structure LastModel (Ξ A D Φ : Type*) [Fintype Ξ] [Fintype A] [Fintype D] [NormedAddCommGroup Φ]
    [InnerProductSpace ℝ Φ] where
  target : LastTarget Ξ A
  /-- the training law of the prefix. -/
  train : FinWeight Ξ
  zmap : Φ → Ξ → EuclideanSpace ℝ D
  bmap : Φ → EuclideanSpace ℝ A

namespace LastModel
variable {Ξ A D Φ : Type*} [Fintype Ξ] [Fintype A] [DecidableEq A] [Fintype D]
  [NormedAddCommGroup Φ] [InnerProductSpace ℝ Φ] (M : LastModel Ξ A D Φ)

/-- The mean logarithmic risk `R(θ)` over the training law. -/
def risk (θ : ParamSpace A D Φ) : ℝ :=
  ∑ ξ, M.train.mass ξ * crossEnt (M.target.p ξ)
    (fun a => (matLin θ.1 (M.zmap θ.2 ξ) + M.bmap θ.2) a)

/-- The last boundary at the parameter `θ`. -/
def atθ (θ : ParamSpace A D Φ) : LastBoundary Ξ A (EuclideanSpace ℝ D) :=
  { toLastTarget := M.target, z := M.zmap θ.2, W := matLin θ.1, b := M.bmap θ.2 }

/-- `a_θ = min_{ξ, i ∈ S} q_i(ξ)`. -/
def aTheta (θ : ParamSpace A D Φ) : ℝ :=
  ⨅ p : {p : Ξ × A // p.2 ∈ M.target.S}, (M.atθ θ).q p.1.1 p.1.2

/-- `γ = ω a_θ m (‖T_*‖_HS - e)² / w²` at the point `θ`. -/
def gammaAt (ω : ℝ) (θ : ParamSpace A D Φ) : ℝ :=
  ω * M.aTheta θ * M.target.m * (hsNorm M.target.Tstar - (M.atθ θ).eErr) ^ 2 /
    ((M.atθ θ).wNorm) ^ 2

end LastModel

/-- The Hessian `∇²f(θ)` as an operator: the derivative of the gradient. -/
def hessOp {Θ : Type*} [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [CompleteSpace Θ]
    (f : Θ → ℝ) (θ : Θ) : Θ →ₗ[ℝ] Θ :=
  (fderiv ℝ (gradient f) θ : Θ →L[ℝ] Θ)

open Classical in
/-- The number of eigenvalues (with multiplicity) of a symmetric operator that are at least `c`
(`0` for a nonsymmetric operator). -/
def eigCount {Θ : Type*} [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [FiniteDimensional ℝ Θ]
    (T : Θ →ₗ[ℝ] Θ) (c : ℝ) : ℕ :=
  if hT : T.IsSymmetric then
    (Finset.univ.filter (fun i : Fin (Module.finrank ℝ Θ) => c ≤ hT.eigenvalues rfl i)).card
  else 0

/-! ### Corollary 514: the entropy hypotheses -/

section Entropy
open MeasureTheory
variable {Θ : Type*} [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [FiniteDimensional ℝ Θ]
  [MeasurableSpace Θ] [BorelSpace Θ]

/-- The differential entropy `h = -∫ ρ log ρ` of a law `ν` on `Θ` with density `ρ` with respect to the
Lebesgue measure. -/
def diffEntropy (ν : Measure Θ) : ℝ := ∫ x, -Real.log ((ν.rnDeriv volume x).toReal) ∂ν

/-- The divergence `tr Dv(θ)` of a vector field. -/
def divergence (v : Θ → Θ) (θ : Θ) : ℝ := LinearMap.trace ℝ Θ (fderiv ℝ v θ : Θ →ₗ[ℝ] Θ)

/-- The Liouville formula for the change of the entropy of a flow (Chen, Rubanova, Bettencourt and
Duvenaud, "Neural ordinary differential equations", NeurIPS 2018, Thm. 1; the instantaneous change of
variables): for a continuously differentiable field `v` on an open set `N` and an ensemble `X_s` with an
initial density with compact support in `N` and finite entropy, whose trajectories solve `θ' = v(θ)` and
stay in `N` on `[0, t]`, the entropy changes by the integral of the mean divergence. It is not proved here
and enters Corollary 514 as a hypothesis. -/
def LiouvilleEntropyFormula (Θ : Type*) [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ]
    [FiniteDimensional ℝ Θ] [MeasurableSpace Θ] [BorelSpace Θ] : Prop :=
  ∀ (v : Θ → Θ) (N : Set Θ), IsOpen N → ContDiffOn ℝ 1 v N →
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (X : ℝ → Ω → Θ)
    (ρ₀ : Θ → ℝ) (t : ℝ), 0 ≤ t → (∀ x, 0 ≤ ρ₀ x) → HasCompactSupport ρ₀ → tsupport ρ₀ ⊆ N →
    Integrable (fun x => ρ₀ x * Real.log (ρ₀ x)) →
    P.map (X 0) = volume.withDensity (fun x => ENNReal.ofReal (ρ₀ x)) →
    (∀ s, AEMeasurable (X s) P) →
    (∀ᵐ ω ∂P, ∀ s ∈ Set.Icc 0 t, X s ω ∈ N ∧
      HasDerivWithinAt (fun r => X r ω) (v (X s ω)) (Set.Icc 0 t) s) →
    diffEntropy (P.map (X t)) - diffEntropy (P.map (X 0)) =
      ∫ s in (0 : ℝ)..t, ∫ ω, divergence v (X s ω) ∂P

/-- The formula for the change of the entropy under an injective differentiable map (the change of
variables formula; Rezende and Mohamed, ICML 2015; Dinh, Sohl-Dickstein and Bengio 2017; Duvenaud's
tutorial, Eq. (2)): for a map `φ` with a continuous derivative `φ'` and nonzero Jacobian on an open set
`B`, injective on `B`, and an ensemble with a density with compact support in `B` and finite entropy,
`h(φ(X)) - h(X) = E log |det φ'(X)|`. It is not proved here and enters Corollary 514 as a hypothesis. -/
def EntropyChangeFormula (Θ : Type*) [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ]
    [FiniteDimensional ℝ Θ] [MeasurableSpace Θ] [BorelSpace Θ] : Prop :=
  ∀ (B : Set Θ) (φ : Θ → Θ) (φ' : Θ → Θ →L[ℝ] Θ), IsOpen B → Set.InjOn φ B →
    (∀ x ∈ B, HasFDerivAt φ (φ' x) x) → ContinuousOn φ' B →
    (∀ x ∈ B, LinearMap.det (φ' x : Θ →ₗ[ℝ] Θ) ≠ 0) →
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (X : Ω → Θ)
    (ρ₀ : Θ → ℝ), (∀ x, 0 ≤ ρ₀ x) → HasCompactSupport ρ₀ → tsupport ρ₀ ⊆ B →
    Integrable (fun x => ρ₀ x * Real.log (ρ₀ x)) →
    P.map X = volume.withDensity (fun x => ENNReal.ofReal (ρ₀ x)) → AEMeasurable X P →
    diffEntropy (P.map (φ ∘ X)) - diffEntropy (P.map X) =
      ∫ ω, Real.log |LinearMap.det (φ' (X ω) : Θ →ₗ[ℝ] Θ)| ∂P

end Entropy

end
end LTIntRelease.LTInt.Ch5
