/- Helper lemmas of Section 5.6 (Theorem 513): the second derivative of the risk along the directions of the
output matrix, its lower bound through `‖B J‖_HS`, the number of large eigenvalues and the trace. -/
import LTIntRelease.Chapter05.Section06.Lemmas.LastBoundary
import LTIntRelease.Chapter05.Section06.Lemmas.Hessian

namespace LTIntRelease.LTInt.Ch5
open scoped InnerProductSpace
open Finset
noncomputable section

/-! ### The logarithmic loss along a line -/

theorem crossEnt_hasDerivAt {A : Type*} [Fintype A] [Nonempty A] (p l u : A → ℝ)
    (hp : ∑ a, p a = 1) (t : ℝ) :
    HasDerivAt (fun s => crossEnt p fun a => l a + s * u a)
      (∑ a, softmax (fun b => l b + t * u b) a * u a - ∑ a, p a * u a) t := by
  have e : (fun s => crossEnt p fun a => l a + s * u a) = fun s =>
      Real.log (∑ b, Real.exp (l b + s * u b)) - ∑ a, p a * (l a + s * u a) := by
    funext s
    unfold crossEnt
    simp only [natcanc_log_softmax, mul_sub]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hp]
    ring
  have h2 : HasDerivAt (fun s => ∑ a, p a * (l a + s * u a)) (∑ a, p a * u a) t :=
    HasDerivAt.sum fun a _ => by
      have h3 : HasDerivAt (fun s : ℝ => l a + s * u a) (u a) t := by
        simpa using ((hasDerivAt_id' t).mul_const (u a)).const_add (l a)
      exact h3.const_mul (p a)
  rw [e]
  exact (natcanc_hasDerivAt_lse l u t).sub h2

/-- The variance of a zero-sum contrast is at least `a₀ ‖v‖²`. -/
theorem lse_hess_lower {A : Type*} [Fintype A] [Nonempty A] (S : Finset A) (l v : A → ℝ) (a₀ : ℝ)
    (ha : 0 ≤ a₀) (hq : ∀ a ∈ S, a₀ ≤ softmax l a) (hv0 : ∀ a, a ∉ S → v a = 0)
    (hv : ∑ a ∈ S, v a = 0) : a₀ * ∑ a, v a ^ 2 ≤ logsumexpHessian l v := by
  obtain ⟨m, hm⟩ : ∃ m, m = ∑ a, softmax l a * v a := ⟨_, rfl⟩
  have e1 : logsumexpHessian l v = ∑ a, softmax l a * (v a - m) ^ 2 := by
    have h1 : ∀ a, softmax l a * (v a - m) ^ 2 =
        softmax l a * v a ^ 2 - 2 * m * (softmax l a * v a) + m ^ 2 * softmax l a := fun a => by ring
    unfold logsumexpHessian
    rw [Finset.sum_congr rfl fun a _ => h1 a, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, natcanc_sum_softmax, ← hm]
    ring
  have e2 : ∑ a, v a ^ 2 = ∑ a ∈ S, v a ^ 2 :=
    (Finset.sum_subset (Finset.subset_univ S) fun a _ h => by rw [hv0 a h]; ring).symm
  have e3 : ∑ a ∈ S, (v a - m) ^ 2 = ∑ a ∈ S, v a ^ 2 + S.card * m ^ 2 := by
    have h1 : ∀ a, (v a - m) ^ 2 = v a ^ 2 - 2 * m * v a + m ^ 2 := fun a => by ring
    rw [Finset.sum_congr rfl fun a _ => h1 a, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, hv, Finset.sum_const, nsmul_eq_mul]
    ring
  have h4 : 0 ≤ (S.card : ℝ) * m ^ 2 := mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
  calc a₀ * ∑ a, v a ^ 2 ≤ a₀ * ∑ a ∈ S, (v a - m) ^ 2 := by
        rw [e2, e3]
        exact mul_le_mul_of_nonneg_left (by linarith) ha
    _ = ∑ a ∈ S, a₀ * (v a - m) ^ 2 := Finset.mul_sum _ _ _
    _ ≤ ∑ a ∈ S, softmax l a * (v a - m) ^ 2 :=
        Finset.sum_le_sum fun a h => mul_le_mul_of_nonneg_right (hq a h) (sq_nonneg _)
    _ ≤ ∑ a, softmax l a * (v a - m) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) fun a _ _ =>
          mul_nonneg (natcanc_softmax_pos l a).le (sq_nonneg _)
    _ = logsumexpHessian l v := e1.symm

/-! ### Matrices as linear maps -/

theorem euc_norm_sq {A : Type*} [Fintype A] (x : EuclideanSpace ℝ A) : ‖x‖ ^ 2 = ∑ a, x a ^ 2 :=
  (PiLp.norm_sq_eq_of_L2 _ x).trans
    (Finset.sum_congr rfl fun i _ => by rw [Real.norm_eq_abs, sq_abs])

theorem euc_sum_apply {A κ : Type*} [Fintype A] (s : Finset κ) (f : κ → EuclideanSpace ℝ A) (a : A) :
    (∑ i ∈ s, f i) a = ∑ i ∈ s, f i a :=
  map_sum ((LinearMap.proj a : (A → ℝ) →ₗ[ℝ] ℝ) ∘ₗ (WithLp.linearEquiv 2 ℝ (A → ℝ)).toLinearMap) f s

section Matrices
variable {A D Φ : Type*} [Fintype A] [Fintype D] [DecidableEq D] [NormedAddCommGroup Φ]
  [InnerProductSpace ℝ Φ]

/-- The matrix of a linear map `ℝ^D → ℝ^A`. -/
def toMat : (EuclideanSpace ℝ D →ₗ[ℝ] EuclideanSpace ℝ A) →ₗ[ℝ] EuclideanSpace ℝ (A × D) where
  toFun B := (WithLp.equiv 2 (A × D → ℝ)).symm fun p => B (EuclideanSpace.single p.2 1) p.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem matLin_toMat (B : EuclideanSpace ℝ D →ₗ[ℝ] EuclideanSpace ℝ A) : matLin (toMat B) = B := by
  refine LinearMap.ext fun z => ?_
  ext a
  have hz := (EuclideanSpace.basisFun D ℝ).sum_repr z
  simp only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] at hz
  show ∑ d, B (EuclideanSpace.single d 1) a * z d = B z a
  conv_rhs => rw [← hz]
  rw [map_sum, euc_sum_apply]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [map_smul, PiLp.smul_apply, smul_eq_mul, mul_comm]

theorem norm_sq_toMat (B : EuclideanSpace ℝ D →ₗ[ℝ] EuclideanSpace ℝ A) :
    ‖toMat B‖ ^ 2 = hsNorm B ^ 2 := by
  rw [strong_hs_sq_basis B (EuclideanSpace.basisFun D ℝ), euc_norm_sq, Fintype.sum_prod_type,
    Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [euc_norm_sq, EuclideanSpace.basisFun_apply]
  rfl

/-- The map `z ↦ z_d x` of rank one. -/
def rankOne (x : EuclideanSpace ℝ A) (d : D) : EuclideanSpace ℝ D →ₗ[ℝ] EuclideanSpace ℝ A :=
  (EuclideanSpace.proj d : EuclideanSpace ℝ D →L[ℝ] ℝ).toLinearMap.smulRight x

theorem rankOne_apply (x : EuclideanSpace ℝ A) (d : D) (z : EuclideanSpace ℝ D) :
    rankOne x d z = z d • x := rfl

theorem inner_toMat_rankOne (x y : EuclideanSpace ℝ A) (d d' : D) :
    ⟪toMat (rankOne x d), toMat (rankOne y d')⟫_ℝ = if d = d' then ⟪x, y⟫_ℝ else 0 := by
  have h1 : ∀ (x : EuclideanSpace ℝ A) (d : D) (a : A) (c : D),
      toMat (rankOne x d) (a, c) = if d = c then x a else 0 := by
    intro x d a c
    show (EuclideanSpace.single c (1 : ℝ)) d * x a = _
    rw [EuclideanSpace.single_apply]
    by_cases h : d = c
    · rw [if_pos h, if_pos h, one_mul]
    · rw [if_neg h, if_neg h, zero_mul]
  rw [PiLp.inner_apply, PiLp.inner_apply, Fintype.sum_prod_type]
  simp only [h1]
  by_cases hd : d = d'
  · subst hd
    rw [if_pos rfl]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_eq_single d]
    · rw [if_pos rfl, if_pos rfl]
    · intro c _ hc
      rw [if_neg (Ne.symm hc), inner_zero_left]
    · intro h
      exact absurd (Finset.mem_univ d) h
  · rw [if_neg hd]
    refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun c _ => ?_
    by_cases hc : d = c
    · rw [if_neg fun h : d' = c => hd (hc.trans h.symm), inner_zero_right]
    · rw [if_neg hc, inner_zero_left]

omit [DecidableEq D] in
/-- The direction of the parameter space that changes only the output matrix. -/
def dirW : EuclideanSpace ℝ (A × D) →ₗ[ℝ] ParamSpace A D Φ where
  toFun B := (WithLp.equiv 2 (EuclideanSpace ℝ (A × D) × Φ)).symm (B, 0)
  map_add' a b := by
    show ((a + b, (0 : Φ)) : EuclideanSpace ℝ (A × D) × Φ) = (a, 0) + (b, 0)
    rw [Prod.mk_add_mk, add_zero]
  map_smul' c a := by
    show ((c • a, (0 : Φ)) : EuclideanSpace ℝ (A × D) × Φ) = c • (a, 0)
    rw [Prod.smul_mk, smul_zero]

omit [DecidableEq D] in
theorem inner_dirW (a b : EuclideanSpace ℝ (A × D)) :
    ⟪(dirW a : ParamSpace A D Φ), dirW b⟫_ℝ = ⟪a, b⟫_ℝ := by
  refine (WithLp.prod_inner_apply _ _).trans ?_
  show ⟪a, b⟫_ℝ + ⟪(0 : Φ), (0 : Φ)⟫_ℝ = _
  rw [inner_zero_left, add_zero]

omit [DecidableEq D] in
theorem norm_sq_dirW (a : EuclideanSpace ℝ (A × D)) : ‖(dirW a : ParamSpace A D Φ)‖ ^ 2 = ‖a‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_dirW, real_inner_self_eq_norm_sq]

end Matrices

/-! ### The second derivative of the risk -/

section Model
variable {Ξ A D Φ : Type*} [Fintype Ξ] [Fintype A] [DecidableEq A] [Fintype D]
  [NormedAddCommGroup Φ] [InnerProductSpace ℝ Φ] [FiniteDimensional ℝ Φ] (M : LastModel Ξ A D Φ)

omit [DecidableEq A] in
theorem nonempty_of_weight (π : FinWeight Ξ) : Nonempty Ξ := by
  by_contra h
  haveI := not_nonempty_iff.1 h
  have := π.sum_one
  rw [Finset.univ_eq_empty, Finset.sum_empty] at this
  exact zero_ne_one this

omit [DecidableEq A] in
theorem LastTarget.nonempty_out (T : LastTarget Ξ A) : Nonempty A := by
  obtain ⟨ξ⟩ := nonempty_of_weight T.law
  by_contra h
  haveI := not_nonempty_iff.1 h
  have := T.p_sum ξ
  rw [Finset.univ_eq_empty, Finset.sum_empty] at this
  exact zero_ne_one this

namespace LastModel

omit [DecidableEq A] [FiniteDimensional ℝ Φ] in
theorem risk_line (θ : ParamSpace A D Φ) (B : EuclideanSpace ℝ (A × D)) (s : ℝ) :
    M.risk (θ + s • dirW B) = ∑ ξ, M.train.mass ξ * crossEnt (M.target.p ξ) (fun a =>
      (matLin θ.1 (M.zmap θ.2 ξ) + M.bmap θ.2) a + s * matLin B (M.zmap θ.2 ξ) a) := by
  have e2 : (θ + s • dirW B : ParamSpace A D Φ).2 = θ.2 := by
    show θ.2 + s • (0 : Φ) = θ.2
    rw [smul_zero, add_zero]
  have e1 : (θ + s • dirW B : ParamSpace A D Φ).1 = θ.1 + s • B := rfl
  unfold LastModel.risk
  rw [e1, e2]
  refine Finset.sum_congr rfl fun ξ _ => ?_
  congr 2
  funext a
  show ∑ d, (θ.1 (a, d) + s * B (a, d)) * M.zmap θ.2 ξ d + M.bmap θ.2 a =
    ∑ d, θ.1 (a, d) * M.zmap θ.2 ξ d + M.bmap θ.2 a + s * ∑ d, B (a, d) * M.zmap θ.2 ξ d
  simp only [add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
  ring

omit [DecidableEq A] in
/-- The second derivative of the risk along a direction of the output matrix is the mean variance. -/
theorem hess_quad (hR : ContDiff ℝ 2 M.risk) (θ : ParamSpace A D Φ) (B : EuclideanSpace ℝ (A × D)) :
    ⟪hessOp M.risk θ (dirW B), dirW B⟫_ℝ = ∑ ξ, M.train.mass ξ *
      logsumexpHessian (fun a => (matLin θ.1 (M.zmap θ.2 ξ) + M.bmap θ.2) a)
        (fun a => matLin B (M.zmap θ.2 ξ) a) := by
  haveI := M.target.nonempty_out
  obtain ⟨l, hl⟩ : ∃ l : Ξ → A → ℝ, l = fun ξ a => (matLin θ.1 (M.zmap θ.2 ξ) + M.bmap θ.2) a :=
    ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u : Ξ → A → ℝ, u = fun ξ a => matLin B (M.zmap θ.2 ξ) a := ⟨_, rfl⟩
  have h0 : (fun s : ℝ => M.risk (θ + s • dirW B)) = fun s => ∑ ξ, M.train.mass ξ *
      crossEnt (M.target.p ξ) (fun a => l ξ a + s * u ξ a) := by
    funext s
    rw [risk_line, hl, hu]
  have h1 : ∀ t : ℝ, HasDerivAt (fun s : ℝ => M.risk (θ + s • dirW B)) (∑ ξ, M.train.mass ξ *
      (∑ a, softmax (fun b => l ξ b + t * u ξ b) a * u ξ a - ∑ a, M.target.p ξ a * u ξ a)) t := by
    intro t
    rw [h0]
    exact HasDerivAt.sum fun ξ _ =>
      (crossEnt_hasDerivAt (M.target.p ξ) (l ξ) (u ξ) (M.target.p_sum ξ) t).const_mul _
  have h2 : HasDerivAt (fun t : ℝ => ∑ ξ, M.train.mass ξ *
      (∑ a, softmax (fun b => l ξ b + t * u ξ b) a * u ξ a - ∑ a, M.target.p ξ a * u ξ a))
      (∑ ξ, M.train.mass ξ * logsumexpHessian (fun b => l ξ b + 0 * u ξ b) (u ξ)) 0 :=
    HasDerivAt.sum fun ξ _ =>
      ((natcanc_hasDerivAt_grad (l ξ) (u ξ) 0).sub_const _).const_mul _
  have e : (fun s : ℝ => ⟪gradient M.risk (θ + s • dirW B), dirW B⟫_ℝ) = fun t : ℝ =>
      ∑ ξ, M.train.mass ξ *
        (∑ a, softmax (fun b => l ξ b + t * u ξ b) a * u ξ a - ∑ a, M.target.p ξ a * u ξ a) :=
    funext fun t => (line_first (hR.differentiable (by norm_num)) θ (dirW B) t).unique (h1 t)
  have h3 := line_second hR θ (dirW B) (dirW B)
  rw [e] at h3
  refine (h3.unique h2).trans ?_
  simp only [zero_mul, add_zero, hl, hu]

theorem aTheta_nonneg (θ : ParamSpace A D Φ) : 0 ≤ M.aTheta θ := by
  haveI := M.target.nonempty_out
  exact Real.iInf_nonneg fun p => (natcanc_softmax_pos _ _).le

theorem aTheta_le (θ : ParamSpace A D Φ) (ξ : Ξ) {a : A} (ha : a ∈ M.target.S) :
    M.aTheta θ ≤ (M.atθ θ).q ξ a :=
  ciInf_le (Set.finite_range fun p : {p : Ξ × A // p.2 ∈ M.target.S} =>
    (M.atθ θ).q p.1.1 p.1.2).bddBelow ⟨(ξ, a), ha⟩

omit [DecidableEq A] in
theorem S_nonempty (hm : 0 < M.target.m) : M.target.S.Nonempty := by
  by_contra h
  have hS := Finset.not_nonempty_iff_eq_empty.1 h
  have h0 : zeroSumSpace M.target.S = ⊥ := by
    refine (Submodule.eq_bot_iff _).2 fun v hv => ?_
    ext i
    exact hv.1 i (by rw [hS]; exact Finset.not_mem_empty i)
  unfold LastTarget.m at hm
  rw [h0, finrank_bot] at hm
  exact lt_irrefl _ hm

theorem aTheta_pos (hm : 0 < M.target.m) (θ : ParamSpace A D Φ) : 0 < M.aTheta θ := by
  haveI := M.target.nonempty_out
  obtain ⟨a, ha⟩ := M.S_nonempty hm
  obtain ⟨ξ⟩ := nonempty_of_weight M.train
  haveI : Nonempty {p : Ξ × A // p.2 ∈ M.target.S} := ⟨⟨(ξ, a), ha⟩⟩
  obtain ⟨p, hp⟩ := exists_eq_ciInf_of_finite (f := fun p : {p : Ξ × A // p.2 ∈ M.target.S} =>
    (M.atθ θ).q p.1.1 p.1.2)
  unfold LastModel.aTheta
  rw [← hp]
  exact natcanc_softmax_pos _ _

/-- The lower bound of the second derivative: `ω a_θ ‖B J‖_HS²`. -/
theorem hess_lower {ω : ℝ} (hω : 0 < ω) (hdom : ∀ ξ, ω * M.target.law.mass ξ ≤ M.train.mass ξ)
    (hR : ContDiff ℝ 2 M.risk) (θ : ParamSpace A D Φ) (B : EuclideanSpace ℝ (A × D))
    (hB : ∀ z, matLin B z ∈ zeroSumSpace M.target.S) :
    ω * M.aTheta θ * hsNorm (matLin B ∘ₗ (M.atθ θ).Jop) ^ 2 ≤
      ⟪hessOp M.risk θ (dirW B), dirW B⟫_ℝ := by
  haveI := M.target.nonempty_out
  have ha := M.aTheta_nonneg θ
  have h1 : ∀ ξ, M.aTheta θ * ‖matLin B (M.zmap θ.2 ξ)‖ ^ 2 ≤
      logsumexpHessian (fun a => (matLin θ.1 (M.zmap θ.2 ξ) + M.bmap θ.2) a)
        (fun a => matLin B (M.zmap θ.2 ξ) a) := by
    intro ξ
    rw [euc_norm_sq]
    exact lse_hess_lower M.target.S _ _ _ ha (fun a h => M.aTheta_le θ ξ h)
      (hB (M.zmap θ.2 ξ)).1 (hB (M.zmap θ.2 ξ)).2
  have h2 : hsNorm (matLin B ∘ₗ (M.atθ θ).Jop) ^ 2 ≤
      ∑ ξ, M.target.law.mass ξ * ‖matLin B (M.zmap θ.2 ξ)‖ ^ 2 := by
    have e : matLin B ∘ₗ (M.atθ θ).Jop = meanOp M.target.law M.target.U0
        (WL2.mk M.target.law fun ξ => matLin B (M.zmap θ.2 ξ)) :=
      (meanOp_comp M.target.law M.target.U0 (matLin B)
        (WL2.mk M.target.law fun ξ => M.zmap θ.2 ξ)).symm
    have h3 : hsNorm (matLin B ∘ₗ (M.atθ θ).Jop) ≤
        ‖(WL2.mk M.target.law fun ξ => matLin B (M.zmap θ.2 ξ) : WL2 M.target.law _)‖ := by
      rw [e, strong_hs_meanOp]
      exact strong_projU_norm_le _ _ _
    refine (pow_le_pow_left₀ (strong_hs_nonneg _) h3 2).trans (le_of_eq ?_)
    rw [wl2_norm_sq]
    rfl
  rw [M.hess_quad hR θ B]
  calc ω * M.aTheta θ * hsNorm (matLin B ∘ₗ (M.atθ θ).Jop) ^ 2
      ≤ ω * M.aTheta θ * ∑ ξ, M.target.law.mass ξ * ‖matLin B (M.zmap θ.2 ξ)‖ ^ 2 :=
        mul_le_mul_of_nonneg_left h2 (mul_nonneg hω.le ha)
    _ = ∑ ξ, (ω * M.target.law.mass ξ) * (M.aTheta θ * ‖matLin B (M.zmap θ.2 ξ)‖ ^ 2) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun ξ _ => by ring
    _ ≤ _ := Finset.sum_le_sum fun ξ _ => mul_le_mul (hdom ξ) (h1 ξ)
        (mul_nonneg ha (sq_nonneg _)) (M.train.pos ξ).le

end LastModel

/-! ### Item 1 of Theorem 513 -/

theorem SingularSystem.rightSpan_finrank {F G : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] {T : F →ₗ[ℝ] G} {n : ℕ} (S : SingularSystem T n)
    {k : ℕ} (hk : k ≤ n) : Module.finrank ℝ (S.rightSpan k) = k := by
  have h1 : S.v '' {i | i.val < k} =
      Set.range fun j : Fin k => S.v ⟨j.val, lt_of_lt_of_le j.2 hk⟩ := by
    ext x
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact ⟨⟨i.val, hi⟩, rfl⟩
    · rintro ⟨j, rfl⟩
      exact ⟨⟨j.val, lt_of_lt_of_le j.2 hk⟩, j.2, rfl⟩
  have h2 : LinearIndependent ℝ fun j : Fin k => S.v ⟨j.val, lt_of_lt_of_le j.2 hk⟩ :=
    (S.v.orthonormal.comp (fun j : Fin k => (⟨j.val, lt_of_lt_of_le j.2 hk⟩ : Fin n))
      fun a b h => by
        have h' := congrArg Fin.val h
        exact Fin.ext h').linearIndependent
  unfold SingularSystem.rightSpan
  rw [h1, finrank_span_eq_card h2, Fintype.card_fin]

omit [Fintype Ξ] [Fintype A] [DecidableEq A] [Fintype D] [NormedAddCommGroup Φ] [InnerProductSpace ℝ Φ]
  [FiniteDimensional ℝ Φ] in
/-- The operators with values in `E` that see only the image of `K` under `J`, where `J` is bounded from
below on `K`. -/
theorem curvature_lift {F Y Z : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z] (K : Submodule ℝ F)
    (E : Submodule ℝ Z) (J : F →ₗ[ℝ] Y) {τ : ℝ} (hτ : 0 < τ) (hlow : ∀ f ∈ K, τ * ‖f‖ ≤ ‖J f‖) :
    ∃ (R : Submodule ℝ Y) (Co : (R →ₗ[ℝ] E) →ₗ[ℝ] (Y →ₗ[ℝ] Z)),
      Module.finrank ℝ R = Module.finrank ℝ K ∧ (∀ β z, Co β z ∈ E) ∧ (∀ β, hsNorm (Co β) = 0 → β = 0) ∧
        ∀ β, τ * hsNorm (Co β) ≤ hsNorm (Co β ∘ₗ J) := by
  have hinj : Function.Injective (J ∘ₗ K.subtype) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro f hf
    have h1 := hlow f f.2
    have h2 : J f.1 = 0 := hf
    rw [h2, norm_zero] at h1
    have h3 : ‖f.1‖ = 0 := le_antisymm (nonpos_of_mul_nonpos_right h1 hτ) (norm_nonneg _)
    exact Subtype.ext (norm_eq_zero.1 h3)
  obtain ⟨R, C, hRk, hJC, hCK⟩ : ∃ (R : Submodule ℝ Y) (C : R →ₗ[ℝ] F),
      Module.finrank ℝ R = Module.finrank ℝ K ∧ (∀ g, J (C g) = g.1) ∧ ∀ g, C g ∈ K :=
    ⟨LinearMap.range (J ∘ₗ K.subtype),
      K.subtype ∘ₗ (LinearEquiv.ofInjective (J ∘ₗ K.subtype) hinj).symm.toLinearMap,
      (LinearEquiv.ofInjective (J ∘ₗ K.subtype) hinj).finrank_eq.symm,
      fun g => congrArg Subtype.val ((LinearEquiv.ofInjective (J ∘ₗ K.subtype) hinj).apply_symm_apply g),
      fun g => ((LinearEquiv.ofInjective (J ∘ₗ K.subtype) hinj).symm g).2⟩
  obtain ⟨P, hP1, hP2⟩ : ∃ P : Y →ₗ[ℝ] R, (∀ x : R, P x.1 = x) ∧ linOpNorm P ≤ 1 :=
    ⟨(R.orthogonalProjection : Y →L[ℝ] R).toLinearMap,
      fun x => Submodule.orthogonalProjection_mem_subspace_eq_self x,
      strong_linOpNorm_le_of_bound _ zero_le_one fun f => (R.orthogonalProjection.le_opNorm f).trans
        (mul_le_mul_of_nonneg_right (Submodule.orthogonalProjection_norm_le _) (norm_nonneg _))⟩
  obtain ⟨Co, hCo⟩ : ∃ Co : (R →ₗ[ℝ] E) →ₗ[ℝ] (Y →ₗ[ℝ] Z), ∀ β, Co β = E.subtype ∘ₗ β ∘ₗ P :=
    ⟨{ toFun := fun β => E.subtype ∘ₗ β ∘ₗ P
       map_add' := fun _ _ => rfl
       map_smul' := fun _ _ => rfl }, fun _ => rfl⟩
  have hCo' : ∀ (β : R →ₗ[ℝ] E) (x : R), Co β x.1 = (β x : Z) := by
    intro β x
    rw [hCo]
    show ((β (P x.1) : E) : Z) = _
    rw [hP1]
  refine ⟨R, Co, hRk, fun β z => ?_, fun β h => ?_, fun β => ?_⟩
  · rw [hCo]
    exact (β (P z)).2
  · refine LinearMap.ext fun x => Subtype.ext ?_
    have h3 := strong_norm_le_hs (Co β) x.1
    rw [h, zero_mul, hCo'] at h3
    exact norm_eq_zero.1 (le_antisymm h3 (norm_nonneg _))
  · have h1 : E.subtype ∘ₗ β = (Co β ∘ₗ J) ∘ₗ C := by
      refine LinearMap.ext fun g => ?_
      show (β g : Z) = Co β (J (C g))
      rw [hJC g, hCo']
    have hC : linOpNorm C ≤ τ⁻¹ := by
      refine strong_linOpNorm_le_of_bound C (inv_nonneg.2 hτ.le) fun g => ?_
      have h2 := hlow (C g) (hCK g)
      rw [hJC g] at h2
      rw [inv_mul_eq_div, le_div_iff₀ hτ, mul_comm]
      exact h2
    have h2 : hsNorm (Co β) ≤ hsNorm (E.subtype ∘ₗ β) := by
      have h4 := strong_hs_comp_right_le (E.subtype ∘ₗ β) P
      rw [LinearMap.comp_assoc, ← hCo] at h4
      exact h4.trans (mul_le_of_le_one_right (strong_hs_nonneg _) hP2)
    have h3 := strong_hs_comp_right_le (Co β ∘ₗ J) C
    rw [← h1] at h3
    have h4 := h3.trans (mul_le_mul_of_nonneg_left hC (strong_hs_nonneg _))
    rw [← div_eq_mul_inv, le_div_iff₀ hτ] at h4
    have h5 := mul_le_mul_of_nonneg_right h2 hτ.le
    linarith

theorem curvature_count {ω : ℝ} (hω : 0 < ω)
    (hdom : ∀ ξ, ω * M.target.law.mass ξ ≤ M.train.mass ξ) (hR : ContDiff ℝ 2 M.risk) (n : ℕ)
    (ST : SingularSystem M.target.Tstar n) (k : ℕ) (θ : ParamSpace A D Φ)
    (hek : (M.atθ θ).eErr < ST.sv k) :
    k * M.target.m ≤ eigCount (hessOp M.risk θ)
      (ω * M.aTheta θ * ((ST.sv k - (M.atθ θ).eErr) / (M.atθ θ).wNorm) ^ 2) := by
  classical
  obtain ⟨J, hJ⟩ : ∃ J : M.target.U0 →ₗ[ℝ] EuclideanSpace ℝ D, J = (M.atθ θ).Jop := ⟨_, rfl⟩
  obtain ⟨w, hwdef⟩ : ∃ w, w = (M.atθ θ).wNorm := ⟨_, rfl⟩
  obtain ⟨e, hedef⟩ : ∃ e, e = (M.atθ θ).eErr := ⟨_, rfl⟩
  have he0 : 0 ≤ e := hedef ▸ norm_nonneg _
  have hw0 : 0 ≤ w := hwdef ▸ strong_linOpNorm_nonneg _
  rw [← hedef] at hek
  rw [← hedef, ← hwdef]
  have hs0 : 0 < ST.sv k := lt_of_le_of_lt he0 hek
  have hkn : 1 ≤ k ∧ k ≤ n := by
    by_contra h
    unfold SingularSystem.sv at hs0
    rw [dif_neg h] at hs0
    exact lt_irrefl _ hs0
  have key : ∀ f ∈ ST.rightSpan k, (ST.sv k - e) * ‖f‖ ≤ w * ‖J f‖ := by
    intro f hf
    have h1 := ST.strong_lower_rightSpan hs0 hf
    have h2 : ‖M.target.Tstar f‖ ≤ e * ‖f‖ + w * ‖J f‖ := by
      rw [hedef, hwdef, hJ]
      exact (M.atθ θ).bound f
    linarith
  have hw : 0 < w := by
    refine lt_of_le_of_ne hw0 fun h => ?_
    let i : Fin n := ⟨0, by omega⟩
    have hmem : ST.v i ∈ ST.rightSpan k :=
      Submodule.subset_span ⟨i, show 0 < k by omega, rfl⟩
    have h1 := key _ hmem
    rw [ST.v.orthonormal.1 i, ← h, zero_mul, mul_one] at h1
    linarith
  obtain ⟨τ, hτdef⟩ : ∃ τ, τ = (ST.sv k - e) / w := ⟨_, rfl⟩
  have hτ : 0 < τ := hτdef ▸ div_pos (by linarith) hw
  have hlow : ∀ f ∈ ST.rightSpan k, τ * ‖f‖ ≤ ‖J f‖ := by
    intro f hf
    rw [hτdef, div_mul_eq_mul_div, div_le_iff₀ hw, mul_comm ‖J f‖]
    exact key f hf
  obtain ⟨R, Co, hRk, hCoE, hCo0, hCoJ⟩ :=
    curvature_lift (ST.rightSpan k) (zeroSumSpace M.target.S) J hτ hlow
  let L : (R →ₗ[ℝ] zeroSumSpace M.target.S) →ₗ[ℝ] ParamSpace A D Φ := dirW ∘ₗ toMat ∘ₗ Co
  have hLn : ∀ β, ‖L β‖ ^ 2 = hsNorm (Co β) ^ 2 := by
    intro β
    show ‖(dirW (toMat (Co β)) : ParamSpace A D Φ)‖ ^ 2 = _
    rw [norm_sq_dirW, norm_sq_toMat]
  have hfin : Module.finrank ℝ (R →ₗ[ℝ] zeroSumSpace M.target.S) = k * M.target.m := by
    rw [Module.finrank_linearMap, hRk, ST.rightSpan_finrank hkn.2]
    rfl
  rw [← hfin, ← hτdef]
  refine le_eigCount (hess_symm hR θ) _ L ?_ ?_
  · intro β hβ hL
    apply hβ
    have h1 : hsNorm (Co β) = 0 := by
      have h2 := hLn β
      rw [hL, norm_zero, zero_pow two_ne_zero] at h2
      exact pow_eq_zero_iff two_ne_zero |>.1 h2.symm
    exact hCo0 β h1
  · intro β
    have h1 := M.hess_lower hω hdom hR θ (toMat (Co β)) (by
      intro z
      rw [matLin_toMat]
      exact hCoE β z)
    rw [matLin_toMat, ← hJ] at h1
    refine le_trans ?_ h1
    have h2 := hCoJ β
    have h3 := pow_le_pow_left₀ (mul_nonneg hτ.le (strong_hs_nonneg _)) h2 2
    rw [hLn β, mul_assoc, ← mul_pow]
    exact mul_le_mul_of_nonneg_left h3 (mul_nonneg hω.le (M.aTheta_nonneg θ))

/-! ### Item 2 of Theorem 513 -/

theorem curvature_trace {ω : ℝ} (hω : 0 < ω)
    (hdom : ∀ ξ, ω * M.target.law.mass ξ ≤ M.train.mass ξ) (hR : ContDiff ℝ 2 M.risk)
    (hm : 0 < M.target.m) (θ : ParamSpace A D Φ) (hmin : IsLocalMin M.risk θ)
    (he : (M.atθ θ).eErr < hsNorm M.target.Tstar) :
    0 < M.gammaAt ω θ ∧ M.gammaAt ω θ ≤ LinearMap.trace ℝ _ (hessOp M.risk θ) := by
  classical
  obtain ⟨J, hJ⟩ : ∃ J : M.target.U0 →ₗ[ℝ] EuclideanSpace ℝ D, J = (M.atθ θ).Jop := ⟨_, rfl⟩
  have ha := M.aTheta_pos hm θ
  have hw0 : 0 ≤ (M.atθ θ).wNorm := strong_linOpNorm_nonneg _
  have hhs : hsNorm M.target.Tstar ≤ (M.atθ θ).eErr + (M.atθ θ).wNorm * hsNorm J := by
    rw [hJ]
    exact (M.atθ θ).hs_bound
  have hw : 0 < (M.atθ θ).wNorm := by
    refine lt_of_le_of_ne hw0 fun h => ?_
    rw [← h, zero_mul] at hhs
    linarith
  have hm' : (0 : ℝ) < M.target.m := Nat.cast_pos.2 hm
  have hd : 0 < hsNorm M.target.Tstar - (M.atθ θ).eErr := sub_pos.2 he
  refine ⟨div_pos (mul_pos (mul_pos (mul_pos hω ha) hm') (pow_pos hd 2)) (pow_pos hw 2), ?_⟩
  let E := zeroSumSpace M.target.S
  let ε : Fin (Module.finrank ℝ E) → EuclideanSpace ℝ A := fun α => (stdOrthonormalBasis ℝ E α : E)
  have hε : ∀ α α', ⟪ε α, ε α'⟫_ℝ = if α = α' then 1 else 0 := fun α α' =>
    orthonormal_iff_ite.1 (stdOrthonormalBasis ℝ E).orthonormal α α'
  let v : Fin (Module.finrank ℝ E) × D → ParamSpace A D Φ := fun p => dirW (toMat (rankOne (ε p.1) p.2))
  have hv : Orthonormal ℝ v := by
    rw [orthonormal_iff_ite]
    rintro ⟨α, d⟩ ⟨α', d'⟩
    show ⟪(dirW (toMat (rankOne (ε α) d)) : ParamSpace A D Φ), dirW (toMat (rankOne (ε α') d'))⟫_ℝ = _
    rw [inner_dirW, inner_toMat_rankOne, hε]
    by_cases h1 : d = d'
    · by_cases h2 : α = α'
      · rw [if_pos h1, if_pos h2, if_pos (Prod.ext h2 h1)]
      · rw [if_pos h1, if_neg h2, if_neg fun h => h2 (congrArg Prod.fst h)]
    · rw [if_neg h1, if_neg fun h => h1 (congrArg Prod.snd h)]
  have h1 : ∀ p, ω * M.aTheta θ * ∑ i, (J (stdOrthonormalBasis ℝ M.target.U0 i)) p.2 ^ 2 ≤
      ⟪hessOp M.risk θ (v p), v p⟫_ℝ := by
    rintro ⟨α, d⟩
    have h2 := M.hess_lower hω hdom hR θ (toMat (rankOne (ε α) d)) (by
      intro z
      rw [matLin_toMat, rankOne_apply]
      exact E.smul_mem _ (stdOrthonormalBasis ℝ E α).2)
    rw [matLin_toMat, ← hJ, strong_hs_sq_basis _ (stdOrthonormalBasis ℝ M.target.U0)] at h2
    refine le_trans (le_of_eq ?_) h2
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    have h3 : ‖ε α‖ = 1 := (stdOrthonormalBasis ℝ E).orthonormal.1 α
    rw [LinearMap.comp_apply, rankOne_apply, norm_smul, h3, mul_one, Real.norm_eq_abs, sq_abs]
  have h4 : ω * M.aTheta θ * (M.target.m * hsNorm J ^ 2) ≤ LinearMap.trace ℝ _ (hessOp M.risk θ) := by
    refine le_trans ?_ (psd_sum_le_trace (hess_symm hR θ) (hess_nonneg_of_min hR hmin) hv)
    refine le_trans (le_of_eq ?_) (Finset.sum_le_sum fun p _ => h1 p)
    have h6 : hsNorm J ^ 2 = ∑ d, ∑ i, (J (stdOrthonormalBasis ℝ M.target.U0 i)) d ^ 2 := by
      rw [strong_hs_sq_basis J (stdOrthonormalBasis ℝ M.target.U0), Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => euc_norm_sq _
    have h7 : ∑ p : Fin (Module.finrank ℝ E) × D, ∑ i, (J (stdOrthonormalBasis ℝ M.target.U0 i)) p.2 ^ 2 =
        M.target.m * hsNorm J ^ 2 := by
      rw [h6, Fintype.sum_prod_type]
      show ∑ _x : Fin (Module.finrank ℝ E), (∑ d, ∑ i, (J (stdOrthonormalBasis ℝ M.target.U0 i)) d ^ 2) = _
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rfl
    rw [← Finset.mul_sum, h7]
  have h5 : (hsNorm M.target.Tstar - (M.atθ θ).eErr) ^ 2 ≤ (hsNorm J * (M.atθ θ).wNorm) ^ 2 :=
    pow_le_pow_left₀ hd.le (by linarith) 2
  refine le_trans ?_ h4
  unfold LastModel.gammaAt
  rw [div_le_iff₀ (pow_pos hw 2)]
  calc ω * M.aTheta θ * M.target.m * (hsNorm M.target.Tstar - (M.atθ θ).eErr) ^ 2
      ≤ ω * M.aTheta θ * M.target.m * (hsNorm J * (M.atθ θ).wNorm) ^ 2 :=
        mul_le_mul_of_nonneg_left h5 (mul_pos (mul_pos hω ha) hm').le
    _ = _ := by ring

end Model

end
end LTIntRelease.LTInt.Ch5
