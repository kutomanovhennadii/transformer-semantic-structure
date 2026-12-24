/- Helper lemmas of Section 5.6 (Theorem 513, Corollary 514): the Hessian of a twice continuously
differentiable function on a Euclidean space, its trace, eigenvalues and determinant. -/
import LTIntRelease.Chapter05.Section06.Lemmas.StrongSingular

namespace LTIntRelease.LTInt.Ch5
open scoped InnerProductSpace Topology
open Finset Filter
noncomputable section

variable {Θ : Type*} [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ]

/-! ### The gradient and the Hessian along a line -/

section Line
variable [CompleteSpace Θ]

theorem inner_gradient (f : Θ → ℝ) (x v : Θ) : ⟪gradient f x, v⟫_ℝ = fderiv ℝ f x v :=
  InnerProductSpace.toDual_symm_apply

theorem gradient_contDiff [FiniteDimensional ℝ Θ] {f : Θ → ℝ} (hf : ContDiff ℝ 2 f) :
    ContDiff ℝ 1 (gradient f) := by
  have h : gradient f = fun x => ∑ i, (fderiv ℝ f x (stdOrthonormalBasis ℝ Θ i)) •
      stdOrthonormalBasis ℝ Θ i := by
    funext x
    refine ((stdOrthonormalBasis ℝ Θ).sum_repr' (gradient f x)).symm.trans ?_
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [real_inner_comm, inner_gradient]
  have h1 : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  rw [h]
  exact ContDiff.sum fun i _ => (h1.clm_apply contDiff_const).smul contDiff_const

theorem line_hasDerivAt (θ v : Θ) (t : ℝ) : HasDerivAt (fun s : ℝ => θ + s • v) v t := by
  simpa using ((hasDerivAt_id' t).smul_const v).const_add θ

theorem line_first {f : Θ → ℝ} (hf : Differentiable ℝ f) (θ v : Θ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => f (θ + s • v)) ⟪gradient f (θ + t • v), v⟫_ℝ t := by
  rw [inner_gradient]
  exact (hf (θ + t • v)).hasFDerivAt.comp_hasDerivAt t (line_hasDerivAt θ v t)

variable [FiniteDimensional ℝ Θ]

theorem line_second {f : Θ → ℝ} (hf : ContDiff ℝ 2 f) (θ v w : Θ) :
    HasDerivAt (fun s : ℝ => ⟪gradient f (θ + s • v), w⟫_ℝ) ⟪hessOp f θ v, w⟫_ℝ 0 := by
  have h1 := (((gradient_contDiff hf).differentiable le_rfl) (θ + (0 : ℝ) • v)).hasFDerivAt.comp_hasDerivAt
    (0 : ℝ) (line_hasDerivAt θ v 0)
  have h2 := h1.inner ℝ (hasDerivAt_const (0 : ℝ) w)
  refine h2.congr_deriv ?_
  simp [hessOp]

theorem hess_inner {f : Θ → ℝ} (hf : ContDiff ℝ 2 f) (θ v w : Θ) :
    ⟪hessOp f θ v, w⟫_ℝ = fderiv ℝ (fderiv ℝ f) θ v w := by
  have h1 := line_second hf θ v w
  have hd : Differentiable ℝ (fderiv ℝ f) :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiable le_rfl
  have h2 : HasDerivAt (fun s : ℝ => fderiv ℝ f (θ + s • v) w) (fderiv ℝ (fderiv ℝ f) θ v w) 0 := by
    have hd0 : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) (θ + (0 : ℝ) • v)) (θ + (0 : ℝ) • v) :=
      (hd _).hasFDerivAt
    have h4 : HasDerivAt (fun s : ℝ => fderiv ℝ f (θ + s • v))
        (fderiv ℝ (fderiv ℝ f) (θ + (0 : ℝ) • v) v) 0 :=
      hd0.comp_hasDerivAt (0 : ℝ) (line_hasDerivAt θ v 0)
    rw [zero_smul, add_zero] at h4
    exact (ContinuousLinearMap.apply ℝ ℝ w).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h4
  have e : (fun s : ℝ => ⟪gradient f (θ + s • v), w⟫_ℝ) = fun s : ℝ => fderiv ℝ f (θ + s • v) w :=
    funext fun s => inner_gradient _ _ _
  rw [e] at h1
  exact h1.unique h2

theorem hess_symm {f : Θ → ℝ} (hf : ContDiff ℝ 2 f) (θ : Θ) : (hessOp f θ).IsSymmetric := by
  intro v w
  rw [hess_inner hf, real_inner_comm, hess_inner hf]
  exact (hf.contDiffAt.isSymmSndFDerivAt (by simp)) v w

/-- At a local minimum the Hessian is positive semidefinite. -/
theorem hess_nonneg_of_min {f : Θ → ℝ} (hf : ContDiff ℝ 2 f) {θ : Θ} (hmin : IsLocalMin f θ) (v : Θ) :
    0 ≤ ⟪hessOp f θ v, v⟫_ℝ := by
  by_contra hneg
  have hneg' : ⟪hessOp f θ v, v⟫_ℝ < 0 := not_le.1 hneg
  have h1 := line_first (hf.differentiable (by norm_num)) θ v
  have h0 : ⟪gradient f (θ + (0 : ℝ) • v), v⟫_ℝ = 0 := by
    rw [inner_gradient, zero_smul, add_zero, hmin.fderiv_eq_zero]
    rfl
  have h3 := (hasDerivAt_iff_tendsto_slope.1 (line_second hf θ v v)) (Iio_mem_nhds hneg')
  obtain ⟨δ, hδ, hs⟩ := Metric.mem_nhdsWithin_iff.1 h3
  have h6 : ∀ᶠ s in 𝓝 (0 : ℝ), f θ ≤ f (θ + s • v) := by
    have h7 : Tendsto (fun s : ℝ => θ + s • v) (𝓝 0) (𝓝 θ) := by
      have h8 := (line_hasDerivAt θ v 0).continuousAt.tendsto
      rwa [zero_smul, add_zero] at h8
    exact h7.eventually hmin
  obtain ⟨δ', hδ', hs'⟩ := Metric.eventually_nhds_iff.1 h6
  have hr : 0 < min δ δ' / 2 := half_pos (lt_min hδ hδ')
  have hr1 : min δ δ' / 2 < δ := lt_of_lt_of_le (half_lt_self (lt_min hδ hδ')) (min_le_left _ _)
  have hr2 : min δ δ' / 2 < δ' := lt_of_lt_of_le (half_lt_self (lt_min hδ hδ')) (min_le_right _ _)
  have hd : ∀ s : ℝ, 0 < s → s < δ → ⟪gradient f (θ + s • v), v⟫_ℝ < 0 := by
    intro s hs0 hsδ
    have h9 : slope (fun s : ℝ => ⟪gradient f (θ + s • v), v⟫_ℝ) 0 s < 0 :=
      hs ⟨by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hs0]; exact hsδ, hs0.ne'⟩
    rw [slope_def_field, h0, sub_zero, sub_zero] at h9
    by_contra hcon
    exact absurd h9 (not_lt.2 (div_nonneg (not_lt.1 hcon) hs0.le))
  have hanti : StrictAntiOn (fun s : ℝ => f (θ + s • v)) (Set.Icc 0 (min δ δ' / 2)) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc _ _)
      (fun s _ => (h1 s).continuousAt.continuousWithinAt) fun s hs1 => ?_
    rw [interior_Icc] at hs1
    rw [(h1 s).deriv]
    exact hd s hs1.1 (hs1.2.trans hr1)
  have h10 := hanti (Set.left_mem_Icc.2 hr.le) (Set.right_mem_Icc.2 hr.le) hr
  have h11 := hs' (show dist (min δ δ' / 2) 0 < δ' by
    rw [Real.dist_eq, sub_zero, abs_of_pos hr]; exact hr2)
  beta_reduce at h10
  rw [zero_smul, add_zero] at h10
  linarith

end Line

/-! ### Symmetric operators: trace, number of eigenvalues, determinant -/

section Spectral
variable [FiniteDimensional ℝ Θ]

theorem trace_basis (T : Θ →ₗ[ℝ] Θ) {κ : Type*} [Fintype κ] (b : OrthonormalBasis κ ℝ Θ) :
    LinearMap.trace ℝ Θ T = ∑ i, ⟪T (b i), b i⟫_ℝ := by
  classical
  rw [LinearMap.trace_eq_matrix_trace ℝ b.toBasis T, Matrix.trace]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply, b.coe_toBasis, b.coe_toBasis_repr_apply,
    b.repr_apply_apply, real_inner_comm]

theorem spectral_apply {T : Θ →ₗ[ℝ] Θ} (hT : T.IsSymmetric) (j : Fin (Module.finrank ℝ Θ)) :
    T (hT.eigenvectorBasis rfl j) = hT.eigenvalues rfl j • hT.eigenvectorBasis rfl j :=
  hT.apply_eigenvectorBasis rfl j

theorem spectral_quad {T : Θ →ₗ[ℝ] Θ} (hT : T.IsSymmetric) (y : Θ) :
    ⟪T y, y⟫_ℝ = ∑ j, hT.eigenvalues rfl j * ⟪hT.eigenvectorBasis rfl j, y⟫_ℝ ^ 2 := by
  rw [← (hT.eigenvectorBasis rfl).sum_inner_mul_inner (T y) y]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hT y, spectral_apply hT, real_inner_smul_right,
    real_inner_comm (hT.eigenvectorBasis rfl j) y]
  ring

theorem spectral_self {T : Θ →ₗ[ℝ] Θ} (hT : T.IsSymmetric) (j : Fin (Module.finrank ℝ Θ)) :
    ⟪T (hT.eigenvectorBasis rfl j), hT.eigenvectorBasis rfl j⟫_ℝ = hT.eigenvalues rfl j := by
  rw [spectral_apply hT, real_inner_smul_left, real_inner_self_eq_norm_sq,
    (hT.eigenvectorBasis rfl).orthonormal.1, one_pow, mul_one]

theorem spectral_trace {T : Θ →ₗ[ℝ] Θ} (hT : T.IsSymmetric) :
    LinearMap.trace ℝ Θ T = ∑ j, hT.eigenvalues rfl j := by
  rw [trace_basis T (hT.eigenvectorBasis rfl)]
  exact Finset.sum_congr rfl fun j _ => spectral_self hT j

/-- For a positive semidefinite operator the sum of the diagonal entries over an orthonormal family is at
most the trace. -/
theorem psd_sum_le_trace {T : Θ →ₗ[ℝ] Θ} (hT : T.IsSymmetric) (h0 : ∀ v, 0 ≤ ⟪T v, v⟫_ℝ)
    {κ : Type*} [Fintype κ] {v : κ → Θ} (hv : Orthonormal ℝ v) :
    ∑ i, ⟪T (v i), v i⟫_ℝ ≤ LinearMap.trace ℝ Θ T := by
  rw [spectral_trace hT, Finset.sum_congr rfl fun i _ => spectral_quad hT (v i), Finset.sum_comm]
  refine Finset.sum_le_sum fun j _ => ?_
  have hl : 0 ≤ hT.eigenvalues rfl j := by
    rw [← spectral_self hT j]
    exact h0 _
  have hb : ∑ i, ⟪hT.eigenvectorBasis rfl j, v i⟫_ℝ ^ 2 ≤ 1 := by
    have h1 := hv.sum_inner_products_le (s := Finset.univ) (hT.eigenvectorBasis rfl j)
    rw [(hT.eigenvectorBasis rfl).orthonormal.1, one_pow] at h1
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_)) h1
    rw [Real.norm_eq_abs, sq_abs, real_inner_comm]
  rw [← Finset.mul_sum]
  exact mul_le_of_le_one_right hl hb

/-- The min-max principle: if the quadratic form of `T` is at least `c` on the image of an injective map of
an `N`-dimensional space, then `T` has at least `N` eigenvalues not less than `c`. -/
theorem le_eigCount {T : Θ →ₗ[ℝ] Θ} (hT : T.IsSymmetric) (c : ℝ) {M : Type*} [AddCommGroup M]
    [Module ℝ M] [FiniteDimensional ℝ M] (L : M →ₗ[ℝ] Θ) (hne : ∀ x, x ≠ 0 → L x ≠ 0)
    (h : ∀ x, c * ‖L x‖ ^ 2 ≤ ⟪T (L x), L x⟫_ℝ) : Module.finrank ℝ M ≤ eigCount T c := by
  classical
  unfold eigCount
  rw [dif_pos hT]
  by_contra hlt
  have hlt' := not_le.1 hlt
  let K : Finset (Fin (Module.finrank ℝ Θ)) :=
    Finset.univ.filter fun i => c ≤ hT.eigenvalues rfl i
  let Ψ : M →ₗ[ℝ] (K → ℝ) := LinearMap.pi fun i =>
    (innerSL ℝ (hT.eigenvectorBasis rfl i.1)).toLinearMap ∘ₗ L
  have hk : LinearMap.ker Ψ ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe]
    exact hlt')
  obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff _).1 hk
  have hz : ∀ i, c ≤ hT.eigenvalues rfl i → ⟪hT.eigenvectorBasis rfl i, L x⟫_ℝ = 0 := fun i hi =>
    congrFun (LinearMap.mem_ker.1 hx) ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩⟩
  have hn : ∑ i, ⟪hT.eigenvectorBasis rfl i, L x⟫_ℝ ^ 2 = ‖L x‖ ^ 2 := by
    rw [← (hT.eigenvectorBasis rfl).sum_sq_norm_inner (L x)]
    exact Finset.sum_congr rfl fun l _ => by rw [Real.norm_eq_abs, sq_abs]
  have h1 := h x
  rw [spectral_quad hT, ← hn, Finset.mul_sum] at h1
  refine absurd h1 (not_le.2 (Finset.sum_lt_sum (fun i _ => ?_) ?_))
  · by_cases hi : c ≤ hT.eigenvalues rfl i
    · rw [hz i hi]
      simp
    · exact mul_le_mul_of_nonneg_right (not_le.1 hi).le (sq_nonneg _)
  · by_contra hcon
    push_neg at hcon
    have h2 : ∀ i, ⟪hT.eigenvectorBasis rfl i, L x⟫_ℝ ^ 2 = 0 := by
      intro i
      by_cases hi : c ≤ hT.eigenvalues rfl i
      · rw [hz i hi, zero_pow two_ne_zero]
      · by_contra hpos
        have hp : 0 < ⟪hT.eigenvectorBasis rfl i, L x⟫_ℝ ^ 2 :=
          lt_of_le_of_ne (sq_nonneg _) (Ne.symm hpos)
        exact absurd (hcon i (Finset.mem_univ i))
          (not_le.2 (mul_lt_mul_of_pos_right (not_le.1 hi) hp))
    have h3 : ‖L x‖ ^ 2 = 0 := by
      rw [← hn]
      exact Finset.sum_eq_zero fun i _ => h2 i
    exact hne x hx0 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h3))

/-- The logarithm of the determinant of the Jacobian of a gradient step. -/
theorem log_det_step {T : Θ →ₗ[ℝ] Θ} (hT : T.IsSymmetric) {η Mb : ℝ} (hη : 0 < η)
    (hb : ∀ v, ‖T v‖ ≤ Mb * ‖v‖) (h1 : η * Mb < 1) :
    LinearMap.det (LinearMap.id - η • T) ≠ 0 ∧
      Real.log |LinearMap.det (LinearMap.id - η • T)| ≤ -(η * LinearMap.trace ℝ Θ T) := by
  classical
  have hdet : LinearMap.det (LinearMap.id - η • T) = ∏ j, (1 - η * hT.eigenvalues rfl j) := by
    rw [← LinearMap.det_toMatrix (hT.eigenvectorBasis rfl).toBasis, ← Matrix.det_diagonal]
    congr 1
    ext i j
    have e : (LinearMap.id - η • T : Θ →ₗ[ℝ] Θ) (hT.eigenvectorBasis rfl j) =
        (1 - η * hT.eigenvalues rfl j) • hT.eigenvectorBasis rfl j := by
      rw [LinearMap.sub_apply, LinearMap.id_apply, LinearMap.smul_apply, spectral_apply hT, smul_smul,
        sub_smul, one_smul]
    rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis, OrthonormalBasis.coe_toBasis_repr_apply,
      OrthonormalBasis.repr_apply_apply, e, real_inner_smul_right, orthonormal_iff_ite.1 (hT.eigenvectorBasis rfl).orthonormal i j,
      Matrix.diagonal_apply]
    by_cases hij : i = j
    · rw [if_pos hij, if_pos hij, mul_one, hij]
    · rw [if_neg hij, if_neg hij, mul_zero]
  have hpos : ∀ j, 0 < 1 - η * hT.eigenvalues rfl j := by
    intro j
    have h2 := hb (hT.eigenvectorBasis rfl j)
    rw [spectral_apply hT, norm_smul, (hT.eigenvectorBasis rfl).orthonormal.1, mul_one, mul_one,
      Real.norm_eq_abs] at h2
    have h3 := mul_le_mul_of_nonneg_left ((le_abs_self _).trans h2) hη.le
    linarith
  have hprod : 0 < ∏ j, (1 - η * hT.eigenvalues rfl j) := Finset.prod_pos fun j _ => hpos j
  rw [hdet]
  refine ⟨hprod.ne', ?_⟩
  rw [abs_of_pos hprod, Real.log_prod _ _ fun j _ => (hpos j).ne', spectral_trace hT, Finset.mul_sum,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  have := Real.log_le_sub_one_of_pos (hpos j)
  linarith

end Spectral

end
end LTIntRelease.LTInt.Ch5
