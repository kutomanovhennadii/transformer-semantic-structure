/- Helper lemmas of Section 5.6 (Corollary 514): the change of the entropy of an ensemble near a point where
the trace of the Hessian is at least `γ > 0`. -/
import LTIntRelease.Chapter05.Section06.Lemmas.Hessian

namespace LTIntRelease.LTInt.Ch5
open scoped InnerProductSpace Topology
open Finset Filter MeasureTheory
noncomputable section

variable {Θ : Type*} [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [FiniteDimensional ℝ Θ]
  [CompleteSpace Θ]

theorem hess_continuous {f : Θ → ℝ} (hf : ContDiff ℝ 2 f) :
    Continuous (fderiv ℝ (gradient f)) :=
  (gradient_contDiff hf).continuous_fderiv le_rfl

theorem hess_trace_continuous {f : Θ → ℝ} (hf : ContDiff ℝ 2 f) :
    Continuous fun θ => LinearMap.trace ℝ Θ (hessOp f θ) := by
  have e : (fun θ => LinearMap.trace ℝ Θ (hessOp f θ)) = fun θ => ∑ i,
      ⟪fderiv ℝ (gradient f) θ (stdOrthonormalBasis ℝ Θ i), stdOrthonormalBasis ℝ Θ i⟫_ℝ :=
    funext fun θ => trace_basis _ _
  rw [e]
  exact continuous_finset_sum _ fun i _ =>
    ((hess_continuous hf).clm_apply continuous_const).inner continuous_const

/-- The neighborhood of Corollary 514: the points of the unit ball where the trace of the Hessian exceeds
half of the bound `γ`. -/
def traceNhd (f : Θ → ℝ) (θs : Θ) (γ : ℝ) : Set Θ :=
  {θ | γ / 2 < LinearMap.trace ℝ Θ (hessOp f θ)} ∩ Metric.ball θs 1

theorem traceNhd_open {f : Θ → ℝ} (hf : ContDiff ℝ 2 f) (θs : Θ) (γ : ℝ) :
    IsOpen (traceNhd f θs γ) :=
  (isOpen_lt continuous_const (hess_trace_continuous hf)).inter Metric.isOpen_ball

theorem mem_traceNhd {f : Θ → ℝ} {θs : Θ} {γ : ℝ} (hγ : 0 < γ)
    (h : γ ≤ LinearMap.trace ℝ Θ (hessOp f θs)) : θs ∈ traceNhd f θs γ :=
  ⟨lt_of_lt_of_le (half_lt_self hγ) h, Metric.mem_ball_self one_pos⟩

variable [MeasurableSpace Θ] [BorelSpace Θ]

/-- Item 1: the flow `θ' = -∇f`. -/
theorem flow_entropy (hLiou : LiouvilleEntropyFormula Θ) {f : Θ → ℝ} (hf : ContDiff ℝ 2 f) (θs : Θ)
    (γ : ℝ) (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (X : ℝ → Ω → Θ)
    (ρ₀ : Θ → ℝ) (t : ℝ) (ht : 0 ≤ t) (hρ : ∀ x, 0 ≤ ρ₀ x) (hcs : HasCompactSupport ρ₀)
    (hsup : tsupport ρ₀ ⊆ traceNhd f θs γ) (hint : Integrable fun x => ρ₀ x * Real.log (ρ₀ x))
    (hlaw : P.map (X 0) = volume.withDensity fun x => ENNReal.ofReal (ρ₀ x))
    (hmeas : ∀ s, AEMeasurable (X s) P)
    (htraj : ∀ᵐ ω ∂P, ∀ s ∈ Set.Icc 0 t, X s ω ∈ traceNhd f θs γ ∧
      HasDerivWithinAt (fun r => X r ω) (-(gradient f (X s ω))) (Set.Icc 0 t) s) :
    diffEntropy (P.map (X t)) - diffEntropy (P.map (X 0)) =
        -∫ s in (0 : ℝ)..t, ∫ ω, LinearMap.trace ℝ _ (hessOp f (X s ω)) ∂P ∧
      -∫ s in (0 : ℝ)..t, ∫ ω, LinearMap.trace ℝ _ (hessOp f (X s ω)) ∂P ≤ -(γ * t / 2) := by
  have hc := hess_trace_continuous hf
  obtain ⟨C, hC⟩ := (isCompact_closedBall θs 1).exists_bound_of_continuousOn hc.continuousOn
  have hdiv : ∀ θ, divergence (fun θ => -gradient f θ) θ = -LinearMap.trace ℝ Θ (hessOp f θ) := by
    intro θ
    have h1 : fderiv ℝ (fun θ => -gradient f θ) θ = -fderiv ℝ (gradient f) θ :=
      ((gradient_contDiff hf).differentiable le_rfl θ).hasFDerivAt.neg.fderiv
    unfold divergence hessOp
    rw [h1, ContinuousLinearMap.coe_neg, map_neg]
  have hb : ∀ s ∈ Set.Icc 0 t, ∀ᵐ ω ∂P, ‖LinearMap.trace ℝ Θ (hessOp f (X s ω))‖ ≤ C := by
    intro s hs
    filter_upwards [htraj] with ω hω
    exact hC _ (Metric.ball_subset_closedBall (hω s hs).1.2)
  have hm : ∀ s, AEStronglyMeasurable (fun ω => LinearMap.trace ℝ Θ (hessOp f (X s ω))) P :=
    fun s => (hc.measurable.comp_aemeasurable (hmeas s)).aestronglyMeasurable
  have hF : ContinuousOn (fun s => ∫ ω, LinearMap.trace ℝ Θ (hessOp f (X s ω)) ∂P) (Set.Icc 0 t) := by
    refine continuousOn_of_dominated (bound := fun _ => C) (fun s _ => hm s) hb (integrable_const C) ?_
    filter_upwards [htraj] with ω hω
    exact hc.comp_continuousOn fun s hs => (hω s hs).2.continuousWithinAt
  have hlow : ∀ s ∈ Set.Icc 0 t, γ / 2 ≤ ∫ ω, LinearMap.trace ℝ Θ (hessOp f (X s ω)) ∂P := by
    intro s hs
    have h1 : ∫ _ω, γ / 2 ∂P ≤ ∫ ω, LinearMap.trace ℝ Θ (hessOp f (X s ω)) ∂P := by
      refine integral_mono_ae (integrable_const _) ((integrable_const C).mono' (hm s) (hb s hs)) ?_
      filter_upwards [htraj] with ω hω
      exact (hω s hs).1.1.le
    simpa using h1
  constructor
  · have h1 := hLiou (fun θ => -gradient f θ) (traceNhd f θs γ) (traceNhd_open hf θs γ)
      (gradient_contDiff hf).neg.contDiffOn Ω P X ρ₀ t ht hρ hcs hsup hint hlaw hmeas htraj
    rw [h1]
    simp only [hdiv, MeasureTheory.integral_neg, intervalIntegral.integral_neg]
  · have h2 : ∫ _s in (0 : ℝ)..t, γ / 2 ≤
        ∫ s in (0 : ℝ)..t, ∫ ω, LinearMap.trace ℝ Θ (hessOp f (X s ω)) ∂P :=
      intervalIntegral.integral_mono_on ht intervalIntegrable_const
        (hF.intervalIntegrable_of_Icc ht) hlow
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at h2
    linarith

/-- Item 2: a gradient step from a ball. -/
theorem step_entropy (hStep : EntropyChangeFormula Θ) {f : Θ → ℝ} (hf : ContDiff ℝ 2 f) (θs : Θ)
    (γ : ℝ) (c : Θ) (r η Msup : ℝ) (hball : Metric.ball c r ⊆ traceNhd f θs γ) (hη : 0 < η)
    (hM : ∀ θ ∈ Metric.ball c r, ‖fderiv ℝ (gradient f) θ‖ ≤ Msup) (hη1 : η * Msup < 1)
    (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (X : Ω → Θ) (ρ₀ : Θ → ℝ)
    (hρ : ∀ x, 0 ≤ ρ₀ x) (hcs : HasCompactSupport ρ₀) (hsup : tsupport ρ₀ ⊆ Metric.ball c r)
    (hint : Integrable fun x => ρ₀ x * Real.log (ρ₀ x))
    (hlaw : P.map X = volume.withDensity fun x => ENNReal.ofReal (ρ₀ x)) (hX : AEMeasurable X P) :
    diffEntropy (P.map fun ω => X ω - η • gradient f (X ω)) - diffEntropy (P.map X) ≤
      -(η * γ / 2) := by
  have hgd : Differentiable ℝ (gradient f) := (gradient_contDiff hf).differentiable le_rfl
  let φ : Θ → Θ := fun θ => θ - η • gradient f θ
  let φ' : Θ → Θ →L[ℝ] Θ := fun θ => ContinuousLinearMap.id ℝ Θ - η • fderiv ℝ (gradient f) θ
  have hφ : ∀ θ, HasFDerivAt φ (φ' θ) θ := fun θ =>
    (hasFDerivAt_id θ).sub ((hgd θ).hasFDerivAt.const_smul η)
  have hφc : Continuous φ' := continuous_const.sub ((hess_continuous hf).const_smul η)
  have hcoe : ∀ θ, (φ' θ : Θ →ₗ[ℝ] Θ) = LinearMap.id - η • hessOp f θ := fun θ => rfl
  have hinj : Set.InjOn φ (Metric.ball c r) := by
    intro x hx y hy hxy
    have h1 := (convex_ball c r).norm_image_sub_le_of_norm_fderiv_le (fun z _ => hgd z) hM hy hx
    have h2 : x - y = η • (gradient f x - gradient f y) := by
      have h3 : x - η • gradient f x = y - η • gradient f y := hxy
      rw [smul_sub]
      exact sub_eq_sub_iff_sub_eq_sub.1 h3
    have h4 : ‖x - y‖ ≤ η * Msup * ‖x - y‖ := by
      calc ‖x - y‖ = η * ‖gradient f x - gradient f y‖ := by
            conv_lhs => rw [h2, norm_smul, Real.norm_eq_abs, abs_of_pos hη]
        _ ≤ η * (Msup * ‖x - y‖) := mul_le_mul_of_nonneg_left h1 hη.le
        _ = _ := by ring
    have h5 : ‖x - y‖ = 0 := by
      by_contra h6
      have h7 : 0 < ‖x - y‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h6)
      have h8 := mul_lt_mul_of_pos_right hη1 h7
      linarith
    exact sub_eq_zero.1 (norm_eq_zero.1 h5)
  have hstep : ∀ θ ∈ Metric.ball c r, LinearMap.det (φ' θ : Θ →ₗ[ℝ] Θ) ≠ 0 ∧
      Real.log |LinearMap.det (φ' θ : Θ →ₗ[ℝ] Θ)| ≤ -(η * LinearMap.trace ℝ Θ (hessOp f θ)) := by
    intro θ hθ
    rw [hcoe]
    refine log_det_step (hess_symm hf θ) hη (Mb := Msup) (fun v => ?_) hη1
    exact ((fderiv ℝ (gradient f) θ).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right (hM θ hθ) (norm_nonneg _))
  have hdetc : Continuous fun θ => LinearMap.det (φ' θ : Θ →ₗ[ℝ] Θ) :=
    ContinuousLinearMap.continuous_det.comp hφc
  -- the ensemble lies in the support of the initial density
  have hmem : ∀ᵐ ω ∂P, X ω ∈ tsupport ρ₀ := by
    refine ae_of_ae_map hX ?_
    rw [hlaw, ae_iff]
    show (volume.withDensity fun x => ENNReal.ofReal (ρ₀ x)) (tsupport ρ₀)ᶜ = 0
    have hms : MeasurableSet (tsupport ρ₀)ᶜ := (isClosed_tsupport ρ₀).measurableSet.compl
    rw [withDensity_apply _ hms]
    refine (lintegral_congr_ae ((ae_restrict_mem hms).mono fun x hx => ?_)).trans lintegral_zero
    show ENNReal.ofReal (ρ₀ x) = 0
    rw [image_eq_zero_of_nmem_tsupport hx, ENNReal.ofReal_zero]
  have h1 := hStep (Metric.ball c r) φ φ' Metric.isOpen_ball hinj (fun x _ => hφ x) hφc.continuousOn
    (fun x hx => (hstep x hx).1) Ω P X ρ₀ hρ hcs hsup hint hlaw hX
  have hK : IsCompact (tsupport ρ₀) := hcs
  have hlc : ContinuousOn (fun θ => Real.log |LinearMap.det (φ' θ : Θ →ₗ[ℝ] Θ)|) (tsupport ρ₀) :=
    hdetc.abs.continuousOn.log fun x hx => abs_ne_zero.2 (hstep x (hsup hx)).1
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hlc
  have hI : Integrable (fun ω => Real.log |LinearMap.det (φ' (X ω) : Θ →ₗ[ℝ] Θ)|) P := by
    refine (integrable_const C).mono' ?_ (hmem.mono fun ω hω => hC _ hω)
    exact ((Real.measurable_log.comp hdetc.abs.measurable).comp_aemeasurable hX).aestronglyMeasurable
  have h2 : ∫ ω, Real.log |LinearMap.det (φ' (X ω) : Θ →ₗ[ℝ] Θ)| ∂P ≤ ∫ _ω, -(η * γ / 2) ∂P := by
    refine integral_mono_ae hI (integrable_const _) (hmem.mono fun ω hω => ?_)
    have h3 := (hstep _ (hsup hω)).2
    have h4 := mul_le_mul_of_nonneg_left (hball (hsup hω)).1.le hη.le
    show Real.log |LinearMap.det (φ' (X ω) : Θ →ₗ[ℝ] Θ)| ≤ -(η * γ / 2)
    linarith
  have h5 : ∫ _ω, -(η * γ / 2) ∂P = -(η * γ / 2) := by simp
  rw [h5] at h2
  exact le_trans (le_of_eq h1) h2

end
end LTIntRelease.LTInt.Ch5
