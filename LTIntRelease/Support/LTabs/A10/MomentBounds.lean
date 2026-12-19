/- Shared formal support for the paper results. -/
import LTIntRelease.Support.LTabs.A10.Moments
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.InnerProductSpace.LinearMap

namespace LTIntRelease.LTabs.A10
open MeasureTheory Set Filter
open scoped BigOperators ENNReal Topology Interval RealInnerProductSpace
open Classical
open LTIntRelease.VarianceScaling
noncomputable section

section Lp
variable {Ω E F : Type*} [MeasurableSpace Ω]
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]
variable (μ : Measure Ω) [IsProbabilityMeasure μ]

theorem memLp_two_iff_sqnorm (X : Ω → E) (hX : AEStronglyMeasurable X μ) :
    MemLp X 2 μ ↔ Integrable (fun w => ‖X w‖^2) μ := by
  simpa [Real.rpow_natCast] using
    (integrable_norm_rpow_iff (p := (2 : ℝ≥0∞)) hX (by norm_num) (by norm_num)).symm

theorem memLp_four_iff_fourth (X : Ω → E) (hX : AEStronglyMeasurable X μ) :
    MemLp X 4 μ ↔ Integrable (fun w => ‖X w‖^4) μ := by
  have h4 : ∀ w, ‖X w‖ ^ (4:ℝ) = ‖X w‖ ^ (4:ℕ) := fun w => by
    rw [show (4:ℝ) = ((4:ℕ):ℝ) by norm_num, Real.rpow_natCast]
  simpa [h4] using
    (integrable_norm_rpow_iff (p := (4 : ℝ≥0∞)) hX (by norm_num) (by norm_num)).symm

theorem linear_memLp_two (L : E →L[ℝ] F) (X : Ω → E)
    (hX : MemLp X 2 μ) :
    MemLp (fun w => L (X w)) 2 μ := by
  apply hX.of_le_mul (L.continuous.comp_aestronglyMeasurable hX.1)
  exact ae_of_all μ (fun w => L.le_opNorm (X w))

theorem random_operator_memLp (B : Ω → E →L[ℝ] F) (X : Ω → E)
    (hV : AEStronglyMeasurable (fun w => B w (X w)) μ)
    (h : Integrable (fun w => ‖B w‖^2 * ‖X w‖^2) μ) :
    MemLp (fun w => B w (X w)) 2 μ := by
  apply (memLp_two_iff_sqnorm μ _ hV).mpr
  apply h.mono' (show AEStronglyMeasurable (fun w => ‖B w (X w)‖^2) μ from hV.norm.pow 2)
  exact ae_of_all μ (fun w => by
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) ((B w).le_opNorm (X w)) 2)

theorem random_operator_memLp_bounded (B : Ω → E →L[ℝ] F) (X : Ω → E)
    (hV : AEStronglyMeasurable (fun w => B w (X w)) μ)
    (hX : MemLp X 2 μ) (M : ℝ)
    (hB : ∀ᵐ w ∂μ, ‖B w‖ ≤ M) :
    MemLp (fun w => B w (X w)) 2 μ := by
  apply hX.of_le_mul hV
  filter_upwards [hB] with w hw
  exact ((B w).le_opNorm (X w)).trans (mul_le_mul_of_nonneg_right hw (norm_nonneg _))

theorem random_operator_memLp_fourth (B : Ω → E →L[ℝ] F) (X : Ω → E)
    (hB : MemLp B 4 μ) (hX : MemLp X 4 μ)
    (hV : AEStronglyMeasurable (fun w => B w (X w)) μ) :
    MemLp (fun w => B w (X w)) 2 μ := by
  apply random_operator_memLp μ B X hV
  have hb := (memLp_four_iff_fourth μ B hB.1).mp hB
  have hx := (memLp_four_iff_fourth μ X hX.1).mp hX
  apply ((hb.add hx).const_mul (1/2:ℝ)).mono'
    (show AEStronglyMeasurable (fun w => ‖B w‖^2 * ‖X w‖^2) μ from
      (hB.1.norm.pow 2).mul (hX.1.norm.pow 2))
  exact ae_of_all μ (fun w => by
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
    simp only [Pi.add_apply]
    nlinarith [sq_nonneg (‖B w‖^2-‖X w‖^2)])

theorem residual_memLp_modulus (R : Ω → F) (X : Ω → E) (ω : ℝ → ℝ)
    (hR : AEStronglyMeasurable R μ)
    (h : Integrable (fun w => (ω ‖X w‖)^2 * ‖X w‖^2) μ)
    (hb : ∀ᵐ w ∂μ, ‖R w‖ ≤ ω ‖X w‖ * ‖X w‖) :
    MemLp R 2 μ := by
  apply (memLp_two_iff_sqnorm μ R hR).mpr
  apply h.mono' (show AEStronglyMeasurable (fun w => ‖R w‖^2) μ from hR.norm.pow 2)
  filter_upwards [hb] with w hw
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) hw 2

theorem residual_memLp_quadratic (R : Ω → F) (X : Ω → E)
    (hR : AEStronglyMeasurable R μ) (hX : MemLp X 4 μ) (C : ℝ)
    (hb : ∀ᵐ w ∂μ, ‖R w‖ ≤ C*‖X w‖^2) :
    MemLp R 2 μ := by
  apply (memLp_two_iff_sqnorm μ R hR).mpr
  have hx := (memLp_four_iff_fourth μ X hX.1).mp hX
  apply (hx.const_mul (C^2)).mono' (show AEStronglyMeasurable (fun w => ‖R w‖^2) μ from hR.norm.pow 2)
  filter_upwards [hb] with w hw
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  calc
    ‖R w‖^2 ≤ (C*‖X w‖^2)^2 := pow_le_pow_left₀ (norm_nonneg _) hw 2
    _ = C^2*‖X w‖^4 := by ring

theorem finite_coordinate_matrix [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (L : E →L[ℝ] F) (x : E) :
    Matrix.mulVec (LinearMap.toMatrix (Module.finBasis ℝ E) (Module.finBasis ℝ F) L.toLinearMap)
        (finiteCoordinates E x) = finiteCoordinates F (L x) := by
  exact LinearMap.toMatrix_mulVec_repr _ _ L.toLinearMap x

theorem coordinate_memLp_iff [FiniteDimensional ℝ E] (X : Ω → E) :
    MemLp X 2 μ ↔ MemLp (fun w => finiteCoordinates E (X w)) 2 μ := by
  constructor
  · exact linear_memLp_two μ (finiteCoordinates E).toContinuousLinearMap X
  · intro h
    simpa using linear_memLp_two μ (finiteCoordinates E).symm.toContinuousLinearMap _ h

theorem pi_memLp_two_iff {I : Type*} [Fintype I] (X : Ω → I → ℝ) :
    MemLp X 2 μ ↔ ∀ i, MemLp (fun w => X w i) 2 μ := by
  classical
  constructor
  · intro h i
    exact linear_memLp_two μ (ContinuousLinearMap.proj i) X h
  · intro h
    have he : X = ∑ i, fun w => Pi.single i (X w i) := by
      funext w j
      simp [Finset.sum_apply, Pi.single_apply]
    rw [he]
    apply memLp_finset_sum'
    intro i hi
    exact linear_memLp_two μ (ContinuousLinearMap.single ℝ (fun _ : I => ℝ) i) _ (h i)

end Lp

section Differential
variable {E F : Type*}
variable [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
variable [CompleteSpace F]
variable [MeasurableSpace E] [BorelSpace E]
variable [MeasurableSpace (E →L[ℝ] F)] [BorelSpace (E →L[ℝ] F)]

def admissiblePairs (U : Set E) : Set (E × E) :=
  {p | MapsTo (A01.segment p.1 p.2) (Icc (0:ℝ) 1) U}

theorem admissiblePairs_open (U : Set E) (ho : IsOpen U) :
    IsOpen (admissiblePairs U) := by
  let s : (E × E) × ℝ → E := fun p => A01.segment p.1.1 p.1.2 p.2
  have hc : Continuous s := by unfold s A01.segment; fun_prop
  apply isOpen_iff_mem_nhds.mpr
  intro p hp
  have hprod : ({p} : Set (E × E)) ×ˢ Icc (0:ℝ) 1 ⊆ s ⁻¹' U := by
    rintro ⟨q,t⟩ ⟨hq,ht⟩
    have he : q = p := hq
    subst q
    exact hp ht
  obtain ⟨V,W,hV,hW,hpV,hIW,hVW⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_Icc (ho.preimage hc) hprod
  apply Filter.mem_of_superset (hV.mem_nhds (hpV (mem_singleton p)))
  intro q hq t ht
  exact hVW (show ((q, t) : (E × E) × ℝ) ∈ V ×ˢ W from ⟨hq, hIW ht⟩)

theorem averageDerivative_continuous (f : E → F) (U : Set E)
    (ho : IsOpen U) (hf : ContDiffOn ℝ 1 f U) :
    Continuous (fun p : admissiblePairs U => A01.averageDerivative f p.1.1 p.1.2) := by
  let D := admissiblePairs U
  let J := Icc (0:ℝ) 1
  letI : CompactSpace J := isCompact_iff_compactSpace.mp isCompact_Icc
  let s : D × J → E := fun p => A01.segment p.1.1.1 p.1.1.2 p.2.val
  have hs : Continuous s := by unfold s A01.segment; fun_prop
  have hd : ContinuousOn (fderiv ℝ f) U :=
    (hf.fderiv_of_isOpen ho (m := 0) (by norm_num)).continuousOn
  let G : D × J → E →L[ℝ] F := fun p => fderiv ℝ f (s p)
  have hG : Continuous G := by
    apply continuous_iff_continuousOn_univ.mpr
    exact hd.comp hs.continuousOn (fun p _ => p.1.2 p.2.2)
  apply Metric.continuous_iff'.mpr
  intro p ε hε
  let W : Set (D × J) := {q | ‖G q - G (p,q.2)‖ < ε/2}
  have hW : IsOpen W := by
    apply isOpen_lt _ continuous_const
    exact (hG.sub (hG.comp (continuous_const.prodMk continuous_snd))).norm
  have hsub : ({p} : Set D) ×ˢ (Set.univ : Set J) ⊆ W := by
    rintro ⟨q,t⟩ ⟨hq,_⟩
    have hq' : q = p := hq
    subst q
    simp [W, hε]
  obtain ⟨V,T,hV,hT,hpV,hJT,hVT⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_univ hW hsub
  filter_upwards [hV.mem_nhds (hpV (mem_singleton p))] with q hq
  let Fp : ℝ → E →L[ℝ] F := fun t => fderiv ℝ f (A01.segment p.1.1 p.1.2 t)
  let Fq : ℝ → E →L[ℝ] F := fun t => fderiv ℝ f (A01.segment q.1.1 q.1.2 t)
  have hpI : IntervalIntegrable Fp volume 0 1 :=
    (A01.derivative_on_segment f U ho hf _ _ p.2).intervalIntegrable_of_Icc (by norm_num)
  have hqI : IntervalIntegrable Fq volume 0 1 :=
    (A01.derivative_on_segment f U ho hf _ _ q.2).intervalIntegrable_of_Icc (by norm_num)
  rw [dist_eq_norm]
  change ‖(∫ t in (0:ℝ)..1, Fq t) - ∫ t in (0:ℝ)..1, Fp t‖ < ε
  rw [← intervalIntegral.integral_sub hqI hpI]
  have hnorm : ‖∫ t in (0:ℝ)..1, Fq t-Fp t‖ ≤ ε/2 * |(1:ℝ)-0| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro t ht
    have ht' : t ∈ J := by
      have ht'' : t ∈ Ioc (0:ℝ) 1 := by simpa [uIoc_of_le (by norm_num : (0:ℝ) ≤ 1)] using ht
      exact ⟨ht''.1.le, ht''.2⟩
    have hb : (q,⟨t,ht'⟩) ∈ W := hVT ⟨hq,hJT (mem_univ _)⟩
    exact le_of_lt (show ‖Fq t-Fp t‖ < ε/2 from hb)
  norm_num at hnorm
  linarith

theorem averageDerivative_measurable (f : E → F) (U : Set E)
    (ho : IsOpen U) (hf : ContDiffOn ℝ 1 f U) :
    Measurable (fun p : admissiblePairs U => A01.averageDerivative f p.1.1 p.1.2) :=
  (averageDerivative_continuous f U ho hf).measurable

end Differential

section OperatorCov
variable {Ω H : Type*} [MeasurableSpace Ω]
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
variable [CompleteSpace H]
variable (μ : Measure Ω) [IsProbabilityMeasure μ]

def vectorCenter (X : Ω → H) (w : Ω) : H := X w - ∫ v, X v ∂μ

theorem vectorCenter_memLp (X : Ω → H) (hX : MemLp X 2 μ) :
    MemLp (vectorCenter μ X) 2 μ :=
  hX.sub (memLp_const (∫ v, X v ∂μ))

def outerOp (u v : H) : H →L[ℝ] H :=
  (innerSL ℝ v).smulRight u

theorem outerOp_apply (u v x : H) : outerOp u v x = ⟪v,x⟫ • u := rfl

theorem outerOp_norm (u v : H) : ‖outerOp u v‖ = ‖u‖ * ‖v‖ := by
  rw [outerOp, ContinuousLinearMap.norm_smulRight_apply, innerSL_apply_norm, mul_comm]

theorem outerOp_add (u v x y : H) :
    outerOp (u+x) (v+y) = outerOp u v + outerOp x y + outerOp u y + outerOp x v := by
  ext z
  simp only [outerOp_apply, ContinuousLinearMap.add_apply, inner_add_left, add_smul, smul_add]
  abel

theorem outerOp_continuous :
    Continuous (fun p : H × H => outerOp p.1 p.2) := by
  change Continuous (fun p : H × H =>
    ContinuousLinearMap.smulRightL ℝ H H (innerSL ℝ p.2) p.1)
  fun_prop

theorem outerOp_integrable (X Y : Ω → H) (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) :
    Integrable (fun w => outerOp (X w) (Y w)) μ := by
  apply (product_integrable_L2 μ hX.norm hY.norm).mono'
    (outerOp_continuous.comp_aestronglyMeasurable (hX.1.prodMk hY.1))
  exact ae_of_all μ (fun w => (outerOp_norm _ _).le)

def covarianceOp (X Y : Ω → H) : H →L[ℝ] H :=
  ∫ w, outerOp (vectorCenter μ X w) (vectorCenter μ Y w) ∂μ

theorem covarianceOp_add (X Y : Ω → H) (hx : MemLp X 2 μ) (hy : MemLp Y 2 μ) :
    covarianceOp μ (X+Y) (X+Y) =
      covarianceOp μ X X + covarianceOp μ Y Y + covarianceOp μ X Y + covarianceOp μ Y X := by
  have hc : vectorCenter μ (X+Y) = vectorCenter μ X + vectorCenter μ Y := by
    funext w
    unfold vectorCenter
    simp only [Pi.add_apply]
    rw [integral_add (hx.integrable one_le_two) (hy.integrable one_le_two)]
    abel
  have hxc := vectorCenter_memLp μ X hx
  have hyc := vectorCenter_memLp μ Y hy
  have hxx := outerOp_integrable μ _ _ hxc hxc
  have hyy := outerOp_integrable μ _ _ hyc hyc
  have hxy := outerOp_integrable μ _ _ hxc hyc
  have hyx := outerOp_integrable μ _ _ hyc hxc
  unfold covarianceOp
  rw [hc]
  simp only [Pi.add_apply, outerOp_add]
  rw [integral_add (show Integrable (fun w => outerOp (vectorCenter μ X w) (vectorCenter μ X w) +
        outerOp (vectorCenter μ Y w) (vectorCenter μ Y w) +
        outerOp (vectorCenter μ X w) (vectorCenter μ Y w)) μ from (hxx.add hyy).add hxy) hyx,
    integral_add (show Integrable (fun w => outerOp (vectorCenter μ X w) (vectorCenter μ X w) +
        outerOp (vectorCenter μ Y w) (vectorCenter μ Y w)) μ from hxx.add hyy) hxy,
    integral_add hxx hyy]

theorem covarianceOp_norm_le (X Y : Ω → H) (hx : MemLp X 2 μ) (hy : MemLp Y 2 μ) :
    ‖covarianceOp μ X Y‖ ≤
      Real.sqrt (∫ w, ‖vectorCenter μ X w‖^2 ∂μ) *
      Real.sqrt (∫ w, ‖vectorCenter μ Y w‖^2 ∂μ) := by
  have hxc := vectorCenter_memLp μ X hx
  have hyc := vectorCenter_memLp μ Y hy
  have hconj : (2:ℝ).HolderConjugate 2 :=
    Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩
  have hb := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μ) hconj
    (ae_of_all μ (fun w => norm_nonneg (vectorCenter μ X w)))
    (ae_of_all μ (fun w => norm_nonneg (vectorCenter μ Y w)))
    (by simpa using hxc.norm) (by simpa using hyc.norm)
  calc
    _ ≤ ∫ w, ‖outerOp (vectorCenter μ X w) (vectorCenter μ Y w)‖ ∂μ :=
      norm_integral_le_integral_norm _
    _ = ∫ w, ‖vectorCenter μ X w‖ * ‖vectorCenter μ Y w‖ ∂μ := by simp_rw [outerOp_norm]
    _ ≤ _ := by simpa [Real.sqrt_eq_rpow, Real.rpow_natCast] using hb

theorem covarianceOp_self_bound (X : Ω → H) (hx : MemLp X 2 μ) :
    ‖covarianceOp μ X X‖ ≤ ∫ w, ‖vectorCenter μ X w‖^2 ∂μ := by
  calc
    _ ≤ ∫ w, ‖outerOp (vectorCenter μ X w) (vectorCenter μ X w)‖ ∂μ :=
      norm_integral_le_integral_norm _
    _ = _ := by simp_rw [outerOp_norm, pow_two]

theorem covariance_remainder_operator_bound (V R : Ω → H)
    (hV : MemLp V 2 μ) (hR : MemLp R 2 μ) :
    ‖covarianceOp μ (V+R) (V+R) - covarianceOp μ V V‖ ≤
      (∫ w, ‖vectorCenter μ R w‖^2 ∂μ) +
      2*Real.sqrt ((∫ w, ‖vectorCenter μ V w‖^2 ∂μ) *
        (∫ w, ‖vectorCenter μ R w‖^2 ∂μ)) := by
  rw [covarianceOp_add μ V R hV hR]
  have he : covarianceOp μ V V + covarianceOp μ R R + covarianceOp μ V R +
      covarianceOp μ R V - covarianceOp μ V V =
      covarianceOp μ R R + covarianceOp μ V R + covarianceOp μ R V := by abel
  rw [he]
  have h1 := covarianceOp_self_bound μ R hR
  have h2 := covarianceOp_norm_le μ V R hV hR
  have h3 := covarianceOp_norm_le μ R V hR hV
  have hp : 0 ≤ ∫ w, ‖vectorCenter μ V w‖^2 ∂μ := integral_nonneg (fun _ => sq_nonneg _)
  rw [Real.sqrt_mul hp]
  calc
    _ ≤ ‖covarianceOp μ R R + covarianceOp μ V R‖ + ‖covarianceOp μ R V‖ := norm_add_le _ _
    _ ≤ (‖covarianceOp μ R R‖ + ‖covarianceOp μ V R‖) + ‖covarianceOp μ R V‖ :=
      add_le_add_right (norm_add_le _ _) _
    _ ≤ _ := by rw [mul_comm] at h3; linarith

-- Matrix entries in any orthonormal basis agree with the earlier cross-covariance.
theorem covarianceOp_entry {I : Type*} [Fintype I]
    (b : OrthonormalBasis I ℝ H) (X Y : Ω → H)
    (hx : MemLp X 2 μ) (hy : MemLp Y 2 μ) (i j : I) :
    ⟪b i, covarianceOp μ X Y (b j)⟫ =
      cov μ (fun w => ⟪b i,X w⟫) (fun w => ⟪b j,Y w⟫) := by
  have hxc := vectorCenter_memLp μ X hx
  have hyc := vectorCenter_memLp μ Y hy
  have hi := outerOp_integrable μ _ _ hxc hyc
  unfold covarianceOp
  rw [ContinuousLinearMap.integral_apply hi]
  rw [← integral_inner (show Integrable
      (fun w => outerOp (vectorCenter μ X w) (vectorCenter μ Y w) (b j)) μ from
      (ContinuousLinearMap.apply ℝ H (b j)).integrable_comp hi) (b i)]
  unfold cov VarianceScaling.center vectorCenter
  rw [integral_inner (hx.integrable one_le_two) (b i),
    integral_inner (hy.integrable one_le_two) (b j)]
  apply integral_congr_ae
  exact ae_of_all μ (fun w => by
    simp only [outerOp_apply, inner_smul_right, inner_sub_right, inner_sub_left]
    rw [real_inner_comm (b j) (Y w), real_inner_comm (b j) (∫ v, Y v ∂μ)]
    ring)

end OperatorCov
end
end LTIntRelease.LTabs.A10
