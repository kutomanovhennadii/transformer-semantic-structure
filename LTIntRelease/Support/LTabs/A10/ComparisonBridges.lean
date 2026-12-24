/- Shared formal support for the paper results.
In the paper: Section 1.6.
Related paper statements: Proposition 92. -/
import LTIntRelease.Support.LTabs.A10.JointBridges
import LTIntRelease.Support.LTabs.A10.Mixtures
import LTIntRelease.Support.LTabs.A10.Configurations

namespace LTIntRelease.LTabs.A10
open MeasureTheory Set Filter
open scoped BigOperators ENNReal
open Classical
open LTIntRelease.Literature.ModernCausal.Stochastic
noncomputable section

section Comparisons
variable {Z A : Type*} [MeasurableSpace Z] [Fintype A]
variable (μ : Measure Z) [IsProbabilityMeasure μ]
variable (p q : Z → A → ℝ)
variable (hp : ∀ z, Normalized (p z)) (hq : ∀ z, Normalized (q z))
variable (hpm : ∀ a, Measurable (fun z => p z a))
variable (hqm : ∀ a, Measurable (fun z => q z a))

include hpm hqm in
theorem tv_measurable :
    Measurable (fun z => tv (p z) (q z)) := by
  unfold tv
  exact (Finset.measurable_sum Finset.univ (fun a _ => ((hpm a).sub (hqm a)).abs)).div_const 2

include hp hq hpm hqm in
theorem tv_integrable :
    Integrable (fun z => tv (p z) (q z)) μ := by
  apply bounded_integrable μ _ (tv_measurable p q hpm hqm) 1
  intro z
  rw [Real.norm_eq_abs, abs_of_nonneg (tv_nonneg _ _)]
  exact tv_le_one _ _ (hp z) (hq z)

include hp hq hpm hqm in
theorem mixture_integrated_bound (b : Z → ℝ) (hb : Integrable b μ)
    (h : ∀ᵐ z ∂μ, tv (p z) (q z) ≤ b z) :
    tv (mixture μ p) (mixture μ q) ≤ ∫ z, b z ∂μ :=
  (mixture_tv μ p q hp hq hpm hqm).trans
    (integral_mono_ae (tv_integrable μ p q hp hq hpm hqm) hb h)

include hp hq hpm hqm in
theorem mixture_sqrt_bound (b : Z → ℝ)
    (hb : Measurable b) (hn : ∀ z, 0 ≤ b z)
    (h : ∀ᵐ z ∂μ, tv (p z) (q z) ≤ min 1 (Real.sqrt (b z))) :
    tv (mixture μ p) (mixture μ q) ≤ ∫ z, min 1 (Real.sqrt (b z)) ∂μ := by
  apply mixture_integrated_bound μ p q hp hq hpm hqm _ _ h
  apply bounded_integrable μ _ (measurable_const.min hb.sqrt) 1
  intro z
  rw [Real.norm_eq_abs, abs_of_nonneg (le_min zero_le_one (Real.sqrt_nonneg _))]
  exact min_le_left _ _

include hp hq hpm hqm in
theorem mixture_sqrt_mean_bound (b : Z → ℝ)
    (hb : Measurable b) (hn : ∀ z, 0 ≤ b z) (hi : Integrable b μ)
    (h : ∀ᵐ z ∂μ, tv (p z) (q z) ≤ Real.sqrt (b z)) :
    tv (mixture μ p) (mixture μ q) ≤ min 1 (Real.sqrt (∫ z, b z ∂μ)) := by
  apply le_min (tv_le_one _ _ (mixture_normalized μ p hp hpm) (mixture_normalized μ q hq hqm))
  let m := ∫ z, b z ∂μ
  have h0 : 0 ≤ m := integral_nonneg hn
  by_cases hm : m = 0
  · have hz := (integral_eq_zero_iff_of_nonneg hn hi).mp hm
    have hh : ∀ᵐ z ∂μ, tv (p z) (q z) ≤ 0 := by
      filter_upwards [h,hz] with z h' hz'
      simpa [show b z = 0 from hz'] using h'
    have hu := mixture_integrated_bound μ p q hp hq hpm hqm (fun _ => 0)
      (integrable_const 0) hh
    simpa [m,hm] using hu
  · let c := Real.sqrt m
    have hc : 0 < c := Real.sqrt_pos.2 (lt_of_le_of_ne h0 (Ne.symm hm))
    have hc2 : c^2 = m := Real.sq_sqrt h0
    have hbound : ∀ᵐ z ∂μ, tv (p z) (q z) ≤ (b z+c^2)/(2*c) := by
      filter_upwards [h] with z hz
      refine hz.trans ?_
      apply (le_div_iff₀ (by positivity : 0 < 2*c)).mpr
      nlinarith [sq_nonneg (Real.sqrt (b z)-c), Real.sq_sqrt (hn z)]
    have hh := mixture_integrated_bound μ p q hp hq hpm hqm _
      ((hi.add (integrable_const (c^2))).div_const (2*c)) hbound
    rw [integral_div, integral_add' hi (integrable_const _)] at hh
    have he : (∫ z, b z ∂μ) + ∫ _ : Z, c^2 ∂μ = m+c^2 := by simp [m]
    rw [he, ← hc2] at hh
    have hh' : (c^2+c^2)/(2*c) = c := by field_simp [hc.ne']; ring
    rwa [hh'] at hh

end Comparisons

section Coupling
variable {Ω A : Type*} [MeasurableSpace Ω] [Fintype A]
variable [MeasurableSpace A] [MeasurableSingletonClass A]
variable (μ : Measure Ω) [IsProbabilityMeasure μ]

theorem finite_event_as_fibers (X : Ω → A) (hx : Measurable X) (E : Finset A) :
    eventMass (configWeight μ X) E = (μ (X ⁻¹' (E : Set A))).toReal := by
  classical
  have he : X ⁻¹' (E : Set A) = ⋃ a ∈ E, configFiber X a := by ext w; simp [configFiber]
  unfold eventMass configWeight
  rw [← ENNReal.toReal_sum (fun a _ => measure_ne_top μ _), he,
    measure_biUnion_finset (fun a ha b hb hab => configFiber_disjoint X hab)
      (fun a _ => configFiber_measurable X hx a)]

theorem finite_coupled_tv (X Y : Ω → A) (hx : Measurable X) (hy : Measurable Y) :
    tv (configWeight μ X) (configWeight μ Y) ≤ (μ {w | X w ≠ Y w}).toReal := by
  have hp : Normalized (configWeight μ X) := ⟨fun _ => ENNReal.toReal_nonneg, configWeight_sum μ X hx⟩
  have hq : Normalized (configWeight μ Y) := ⟨fun _ => ENNReal.toReal_nonneg, configWeight_sum μ Y hy⟩
  obtain ⟨E, he⟩ := tv_attained _ _ hp hq
  have h := coupled_event_bound μ X Y (E : Set A) (hx E.finite_toSet.measurableSet)
    (hy E.finite_toSet.measurableSet)
  rw [← finite_event_as_fibers μ X hx E, ← finite_event_as_fibers μ Y hy E, he,
    abs_of_nonneg (tv_nonneg _ _)] at h
  exact h

theorem agreePrefix_measurable (X Y : Ω → ℕ → A)
    (hx : ∀ t, Measurable (fun w => X w t))
    (hy : ∀ t, Measurable (fun w => Y w t)) (n : ℕ) :
    MeasurableSet (agreePrefix X Y n) := by
  have he : agreePrefix X Y n = ⋂ t : Fin n, {w | X w t.val = Y w t.val} := by
    ext w
    simp only [agreePrefix, mem_setOf_eq, mem_iInter]
    exact ⟨fun h t => h t.val t.isLt, fun h t ht => h ⟨t,ht⟩⟩
  rw [he]
  exact MeasurableSet.iInter (fun t => measurableSet_eq_fun_of_countable (hx t.val) (hy t.val))

/- Paper: Proposition 92 "Total variation through stepwise differences" (Section 1.6). -/
theorem product_nonneg (e : ℕ → ℝ) (he : ∀ t, 0 ≤ e t ∧ e t ≤ 1) (n : ℕ) :
    0 ≤ ∏ t ∈ Finset.range n, (1-e t) :=
  Finset.prod_nonneg (fun t _ => sub_nonneg.mpr (he t).2)

/- Paper: Proposition 92 "Total variation through stepwise differences" (Section 1.6). -/
theorem product_to_sum (e : ℕ → ℝ) (he : ∀ t, 0 ≤ e t ∧ e t ≤ 1) (n : ℕ) :
    1 - ∏ t ∈ Finset.range n, (1-e t) ≤ ∑ t ∈ Finset.range n, e t := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, Finset.sum_range_succ]
    have hle : (∏ t ∈ Finset.range n, (1-e t)) ≤ 1 := by
      exact Finset.prod_le_one (fun t _ => sub_nonneg.mpr (he t).2)
        (fun t _ => by linarith [(he t).1])
    have h := mul_le_mul_of_nonneg_right hle (he n).1
    nlinarith

theorem disagreement_sum_bound (X Y : Ω → ℕ → A)
    (hm : ∀ n, MeasurableSet (agreePrefix X Y n))
    (e : ℕ → ℝ) (he : ∀ t, 0 ≤ e t ∧ e t ≤ 1)
    (hb : ∀ t, (μ (agreePrefix X Y t \ agreePrefix X Y (t+1))).toReal ≤
      e t * (μ (agreePrefix X Y t)).toReal) (n : ℕ) :
    (μ (agreePrefix X Y n)ᶜ).toReal ≤ ∑ t ∈ Finset.range n, e t :=
  (disagreement_product_bound μ X Y hm e he hb n).trans (product_to_sum e he n)

theorem first_difference_conditional (X Y : Ω → ℕ → A) (n : ℕ)
    (f : ℝ) :
    (μ (agreePrefix X Y n)).toReal *
      (if μ (agreePrefix X Y n) = 0 then f else
        (μ (agreePrefix X Y n \ agreePrefix X Y (n+1))).toReal /
          (μ (agreePrefix X Y n)).toReal) =
      (μ (agreePrefix X Y n \ agreePrefix X Y (n+1))).toReal := by
  by_cases h : μ (agreePrefix X Y n) = 0
  · have hz := measure_mono_null (μ := μ)
      (Set.diff_subset : agreePrefix X Y n \ agreePrefix X Y (n+1) ⊆ agreePrefix X Y n) h
    simp [h,hz]
  · have hreal : (μ (agreePrefix X Y n)).toReal ≠ 0 :=
      ENNReal.toReal_ne_zero.mpr ⟨h,measure_ne_top μ _⟩
    simp only [if_neg h]
    field_simp [hreal]

theorem first_difference_stability {H : Type*} [MetricSpace H]
    (X Y : Ω → ℕ → A) (D : H → A) (U V : Ω → H) (n : ℕ)
    (stopMismatch : Set Ω)
    (hD : ∀ w ∈ agreePrefix X Y n, w ∉ stopMismatch →
      X w n = D (U w) ∧ Y w n = D (V w)) :
    μ (agreePrefix X Y n \ agreePrefix X Y (n+1)) ≤
      μ (agreePrefix X Y n ∩ ({w | selectedRadius D (U w) ≤
        ENNReal.ofReal (dist (U w) (V w))} ∪ stopMismatch)) := by
  rw [first_difference_set]
  apply measure_mono
  rintro w ⟨hw,hn⟩
  refine ⟨hw,?_⟩
  by_cases hs : w ∈ stopMismatch
  · exact Or.inr hs
  · left
    by_contra hb
    have hd := hD w hw hs
    have he := stable_choice D (U w) (V w) (lt_of_not_ge hb)
    exact hn (hd.1.trans (he.symm.trans hd.2.symm))

end Coupling

section Geometry
variable {Ω H A : Type*} [MeasurableSpace Ω]
variable [MetricSpace H] [MeasurableSpace H] [OpensMeasurableSpace H]
variable [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]

theorem margin_distance_joint (μ : Measure Ω) (D : H → A) (hD : Measurable D)
    (X Y : Ω → H) (hx : Measurable X) (hy : Measurable Y)
    (hdist : Measurable (fun w => dist (X w) (Y w))) :
    Measurable (fun w => (selectedRadius D (X w), ENNReal.ofReal (dist (X w) (Y w)))) ∧
    (μ.map (fun w => (selectedRadius D (X w), ENNReal.ofReal (dist (X w) (Y w)))))
      {p | p.2 < p.1} = μ {w | ENNReal.ofReal (dist (X w) (Y w)) < selectedRadius D (X w)} := by
  have hm := ((selectedRadius_measurable D hD).comp hx).prodMk hdist.ennreal_ofReal
  refine ⟨hm,?_⟩
  exact Measure.map_apply hm (measurableSet_lt measurable_snd measurable_fst)

theorem sufficient_radius_ae_bound (μ : Measure Ω) (D : H → A) (X Y : Ω → H)
    (R Δ : Ω → ℝ≥0∞)
    (hR : ∀ᵐ w ∂μ, R w ≤ selectedRadius D (X w))
    (hΔ : ∀ᵐ w ∂μ, ENNReal.ofReal (dist (X w) (Y w)) ≤ Δ w) :
    μ {w | D (X w) ≠ D (Y w)} ≤ μ {w | R w ≤ Δ w} := by
  apply measure_mono_ae
  filter_upwards [hR,hΔ] with w hr hd
  intro hw
  by_contra hn
  exact hw (stable_choice D (X w) (Y w) (hd.trans_lt ((lt_of_not_ge hn).trans_le hr))).symm

end Geometry
end
end LTIntRelease.LTabs.A10
