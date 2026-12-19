/- Shared formal support for the paper results. -/
import LTIntRelease.Support.LTabs.A10.Compare
import Mathlib.MeasureTheory.Integral.Layercake

namespace LTIntRelease.LTabs.A10
open MeasureTheory Set
open scoped BigOperators ENNReal
open Classical
open LTIntRelease.Literature.ModernCausal.Stochastic
open LTIntRelease.Literature.ModernCausal.S61
noncomputable section

section Hellinger
variable {Z : Type*} [MeasurableSpace Z] (μ : Measure Z) [IsProbabilityMeasure μ]

theorem sqrt_product_integrable (f g : Z → ℝ)
    (hf : Measurable f) (hg : Measurable g)
    (hf0 : ∀ z, 0 ≤ f z) (hf1 : ∀ z, f z ≤ 1)
    (hg0 : ∀ z, 0 ≤ g z) (hg1 : ∀ z, g z ≤ 1) :
    Integrable (fun z => Real.sqrt (f z) * Real.sqrt (g z)) μ := by
  apply bounded_integrable μ _ (hf.sqrt.mul hg.sqrt) 1
  intro z
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
  calc
    _ ≤ Real.sqrt 1 * Real.sqrt 1 :=
      mul_le_mul (Real.sqrt_le_sqrt (hf1 z)) (Real.sqrt_le_sqrt (hg1 z))
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    _ = 1 := by simp

theorem sqrt_product_mean_le (f g : Z → ℝ)
    (hf : Measurable f) (hg : Measurable g)
    (hf0 : ∀ z, 0 ≤ f z) (hf1 : ∀ z, f z ≤ 1)
    (hg0 : ∀ z, 0 ≤ g z) (hg1 : ∀ z, g z ≤ 1) :
    (∫ z, Real.sqrt (f z) * Real.sqrt (g z) ∂μ) ≤
      Real.sqrt (∫ z, f z ∂μ) * Real.sqrt (∫ z, g z ∂μ) := by
  have hfi : Integrable f μ := bounded_integrable μ f hf 1 (fun z => by
    rw [Real.norm_eq_abs, abs_of_nonneg (hf0 z)]; exact hf1 z)
  have hgi : Integrable g μ := bounded_integrable μ g hg 1 (fun z => by
    rw [Real.norm_eq_abs, abs_of_nonneg (hg0 z)]; exact hg1 z)
  let P := ∫ z, f z ∂μ
  let Q := ∫ z, g z ∂μ
  let R := ∫ z, Real.sqrt (f z) * Real.sqrt (g z) ∂μ
  have hp : 0 ≤ P := integral_nonneg hf0
  have hq : 0 ≤ Q := integral_nonneg hg0
  change R ≤ Real.sqrt P * Real.sqrt Q
  by_cases hpz : P = 0
  · have hzero := (integral_eq_zero_iff_of_nonneg hf0 hfi).mp hpz
    have hr : R = 0 := by
      unfold R
      calc
        _ = ∫ _ : Z, (0:ℝ) ∂μ := integral_congr_ae (by
          filter_upwards [hzero] with z hz
          simp [show f z = 0 from hz])
        _ = 0 := by simp
    simp [hpz, hr]
  by_cases hqz : Q = 0
  · have hzero := (integral_eq_zero_iff_of_nonneg hg0 hgi).mp hqz
    have hr : R = 0 := by
      unfold R
      calc
        _ = ∫ _ : Z, (0:ℝ) ∂μ := integral_congr_ae (by
          filter_upwards [hzero] with z hz
          simp [show g z = 0 from hz])
        _ = 0 := by simp
    simp [hqz, hr]
  let u := Real.sqrt P
  let v := Real.sqrt Q
  have hu : 0 < u := Real.sqrt_pos.2 (lt_of_le_of_ne hp (Ne.symm hpz))
  have hv : 0 < v := Real.sqrt_pos.2 (lt_of_le_of_ne hq (Ne.symm hqz))
  have hu2 : u^2 = P := Real.sq_sqrt hp
  have hv2 : v^2 = Q := Real.sq_sqrt hq
  have hab : ∀ z, 0 ≤ v^2 * f z + u^2 * g z -
      (2*v*u) * (Real.sqrt (f z) * Real.sqrt (g z)) := by
    intro z
    have h := sq_nonneg (v * Real.sqrt (f z) - u * Real.sqrt (g z))
    calc
      0 ≤ (v * Real.sqrt (f z) - u * Real.sqrt (g z))^2 := h
      _ = _ := by rw [sub_sq, mul_pow, mul_pow, Real.sq_sqrt (hf0 z),
          Real.sq_sqrt (hg0 z)]; ring
  have hi : 0 ≤ ∫ z, (v^2 * f z + u^2 * g z -
      (2*v*u) * (Real.sqrt (f z) * Real.sqrt (g z))) ∂μ := integral_nonneg hab
  rw [integral_sub (show Integrable (fun z => v^2 * f z + u^2 * g z) μ from
        (hfi.const_mul _).add (hgi.const_mul _))
      (show Integrable (fun z => (2*v*u) * (Real.sqrt (f z) * Real.sqrt (g z))) μ from
        (sqrt_product_integrable μ f g hf hg hf0 hf1 hg0 hg1).const_mul _),
    integral_add (show Integrable (fun z => v^2 * f z) μ from hfi.const_mul _)
      (show Integrable (fun z => u^2 * g z) μ from hgi.const_mul _),
    integral_const_mul, integral_const_mul, integral_const_mul] at hi
  change 0 ≤ v^2*P + u^2*Q - (2*v*u)*R at hi
  rw [← hu2, ← hv2] at hi
  have hh : 0 ≤ (2*v*u)*(u*v-R) := by
    calc
      0 ≤ v^2*u^2 + u^2*v^2 - (2*v*u)*R := hi
      _ = _ := by ring
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hh (by positivity : 0 < 2*v*u))

theorem mixture_hellinger {A : Type*} [Fintype A]
    (p q : Z → A → ℝ) (hp : ∀ z, Normalized (p z)) (hq : ∀ z, Normalized (q z))
    (hpm : ∀ a, Measurable (fun z => p z a))
    (hqm : ∀ a, Measurable (fun z => q z a)) :
    deficit (mixture μ p) (mixture μ q) ≤ ∫ z, deficit (p z) (q z) ∂μ := by
  have hi (a : A) : Integrable (fun z => Real.sqrt (p z a) * Real.sqrt (q z a)) μ :=
    sqrt_product_integrable μ _ _ (hpm a) (hqm a)
      (fun z => (hp z).1 a) (fun z => normalized_le_one _ (hp z) a)
      (fun z => (hq z).1 a) (fun z => normalized_le_one _ (hq z) a)
  have hb (a : A) : (∫ z, Real.sqrt (p z a) * Real.sqrt (q z a) ∂μ) ≤
      Real.sqrt (mixture μ p a) * Real.sqrt (mixture μ q a) :=
    sqrt_product_mean_le μ _ _ (hpm a) (hqm a)
      (fun z => (hp z).1 a) (fun z => normalized_le_one _ (hp z) a)
      (fun z => (hq z).1 a) (fun z => normalized_le_one _ (hq z) a)
  unfold deficit affinity
  rw [integral_sub (integrable_const _) (integrable_finset_sum _ (fun a _ => hi a)),
    integral_finset_sum _ (fun a _ => hi a)]
  simp only [integral_const, measureReal_univ_eq_one, one_smul]
  exact sub_le_sub_left (Finset.sum_le_sum (fun a _ => hb a)) 1

end Hellinger

section KL
variable {Z A : Type*} [MeasurableSpace Z] [Fintype A]
variable (μ : Measure Z) [IsProbabilityMeasure μ]
variable (p q : Z → A → ℝ)
variable (hp : ∀ z, Normalized (p z)) (hq : ∀ z, Normalized (q z))
variable (hpm : ∀ a, Measurable (fun z => p z a))
variable (hqm : ∀ a, Measurable (fun z => q z a))

theorem kl_term_rescale (x y c : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hc : 0 < c) (hs : x = 0 ↔ y = 0) :
    KL.term x (c*y) = KL.term x y - x*Real.log c := by
  by_cases hz : x = 0
  · simp [KL.term, hz]
  · have hyz : y ≠ 0 := fun h => hz (hs.mpr h)
    have hr : x / (c*y) = (x/y)/c := by rw [div_div, mul_comm c y]
    simp only [KL.term, if_neg hz, hr, Real.log_div (div_ne_zero hz hyz) hc.ne']
    ring

include hpm hqm in
theorem kl_term_measurable (a : A) :
    Measurable (fun z => KL.term (p z a) (q z a)) := by
  unfold KL.term
  exact Measurable.ite (measurableSet_eq_fun (hpm a) measurable_const) measurable_const
    ((hpm a).mul ((hpm a).div (hqm a)).log)

include hp hq hpm hqm in
theorem kl_term_integrable
    (hs : ∀ᵐ z ∂μ, KL.SameSupport (p z) (q z))
    (hi : Integrable (fun z => KL.divergence (p z) (q z)) μ) (a : A) :
    Integrable (fun z => KL.term (p z a) (q z a)) μ := by
  apply (hi.abs.add (integrable_const (Fintype.card A + 1 : ℝ))).mono'
    ((kl_term_measurable p q hpm hqm a).aestronglyMeasurable)
  filter_upwards [hs] with z hz
  have hlow (b : A) : -1 ≤ KL.term (p z b) (q z b) := by
    linarith [KL.term_lower (p z b) (q z b) ((hp z).1 b) ((hq z).1 b) (hz b),
      normalized_le_one _ (hq z) b, (hp z).1 b]
  have hh := Finset.single_le_sum
    (s := Finset.univ) (f := fun b => KL.term (p z b) (q z b)+1)
      (fun b _ => by show 0 ≤ KL.term (p z b) (q z b) + 1; linarith [hlow b]) (Finset.mem_univ a)
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at hh
  change KL.term (p z a) (q z a)+1 ≤ KL.divergence (p z) (q z) + (Fintype.card A : ℝ) at hh
  simp only [Pi.add_apply]
  rw [Real.norm_eq_abs, abs_le]
  constructor
  · linarith [hlow a, abs_nonneg (KL.divergence (p z) (q z)), Nat.cast_nonneg (α := ℝ) (Fintype.card A)]
  · linarith [le_abs_self (KL.divergence (p z) (q z))]

include hp hq hpm hqm in
theorem mixture_kl_term
    (hs : ∀ᵐ z ∂μ, KL.SameSupport (p z) (q z)) (a : A)
    (hi : Integrable (fun z => KL.term (p z a) (q z a)) μ) :
    KL.term (mixture μ p a) (mixture μ q a) ≤
      ∫ z, KL.term (p z a) (q z a) ∂μ := by
  have hpi := mass_integrable μ p hp hpm a
  have hqi := mass_integrable μ q hq hqm a
  let P := mixture μ p a
  let Q := mixture μ q a
  have hP : 0 ≤ P := (mixture_normalized μ p hp hpm).1 a
  have hQ : 0 ≤ Q := (mixture_normalized μ q hq hqm).1 a
  have hPQ : P = 0 ↔ Q = 0 := mixture_sameSupport μ p q hp hq hpm hqm hs a
  by_cases hP0 : P = 0
  · have hz := (integral_eq_zero_iff_of_nonneg (fun z => (hp z).1 a) hpi).mp hP0
    have hzero : (∫ z, KL.term (p z a) (q z a) ∂μ) = 0 := by
      calc
        _ = ∫ _ : Z, (0:ℝ) ∂μ := integral_congr_ae (by
          filter_upwards [hz] with z hz'
          simp [KL.term, show p z a = 0 from hz'])
        _ = 0 := by simp
    change KL.term P Q ≤ _
    rw [hzero]
    simp [KL.term, hP0]
  have hp' : 0 < P := lt_of_le_of_ne hP (Ne.symm hP0)
  have hQ0 : Q ≠ 0 := fun h => hP0 (hPQ.mpr h)
  have hq' : 0 < Q := lt_of_le_of_ne hQ (Ne.symm hQ0)
  let c := P / Q
  have hc : 0 < c := div_pos hp' hq'
  have hineq : ∀ᵐ z ∂μ, p z a - c*q z a + p z a*Real.log c ≤
      KL.term (p z a) (q z a) := by
    filter_upwards [hs] with z hz
    have hsup : p z a = 0 ↔ c*q z a = 0 := by
      rw [mul_eq_zero, or_iff_right hc.ne']; exact hz a
    have h := KL.term_lower (p z a) (c*q z a) ((hp z).1 a)
      (mul_nonneg hc.le ((hq z).1 a)) hsup
    rw [kl_term_rescale _ _ _ ((hp z).1 a) ((hq z).1 a) hc (hz a)] at h
    linarith
  have hbound : (∫ z, (p z a - c * q z a + p z a * Real.log c) ∂μ) ≤
      ∫ z, KL.term (p z a) (q z a) ∂μ :=
    integral_mono_ae ((hpi.sub (hqi.const_mul c)).add (hpi.mul_const (Real.log c))) hi hineq
  rw [integral_add (show Integrable (fun z => p z a - c * q z a) μ from hpi.sub (hqi.const_mul c))
      (show Integrable (fun z => p z a * Real.log c) μ from hpi.mul_const (Real.log c)),
    integral_sub hpi (show Integrable (fun z => c * q z a) μ from hqi.const_mul c),
    integral_const_mul, integral_mul_const] at hbound
  change P - c*Q + P*Real.log c ≤ _ at hbound
  have hcQ : c*Q = P := div_mul_cancel₀ _ hQ0
  rw [hcQ, sub_self, zero_add] at hbound
  simpa [KL.term, P, Q, c, hP0] using hbound

include hp hq hpm hqm in
theorem mixture_kl
    (hs : ∀ᵐ z ∂μ, KL.SameSupport (p z) (q z))
    (hi : Integrable (fun z => KL.divergence (p z) (q z)) μ) :
    KL.divergence (mixture μ p) (mixture μ q) ≤
      ∫ z, KL.divergence (p z) (q z) ∂μ := by
  unfold KL.divergence
  rw [integral_finset_sum Finset.univ (fun a _ =>
    kl_term_integrable μ p q hp hq hpm hqm hs hi a)]
  exact Finset.sum_le_sum (fun a _ => mixture_kl_term μ p q hp hq hpm hqm hs a
    (kl_term_integrable μ p q hp hq hpm hqm hs hi a))

end KL

section DifferentLaw
variable {Z : Type*} [MeasurableSpace Z]
variable (μ ν : Measure Z) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

def measureTV : ℝ := sSup {r : ℝ | ∃ E : Set Z, MeasurableSet E ∧
  r = |(μ E).toReal - (ν E).toReal|}

theorem measureTV_bdd : BddAbove {r : ℝ | ∃ E : Set Z, MeasurableSet E ∧
    r = |(μ E).toReal - (ν E).toReal|} := by
  refine ⟨1, ?_⟩
  rintro r ⟨E, hE, rfl⟩
  have hm := ENNReal.toReal_mono (by norm_num : (1:ℝ≥0∞) ≠ ∞)
    (prob_le_one (μ := μ) (s := E))
  have hn := ENNReal.toReal_mono (by norm_num : (1:ℝ≥0∞) ≠ ∞)
    (prob_le_one (μ := ν) (s := E))
  rw [abs_le]
  simp only [ENNReal.toReal_one] at hm hn
  constructor <;> linarith [ENNReal.toReal_nonneg (a := μ E),
    ENNReal.toReal_nonneg (a := ν E)]

theorem measure_event_le_tv (E : Set Z) (hE : MeasurableSet E) :
    |(μ E).toReal - (ν E).toReal| ≤ measureTV μ ν :=
  le_csSup (measureTV_bdd μ ν) ⟨E, hE, rfl⟩

theorem bounded_test_measureTV (f : Z → ℝ) (hf : Measurable f)
    (hf0 : ∀ z, 0 ≤ f z) (hf1 : ∀ z, f z ≤ 1) :
    |(∫ z, f z ∂μ) - ∫ z, f z ∂ν| ≤ measureTV μ ν := by
  have hiμ := bounded_integrable μ f hf 1 (fun z => by
    rw [Real.norm_eq_abs, abs_of_nonneg (hf0 z)]; exact hf1 z)
  have hiν := bounded_integrable ν f hf 1 (fun z => by
    rw [Real.norm_eq_abs, abs_of_nonneg (hf0 z)]; exact hf1 z)
  let ρ := volume.restrict (Ioc (0:ℝ) 1)
  let u : ℝ → ℝ := fun t => (μ {z | t ≤ f z}).toReal
  let v : ℝ → ℝ := fun t => (ν {z | t ≤ f z}).toReal
  have hρ : ρ Set.univ = 1 := by simp [ρ, Real.volume_Ioc]
  letI : IsProbabilityMeasure ρ := ⟨hρ⟩
  have hu : Antitone u := by
    intro s t h
    exact ENNReal.toReal_mono (measure_ne_top μ _)
      (measure_mono (fun z hz => h.trans hz))
  have hv : Antitone v := by
    intro s t h
    exact ENNReal.toReal_mono (measure_ne_top ν _)
      (measure_mono (fun z hz => h.trans hz))
  have hui : Integrable u ρ := bounded_integrable ρ u hu.measurable 1 (fun t => by
    rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
    simpa [u] using ENNReal.toReal_mono (by norm_num : (1:ℝ≥0∞) ≠ ∞)
      (prob_le_one (μ := μ) (s := {z | t ≤ f z})))
  have hvi : Integrable v ρ := bounded_integrable ρ v hv.measurable 1 (fun t => by
    rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
    simpa [v] using ENNReal.toReal_mono (by norm_num : (1:ℝ≥0∞) ≠ ∞)
      (prob_le_one (μ := ν) (s := {z | t ≤ f z})))
  rw [hiμ.integral_eq_integral_Ioc_meas_le (ae_of_all μ hf0) (ae_of_all μ hf1),
    hiν.integral_eq_integral_Ioc_meas_le (ae_of_all ν hf0) (ae_of_all ν hf1)]
  change |(∫ t, u t ∂ρ) - ∫ t, v t ∂ρ| ≤ _
  rw [← integral_sub hui hvi]
  refine abs_integral_le_integral_abs.trans ?_
  have hh : (∫ t, |u t - v t| ∂ρ) ≤ ∫ _ : ℝ, measureTV μ ν ∂ρ :=
    integral_mono ((hui.sub hvi).abs) (integrable_const _) (fun t =>
      measure_event_le_tv μ ν {z | t ≤ f z} (measurableSet_le measurable_const hf))
  simpa using hh

theorem tv_triangle {A : Type*} [Fintype A] (p q s : A → ℝ) :
    tv p s ≤ tv p q + tv q s := by
  unfold tv
  rw [← add_div, ← Finset.sum_add_distrib]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply Finset.sum_le_sum
  intro a ha
  have h := abs_add_le (p a-q a) (q a-s a)
  rwa [show p a-q a+(q a-s a)=p a-s a by ring] at h

theorem mixture_change_law {A : Type*} [Fintype A]
    (q : Z → A → ℝ) (hq : ∀ z, Normalized (q z))
    (hqm : ∀ a, Measurable (fun z => q z a)) :
    tv (mixture μ q) (mixture ν q) ≤ measureTV μ ν := by
  obtain ⟨E, hE⟩ := tv_attained (mixture μ q) (mixture ν q)
    (mixture_normalized μ q hq hqm) (mixture_normalized ν q hq hqm)
  have hm : Measurable (fun z => eventMass (q z) E) :=
    Finset.measurable_sum _ (fun a _ => hqm a)
  have h0 : ∀ z, 0 ≤ eventMass (q z) E := fun z =>
    Finset.sum_nonneg (fun a _ => (hq z).1 a)
  have h1 : ∀ z, eventMass (q z) E ≤ 1 := by
    intro z
    calc
      _ ≤ ∑ a, q z a := Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.subset_univ E) (fun a _ _ => (hq z).1 a)
      _ = 1 := (hq z).2
  have hb := bounded_test_measureTV μ ν _ hm h0 h1
  unfold eventMass at hb hE
  rw [integral_finset_sum E (fun a _ => mass_integrable μ q hq hqm a),
    integral_finset_sum E (fun a _ => mass_integrable ν q hq hqm a)] at hb
  change |(∑ a ∈ E, mixture μ q a) - ∑ a ∈ E, mixture ν q a| ≤ _ at hb
  rw [hE, abs_of_nonneg (tv_nonneg _ _)] at hb
  exact hb

theorem mixture_two_laws {A : Type*} [Fintype A]
    (p q : Z → A → ℝ) (hp : ∀ z, Normalized (p z)) (hq : ∀ z, Normalized (q z))
    (hpm : ∀ a, Measurable (fun z => p z a))
    (hqm : ∀ a, Measurable (fun z => q z a)) :
    tv (mixture μ p) (mixture ν q) ≤
      (∫ z, tv (p z) (q z) ∂μ) + measureTV μ ν :=
  (tv_triangle _ (mixture μ q) _).trans
    (add_le_add (mixture_tv μ p q hp hq hpm hqm) (mixture_change_law μ ν q hq hqm))

end DifferentLaw
end
end LTIntRelease.LTabs.A10
