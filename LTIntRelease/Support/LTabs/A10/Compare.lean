/- Shared formal support for the paper results. -/
import LTIntRelease.Support.LTabs.A10.Paths
import LTIntRelease.Support.LTabs.A10.Decisions
import LTIntRelease.Support.Literature.ModernS61KLTree

namespace LTIntRelease.LTabs.A10
open MeasureTheory Set
open scoped BigOperators ENNReal
open Classical
open LTIntRelease.Literature.ModernCausal.Stochastic
open LTIntRelease.Literature.ModernCausal.S61
noncomputable section

def tv {A : Type*} [Fintype A] (p q : A → ℝ) : ℝ :=
  (∑ a, |p a - q a|) / 2

theorem tv_symm {A : Type*} [Fintype A] (p q : A → ℝ) :
    tv p q = tv q p := by
  unfold tv
  simp_rw [abs_sub_comm]

theorem tv_nonneg {A : Type*} [Fintype A] (p q : A → ℝ) :
    0 ≤ tv p q := div_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) (by norm_num)

theorem tv_le_one {A : Type*} [Fintype A] (p q : A → ℝ)
    (hp : Normalized p) (hq : Normalized q) : tv p q ≤ 1 := by
  have h : (∑ a, |p a - q a|) ≤ ∑ a, (p a + q a) := by
    apply Finset.sum_le_sum
    intro a ha
    rw [abs_le]
    constructor <;> linarith [hp.1 a, hq.1 a]
  rw [Finset.sum_add_distrib, hp.2, hq.2] at h
  unfold tv
  linarith

theorem tv_positive_part {A : Type*} [Fintype A] (p q : A → ℝ)
    (hp : Normalized p) (hq : Normalized q) :
    tv p q = ∑ a, max (p a - q a) 0 := by
  have h : ∀ a, |p a - q a| = 2 * max (p a - q a) 0 - (p a - q a) := by
    intro a
    by_cases h : 0 ≤ p a - q a
    · rw [abs_of_nonneg h, max_eq_left h]
      ring
    · have hl := le_of_not_ge h
      rw [abs_of_nonpos hl, max_eq_right hl]
      ring
  unfold tv
  simp_rw [h]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, hp.2, hq.2]
  ring

theorem event_signed_le_tv {A : Type*} [Fintype A] (p q : A → ℝ)
    (hp : Normalized p) (hq : Normalized q) (E : Finset A) :
    eventMass p E - eventMass q E ≤ tv p q := by
  rw [tv_positive_part p q hp hq]
  unfold eventMass
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ a ∈ E, max (p a - q a) 0 :=
      Finset.sum_le_sum (fun a _ => le_max_left _ _)
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ E)
      (fun a _ _ => le_max_right _ _)

theorem event_le_tv {A : Type*} [Fintype A] (p q : A → ℝ)
    (hp : Normalized p) (hq : Normalized q) (E : Finset A) :
    |eventMass p E - eventMass q E| ≤ tv p q := by
  rw [abs_le]
  constructor
  · have h := event_signed_le_tv q p hq hp E
    rw [tv_symm q p] at h
    linarith
  · exact event_signed_le_tv p q hp hq E

theorem tv_attained {A : Type*} [Fintype A] (p q : A → ℝ)
    (hp : Normalized p) (hq : Normalized q) :
    ∃ E : Finset A, eventMass p E - eventMass q E = tv p q := by
  classical
  refine ⟨Finset.univ.filter (fun a => q a ≤ p a), ?_⟩
  unfold eventMass
  rw [← Finset.sum_sub_distrib, tv_positive_part p q hp hq, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro a ha
  by_cases h : q a ≤ p a
  · simp [h, max_eq_left (sub_nonneg.mpr h)]
  · simp [h, max_eq_right (sub_nonpos.mpr (le_of_not_ge h))]

theorem tv_hellinger {A : Type*} [Fintype A] (p q : A → ℝ)
    (hp : Normalized p) (hq : Normalized q) :
    tv p q ≤ Real.sqrt (2 * deficit p q) := by
  obtain ⟨E, he⟩ := tv_attained p q hp hq
  simpa [he, abs_of_nonneg (tv_nonneg p q)] using
    event_difference_bound p q hp hq E

theorem tv_pinsker {A : Type*} [Fintype A] (p q : A → ℝ)
    (hp : Normalized p) (hq : Normalized q) (hs : KL.SameSupport p q) :
    tv p q ≤ Real.sqrt (KL.divergence p q / 2) := by
  obtain ⟨E, he⟩ := tv_attained p q hp hq
  simpa [he, abs_of_nonneg (tv_nonneg p q)] using
    KL.event_pinsker p q hp hq hs E

local instance comparePathFintype {A : Type*} [Fintype A] (n : ℕ) : Fintype (Path A n) :=
  pathFintype A n

theorem path_tv_hellinger {A : Type*} [Fintype A]
    (p q : LTIntRelease.Literature.ModernCausal.Stochastic.Kernel A)
    (hp : NormalKernel p) (hq : NormalKernel q)
    (e : ℕ → ℝ) (he : ∀ t, 0 ≤ e t)
    (hs : ∀ h, deficit (p h) (q h) ≤ e h.length) (n : ℕ) (h : List A) :
    tv (pathMass p n h) (pathMass q n h) ≤
      min 1 (Real.sqrt (2 * ∑ t ∈ Finset.range n, e (h.length+t))) := by
  apply le_min (tv_le_one _ _ (pathMass_normalized p hp n h)
    (pathMass_normalized q hq n h))
  refine (tv_hellinger _ _ (pathMass_normalized p hp n h)
    (pathMass_normalized q hq n h)).trans (Real.sqrt_le_sqrt ?_)
  exact mul_le_mul_of_nonneg_left (path_deficit_bound p q hp hq e he hs n h) (by norm_num)

theorem path_tv_kl {A : Type*} [Fintype A]
    (p q : LTIntRelease.Literature.ModernCausal.Stochastic.Kernel A)
    (hp : NormalKernel p) (hq : NormalKernel q) (hs : KLTree.KernelSupport p q)
    (e : ℕ → ℝ) (he : ∀ t, 0 ≤ e t)
    (hb : ∀ h, KL.divergence (p h) (q h) ≤ e h.length) (n : ℕ) (h : List A) :
    tv (pathMass p n h) (pathMass q n h) ≤
      min 1 (Real.sqrt ((∑ t ∈ Finset.range n, e (h.length+t))/2)) := by
  apply le_min (tv_le_one _ _ (pathMass_normalized p hp n h)
    (pathMass_normalized q hq n h))
  refine (tv_pinsker _ _ (pathMass_normalized p hp n h)
    (pathMass_normalized q hq n h) (KLTree.path_support p q hs n h)).trans
      (Real.sqrt_le_sqrt ?_)
  exact div_le_div_of_nonneg_right (KLTree.path_kl_bound p q hp hq hs e he hb n h) (by norm_num)

section Mix
variable {Z A : Type*} [MeasurableSpace Z] [Fintype A]
variable (μ : Measure Z) [IsProbabilityMeasure μ]
variable (p q : Z → A → ℝ)
variable (hp : ∀ z, Normalized (p z)) (hq : ∀ z, Normalized (q z))
variable (hpm : ∀ a, Measurable (fun z => p z a))
variable (hqm : ∀ a, Measurable (fun z => q z a))

include hp hq hpm hqm in
theorem mixture_tv :
    tv (mixture μ p) (mixture μ q) ≤ ∫ z, tv (p z) (q z) ∂μ := by
  unfold tv mixture
  simp_rw [← integral_sub (mass_integrable μ p hp hpm _)
    (mass_integrable μ q hq hqm _)]
  rw [integral_div, integral_finset_sum Finset.univ
    (fun a _ => (show Integrable (fun z => |p z a - q z a|) μ from
      ((mass_integrable μ p hp hpm a).sub (mass_integrable μ q hq hqm a)).abs))]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  exact Finset.sum_le_sum (fun a ha => abs_integral_le_integral_abs)

include hp hq hpm hqm in
theorem mixture_sameSupport (hs : ∀ᵐ z ∂μ, KL.SameSupport (p z) (q z)) :
    KL.SameSupport (mixture μ p) (mixture μ q) := by
  intro a
  unfold mixture
  rw [integral_eq_zero_iff_of_nonneg_ae (ae_of_all μ (fun z => (hp z).1 a))
      (mass_integrable μ p hp hpm a),
    integral_eq_zero_iff_of_nonneg_ae (ae_of_all μ (fun z => (hq z).1 a))
      (mass_integrable μ q hq hqm a)]
  constructor
  · intro h
    filter_upwards [h, hs] with z hz hs'
    exact (hs' a).mp hz
  · intro h
    filter_upwards [h, hs] with z hz hs'
    exact (hs' a).mpr hz

end Mix

section Coupling
variable {Ω A : Type*} [MeasurableSpace Ω]
variable (μ : Measure Ω) [IsProbabilityMeasure μ]

theorem coupled_event_bound (X Y : Ω → A) (E : Set A)
    (hx : MeasurableSet (X ⁻¹' E)) (hy : MeasurableSet (Y ⁻¹' E)) :
    |(μ (X ⁻¹' E)).toReal - (μ (Y ⁻¹' E)).toReal| ≤
      (μ {w | X w ≠ Y w}).toReal := by
  let U := X ⁻¹' E
  let V := Y ⁻¹' E
  have hU : U \ V ⊆ {w | X w ≠ Y w} := by
    intro w hw he
    exact hw.2 (by simpa [U, V, he] using hw.1)
  have hV : V \ U ⊆ {w | X w ≠ Y w} := by
    intro w hw he
    exact hw.2 (by simpa [U, V, he] using hw.1)
  have h1 := measure_inter_add_diff (μ := μ) U hy
  have h2 := measure_inter_add_diff (μ := μ) V hx
  rw [Set.inter_comm V U] at h2
  have hr1 := congrArg ENNReal.toReal h1
  have hr2 := congrArg ENNReal.toReal h2
  rw [ENNReal.toReal_add (measure_ne_top μ _) (measure_ne_top μ _)] at hr1 hr2
  have b1 := ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono hU)
  have b2 := ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono hV)
  rw [abs_le]
  change - (μ {w | X w ≠ Y w}).toReal ≤ (μ U).toReal - (μ V).toReal ∧
    (μ U).toReal - (μ V).toReal ≤ (μ {w | X w ≠ Y w}).toReal
  constructor <;> linarith [ENNReal.toReal_nonneg (a := μ (U \ V)),
    ENNReal.toReal_nonneg (a := μ (V \ U))]

def agreePrefix (X Y : Ω → ℕ → A) (n : ℕ) : Set Ω :=
  {w | ∀ t < n, X w t = Y w t}

theorem agreePrefix_zero (X Y : Ω → ℕ → A) :
    agreePrefix X Y 0 = Set.univ := by ext w; simp [agreePrefix]

theorem agreePrefix_antitone (X Y : Ω → ℕ → A) :
    Antitone (agreePrefix X Y) := by
  intro m n h w hw t ht
  exact hw t (lt_of_lt_of_le ht h)

theorem first_difference_set (X Y : Ω → ℕ → A) (n : ℕ) :
    agreePrefix X Y n \ agreePrefix X Y (n+1) =
      agreePrefix X Y n ∩ {w | X w n ≠ Y w n} := by
  ext w
  constructor
  · rintro ⟨hw, hn⟩
    refine ⟨hw, ?_⟩
    intro he
    apply hn
    intro t ht
    by_cases h : t = n
    · simpa [h] using he
    · exact hw t (by omega)
  · rintro ⟨hw, hn⟩
    refine ⟨hw, ?_⟩
    intro h
    exact hn (h n (by omega))

theorem first_difference_disjoint (X Y : Ω → ℕ → A) {m n : ℕ}
    (hmn : m ≠ n) :
    Disjoint (agreePrefix X Y m \ agreePrefix X Y (m+1))
      (agreePrefix X Y n \ agreePrefix X Y (n+1)) := by
  rw [Set.disjoint_left]
  intro w hw hv
  rcases lt_or_gt_of_ne hmn with h | h
  · exact hw.2 (agreePrefix_antitone X Y (by omega : m+1 ≤ n) hv.1)
  · exact hv.2 (agreePrefix_antitone X Y (by omega : n+1 ≤ m) hw.1)

theorem first_difference_mass (X Y : Ω → ℕ → A)
    (hm : ∀ n, MeasurableSet (agreePrefix X Y n)) (n : ℕ) :
    (μ (agreePrefix X Y n)).toReal +
      ∑ t ∈ Finset.range n,
        (μ (agreePrefix X Y t \ agreePrefix X Y (t+1))).toReal = 1 := by
  induction n with
  | zero => simp [agreePrefix_zero]
  | succ n ih =>
    have h := measure_inter_add_diff (μ := μ)
      (agreePrefix X Y n) (hm (n+1))
    rw [Set.inter_eq_right.mpr (agreePrefix_antitone X Y (by omega : n ≤ n+1))] at h
    have hr := congrArg ENNReal.toReal h
    rw [ENNReal.toReal_add (measure_ne_top μ _) (measure_ne_top μ _)] at hr
    rw [Finset.sum_range_succ]
    linarith

theorem survival_product (s e : ℕ → ℝ) (h0 : s 0 = 1)
    (he : ∀ t, 0 ≤ e t ∧ e t ≤ 1)
    (hs : ∀ t, (1-e t)*s t ≤ s (t+1)) (n : ℕ) :
    (∏ t ∈ Finset.range n, (1-e t)) ≤ s n := by
  induction n with
  | zero => simp [h0]
  | succ n ih =>
    rw [Finset.prod_range_succ]
    calc
      _ ≤ s n * (1-e n) := mul_le_mul_of_nonneg_right ih (sub_nonneg.mpr (he n).2)
      _ ≤ _ := by simpa [mul_comm] using hs n

theorem disagreement_product_bound (X Y : Ω → ℕ → A)
    (hm : ∀ n, MeasurableSet (agreePrefix X Y n))
    (e : ℕ → ℝ) (he : ∀ t, 0 ≤ e t ∧ e t ≤ 1)
    (hb : ∀ t, (μ (agreePrefix X Y t \ agreePrefix X Y (t+1))).toReal ≤
      e t * (μ (agreePrefix X Y t)).toReal) (n : ℕ) :
    (μ (agreePrefix X Y n)ᶜ).toReal ≤
      1 - ∏ t ∈ Finset.range n, (1-e t) := by
  let s := fun t => (μ (agreePrefix X Y t)).toReal
  have hstep : ∀ t, (1-e t)*s t ≤ s (t+1) := by
    intro t
    have h := measure_inter_add_diff (μ := μ)
      (agreePrefix X Y t) (hm (t+1))
    rw [Set.inter_eq_right.mpr (agreePrefix_antitone X Y (by omega : t ≤ t+1))] at h
    have hr := congrArg ENNReal.toReal h
    rw [ENNReal.toReal_add (measure_ne_top μ _) (measure_ne_top μ _)] at hr
    dsimp [s]
    nlinarith [hb t]
  have hp := survival_product s e (by simp [s, agreePrefix_zero]) he hstep n
  have hc := measure_add_measure_compl (μ := μ) (hm n)
  have hr := congrArg ENNReal.toReal hc
  rw [ENNReal.toReal_add (measure_ne_top μ _) (measure_ne_top μ _), measure_univ,
    ENNReal.toReal_one] at hr
  dsimp [s] at hp
  linarith

end Coupling
end
end LTIntRelease.LTabs.A10
