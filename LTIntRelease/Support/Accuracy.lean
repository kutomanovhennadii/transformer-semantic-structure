/- Shared formal support for the paper results. -/
import LTIntRelease.Support.Trace

namespace LTIntRelease.Accuracy
open Real Set Filter MeasureTheory
open scoped BigOperators Topology ENNReal

noncomputable def kernel (s t : ℝ) : ℝ := Real.exp (-t) * t^(s-1)
noncomputable def lowerGamma (s x : ℝ) : ℝ := ∫ t in (0:ℝ)..x, kernel s t
noncomputable def gammaCDF (s x : ℝ) : ℝ := lowerGamma s x / Real.Gamma s
noncomputable def gammaTail (s x : ℝ) : ℝ := Real.Gamma s - lowerGamma s x

theorem kernel_pos (s : ℝ) {x : ℝ} (hx : 0 < x) : 0 < kernel s x := by
  unfold kernel
  positivity

theorem kernel_integrable {s : ℝ} (hs : 0 < s) :
    IntegrableOn (kernel s) (Ioi 0) :=
  Real.GammaIntegral_convergent hs

theorem kernel_interval {s a b : ℝ} (hs : 0 < s) (ha : 0 ≤ a) (hab : a ≤ b) :
    IntervalIntegrable (kernel s) volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  exact (kernel_integrable hs).mono_set (fun x hx => lt_of_le_of_lt ha hx.1)

theorem gamma_total {s : ℝ} (hs : 0 < s) :
    (∫ t in Ioi (0 : ℝ), kernel s t) = Real.Gamma s :=
  (Real.Gamma_eq_integral hs).symm

theorem gamma_recurrence {s : ℝ} (hs : 0 < s) :
    Real.Gamma (s+1) = s*Real.Gamma s :=
  Real.Gamma_add_one hs.ne'

theorem lower_zero (s : ℝ) : lowerGamma s 0 = 0 := by simp [lowerGamma]

theorem lower_pos {s x : ℝ} (hs : 0 < s) (hx : 0 < x) :
    0 < lowerGamma s x := by
  exact intervalIntegral.intervalIntegral_pos_of_pos_on
    (kernel_interval hs le_rfl hx.le) (fun t ht => kernel_pos s ht.1) hx

theorem lower_strict {s a b : ℝ} (hs : 0 < s) (ha : 0 ≤ a) (hab : a < b) :
    lowerGamma s a < lowerGamma s b := by
  have hp : 0 < ∫ t in a..b, kernel s t :=
    intervalIntegral.intervalIntegral_pos_of_pos_on (kernel_interval hs ha hab.le)
      (fun t ht => kernel_pos s (lt_of_le_of_lt ha ht.1)) hab
  have he := intervalIntegral.integral_add_adjacent_intervals
    (kernel_interval hs le_rfl ha) (kernel_interval hs ha hab.le)
  unfold lowerGamma
  linarith

theorem lower_nonneg {s x : ℝ} (hs : 0 < s) (hx : 0 ≤ x) :
    0 ≤ lowerGamma s x := by
  rcases eq_or_lt_of_le hx with h | h
  · rw [← h, lower_zero]
  · exact (lower_pos hs h).le

theorem lower_tendsto_total {s : ℝ} (hs : 0 < s) :
    Tendsto (lowerGamma s) atTop (𝓝 (Real.Gamma s)) := by
  rw [← gamma_total hs]
  exact intervalIntegral_tendsto_integral_Ioi 0 (kernel_integrable hs) tendsto_id

theorem lower_lt_total {s x : ℝ} (hs : 0 < s) (hx : 0 ≤ x) :
    lowerGamma s x < Real.Gamma s := by
  have h := lower_strict hs hx (show x < x+1 by linarith)
  have hbound : lowerGamma s (x+1) ≤ Real.Gamma s := by
    apply ge_of_tendsto (lower_tendsto_total hs)
    filter_upwards [eventually_gt_atTop (x+1)] with y hy
    exact (lower_strict hs (by linarith) hy).le
  exact h.trans_le hbound

theorem gammaCDF_bounds {s x : ℝ} (hs : 0 < s) (hx : 0 < x) :
    0 < gammaCDF s x ∧ gammaCDF s x < 1 := by
  unfold gammaCDF
  exact ⟨div_pos (lower_pos hs hx) (Real.Gamma_pos_of_pos hs),
    (div_lt_one (Real.Gamma_pos_of_pos hs)).2 (lower_lt_total hs hx.le)⟩

theorem gammaCDF_strict {s a b : ℝ} (hs : 0 < s) (ha : 0 ≤ a) (hab : a < b) :
    gammaCDF s a < gammaCDF s b :=
  div_lt_div_of_pos_right (lower_strict hs ha hab) (Real.Gamma_pos_of_pos hs)

theorem gammaCDF_tendsto_one {s : ℝ} (hs : 0 < s) :
    Tendsto (gammaCDF s) atTop (𝓝 1) := by
  have h := (lower_tendsto_total hs).div_const (Real.Gamma s)
  simpa [gammaCDF, (Real.Gamma_pos_of_pos hs).ne'] using h

-- The elementary bounds prove the small-x equivalence without assuming a series.
theorem power_integral {s x : ℝ} (hs : 0 < s) (hx : 0 ≤ x) :
    (∫ t : ℝ in (0:ℝ)..x, t^(s-1)) = x^s/s := by
  rw [integral_rpow (Or.inl (by linarith : -1 < s-1))]
  rw [sub_add_cancel, Real.zero_rpow hs.ne', sub_zero]

theorem lower_bounds {s x : ℝ} (hs : 0 < s) (hx : 0 < x) :
    Real.exp (-x)*(x^s/s) ≤ lowerGamma s x ∧ lowerGamma s x ≤ x^s/s := by
  have hp : IntervalIntegrable (fun t : ℝ => t^(s-1)) volume 0 x :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < s-1)
  have hk := kernel_interval hs (show 0 ≤ (0:ℝ) by rfl) hx.le
  constructor
  · rw [← power_integral hs hx.le, ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on_of_le_Ioo hx.le (hp.const_mul _) hk
    intro t ht
    unfold kernel
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith [ht.2]))
      (Real.rpow_nonneg ht.1.le _)
  · rw [← power_integral hs hx.le]
    apply intervalIntegral.integral_mono_on_of_le_Ioo hx.le hk hp
    intro t ht
    unfold kernel
    exact mul_le_of_le_one_left (Real.rpow_nonneg ht.1.le _)
      (Real.exp_le_one_iff.mpr (by linarith [ht.1]))

theorem lower_small_ratio {s : ℝ} (hs : 0 < s) :
    Tendsto (fun x : ℝ => lowerGamma s x / (x^s/s)) (𝓝[>] 0) (𝓝 1) := by
  have he : Tendsto (fun x : ℝ => Real.exp (-x)) (𝓝[>] 0) (𝓝 1) := by
    have h := (Real.continuous_exp.comp continuous_neg).continuousAt (x:= (0:ℝ))
    simpa using h.continuousWithinAt (s:=Ioi 0).tendsto
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' he tendsto_const_nhds ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with x hx
    have hx' : 0 < x := hx
    exact (le_div_iff₀ (show 0 < x^s/s by positivity)).2 (lower_bounds hs hx').1
  · filter_upwards [self_mem_nhdsWithin] with x hx
    have hx' : 0 < x := hx
    exact (div_le_one (show 0 < x^s/s by positivity)).2 (lower_bounds hs hx').2

theorem lower_tendsto_zero {s : ℝ} (hs : 0 < s) :
    Tendsto (lowerGamma s) (𝓝[>] 0) (𝓝 0) := by
  have hp : Tendsto (fun x : ℝ => x^s/s) (𝓝[>] 0) (𝓝 0) := by
    have h := (Real.continuous_rpow_const hs.le).continuousAt (x:=(0:ℝ))
    simpa [Real.zero_rpow hs.ne'] using h.continuousWithinAt (s:=Ioi 0).tendsto.div_const s
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hp ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with x hx
    exact lower_nonneg hs (le_of_lt hx)
  · filter_upwards [self_mem_nhdsWithin] with x hx
    exact (lower_bounds hs hx).2

theorem gammaCDF_tendsto_zero {s : ℝ} (hs : 0 < s) :
    Tendsto (gammaCDF s) (𝓝[>] 0) (𝓝 0) := by
  simpa [gammaCDF] using (lower_tendsto_zero hs).div_const (Real.Gamma s)

theorem gammaCDF_small_ratio {s : ℝ} (hs : 0 < s) :
    Tendsto (fun x : ℝ => gammaCDF s x / (x^s / Real.Gamma (s+1)))
      (𝓝[>] 0) (𝓝 1) := by
  refine (lower_small_ratio hs).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hx' : 0 < x := hx
  unfold gammaCDF
  rw [gamma_recurrence hs]
  field_simp [hs.ne', (Real.Gamma_pos_of_pos hs).ne', (Real.rpow_pos_of_pos hx' s).ne']
  <;> ring

theorem gamma_tail_integral {s x : ℝ} (hs : 0 < s) (hx : 0 ≤ x) :
    gammaTail s x = ∫ t in Ioi x, kernel s t := by
  have h := kernel_integrable hs
  have hsplit : Ioc (0:ℝ) x ∪ Ioi x = Ioi 0 := Ioc_union_Ioi_eq_Ioi hx
  unfold gammaTail lowerGamma
  rw [← gamma_total hs, ← hsplit,
    setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      (h.mono_set (fun t ht => ht.1)) (h.mono_set (fun t ht => lt_of_le_of_lt hx ht))]
  rw [intervalIntegral.integral_of_le hx]
  ring

theorem lower_hasDeriv {s x : ℝ} (hs : 0 < s) (hx : 0 < x) :
    HasDerivAt (lowerGamma s) (kernel s x) x := by
  have hc : ContinuousAt (kernel s) x :=
    (Real.continuous_exp.comp continuous_neg).continuousAt.mul
      (Real.continuousAt_rpow_const x (s-1) (Or.inl hx.ne'))
  exact intervalIntegral.integral_hasDerivAt_right (kernel_interval hs le_rfl hx.le)
    ((show Measurable (kernel s) from
      (Real.measurable_exp.comp measurable_neg).mul (measurable_id.pow_const (s-1))
      ).aestronglyMeasurable.stronglyMeasurableAtFilter) hc

theorem tail_hasDeriv {s x : ℝ} (hs : 0 < s) (hx : 0 < x) :
    HasDerivAt (gammaTail s) (-kernel s x) x := by
  simpa [gammaTail] using (hasDerivAt_const x (Real.Gamma s)).sub (lower_hasDeriv hs hx)

theorem tail_tendsto_zero {s : ℝ} (hs : 0 < s) :
    Tendsto (gammaTail s) atTop (𝓝 0) := by
  have h := (tendsto_const_nhds : Tendsto (fun _ : ℝ => Real.Gamma s) atTop
    (𝓝 (Real.Gamma s))).sub (lower_tendsto_total hs)
  rw [sub_self] at h
  exact h

noncomputable def tailLead (s x : ℝ) : ℝ := x^(s-1)*Real.exp (-x)

theorem tailLead_deriv (s : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (tailLead s) ((s-1)*x^(s-2)*Real.exp (-x) - tailLead s x) x := by
  have h₁ := Real.hasDerivAt_rpow_const (x:=x) (p:=s-1) (Or.inl hx.ne')
  have h₂ := (hasDerivAt_id x).neg.exp
  convert h₁.mul h₂ using 1 <;> simp [tailLead] <;> ring_nf

theorem tailLead_deriv_factor (s : ℝ) {x : ℝ} (hx : 0 < x) :
    (s-1)*x^(s-2)*Real.exp (-x) - tailLead s x =
      tailLead s x * ((s-1)/x-1) := by
  unfold tailLead
  have he : x^(s-1) = x^(s-2)*x := by
    rw [show s - 1 = (s - 2) + 1 by ring, Real.rpow_add_one hx.ne']
  rw [he]
  field_simp [hx.ne'] <;> ring

-- True ratio limit, not merely equality of two zero limits.
theorem gamma_tail_ratio {s : ℝ} (hs : 0 < s) :
    Tendsto (fun x : ℝ => gammaTail s x / tailLead s x) atTop (𝓝 1) := by
  have hd : ∀ᶠ x : ℝ in atTop, HasDerivAt (gammaTail s) (-kernel s x) x :=
    (eventually_gt_atTop 0).mono (fun x hx => tail_hasDeriv hs hx)
  have hg : ∀ᶠ x : ℝ in atTop, HasDerivAt (tailLead s)
      (tailLead s x*((s-1)/x-1)) x := by
    filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
    rw [← tailLead_deriv_factor s hx]
    exact tailLead_deriv s hx
  have hn : ∀ᶠ x : ℝ in atTop, tailLead s x*((s-1)/x-1) ≠ 0 := by
    filter_upwards [eventually_gt_atTop (max 1 s)] with x hx
    have hx' : 0 < x := lt_trans zero_lt_one (lt_of_le_of_lt (le_max_left 1 s) hx)
    have hlt : (s-1)/x < 1 := (div_lt_one hx').2 (by linarith [lt_of_le_of_lt (le_max_right 1 s) hx])
    exact mul_ne_zero (by unfold tailLead; positivity) (sub_ne_zero.mpr hlt.ne)
  have hratio : Tendsto (fun x : ℝ => -kernel s x/(tailLead s x*((s-1)/x-1))) atTop (𝓝 1) := by
    have h : Tendsto (fun x : ℝ => (s-1)/x) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using tendsto_const_nhds.mul (tendsto_inv_atTop_zero (𝕜:=ℝ))
    have h' : Tendsto (fun x : ℝ => 1/(1-(s-1)/x)) atTop (𝓝 1) := by
      have hc : Tendsto (fun _ : ℝ => (1:ℝ)) atTop (𝓝 1) := tendsto_const_nhds
      simpa using (hc.sub h).inv₀ (by norm_num : (1:ℝ)-0 ≠ 0)
    refine h'.congr' ?_
    filter_upwards [eventually_gt_atTop (max 1 s)] with x hx
    have hx' : 0 < x := lt_trans zero_lt_one (lt_of_le_of_lt (le_max_left 1 s) hx)
    have hn' : (s-1)/x ≠ 1 := ((div_lt_one hx').2 (by linarith [lt_of_le_of_lt (le_max_right 1 s) hx])).ne
    have he : tailLead s x ≠ 0 := by unfold tailLead; positivity
    rw [show kernel s x = tailLead s x by unfold kernel tailLead; ring]
    rw [div_eq_div_iff (sub_ne_zero.mpr hn'.symm) (mul_ne_zero he (sub_ne_zero.mpr hn'))]
    ring
  exact HasDerivAt.lhopital_zero_atTop hd hg hn (tail_tendsto_zero hs)
    (show Tendsto (fun x : ℝ => x^(s-1)*Real.exp (-x)) atTop (𝓝 0) by
      simpa [one_mul] using tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (s-1) 1 one_pos) hratio

theorem gammaCDF_tail_ratio {s : ℝ} (hs : 0 < s) :
    Tendsto (fun x : ℝ => (1-gammaCDF s x)/(tailLead s x/Real.Gamma s)) atTop (𝓝 1) := by
  refine (gamma_tail_ratio hs).congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  unfold gammaCDF gammaTail
  have h : tailLead s x ≠ 0 := by unfold tailLead; positivity
  field_simp [h, (Real.Gamma_pos_of_pos hs).ne'] <;> ring

-- (1), (28) and A4: a conditional model, not an architectural theorem.
noncomputable def varianceLaw (sigma alpha c : ℝ) : ℝ := sigma^2*c^(2*alpha)
noncomputable def scaleR (q sigma tau : ℝ) : ℝ := q*sigma^2/tau^2
noncomputable def threshold (q r alpha c : ℝ) : ℝ := q/(2*r*c^(2*alpha))
noncomputable def accuracy (q r alpha c : ℝ) : ℝ := gammaCDF (q/2) (threshold q r alpha c)

theorem threshold_substitution {q sigma tau alpha c : ℝ}
    (hq : 0 < q) (hs : 0 < sigma) (ht : 0 < tau) (hc : 0 < c) :
    tau^2/(2*varianceLaw sigma alpha c) = threshold q (scaleR q sigma tau) alpha c := by
  unfold varianceLaw threshold scaleR
  field_simp [hq.ne', hs.ne', ht.ne', (Real.rpow_pos_of_pos hc (2*alpha)).ne'] <;> ring

theorem scale_invariance {q r alpha c k : ℝ} (hc : 0 < c) (hk : 0 < k) :
    accuracy q (k^(-2*alpha)*r) alpha (k*c) = accuracy q r alpha c := by
  unfold accuracy threshold
  congr 1
  rw [Real.mul_rpow hk.le hc.le, show -2*alpha = -(2*alpha) by ring,
    Real.rpow_neg hk.le]
  have h : k^(2*alpha) ≠ 0 := (Real.rpow_pos_of_pos hk _).ne'
  congr 1
  field_simp [h] <;> ring

theorem accuracy_bounds {q r alpha c : ℝ} (hq : 0 < q) (hr : 0 < r) (hc : 0 < c) :
    0 < accuracy q r alpha c ∧ accuracy q r alpha c < 1 := by
  apply gammaCDF_bounds (by positivity)
  unfold threshold
  positivity

theorem threshold_strict_antitone {q r alpha a b : ℝ}
    (hq : 0 < q) (hr : 0 < r) (hα : 0 < alpha) (ha : 0 < a) (hab : a < b) :
    threshold q r alpha b < threshold q r alpha a := by
  unfold threshold
  apply div_lt_div_of_pos_left hq (by positivity)
  exact mul_lt_mul_of_pos_left (Real.rpow_lt_rpow ha.le hab (by positivity)) (by positivity)

theorem accuracy_strict_antitone {q r alpha a b : ℝ}
    (hq : 0 < q) (hr : 0 < r) (hα : 0 < alpha) (ha : 0 < a) (hab : a < b) :
    accuracy q r alpha b < accuracy q r alpha a := by
  have hb : 0 < b := ha.trans hab
  apply gammaCDF_strict (by positivity) (by unfold threshold; positivity)
    (threshold_strict_antitone hq hr hα ha hab)

theorem threshold_large {q r alpha : ℝ} (hq : 0 < q) (hr : 0 < r) (hα : 0 < alpha) :
    Tendsto (threshold q r alpha) atTop (𝓝[>] 0) := by
  have h : Tendsto (fun c : ℝ => c^(2*alpha)) atTop atTop :=
    tendsto_rpow_atTop (by positivity)
  have h' : Tendsto (threshold q r alpha) atTop (𝓝 0) := by
    have hh : Tendsto (fun c : ℝ => (q/(2*r))*(c^(2*alpha))⁻¹) atTop (𝓝 ((q/(2*r))*0)) :=
      tendsto_const_nhds.mul h.inv_tendsto_atTop
    have hh' : Tendsto (fun c : ℝ => (q/(2*r))*(c^(2*alpha))⁻¹) atTop (𝓝 0) := by simpa using hh
    refine hh'.congr' ?_
    filter_upwards with c
    unfold threshold
    ring
  refine tendsto_nhdsWithin_iff.2 ⟨h', ?_⟩
  filter_upwards [eventually_gt_atTop (0:ℝ)] with c hc
  show 0 < threshold q r alpha c
  unfold threshold
  positivity

theorem threshold_small {q r alpha : ℝ} (hq : 0 < q) (hr : 0 < r) (hα : 0 < alpha) :
    Tendsto (threshold q r alpha) (𝓝[>] 0) atTop := by
  have h : Tendsto (fun c : ℝ => c^(2*alpha)) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have hh := (Real.continuous_rpow_const (show 0 ≤ 2*alpha by positivity)).continuousAt (x:=(0:ℝ))
      simpa [Real.zero_rpow (show 2*alpha ≠ 0 by positivity)] using hh.continuousWithinAt (s:=Ioi 0).tendsto
    · filter_upwards [self_mem_nhdsWithin] with c hc
      exact Real.rpow_pos_of_pos hc _
  have hi := tendsto_inv_nhdsGT_zero.comp h
  refine (tendsto_const_mul_atTop_of_pos (show 0 < q/(2*r) by positivity)).2 hi |>.congr' ?_
  filter_upwards with c
  unfold threshold
  simp only [Function.comp_apply]
  ring

theorem accuracy_large_limit {q r alpha : ℝ} (hq : 0 < q) (hr : 0 < r) (hα : 0 < alpha) :
    Tendsto (accuracy q r alpha) atTop (𝓝 0) :=
  (gammaCDF_tendsto_zero (show 0 < q/2 by positivity)).comp (threshold_large hq hr hα)

theorem accuracy_small_limit {q r alpha : ℝ} (hq : 0 < q) (hr : 0 < r) (hα : 0 < alpha) :
    Tendsto (accuracy q r alpha) (𝓝[>] 0) (𝓝 1) :=
  (gammaCDF_tendsto_one (show 0 < q/2 by positivity)).comp (threshold_small hq hr hα)

noncomputable def largeLead (q r alpha c : ℝ) : ℝ :=
  (q/(2*r))^(q/2)*c^(-alpha*q)/Real.Gamma (q/2+1)

theorem largeLead_identity {q r alpha c : ℝ} (hq : 0 < q) (hr : 0 < r) (hc : 0 < c) :
    (threshold q r alpha c)^(q/2)/Real.Gamma (q/2+1) = largeLead q r alpha c := by
  unfold largeLead threshold
  rw [show q/(2*r*c^(2*alpha)) = (q/(2*r))*(c^(2*alpha))⁻¹ by ring]
  rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_neg hc.le,
    ← Real.rpow_mul hc.le]
  congr 2 <;> ring

theorem accuracy_large_ratio {q r alpha : ℝ} (hq : 0 < q) (hr : 0 < r) (hα : 0 < alpha) :
    Tendsto (fun c => accuracy q r alpha c / largeLead q r alpha c) atTop (𝓝 1) := by
  have h := (gammaCDF_small_ratio (show 0 < q/2 by positivity)).comp (threshold_large hq hr hα)
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with c hc
  exact congrArg (fun x => accuracy q r alpha c / x) (largeLead_identity hq hr hc)

theorem accuracy_small_ratio {q r alpha : ℝ} (hq : 0 < q) (hr : 0 < r) (hα : 0 < alpha) :
    Tendsto (fun c => (1-accuracy q r alpha c) /
      (tailLead (q/2) (threshold q r alpha c)/Real.Gamma (q/2))) (𝓝[>] 0) (𝓝 1) :=
  (gammaCDF_tail_ratio (show 0 < q/2 by positivity)).comp (threshold_small hq hr hα)

-- P-003: the power printed in §2.5 is not the one in (29).
theorem exponents_differ {q alpha : ℝ} (hq : 0 < q) (ha : 0 < alpha) :
    -alpha*q ≠ -2*alpha*q := by nlinarith [mul_pos ha hq]

theorem incorrect_lead_ratio_diverges {q r alpha : ℝ} (hq : 0 < q) (hr : 0 < r) (ha : 0 < alpha) :
    Tendsto (fun c : ℝ => accuracy q r alpha c /
      ((q/(2*r))^(q/2)*c^(-2*alpha*q)/Real.Gamma (q/2+1))) atTop atTop := by
  have h := accuracy_large_ratio hq hr ha
  have hp := tendsto_rpow_atTop (mul_pos ha hq)
  have ht : Tendsto (fun c : ℝ => (accuracy q r alpha c / largeLead q r alpha c)*c^(alpha*q)) atTop atTop :=
    h.pos_mul_atTop one_pos hp
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with c hc
  unfold largeLead
  have hN : 0 < c^(-alpha*q) := Real.rpow_pos_of_pos hc _
  have hP : c^(alpha*q) = (c^(-alpha*q))⁻¹ := by
    rw [← Real.rpow_neg hc.le]; congr 1; ring
  have h1 : c^(-2*alpha*q) = c^(-alpha*q) * c^(-alpha*q) := by
    rw [← Real.rpow_add hc]; congr 1; ring
  have hK : 0 < (q/(2*r))^(q/2) := Real.rpow_pos_of_pos (by positivity) _
  have hG : 0 < Real.Gamma (q/2+1) := Real.Gamma_pos_of_pos (by positivity)
  rw [hP, h1]
  field_simp [hN.ne', hK.ne', hG.ne']
  ring_nf
  simp

end LTIntRelease.Accuracy
