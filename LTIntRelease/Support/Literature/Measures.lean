/- Shared formal support for the paper results. -/
import LTIntRelease.Support.Literature.Basic

namespace LTIntRelease.Literature
open MeasureTheory Filter Set
open scoped BigOperators Topology ENNReal
open LTIntRelease

noncomputable section

section Integral
variable {Y : Type*} [MeasurableSpace Y]

def normalizedIntegral (μ : Measure Y) (k v : Y → ℝ) : ℝ :=
  (∫ y, k y * v y ∂μ) / (∫ y, k y ∂μ)

def attentionDensity (μ : Measure Y) (k : Y → ℝ) (y : Y) : ℝ :=
  k y / (∫ z, k z ∂μ)

-- Real-valued coordinate of a cross-attention head. X and Y may differ.
def continuumAttention {X : Type*} (μ : Measure Y)
    (score : X → Y → ℝ) (value : Y → ℝ) (x : X) : ℝ :=
  normalizedIntegral μ (fun y => Real.exp (score x y)) value

theorem bounded_integrable (μ : Measure Y) [IsFiniteMeasure μ]
    {f : Y → ℝ} (hf : Measurable f) (M : ℝ)
    (h : ∀ y, |f y| ≤ M) : Integrable f μ := by
  exact (integrable_const M).mono' hf.aestronglyMeasurable
    (ae_of_all _ (fun y => by simpa [Real.norm_eq_abs] using h y))

theorem finite_integral_bounds (μ : Measure Y) [IsFiniteMeasure μ]
    {f : Y → ℝ} (hf : Integrable f μ) (L U : ℝ)
    (hl : ∀ y, L ≤ f y) (hu : ∀ y, f y ≤ U) :
    L * μ.real Set.univ ≤ (∫ y, f y ∂μ) ∧
      (∫ y, f y ∂μ) ≤ U * μ.real Set.univ := by
  constructor
  · simpa [integral_const, measureReal_def, smul_eq_mul, mul_comm] using
      (integral_mono (integrable_const L) hf hl)
  · simpa [integral_const, measureReal_def, smul_eq_mul, mul_comm] using
      (integral_mono hf (integrable_const U) hu)

theorem denominator_pos (μ : Measure Y) [IsFiniteMeasure μ]
    (hm : 0 < μ.real Set.univ) {k : Y → ℝ} (hk : Integrable k μ)
    (L : ℝ) (hL : 0 < L) (hl : ∀ y, L ≤ k y) :
    0 < ∫ y, k y ∂μ := by
  have h := integral_mono (integrable_const L) hk hl
  have h' : L * μ.real Set.univ ≤ ∫ y, k y ∂μ := by
    simpa [integral_const, measureReal_def, smul_eq_mul, mul_comm] using h
  exact lt_of_lt_of_le (mul_pos hL hm) h'

theorem density_integral_one (μ : Measure Y) (k : Y → ℝ)
    (hk : 0 < ∫ y, k y ∂μ) :
    (∫ y, attentionDensity μ k y ∂μ) = 1 := by
  unfold attentionDensity
  rw [integral_div, div_self (ne_of_gt hk)]

theorem density_nonneg (μ : Measure Y) (k : Y → ℝ)
    (hk : 0 < ∫ y, k y ∂μ) (h : ∀ y, 0 ≤ k y) (y : Y) :
    0 ≤ attentionDensity μ k y := div_nonneg (h y) hk.le

theorem normalized_constant (μ : Measure Y) (k : Y → ℝ)
    (hk : 0 < ∫ y, k y ∂μ) (v : ℝ) :
    normalizedIntegral μ k (fun _ => v) = v := by
  unfold normalizedIntegral
  have he : (fun y => k y * v) = fun y => v * k y := by funext y; ring
  rw [he, integral_const_mul]
  field_simp [ne_of_gt hk]

theorem normalized_abs_bound (μ : Measure Y) {k v : Y → ℝ}
    (hk : Integrable k μ) (hkv : Integrable (fun y => k y * v y) μ)
    (hp : 0 < ∫ y, k y ∂μ) (hkn : ∀ y, 0 ≤ k y)
    (W : ℝ) (hv : ∀ y, |v y| ≤ W) :
    |normalizedIntegral μ k v| ≤ W := by
  have hlo : (∫ y, (-W)*k y ∂μ) ≤ ∫ y, k y*v y ∂μ := by
    apply integral_mono (hk.const_mul (-W)) hkv
    intro y
    have hh := mul_le_mul_of_nonneg_left (abs_le.mp (hv y)).1 (hkn y)
    simpa [mul_comm] using hh
  have hhi : (∫ y, k y*v y ∂μ) ≤ ∫ y, W*k y ∂μ := by
    apply integral_mono hkv (hk.const_mul W)
    intro y
    have hh := mul_le_mul_of_nonneg_left (abs_le.mp (hv y)).2 (hkn y)
    simpa [mul_comm] using hh
  rw [integral_const_mul] at hlo hhi
  unfold normalizedIntegral
  exact abs_le.mpr ⟨(le_div_iff₀ hp).2 hlo, (div_le_iff₀ hp).2 hhi⟩

theorem normalized_scale (μ : Measure Y) (r : ℝ≥0∞)
    (hr : r.toReal ≠ 0) (k v : Y → ℝ) :
    normalizedIntegral (r • μ) k v = normalizedIntegral μ k v := by
  unfold normalizedIntegral
  simp only [integral_smul_measure, smul_eq_mul]
  by_cases h : (∫ y, k y ∂μ) = 0
  · simp [h]
  · field_simp [hr, h] <;> ring

theorem zero_scores_mean (μ : Measure Y) [IsProbabilityMeasure μ]
    {X : Type*} (v : Y → ℝ) (x : X) :
    continuumAttention μ (fun _ _ => 0) v x = ∫ y, v y ∂μ := by
  simp [continuumAttention, normalizedIntegral]

theorem prob_integral_bounds (μ : Measure Y) [IsProbabilityMeasure μ]
    {f : Y → ℝ} (hf : Integrable f μ) (L U : ℝ)
    (hl : ∀ y, L ≤ f y) (hu : ∀ y, f y ≤ U) :
    L ≤ (∫ y, f y ∂μ) ∧ (∫ y, f y ∂μ) ≤ U := by
  constructor
  · simpa using integral_mono (integrable_const L) hf hl
  · simpa using integral_mono hf (integrable_const U) hu

theorem prob_integral_difference (μ : Measure Y) [IsProbabilityMeasure μ]
    {f g : Y → ℝ} (hf : Integrable f μ) (hg : Integrable g μ)
    (ε : ℝ) (h : ∀ y, |f y-g y| ≤ ε) :
    |(∫ y, f y ∂μ)-(∫ y, g y ∂μ)| ≤ ε := by
  have hh := prob_integral_bounds μ (hf.sub hg) (-ε) ε
    (fun y => (abs_le.mp (h y)).1) (fun y => (abs_le.mp (h y)).2)
  simp only [Pi.sub_apply] at hh
  rw [integral_sub hf hg] at hh
  exact abs_le.mpr hh

theorem score_exp_bounds (C z : ℝ) (hz : |z| ≤ C) :
    Real.exp (-C) ≤ Real.exp z ∧ Real.exp z ≤ Real.exp C :=
  ⟨Real.exp_le_exp.mpr (abs_le.mp hz).1, Real.exp_le_exp.mpr (abs_le.mp hz).2⟩

theorem integral_pushforward {Z : Type*} [MeasurableSpace Z]
    (μ : Measure Y) (v : Y → Z) (hv : Measurable v)
    (f : Z → ℝ) (hf : Measurable f) :
    (∫ z, f z ∂Measure.map v μ) = ∫ y, f (v y) ∂μ := by
  exact integral_map_of_stronglyMeasurable hv hf.stronglyMeasurable

theorem ratio_limit {ι : Type*} {l : Filter ι} {a b : ι → ℝ}
    {A B : ℝ} (ha : Tendsto a l (𝓝 A)) (hb : Tendsto b l (𝓝 B))
    (hB : B ≠ 0) : Tendsto (fun i => a i / b i) l (𝓝 (A/B)) :=
  ha.div hb hB

end Integral

section Empirical
variable {Y : Type*} [MeasurableSpace Y] [MeasurableSingletonClass Y]
variable {I : Type}

def diracSum (s : Finset I) (y : I → Y) : Measure Y :=
  ∑ i ∈ s, Measure.dirac (y i)

def empiricalMeasure (s : Finset I) (y : I → Y) : Measure Y :=
  ((s.card : ℝ≥0∞)⁻¹) • diracSum s y

theorem diracSum_integrable (s : Finset I) (y : I → Y)
    (f : Y → ℝ) (hf : Measurable f) : Integrable f (diracSum s y) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [diracSum]
  | @insert a s ha ih =>
      have hd : Integrable f (Measure.dirac (y a)) := by
        first | exact integrable_dirac | simp [hf]
      rw [diracSum, Finset.sum_insert ha]
      exact hd.add_measure ih

theorem diracSum_integral (s : Finset I) (y : I → Y)
    (f : Y → ℝ) (hf : Measurable f) :
    (∫ z, f z ∂diracSum s y) = ∑ i ∈ s, f (y i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [diracSum]
  | @insert a s ha ih =>
      have hd : Integrable f (Measure.dirac (y a)) := by
        first | exact integrable_dirac | simp [hf]
      have hs : diracSum (insert a s) y = Measure.dirac (y a) + diracSum s y := by
        simp only [diracSum, Finset.sum_insert ha]
      rw [hs, integral_add_measure hd (diracSum_integrable s y f hf)]
      have he : (∫ z, f z ∂Measure.dirac (y a)) = f (y a) := by
        first | exact integral_dirac _ _ | simp [hf]
      rw [he, ih, Finset.sum_insert ha]

theorem diracSum_mass (s : Finset I) (y : I → Y) :
    diracSum s y Set.univ = (s.card : ℝ≥0∞) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [diracSum]
  | @insert a s ha ih =>
      have hs : diracSum (insert a s) y = Measure.dirac (y a) + diracSum s y := by
        simp only [diracSum, Finset.sum_insert ha]
      rw [hs, Measure.add_apply, ih]
      simp [ha, add_comm]

theorem empirical_probability (s : Finset I) (y : I → Y)
    (hs : s.Nonempty) : IsProbabilityMeasure (empiricalMeasure s y) := by
  constructor
  have hn : s.card ≠ 0 := Finset.card_ne_zero.mpr hs
  rw [empiricalMeasure, Measure.smul_apply, diracSum_mass]
  simp [ENNReal.inv_mul_cancel, hn]

theorem empirical_integral (s : Finset I) (y : I → Y)
    (f : Y → ℝ) (hf : Measurable f) :
    (∫ z, f z ∂empiricalMeasure s y) = (∑ i ∈ s, f (y i))/(s.card:ℝ) := by
  rw [empiricalMeasure, integral_smul_measure, diracSum_integral s y f hf]
  simp [ENNReal.toReal_inv, div_eq_inv_mul, smul_eq_mul]

theorem empirical_attention (s : Finset I) (y : I → Y)
    (hs : s.Nonempty) (z v : Y → ℝ) (hz : Measurable z) (hv : Measurable v) :
    normalizedIntegral (empiricalMeasure s y) (fun t => Real.exp (z t)) v =
      ∑ i ∈ s, weight s (fun j => z (y j)) i * v (y i) := by
  have hn : (s.card:ℝ) ≠ 0 := by exact_mod_cast (Finset.card_ne_zero.mpr hs)
  have hp : 0 < normalizer s (fun j => z (y j)) := normalizer_pos _ _ hs
  have hz' : Measurable (fun t => Real.exp (z t)) := Real.continuous_exp.measurable.comp hz
  have hv' : Measurable (fun t => Real.exp (z t) * v t) := hz'.mul hv
  unfold normalizedIntegral
  change ((∫ t, Real.exp (z t) * v t ∂empiricalMeasure s y) /
    (∫ t, Real.exp (z t) ∂empiricalMeasure s y)) = _
  rw [empirical_integral s y (fun t => Real.exp (z t) * v t) hv',
    empirical_integral s y (fun t => Real.exp (z t)) hz']
  have he : (∑ i ∈ s, weight s (fun j => z (y j)) i * v (y i)) =
      (∑ i ∈ s, Real.exp (z (y i))*v (y i)) /
        normalizer s (fun j => z (y j)) := by
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i hi
    unfold weight
    ring
  rw [he]
  change ((∑ i ∈ s, Real.exp (z (y i))*v (y i))/(s.card:ℝ)) /
      (normalizer s (fun j => z (y j))/(s.card:ℝ)) = _
  field_simp [hn, ne_of_gt hp] <;> ring

end Empirical

-- Correct pointwise substitute for LT-03 (46a)/(53a).
theorem ratio_pointwise_bound (a b c d I J : ℝ)
    (hI : 0 < I) (ha : I ≤ a) (hc : I ≤ c) (hd : |d| ≤ J) :
    |b/a-d/c| ≤ |b-d|/I + J*|c-a|/(I*I) := by
  have ha0 : 0 < a := lt_of_lt_of_le hI ha
  have hc0 : 0 < c := lt_of_lt_of_le hI hc
  have hprod : I*I ≤ a*c := mul_le_mul ha hc hI.le ha0.le
  rw [ratio_difference a b c d ha0.ne' hc0.ne']
  calc
    _ ≤ |(b-d)/a| + |d*(c-a)/(a*c)| := abs_add_le _ _
    _ = |b-d|/a + |d| * |c-a|/(a*c) := by
      rw [abs_div, abs_div, abs_mul, abs_of_pos ha0, abs_of_pos (mul_pos ha0 hc0)]
    _ ≤ |b-d|/I + J*|c-a|/(I*I) := by
      apply add_le_add
      · exact div_le_div_of_nonneg_left (abs_nonneg _) hI ha
      · calc
          _ ≤ J*|c-a|/(a*c) := div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right hd (abs_nonneg _)) (mul_pos ha0 hc0).le
          _ ≤ _ := div_le_div_of_nonneg_left
            (mul_nonneg ((abs_nonneg d).trans hd) (abs_nonneg _))
            (mul_pos hI hI) hprod

theorem denominator_product_bound (a c I : ℝ) (hI : 0 < I)
    (ha : I ≤ a) (hc : I ≤ c) : I*I ≤ a*c :=
  mul_le_mul ha hc hI.le (hI.le.trans ha)

-- A concrete two-key example: F(q0)=(1/2,1/4), F(q1)=(1/4,1/16),
-- values=(0,1), I=1/16. All four weights are >= I.
theorem eq49_counterexample :
    |(1/4:ℝ)/(1/2+1/4)-(1/16)/(1/4+1/16)| >
      |(1/4:ℝ)*(1/4+1/16)-(1/16)*(1/2+1/4)|/(4*(1/16)) := by
  norm_num <;> norm_num [abs_of_nonneg (by norm_num : 0 ≤ (1/32:ℝ)),
    abs_of_nonneg (by norm_num : 0 ≤ (2/15:ℝ))]

theorem eq49_exp_weights :
    Real.exp (Real.log (1/2:ℝ)) = 1/2 ∧
    Real.exp (Real.log (1/4:ℝ)) = 1/4 ∧
    Real.exp (2*Real.log (1/2:ℝ)) = 1/4 ∧
    Real.exp (2*Real.log (1/4:ℝ)) = 1/16 := by
  rw [two_mul, two_mul, Real.exp_add, Real.exp_add]
  rw [Real.exp_log (by norm_num : 0 < (1/2:ℝ)),
    Real.exp_log (by norm_num : 0 < (1/4:ℝ))]
  norm_num

-- L² norms of constant functions on a domain of mass 4: factor sqrt 4=2.
theorem eq46_constant_counterexample :
    2*|(8:ℝ)/4-0/4| > (2*|(8:ℝ)-0|)/(2*4) := by norm_num

-- Mass mismatch produces bias; geometric fat-Cantor realization is separate.
theorem boundary_mean_mismatch (m c : ℝ) (hm : 0 < m) (hm1 : m < 1)
    (hc : 0 < c) : c < c/m := by
  apply (lt_div_iff₀ hm).2
  nlinarith [mul_pos hc (sub_pos.mpr hm1)]

end
end LTIntRelease.Literature

namespace LTIntRelease.Literature
open MeasureTheory Filter Set
open scoped BigOperators Topology ENNReal

noncomputable section

section NormalizeMeasure
variable {Y : Type*} [MeasurableSpace Y]

def normalizeFiniteMeasure (μ : Measure Y) : Measure Y :=
  (μ Set.univ)⁻¹ • μ

theorem normalizeFiniteMeasure_probability (μ : Measure Y) [IsFiniteMeasure μ]
    (hm : 0 < μ.real Set.univ) : IsProbabilityMeasure (normalizeFiniteMeasure μ) := by
  have hn : μ Set.univ ≠ 0 := by
    intro h
    simp [measureReal_def, h] at hm
  have ht : μ Set.univ ≠ ⊤ := measure_ne_top μ _
  constructor
  rw [normalizeFiniteMeasure, Measure.smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel hn ht]

theorem integral_normalizeFiniteMeasure (μ : Measure Y) [IsFiniteMeasure μ]
    (hm : 0 < μ.real Set.univ) (f : Y → ℝ) :
    (∫ y, f y ∂μ) = μ.real Set.univ * ∫ y, f y ∂normalizeFiniteMeasure μ := by
  rw [normalizeFiniteMeasure, integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul]
  change _ = μ.real Set.univ * ((μ.real Set.univ)⁻¹ * _)
  field_simp [hm.ne']

theorem bounded_integrable_ae (μ : Measure Y) [IsFiniteMeasure μ]
    {f : Y → ℝ} (hf : Measurable f) (M : ℝ)
    (h : ∀ᵐ y ∂μ, |f y| ≤ M) : Integrable f μ := by
  apply (integrable_const M).mono' hf.aestronglyMeasurable
  filter_upwards [h] with y hy
  simpa [Real.norm_eq_abs] using hy

theorem normalized_congr_ae (μ : Measure Y) {k k' v v' : Y → ℝ}
    (hk : k =ᵐ[μ] k') (hv : v =ᵐ[μ] v') :
    normalizedIntegral μ k v = normalizedIntegral μ k' v' := by
  unfold normalizedIntegral
  have hp : (fun y => k y*v y) =ᵐ[μ] fun y => k' y*v' y := by
    filter_upwards [hk,hv] with y h1 h2
    rw [h1,h2]
  rw [integral_congr_ae hp, integral_congr_ae hk]

theorem prob_denominator_pos_ae (μ : Measure Y) [IsProbabilityMeasure μ]
    {k : Y → ℝ} (hk : Integrable k μ) (L : ℝ) (hL : 0 < L)
    (hl : ∀ᵐ y ∂μ, L ≤ k y) : 0 < ∫ y, k y ∂μ := by
  have h : L ≤ ∫ y, k y ∂μ := by
    simpa using integral_mono_ae (integrable_const L) hk hl
  exact hL.trans_le h

theorem normalized_abs_bound_ae (μ : Measure Y) {k v : Y → ℝ}
    (hk : Integrable k μ) (hkv : Integrable (fun y => k y*v y) μ)
    (hp : 0 < ∫ y, k y ∂μ) (hkn : ∀ᵐ y ∂μ, 0 ≤ k y)
    (W : ℝ) (hv : ∀ᵐ y ∂μ, |v y| ≤ W) :
    |normalizedIntegral μ k v| ≤ W := by
  have hlo : (∫ y, (-W)*k y ∂μ) ≤ ∫ y, k y*v y ∂μ := by
    apply integral_mono_ae (hk.const_mul (-W)) hkv
    filter_upwards [hkn,hv] with y hky hvy
    simpa [mul_comm] using mul_le_mul_of_nonneg_left (abs_le.mp hvy).1 hky
  have hhi : (∫ y, k y*v y ∂μ) ≤ ∫ y, W*k y ∂μ := by
    apply integral_mono_ae hkv (hk.const_mul W)
    filter_upwards [hkn,hv] with y hky hvy
    simpa [mul_comm] using mul_le_mul_of_nonneg_left (abs_le.mp hvy).2 hky
  rw [integral_const_mul] at hlo hhi
  unfold normalizedIntegral
  exact abs_le.mpr ⟨(le_div_iff₀ hp).2 hlo,(div_le_iff₀ hp).2 hhi⟩

end NormalizeMeasure

section AELayer
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

-- Representative invariance for an arbitrary fixed score and value map on features.
theorem feature_attention_congr_ae {U V : Type*}
    (ξ : Measure X) (ν : Measure Y) (s : U → V → ℝ) (vmap : V → ℝ)
    {u u' : X → U} {v v' : Y → V}
    (hu : u =ᵐ[ξ] u') (hv : v =ᵐ[ν] v') :
    continuumAttention ν (fun x y => s (u x) (v y)) (fun y => vmap (v y)) =ᵐ[ξ]
      continuumAttention ν (fun x y => s (u' x) (v' y)) (fun y => vmap (v' y)) := by
  filter_upwards [hu] with x hx
  unfold continuumAttention
  apply normalized_congr_ae
  · filter_upwards [hv] with y hy
    rw [hx,hy]
  · filter_upwards [hv] with y hy
    rw [hy]

-- Parametrized Bochner integrals: the two actual real functions are measurable.
theorem continuumAttention_measurable (ν : Measure Y) [IsProbabilityMeasure ν]
    (s : X → Y → ℝ) (v : Y → ℝ)
    (hs : Measurable (fun p : X × Y => s p.1 p.2)) (hv : Measurable v) :
    Measurable (continuumAttention ν s v) := by
  have hF : Measurable (fun p : X × Y => Real.exp (s p.1 p.2)) :=
    Real.continuous_exp.measurable.comp hs
  have hG : Measurable (fun p : X × Y => Real.exp (s p.1 p.2)*v p.2) :=
    hF.mul (hv.comp measurable_snd)
  have ha : Measurable (fun x => ∫ y, Real.exp (s x y) ∂ν) := by
    first | exact hF.integral_prod_right | exact hF.stronglyMeasurable.integral_prod_right.measurable
  have hb : Measurable (fun x => ∫ y, Real.exp (s x y)*v y ∂ν) := by
    first | exact hG.integral_prod_right | exact hG.stronglyMeasurable.integral_prod_right.measurable
  exact hb.div ha

theorem continuumAttention_ae_bound (ξ : Measure X) (ν : Measure Y)
    [IsProbabilityMeasure ν] (s : X → Y → ℝ) (v : Y → ℝ)
    (hs : Measurable (fun p : X × Y => s p.1 p.2)) (hv : Measurable v)
    (C W : ℝ) (hW : 0 ≤ W)
    (hS : ∀ᵐ x ∂ξ, ∀ᵐ y ∂ν, |s x y| ≤ C)
    (hV : ∀ᵐ y ∂ν, |v y| ≤ W) :
    ∀ᵐ x ∂ξ, |continuumAttention ν s v x| ≤ W := by
  filter_upwards [hS] with x hx
  have hsx : Measurable (s x) := hs.comp (measurable_const.prod_mk measurable_id)
  have hkmeas : Measurable (fun y => Real.exp (s x y)) :=
    Real.continuous_exp.measurable.comp hsx
  have hk : Integrable (fun y => Real.exp (s x y)) ν := by
    apply bounded_integrable_ae ν hkmeas (Real.exp C)
    filter_upwards [hx] with y hy
    rw [abs_of_pos (Real.exp_pos _)]
    exact (score_exp_bounds C _ hy).2
  have hkv : Integrable (fun y => Real.exp (s x y)*v y) ν := by
    apply bounded_integrable_ae ν (hkmeas.mul hv) (Real.exp C*W)
    filter_upwards [hx,hV] with y hy hyv
    rw [abs_mul,abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul (score_exp_bounds C _ hy).2 hyv (abs_nonneg _) (Real.exp_pos _).le
  have hp : 0 < ∫ y, Real.exp (s x y) ∂ν := by
    apply prob_denominator_pos_ae ν hk (Real.exp (-C)) (Real.exp_pos _)
    filter_upwards [hx] with y hy
    exact (score_exp_bounds C _ hy).1
  unfold continuumAttention
  exact normalized_abs_bound_ae ν hk hkv hp
    (ae_of_all _ (fun _ => (Real.exp_pos _).le)) W hV

-- Bounded measurable representatives on finite query domain define an L∞ class.
theorem continuumAttention_memLp_top (ξ : Measure X) [IsFiniteMeasure ξ]
    (ν : Measure Y) [IsProbabilityMeasure ν] (s : X → Y → ℝ) (v : Y → ℝ)
    (hs : Measurable (fun p : X × Y => s p.1 p.2)) (hv : Measurable v)
    (C W : ℝ) (hW : 0 ≤ W)
    (hS : ∀ᵐ x ∂ξ, ∀ᵐ y ∂ν, |s x y| ≤ C)
    (hV : ∀ᵐ y ∂ν, |v y| ≤ W) :
    MemLp (continuumAttention ν s v) ∞ ξ := by
  have h : MemLp (fun _ : X => W) ∞ ξ := memLp_const W
  apply h.mono' (continuumAttention_measurable ν s v hs hv).aestronglyMeasurable
  filter_upwards [continuumAttention_ae_bound ξ ν s v hs hv C W hW hS hV] with x hx
  simpa [Real.norm_eq_abs,abs_of_nonneg hW] using hx

end AELayer
end
end LTIntRelease.Literature

namespace LTIntRelease.Literature
open MeasureTheory Filter Set
open scoped BigOperators Topology ENNReal
noncomputable section

def boundaryRadius (n : ℕ) : ℝ := (1/2 : ℝ)^n / 16

def boundaryOpen (q : ℕ → ℝ) : Set ℝ :=
  Ioo 0 1 ∩ (Ioo (1/4) (3/4) ∪
    ⋃ n, Ioo (q n - boundaryRadius n) (q n + boundaryRadius n))

theorem boundaryOpen_properties (q : ℕ → ℝ) (hq : DenseRange q) :
    IsOpen (boundaryOpen q) ∧ closure (boundaryOpen q) = Icc 0 1 ∧
    ENNReal.ofReal (1/2) ≤ volume (boundaryOpen q) ∧
    volume (boundaryOpen q) ≤ ENNReal.ofReal (3/4) := by
  have hr : ∀ n, 0 < boundaryRadius n := by
    intro n
    unfold boundaryRadius
    positivity
  have hopen : IsOpen (boundaryOpen q) :=
    isOpen_Ioo.inter (isOpen_Ioo.union (isOpen_iUnion fun _ => isOpen_Ioo))
  have hsub : boundaryOpen q ⊆ Icc (0:ℝ) 1 := by
    intro x hx
    exact ⟨hx.1.1.le, hx.1.2.le⟩
  have hcentral : Ioo (1/4:ℝ) (3/4) ⊆ boundaryOpen q := by
    intro x hx
    exact ⟨⟨by linarith [hx.1], by linarith [hx.2]⟩, Or.inl hx⟩
  have hdense : Ioo (0:ℝ) 1 ⊆ closure (boundaryOpen q) := by
    intro x hx
    apply Metric.mem_closure_iff.mpr
    intro e he
    let d := min e (min x (1-x))
    have hd : 0 < d := lt_min he (lt_min hx.1 (by linarith [hx.2]))
    obtain ⟨y, ⟨n, rfl⟩, hn⟩ := Metric.mem_closure_iff.mp (hq x) d hd
    have hn' : |q n-x| < d := by
      first
      | simpa [Real.dist_eq, abs_sub_comm] using hn
      | simpa [Real.dist_eq] using hn
    have hde : d ≤ e := min_le_left _ _
    have hdx : d ≤ x := (min_le_right _ _).trans (min_le_left _ _)
    have hd1 : d ≤ 1-x := (min_le_right _ _).trans (min_le_right _ _)
    have hq0 : 0 < q n := by linarith [(abs_lt.mp hn').1]
    have hq1 : q n < 1 := by linarith [(abs_lt.mp hn').2]
    have hnD : q n ∈ boundaryOpen q :=
      ⟨⟨hq0,hq1⟩, Or.inr (mem_iUnion.mpr
        ⟨n, ⟨by linarith [hr n], by linarith [hr n]⟩⟩)⟩
    refine ⟨q n, hnD, ?_⟩
    first
    | simpa [Real.dist_eq, abs_sub_comm] using hn'.trans_le hde
    | simpa [Real.dist_eq] using hn'.trans_le hde
  have hcl : closure (boundaryOpen q) = Icc 0 1 := by
    apply le_antisymm (closure_minimal hsub isClosed_Icc)
    have hI : closure (Ioo (0:ℝ) 1) = Icc 0 1 := by
      first | exact closure_Ioo (by norm_num : (0:ℝ) < 1)
            | exact closure_Ioo (by norm_num : (0:ℝ) ≠ 1)
    rw [← hI]
    exact closure_minimal hdense isClosed_closure
  have hcentralMass : volume (Ioo (1/4:ℝ) (3/4)) = ENNReal.ofReal (1/2) := by
    rw [Real.volume_Ioo]
    congr 1
    norm_num
  have hrMass : ∀ n, volume (Ioo (q n-boundaryRadius n) (q n+boundaryRadius n)) =
      ENNReal.ofReal ((1/8:ℝ)*(1/2:ℝ)^n) := by
    intro n
    rw [Real.volume_Ioo]
    congr 1
    unfold boundaryRadius
    ring
  have hnorm : ‖(1/2:ℝ)‖ < 1 := by norm_num
  have hsum : Summable (fun n : ℕ => (1/8:ℝ)*(1/2:ℝ)^n) :=
    (summable_geometric_of_norm_lt_one hnorm).mul_left _
  have hts : (∑' n : ℕ, (1/8:ℝ)*(1/2:ℝ)^n) = (1/4:ℝ) := by
    rw [tsum_mul_left, tsum_geometric_of_norm_lt_one hnorm]
    norm_num
  have hconv : ENNReal.ofReal (∑' n : ℕ, (1/8:ℝ)*(1/2:ℝ)^n) =
      ∑' n : ℕ, ENNReal.ofReal ((1/8:ℝ)*(1/2:ℝ)^n) := by
    first
    | exact ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hsum
  have hUnion : volume (⋃ n, Ioo (q n-boundaryRadius n) (q n+boundaryRadius n)) ≤
      ENNReal.ofReal (1/4) := by
    calc
      _ ≤ ∑' n, volume (Ioo (q n-boundaryRadius n) (q n+boundaryRadius n)) :=
        measure_iUnion_le _
      _ = ∑' n, ENNReal.ofReal ((1/8:ℝ)*(1/2:ℝ)^n) := by simp only [hrMass]
      _ = ENNReal.ofReal (1/4) := by rw [← hconv, hts]
  refine ⟨hopen,hcl,?_,?_⟩
  · rw [← hcentralMass]
    exact measure_mono hcentral
  · calc
      _ ≤ volume (Ioo (1/4:ℝ) (3/4) ∪
        ⋃ n, Ioo (q n-boundaryRadius n) (q n+boundaryRadius n)) :=
          measure_mono inter_subset_right
      _ ≤ volume (Ioo (1/4:ℝ) (3/4)) +
        volume (⋃ n, Ioo (q n-boundaryRadius n) (q n+boundaryRadius n)) :=
          measure_union_le _ _
      _ ≤ ENNReal.ofReal (1/2) + ENNReal.ofReal (1/4) :=
        add_le_add (le_of_eq hcentralMass) hUnion
      _ = ENNReal.ofReal (3/4) := by
        rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
        congr 1
        norm_num

theorem boundary_geometry_counterexample :
    ∃ (D : Set ℝ) (u : ℝ → ℝ), IsOpen D ∧ closure D = Icc 0 1 ∧
      ENNReal.ofReal (1/2) ≤ volume D ∧ volume D ≤ ENNReal.ofReal (3/4) ∧
      Continuous u ∧ (∀ x, |u x| ≤ 1/4) ∧
      (0 < ∫ y, u y ∂(volume.restrict (closure D))) ∧
      (∫ y, u y ∂(volume.restrict (closure D))) <
        continuumAttention (volume.restrict D) (fun (_ : Unit) _ => 0) u () := by
  obtain ⟨q,hq⟩ : ∃ q : ℕ → ℝ, DenseRange q := by
    first | exact ⟨TopologicalSpace.denseSeq ℝ, TopologicalSpace.denseRange_denseSeq ℝ⟩
  let D := boundaryOpen q
  obtain ⟨hopen,hcl,hlo,hhi⟩ := boundaryOpen_properties q hq
  change IsOpen D at hopen
  change closure D = Icc (0:ℝ) 1 at hcl
  change ENNReal.ofReal (1/2) ≤ volume D at hlo
  change volume D ≤ ENNReal.ofReal (3/4) at hhi
  let u : ℝ → ℝ := fun x => max 0 (1/4 - |x-1/2|)
  have hu : Continuous u := by dsimp [u]; fun_prop
  have hub : ∀ x, |u x| ≤ 1/4 := by
    intro x
    dsimp [u]
    rw [abs_of_nonneg (le_max_left _ _)]
    exact max_le (by norm_num) (by linarith [abs_nonneg (x-1/2)])
  have hun : ∀ x, 0 ≤ u x := fun _ => le_max_left _ _
  have hsub : D ⊆ Icc (0:ℝ) 1 := by
    intro x hx
    exact ⟨hx.1.1.le,hx.1.2.le⟩
  have hcentral : Ioo (1/4:ℝ) (3/4) ⊆ D := by
    intro x hx
    exact ⟨⟨by linarith [hx.1],by linarith [hx.2]⟩,Or.inl hx⟩
  have hzero : ∀ x ∉ D, u x = 0 := by
    intro x hx
    have hn : ¬ x ∈ Ioo (1/4:ℝ) (3/4) := fun h => hx (hcentral h)
    dsimp [u]
    by_cases h : x ≤ 1/4
    · rw [abs_of_nonpos (by linarith : x-1/2 ≤ 0), max_eq_left (by linarith)]
    · have h' : 3/4 ≤ x := le_of_not_gt (fun hh => hn ⟨lt_of_not_ge h,hh⟩)
      rw [abs_of_nonneg (by linarith : 0 ≤ x-1/2), max_eq_left (by linarith)]
  let μ : Measure ℝ := volume.restrict (Icc 0 1)
  let ν : Measure ℝ := volume.restrict D
  have hμone : μ univ = 1 := by
    simp [μ, Real.volume_Icc]
  have hνmass : ν univ = volume D := by simp [ν]
  have hfin : volume D < ⊤ := hhi.trans_lt ENNReal.ofReal_lt_top
  letI : IsFiniteMeasure μ := ⟨by rw [hμone]; exact ENNReal.one_lt_top⟩
  letI : IsFiniteMeasure ν := ⟨by rw [hνmass]; exact hfin⟩
  have hmlo : (1/2:ℝ) ≤ ν.real univ := by
    rw [measureReal_def,hνmass]
    simpa using ENNReal.toReal_mono hfin.ne hlo
  have hmhi : ν.real univ ≤ (3/4:ℝ) := by
    rw [measureReal_def,hνmass]
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hhi
    rwa [ENNReal.toReal_ofReal (by norm_num : (0:ℝ) ≤ 3/4)] at h
  have hI : Integrable u μ := bounded_integrable μ hu.measurable _ hub
  let W : Set ℝ := Ioo (3/8) (5/8)
  let g : ℝ → ℝ := W.indicator (fun _ => 1/8)
  have hW : MeasurableSet W := measurableSet_Ioo
  have hg : Measurable g := measurable_const.indicator hW
  have hgb : ∀ x, |g x| ≤ 1/8 := by
    intro x
    by_cases hx : x ∈ W
    · simp only [g, Set.indicator_of_mem hx]
      exact (abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/8)).le
    · simp only [g, Set.indicator_of_not_mem hx, abs_zero]
      norm_num
  have hgi : Integrable g μ := bounded_integrable μ hg _ hgb
  have hgu : ∀ x, g x ≤ u x := by
    intro x
    by_cases hx : x ∈ W
    · have hx' : 3/8 < x ∧ x < 5/8 := hx
      have ha : |x-1/2| ≤ (1/8:ℝ) := abs_le.mpr ⟨by linarith [hx'.1],by linarith [hx'.2]⟩
      simp only [g, Set.indicator_of_mem hx]
      exact (show (1/8:ℝ) ≤ 1/4-|x-1/2| by linarith).trans (le_max_right _ _)
    · simp only [g,Set.indicator_of_not_mem hx]
      exact hun x
  have hWsub : W ⊆ Icc (0:ℝ) 1 := by
    intro x hx
    exact ⟨by linarith [hx.1],by linarith [hx.2]⟩
  have hμW : μ W = ENNReal.ofReal (1/4) := by
    rw [show μ = volume.restrict (Icc (0:ℝ) 1) by rfl,
      Measure.restrict_apply hW, inter_eq_left.mpr hWsub]
    rw [show W = Ioo (3/8:ℝ) (5/8) by rfl, Real.volume_Ioo]
    congr 1
    norm_num
  have hgiEq : (∫ x, g x ∂μ) = 1/32 := by
    rw [show g = W.indicator (fun _ : ℝ => (1/8:ℝ)) by rfl,
      integral_indicator hW, integral_const, smul_eq_mul,
      measureReal_def, Measure.restrict_apply_univ, hμW]
    norm_num
  have hc : 0 < ∫ x, u x ∂μ := by
    have h := integral_mono hgi hI hgu
    rw [hgiEq] at h
    linarith
  have heq : (∫ x, u x ∂ν) = ∫ x, u x ∂μ := by
    change (∫ x in D, u x) = ∫ x in Icc (0:ℝ) 1, u x
    rw [← integral_indicator hopen.measurableSet, ← integral_indicator measurableSet_Icc]
    congr 1
    funext x
    by_cases hx : x ∈ D
    · simp [hx,hsub hx]
    · simp [hx,Set.indicator_apply,hzero x hx]
  have ha : continuumAttention ν (fun (_ : Unit) _ => 0) u () =
      (∫ x, u x ∂μ) / ν.real univ := by
    simp [continuumAttention,normalizedIntegral,integral_const,smul_eq_mul,heq]
  refine ⟨D,u,hopen,hcl,hlo,hhi,hu,hub,?_,?_⟩
  · rw [hcl]
    exact hc
  · rw [hcl]
    change (∫ x, u x ∂μ) < continuumAttention ν (fun (_ : Unit) _ => 0) u ()
    rw [ha]
    exact boundary_mean_mismatch _ _ (by linarith) (by linarith) hc

end
end LTIntRelease.Literature
