/- Shared formal support for the paper results. -/
import LTIntRelease.Support.VarianceScaling

namespace LTIntRelease.ScalingBounds
open MeasureTheory ProbabilityTheory Filter Set
open scoped BigOperators Topology ENNReal
open LTIntRelease.Propagation LTIntRelease.VarianceScaling

-- Attention's coefficients are random in general; the following pointwise
-- bound requires no independence and does not freeze the random weights.
theorem weighted_abs_bound {I : Type*} (s : Finset I) (w x : I → ℝ) (B : ℝ)
    (hw : ∀ j ∈ s, 0 ≤ w j) (hs : (∑ j ∈ s, w j) = 1)
    (hx : ∀ j ∈ s, |x j| ≤ B) :
    |∑ j ∈ s, (w j*x j)| ≤ B := by
  calc
    |∑ j ∈ s, (w j*x j)| ≤ ∑ j ∈ s, |w j*x j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ s, (w j*B) := by
      apply Finset.sum_le_sum
      intro j hj
      rw [abs_mul, abs_of_nonneg (hw j hj)]
      exact mul_le_mul_of_nonneg_left (hx j hj) (hw j hj)
    _ = B := by rw [← Finset.sum_mul,hs,one_mul]

theorem attention_coordinate_bound {n d : ℕ} (mode : MaskKind) (L : Layer d)
    (v : Seq (Vec d) n) (i : Fin n) (k : Fin d) (B : ℝ)
    (h : ∀ j ∈ keys mode i, |v j k| ≤ B) :
    |attention mode L v i k| ≤ B := by
  exact weighted_abs_bound (keys mode i) (weight (keys mode i) (logit L.Q L.K v i))
    (fun j => v j k) B
    (fun j _ => (weight_pos _ _ (keys_nonempty mode i) j).le)
    (weight_sum _ _ (keys_nonempty mode i)) h

noncomputable def rate {n d : ℕ} (mode : MaskKind) (L : Layer d)
    (dQ dK : Mat d) (v : Seq (Vec d) n) (i : Fin n) (k : Fin d) : ℝ :=
  ∑ j ∈ keys mode i, (weight (keys mode i) (logit L.Q L.K v i) j *
    logitLinear L.Q L.K dQ dK v i j * (v j k-attention mode L v i k))

theorem rate_is_derivative {n d : ℕ} (mode : MaskKind) (L : Layer d)
    (dQ dK : Mat d) (v : Seq (Vec d) n) (i : Fin n) (k : Fin d) :
    HasDerivAt (fun t => attention mode (perturbedLayer L dQ dK t) v i k)
      (rate mode L dQ dK v i k) 0 :=
  attention_deriv_fixed mode L dQ dK v i k

theorem rate_bounded {n d : ℕ} (mode : MaskKind) (L : Layer d)
    (dQ dK : Mat d) (v : Seq (Vec d) n) (i : Fin n) (k : Fin d) (B H : ℝ)
    (hB : 0 ≤ B) (hH : 0 ≤ H)
    (hv : ∀ j ∈ keys mode i, |v j k| ≤ B)
    (hz : ∀ j ∈ keys mode i, |logitLinear L.Q L.K dQ dK v i j| ≤ H) :
    |rate mode L dQ dK v i k| ≤ 2*B*H := by
  unfold rate
  have he : (∑ j ∈ keys mode i, (weight (keys mode i) (logit L.Q L.K v i) j *
    logitLinear L.Q L.K dQ dK v i j * (v j k-attention mode L v i k))) =
      ∑ j ∈ keys mode i, (weight (keys mode i) (logit L.Q L.K v i) j *
      (logitLinear L.Q L.K dQ dK v i j * (v j k-attention mode L v i k))) := by
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [he]
  apply weighted_abs_bound _ _ _ _
    (fun j _ => (weight_pos _ _ (keys_nonempty mode i) j).le)
    (weight_sum _ _ (keys_nonempty mode i))
  intro j hj
  rw [abs_mul]
  have hsub : |v j k-attention mode L v i k| ≤ 2*B := by
    have h := abs_sub_le (v j k) 0 (attention mode L v i k)
    simp only [sub_zero,zero_sub,abs_neg] at h
    linarith [hv j hj,attention_coordinate_bound mode L v i k B hv]
  calc
    _ ≤ H*(2*B) := mul_le_mul (hz j hj) hsub (abs_nonneg _) hH
    _ = _ := by ring

theorem attention_equal_values {n d : ℕ} (mode : MaskKind) (L : Layer d)
    (v : Seq (Vec d) n) (i : Fin n) (k : Fin d) (a : ℝ)
    (hv : ∀ j ∈ keys mode i, v j k = a) :
    attention mode L v i k = a := by
  unfold attention
  calc
    _ = ∑ j ∈ keys mode i, (weight (keys mode i) (logit L.Q L.K v i) j * a) := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [hv j hj]
    _ = a := by rw [← Finset.sum_mul,weight_sum _ _ (keys_nonempty mode i),one_mul]

-- M-095: there can be arbitrarily many keys with identically zero derivative.
theorem rate_equal_values_zero {n d : ℕ} (mode : MaskKind) (L : Layer d)
    (dQ dK : Mat d) (v : Seq (Vec d) n) (i : Fin n) (k : Fin d) (a : ℝ)
    (hv : ∀ j ∈ keys mode i, v j k = a) :
    rate mode L dQ dK v i k = 0 := by
  unfold rate
  rw [attention_equal_values mode L v i k a hv]
  apply Finset.sum_eq_zero
  intro j hj
  rw [hv j hj,sub_self,mul_zero]

theorem encoder_keys_card {n : ℕ} (i : Fin n) :
    (keys .encoder i).card = n := by simp [keys]

theorem many_keys_zero_rate (n : ℕ) (i : Fin (n+1)) (L : Layer 1)
    (dQ dK : Mat 1) (a : ℝ) :
    (keys .encoder i).card = n+1 ∧
    rate .encoder L dQ dK (fun _ _ => a) i 0 = 0 := by
  exact ⟨encoder_keys_card i,rate_equal_values_zero _ _ _ _ _ _ _ a (fun _ _ => rfl)⟩

-- M-021: maximum of energies, not the variance of a random vector.
noncomputable def maxEnergy {I Ω : Type*} (s : Finset I) (hs : s.Nonempty)
    (E : I → Ω → ℝ) (w : Ω) : ℝ := s.sup' hs (fun i => (E i w)^2)

theorem energy_le_max {I Ω : Type*} (s : Finset I) (hs : s.Nonempty)
    (E : I → Ω → ℝ) (w : Ω) {i : I} (hi : i ∈ s) :
    (E i w)^2 ≤ maxEnergy s hs E w := Finset.le_sup' (fun i => (E i w)^2) hi

theorem max_le_sum_energy {I Ω : Type*} (s : Finset I) (hs : s.Nonempty)
    (E : I → Ω → ℝ) (w : Ω) :
    maxEnergy s hs E w ≤ ∑ i ∈ s, (E i w)^2 := by
  unfold maxEnergy
  exact Finset.sup'_le hs _ (fun i hi => Finset.single_le_sum (fun j _ => sq_nonneg (E j w)) hi)

theorem max_energy_attained {I Ω : Type*} (s : Finset I) (hs : s.Nonempty)
    (E : I → Ω → ℝ) (w : Ω) :
    ∃ i ∈ s, maxEnergy s hs E w = (E i w)^2 := by
  exact Finset.exists_mem_eq_sup' hs (fun i => (E i w)^2)

theorem expected_max_bounds {I Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (s : Finset I) (hs : s.Nonempty) (E : I → Ω → ℝ)
    (h : ∀ i ∈ s, Integrable (fun w => (E i w)^2) μ)
    (hmax : Integrable (maxEnergy s hs E) μ) :
    (s.sup' hs (fun i => ∫ w, (E i w)^2 ∂μ)) ≤
      (∫ w, maxEnergy s hs E w ∂μ) ∧
    (∫ w, maxEnergy s hs E w ∂μ) ≤ ∑ i ∈ s, ∫ w, (E i w)^2 ∂μ := by
  constructor
  · apply Finset.sup'_le hs
    intro i hi
    exact integral_mono (h i hi) hmax (fun w => energy_le_max s hs E w hi)
  · rw [← integral_finset_sum s h]
    exact integral_mono hmax (integrable_finset_sum s h) (max_le_sum_energy s hs E)

theorem expected_max_le_uniform {I Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (s : Finset I) (hs : s.Nonempty) (E : I → Ω → ℝ)
    (hmax : Integrable (maxEnergy s hs E) μ) (B : ℝ)
    (h : ∀ w i, i ∈ s → (E i w)^2 ≤ B) :
    (∫ w, maxEnergy s hs E w ∂μ) ≤ B := by
  have he := integral_mono hmax (integrable_const B) (fun w => Finset.sup'_le hs _ (h w))
  simpa using he

-- Centered vector energy is the trace of its covariance matrix.
theorem vector_centered_energy {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {d : ℕ} (E : Ω → Vec d)
    (h : ∀ k, MemLp (fun w => E w k) 2 μ) :
    (∫ w, normSq (fun k => center μ (fun a => E a k) w) ∂μ) =
      ∑ k : Fin d, variance (fun w => E w k) μ := by
  unfold normSq dot
  simp_rw [← pow_two]
  rw [integral_finset_sum Finset.univ (fun k _ => (center_memLp μ (h k)).integrable_sq)]
  apply Finset.sum_congr rfl
  intro k _
  exact (variance_eq_integral (h k).1.aemeasurable).symm

theorem second_moment_variance_gap {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Ω → ℝ)
    (h : MemLp X 2 μ) :
    (∫ w, X w^2 ∂μ) = variance X μ + (∫ w, X w ∂μ)^2 := by
  rw [variance_def' h]
  simp only [Pi.pow_apply]
  ring

-- Two equally likely samples and two positions, with the active position swapped.
-- Each position has mean squared error 1/2, the maximum has mean 1.
noncomputable def twoMean (f : Fin 2 → ℝ) : ℝ := (f 0+f 1)/2

theorem maximum_expectation_counterexample :
    let E : Fin 2 → Fin 2 → ℝ := fun i w => if i = w then 1 else 0
    twoMean (fun w => max ((E 0 w)^2) ((E 1 w)^2)) = 1 ∧
    max (twoMean (fun w => (E 0 w)^2)) (twoMean (fun w => (E 1 w)^2)) = 1/2 := by
  norm_num [twoMean]

theorem last_position_counterexample (a : ℝ) (ha : 0 < a) :
    max (a^2) ((0:ℝ)^2) > (0:ℝ)^2 := by
  rw [max_eq_left (by nlinarith [sq_nonneg a] : (0:ℝ)^2 ≤ a^2)]
  simpa using pow_pos ha 2

-- Relate the S2 trace maximum to a uniform bound on every prefix.
theorem trace_bound {T : Type} (e : List T → ℝ) (s ys : List T) (B : ℝ)
    (hB : 0 ≤ B) (h : ∀ x ∈ prefixes s ys, e x ≤ B) :
    traceMax e s ys ≤ B := by
  induction ys generalizing s with
  | nil => simpa [traceMax] using hB
  | cons t ts ih =>
    change max (e s) (traceMax e (s++[t]) ts) ≤ B
    apply max_le
    · exact h s (by simp [prefixes])
    · exact ih (s++[t]) (fun x hx => h x (by simp [prefixes,hx]))

section Layer
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

-- S3 joint derivative D(1,x) decomposes into parameter and input terms.
theorem joint_direction_split (D : (ℝ × E) →L[ℝ] E) (x : E) :
    D (1,x) = D (1,0) + D (0,x) := by
  rw [← map_add]
  congr 1
  simp

theorem affine_norm_upper (b y : E) (U r B : ℝ)
    (hb : ‖b‖ ≤ B) (hy : ‖y‖ ≤ U*r) :
    ‖b+y‖ ≤ B+U*r :=
  (norm_add_le _ _).trans (add_le_add hb hy)

theorem affine_norm_lower (b y : E) (l r B : ℝ)
    (hb : ‖b‖ ≤ B) (hy : l*r ≤ ‖y‖) :
    l*r-B ≤ ‖b+y‖ := by
  have h : ‖y‖ ≤ ‖b+y‖+‖b‖ := by
    have h' := norm_sub_le (b+y) b
    simpa [add_sub_cancel_left] using h'
  linarith

theorem joint_norm_bounds (D : (ℝ × E) →L[ℝ] E) (x : E) (l U B : ℝ)
    (hb : ‖D (1,0)‖ ≤ B) (hl : l*‖x‖ ≤ ‖D (0,x)‖)
    (hu : ‖D (0,x)‖ ≤ U*‖x‖) :
    l*‖x‖-B ≤ ‖D (1,x)‖ ∧ ‖D (1,x)‖ ≤ B+U*‖x‖ := by
  rw [joint_direction_split]
  exact ⟨affine_norm_lower _ _ _ _ _ hb hl,affine_norm_upper _ _ _ _ _ hb hu⟩

theorem power_eventually_large {α : ℝ} (ha : 0 < α) (A : ℝ) :
    ∀ᶠ c : ℝ in atTop, A ≤ c^α :=
  (tendsto_rpow_atTop ha).eventually (eventually_ge_atTop A)

-- Uniform upper gain and bounded forcing preserve only an upper power bound.
theorem layer_upper_order {f g : ℝ → ℝ} {α U B : ℝ}
    (ha : 0 < α) (hU : 0 ≤ U) (hB : 0 ≤ B)
    (hf : PowerUpper f α) (h : ∀ᶠ c in atTop, g c ≤ B+U*f c) :
    PowerUpper g α := by
  rcases hf with ⟨b,hb,hf⟩
  refine ⟨B+U*b+1,by positivity,?_⟩
  filter_upwards [hf,h,power_eventually_large ha 1] with c hc hg hp
  have h1 := mul_le_mul_of_nonneg_left hc hU
  have h2 := mul_le_mul_of_nonneg_left hp hB
  linarith

-- Lower gain on the reached direction is sufficient; global invertibility
-- is not assumed. Bounded parameter forcing cannot cancel a growing input.
theorem layer_two_sided_order {f g : ℝ → ℝ} {α l U B : ℝ}
    (ha : 0 < α) (hl : 0 < l) (hU : 0 < U) (hB : 0 ≤ B)
    (hf : PowerOrder f α)
    (h : ∀ᶠ c in atTop, l*f c-B ≤ g c ∧ g c ≤ B+U*f c) :
    PowerOrder g α := by
  rcases hf with ⟨a,b,ha',hb,hf⟩
  have hla : 0 < l*a/2 := by positivity
  refine ⟨l*a/2,B+U*b+1,hla,by positivity,?_⟩
  filter_upwards [hf,h,power_eventually_large ha 1,power_eventually_large ha (B/(l*a/2))] with c hc hg hp hlarge
  have h1 := mul_le_mul_of_nonneg_left hc.1 hl.le
  have h2 := mul_le_mul_of_nonneg_left hc.2 hU.le
  have h3 := (div_le_iff₀ hla).1 hlarge
  have h4 := mul_le_mul_of_nonneg_left hp hB
  constructor <;> nlinarith

theorem fixed_depth_upper (f : ℕ → ℝ → ℝ) (depth : ℕ) {α : ℝ}
    (ha : 0 < α) (h0 : PowerUpper (f 0) α)
    (h : ∀ k < depth, ∃ U B : ℝ, 0 ≤ U ∧ 0 ≤ B ∧
      ∀ᶠ c in atTop, f (k+1) c ≤ B+U*f k c) :
    PowerUpper (f depth) α := by
  induction depth with
  | zero => exact h0
  | succ d ih =>
    have hp := ih (fun k hk => h k (Nat.lt_trans hk (Nat.lt_succ_self d)))
    rcases h d (Nat.lt_succ_self d) with ⟨U,B,hU,hB,hh⟩
    exact layer_upper_order ha hU hB hp hh

theorem fixed_depth_two_sided (f : ℕ → ℝ → ℝ) (depth : ℕ) {α : ℝ}
    (ha : 0 < α) (h0 : PowerOrder (f 0) α)
    (h : ∀ k < depth, ∃ l U B : ℝ, 0 < l ∧ 0 < U ∧ 0 ≤ B ∧
      ∀ᶠ c in atTop, l*f k c-B ≤ f (k+1) c ∧ f (k+1) c ≤ B+U*f k c) :
    PowerOrder (f depth) α := by
  induction depth with
  | zero => exact h0
  | succ d ih =>
    have hp := ih (fun k hk => h k (Nat.lt_trans hk (Nat.lt_succ_self d)))
    rcases h d (Nat.lt_succ_self d) with ⟨l,U,B,hl,hU,hB,hh⟩
    exact layer_two_sided_order ha hl hU hB hp hh

theorem order_square {f : ℝ → ℝ} {α : ℝ} (h : PowerOrder f α) :
    PowerOrder (fun c => (f c)^2) (2*α) := by
  rcases h with ⟨a,b,ha,hb,h⟩
  refine ⟨a^2,b^2,by positivity,by positivity,?_⟩
  filter_upwards [h,eventually_gt_atTop (0:ℝ)] with c hc hc0
  have hp : 0 < c^α := Real.rpow_pos_of_pos hc0 _
  have hf : 0 ≤ f c := (mul_nonneg ha.le hp.le).trans hc.1
  have he : c^(2*α) = (c^α)^2 := by
    rw [show 2*α = α+α by ring, Real.rpow_add hc0]
    ring
  rw [he]
  constructor
  · have h1 := mul_nonneg (sub_nonneg.mpr hc.1) (add_nonneg hf (mul_nonneg ha.le hp.le))
    nlinarith
  · have h2 := mul_nonneg (sub_nonneg.mpr hc.2) (add_nonneg hf (mul_nonneg hb.le hp.le))
    nlinarith

theorem actual_layer_direction_bound (φ : ℝ × E → E) (D : (ℝ × E) →L[ℝ] E)
    (V : ℝ → E) (x : E) (l U B : ℝ)
    (hφ : HasFDerivAt φ D (0,V 0)) (hV : HasDerivAt V x 0)
    (hb : ‖D (1,0)‖ ≤ B) (hl : l*‖x‖ ≤ ‖D (0,x)‖)
    (hu : ‖D (0,x)‖ ≤ U*‖x‖) :
    HasDerivAt (fun t => φ (t,V t)) (D (1,x)) 0 ∧
      l*‖x‖-B ≤ ‖D (1,x)‖ ∧ ‖D (1,x)‖ ≤ B+U*‖x‖ :=
  ⟨joint_path_rule φ D V x hφ hV,joint_norm_bounds D x l U B hb hl hu⟩

end Layer

theorem fixed_layer_can_shrink {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X : Ω → ℝ) (hv : 0 < variance X μ) :
    variance (fun w => (1/2:ℝ)*X w) μ < variance X μ := by
  rw [variance_mul]
  linarith

-- M-145: global A1 with one pair of fixed parameters, not a new pair per c.
def FixedA1 {T : Type} {d : ℕ} (F : ModelFamily T d)
    (close : F.Param → F.Param → Prop) (ideal eff : F.Param)
    (task : ℕ → Task T) (run : F.Param → List T → Option (List T)) : Prop :=
  A1 F close ideal eff ∧ ∀ c : ℕ, Realizes (task c) run ideal

noncomputable def constantErrorFamily : ModelFamily Bool 1 where
  Param := ℝ
  embed := fun p _ _ _ _ => p
  layers := fun _ => [{Q := 0, K := 0, phi := fun _ v => v}]
  mode := .decoder
  depth := 1
  depth_fixed := by intro p; rfl

theorem constant_stack_output (p : ℝ) (s : List Bool) (hs : 0 < s.length) :
    stackOutput constantErrorFamily p s = fun _ => p := by
  funext k
  simp [stackOutput,hs,constantErrorFamily,applyStack,applyLayer]

theorem constant_family_error (p q : ℝ) (s : List Bool) (hs : 0 < s.length) :
    errorVec constantErrorFamily p q s = fun _ => q-p := by
  unfold errorVec
  rw [constant_stack_output p s hs,constant_stack_output q s hs]
  rfl

theorem constant_family_errorSq (p q : ℝ) (s : List Bool) (hs : 0 < s.length) :
    modelErrorSq constantErrorFamily p q s = (q-p)^2 := by
  rw [modelErrorSq,constant_family_error p q s hs]
  simp [normSq,dot,Fin.sum_univ_one,pow_two]

theorem constant_variance_zero {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (a : ℝ) :
    variance (fun _ : Ω => a) μ = 0 := by
  rw [variance_eq_integral aemeasurable_const]
  simp

-- Actual S2 model family with one fixed nonzero parameter displacement.
-- At every positive input length and every ensemble supported on that length,
-- the coordinate variance is zero; positive A4 cannot follow from A1 alone.
theorem fixed_A1_zero_variance {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (δ : ℝ) (hδ : 0 < δ)
    (inputs : ℕ → Ω → List Bool) (hlen : ∀ c > 0, ∀ w, (inputs c w).length = c) :
    A1 constantErrorFamily (fun p q : ℝ => |p-q| ≤ δ) (0:ℝ) (δ/2) ∧
    (∀ c > 0, ∀ w, modelErrorSq constantErrorFamily (0:ℝ) (δ/2) (inputs c w) = (δ/2)^2) ∧
    (∀ sigma alpha : ℝ, ¬ A4Nat (fun c =>
      variance (fun w => errorVec constantErrorFamily (0:ℝ) (δ/2) (inputs c w) 0) μ) sigma alpha) := by
  constructor
  · change |(0:ℝ)-δ/2| ≤ δ
    rw [abs_of_nonpos (by linarith)]
    linarith
  constructor
  · intro c hc w
    rw [constant_family_errorSq 0 (δ/2) _ (by rw [hlen c hc w]; exact hc),sub_zero]
  · intro sigma alpha h
    have he : (fun w => errorVec constantErrorFamily (0:ℝ) (δ/2) (inputs 1 w) 0) =
        fun _ => δ/2 := by
      funext w
      rw [constant_family_error 0 (δ/2) _ (by rw [hlen 1 (by decide) w]; decide),sub_zero]
    have hh := h.2.2 1 (by decide)
    dsimp only at hh
    rw [he,constant_variance_zero] at hh
    norm_num [Accuracy.varianceLaw] at hh
    exact (ne_of_gt (sq_pos_of_pos h.1)) hh.symm


-- The bound is on actual random attention rates, even for input-dependent weights.
theorem bounded_rate_variance {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {n d : ℕ} (mode : MaskKind) (L : Layer d)
    (dQ dK : Mat d) (v : Ω → Seq (Vec d) n) (i : Fin n) (k : Fin d)
    (B H : ℝ) (hB : 0 ≤ B) (hH : 0 ≤ H)
    (hmeas : AEMeasurable (fun w => rate mode L dQ dK (v w) i k) μ)
    (h : ∀ᵐ w ∂μ, (∀ j ∈ keys mode i, |v w j k| ≤ B) ∧
      (∀ j ∈ keys mode i, |logitLinear L.Q L.K dQ dK (v w) i j| ≤ H)) :
    variance (fun w => rate mode L dQ dK (v w) i k) μ ≤ (2*B*H)^2 := by
  have he : ∀ᵐ w ∂μ, rate mode L dQ dK (v w) i k ∈ Icc (-(2*B*H)) (2*B*H) := by
    filter_upwards [h] with w hw
    exact abs_le.mp (rate_bounded mode L dQ dK (v w) i k B H hB hH hw.1 hw.2)
  have hh := variance_le_sq_of_bounded he hmeas
  calc
    _ ≤ ((2*B*H-(-(2*B*H)))/2)^2 := hh
    _ = _ := by ring

noncomputable def maxVectorEnergy {I Ω : Type*} {d : ℕ}
    (s : Finset I) (hs : s.Nonempty) (E : I → Ω → Vec d) (w : Ω) : ℝ :=
  s.sup' hs (fun i => normSq (E i w))

theorem expected_max_vector_bounds {I Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (μ : Measure Ω) (s : Finset I) (hs : s.Nonempty) (E : I → Ω → Vec d)
    (h : ∀ i ∈ s, Integrable (fun w => normSq (E i w)) μ)
    (hmax : Integrable (maxVectorEnergy s hs E) μ) :
    (s.sup' hs (fun i => ∫ w, normSq (E i w) ∂μ)) ≤
      (∫ w, maxVectorEnergy s hs E w ∂μ) ∧
      (∫ w, maxVectorEnergy s hs E w ∂μ) ≤ ∑ i ∈ s, ∫ w, normSq (E i w) ∂μ := by
  constructor
  · apply Finset.sup'_le hs
    intro i hi
    exact integral_mono (h i hi) hmax (fun w => Finset.le_sup' (fun i => normSq (E i w)) hi)
  · rw [← integral_finset_sum s h]
    apply integral_mono hmax (integrable_finset_sum s h)
    intro w
    apply Finset.sup'_le hs
    intro i hi
    exact Finset.single_le_sum (fun j _ => normSq_nonneg (E j w)) hi

-- A uniform two-sided bound on the norm of the maximum, at least one
-- position witnessing the lower bound, gives the same order in expectation.
theorem expected_max_order {I Ω : Type*} [MeasurableSpace Ω]
    (μ : ℝ → Measure Ω) (hμ : ∀ c, IsProbabilityMeasure (μ c))
    (s : ℝ → Finset I) (hs : ∀ c, (s c).Nonempty)
    (E : ℝ → I → Ω → ℝ) (β a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hint : ∀ᶠ c in atTop, Integrable (maxEnergy (s c) (hs c) (E c)) (μ c))
    (h : ∀ᶠ c in atTop, ∀ᵐ w ∂μ c,
      (∃ i ∈ s c, a*c^β ≤ (E c i w)^2) ∧
      (∀ i ∈ s c, (E c i w)^2 ≤ b*c^β)) :
    PowerOrder (fun c => ∫ w, maxEnergy (s c) (hs c) (E c) w ∂μ c) β := by
  refine ⟨a,b,ha,hb,?_⟩
  filter_upwards [hint,h] with c hi hc
  letI := hμ c
  have hl : ∀ᵐ w ∂μ c, a*c^β ≤ maxEnergy (s c) (hs c) (E c) w := by
    filter_upwards [hc] with w hw
    rcases hw.1 with ⟨i,him,hi'⟩
    exact hi'.trans (energy_le_max _ _ _ _ him)
  have hu : ∀ᵐ w ∂μ c, maxEnergy (s c) (hs c) (E c) w ≤ b*c^β := by
    filter_upwards [hc] with w hw
    exact Finset.sup'_le (hs c) _ hw.2
  constructor
  · simpa using integral_mono_ae (integrable_const (a*c^β)) hi hl
  · simpa using integral_mono_ae hi (integrable_const (b*c^β)) hu

-- Apply the two-sided layer theorem to the actual directional recursion D(1,x).
theorem fixed_directional_stack_order {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x : ℕ → ℝ → E) (D : ℕ → ℝ → (ℝ × E) →L[ℝ] E)
    (depth : ℕ) {α : ℝ} (ha : 0 < α)
    (h0 : PowerOrder (fun c => ‖x 0 c‖) α)
    (hr : ∀ k < depth, ∀ c, x (k+1) c = D k c (1,x k c))
    (h : ∀ k < depth, ∃ l U B : ℝ, 0 < l ∧ 0 < U ∧ 0 ≤ B ∧
      ∀ᶠ c in atTop, ‖D k c (1,0)‖ ≤ B ∧
      l*‖x k c‖ ≤ ‖D k c (0,x k c)‖ ∧ ‖D k c (0,x k c)‖ ≤ U*‖x k c‖) :
    PowerOrder (fun c => ‖x depth c‖^2) (2*α) := by
  apply order_square
  apply fixed_depth_two_sided (fun k c => ‖x k c‖) depth ha h0
  intro k hk
  rcases h k hk with ⟨l,U,B,hl,hU,hB,hk'⟩
  refine ⟨l,U,B,hl,hU,hB,?_⟩
  filter_upwards [hk'] with c hc
  rw [hr k hk c]
  exact joint_norm_bounds (D k c) (x k c) l U B hc.1 hc.2.1 hc.2.2

-- The fixed parameters also realize a simple length-indexed task.
-- The task is a one-token constant output, not a claim about addition/Hanoi.
def constantTask (c : ℕ) : Task Bool where
  valid := fun s => 0 < c ∧ s.length = c
  reference := fun _ => [false]

noncomputable def constantRun (p : ℝ) (s : List Bool) : Option (List Bool) :=
  some [predict constantErrorFamily simpleDecode p s]

theorem constant_ideal_realizes (c : ℕ) :
    Realizes (constantTask c) constantRun 0 := by
  intro s hs
  have hlen : 0 < s.length := by
    change 0 < c ∧ s.length = c at hs
    rw [hs.2]
    exact hs.1
  unfold constantRun predict
  rw [constant_stack_output 0 s hlen]
  simp [constantTask,simpleDecode]

theorem fixed_A1_realized (δ : ℝ) (hδ : 0 < δ) :
    FixedA1 constantErrorFamily (fun p q : ℝ => |p-q| ≤ δ) (0:ℝ) (δ/2)
      constantTask constantRun := by
  constructor
  · change |(0:ℝ)-δ/2| ≤ δ
    rw [abs_of_nonpos (by linarith)]
    linarith
  · exact constant_ideal_realizes

end LTIntRelease.ScalingBounds
