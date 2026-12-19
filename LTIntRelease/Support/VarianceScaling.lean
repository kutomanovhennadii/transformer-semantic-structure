/- Shared formal support for the paper results. -/
import LTIntRelease.Support.Propagation
import LTIntRelease.Support.Accuracy

namespace LTIntRelease.VarianceScaling
open MeasureTheory ProbabilityTheory Filter Set
open scoped BigOperators Topology ENNReal
open LTIntRelease.Propagation

section Covariance
variable {Ω I : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
variable [IsProbabilityMeasure μ]

noncomputable def center (X : Ω → ℝ) : Ω → ℝ :=
  fun w => X w - ∫ a, X a ∂μ

noncomputable def cov (X Y : Ω → ℝ) : ℝ :=
  ∫ w, center μ X w * center μ Y w ∂μ

theorem center_memLp {X : Ω → ℝ} (hX : MemLp X 2 μ) :
    MemLp (center μ X) 2 μ := by
  exact hX.sub (memLp_const (∫ a, X a ∂μ))

theorem product_integrable_L2 {X Y : Ω → ℝ}
    (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) :
    Integrable (fun w => X w * Y w) μ := by
  have h := (((hX.add hY).integrable_sq.sub hX.integrable_sq).sub hY.integrable_sq).const_mul (1/2:ℝ)
  convert h using 1
  funext w
  simp only [Pi.add_apply, Pi.sub_apply]
  ring

theorem cov_integrable {X Y : Ω → ℝ}
    (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) :
    Integrable (fun w => center μ X w * center μ Y w) μ :=
  product_integrable_L2 μ (center_memLp μ hX) (center_memLp μ hY)

theorem cov_symm (X Y : Ω → ℝ) : cov μ X Y = cov μ Y X := by
  unfold cov
  apply integral_congr_ae
  exact ae_of_all _ (fun w => mul_comm _ _)

theorem cov_self {X : Ω → ℝ} (hX : MemLp X 2 μ) :
    cov μ X X = variance X μ := by
  rw [variance_eq_integral hX.1.aemeasurable]
  simp only [cov, center, pow_two]

theorem center_sum (s : Finset I) (X : I → Ω → ℝ)
    (h : ∀ i ∈ s, MemLp (X i) 2 μ) (w : Ω) :
    center μ (∑ i ∈ s, X i) w = ∑ i ∈ s, center μ (X i) w := by
  unfold center
  simp only [Finset.sum_apply]
  rw [integral_finset_sum s (fun i hi => (h i hi).integrable one_le_two), Finset.sum_sub_distrib]

theorem cov_sum_double (s : Finset I) (X : I → Ω → ℝ)
    (h : ∀ i ∈ s, MemLp (X i) 2 μ) :
    variance (∑ i ∈ s, X i) μ =
      ∑ i ∈ s, ∑ j ∈ s, cov μ (X i) (X j) := by
  classical
  rw [← cov_self μ (memLp_finset_sum' s h)]
  unfold cov
  have he : (fun w => center μ (∑ i ∈ s, X i) w * center μ (∑ i ∈ s, X i) w) =
      fun w => ∑ i ∈ s, ∑ j ∈ s, (center μ (X i) w * center μ (X j) w) := by
    funext w
    rw [center_sum μ s X h w, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
  rw [he, integral_finset_sum s (fun i hi => integrable_finset_sum s (fun j hj => cov_integrable μ (h i hi) (h j hj)))]
  apply Finset.sum_congr rfl
  intro i hi
  exact integral_finset_sum s (fun j hj => cov_integrable μ (h i hi) (h j hj))

noncomputable def offCov (s : Finset I) (X : I → Ω → ℝ) : ℝ := by
  classical
  exact ∑ i ∈ s, ∑ j ∈ s, (if i = j then 0 else cov μ (X i) (X j))

theorem covariance_diagonal_split (s : Finset I) (X : I → Ω → ℝ)
    (h : ∀ i ∈ s, MemLp (X i) 2 μ) :
    variance (∑ i ∈ s, X i) μ = (∑ i ∈ s, variance (X i) μ) + offCov μ s X := by
  classical
  rw [cov_sum_double μ s X h]
  unfold offCov
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  have hd : (∑ j ∈ s, (if i = j then cov μ (X i) (X j) else 0)) = variance (X i) μ := by
    rw [Finset.sum_eq_single i]
    · simp [cov_self μ (h i hi)]
    · intro j _ hj
      simp [Ne.symm hj]
    · intro hnot
      exact (hnot hi).elim
  rw [← hd, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  by_cases he : i = j <;> simp [he]

noncomputable def upperCov [LinearOrder I] (s : Finset I) (X : I → Ω → ℝ) : ℝ :=
  ∑ i ∈ s, ∑ j ∈ s, (if i < j then cov μ (X i) (X j) else 0)

-- M-135, the usual unordered-pair identity; no independence hypothesis.
theorem covariance_pair_identity [LinearOrder I] (s : Finset I) (X : I → Ω → ℝ)
    (h : ∀ i ∈ s, MemLp (X i) 2 μ) :
    variance (∑ i ∈ s, X i) μ =
      (∑ i ∈ s, variance (X i) μ) + 2 * upperCov μ s X := by
  classical
  rw [covariance_diagonal_split μ s X h]
  congr 1
  unfold offCov upperCov
  have he : (∑ i ∈ s, ∑ j ∈ s, (if i = j then 0 else cov μ (X i) (X j))) =
      (∑ i ∈ s, ∑ j ∈ s, (if i < j then cov μ (X i) (X j) else 0)) +
      (∑ i ∈ s, ∑ j ∈ s, (if j < i then cov μ (X i) (X j) else 0)) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rcases lt_trichotomy i j with hij | hij | hij
    · simp [hij, hij.ne, not_lt_of_ge hij.le]
    · simp [hij]
    · simp [hij, hij.ne.symm, not_lt_of_ge hij.le]
  have hswap : (∑ i ∈ s, ∑ j ∈ s, (if j < i then cov μ (X i) (X j) else 0)) =
      ∑ i ∈ s, ∑ j ∈ s, (if i < j then cov μ (X i) (X j) else 0) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [cov_symm μ (X j) (X i)]
  calc _ = (∑ i ∈ s, ∑ j ∈ s, (if i < j then cov μ (X i) (X j) else 0)) +
        (∑ i ∈ s, ∑ j ∈ s, (if j < i then cov μ (X i) (X j) else 0)) := by convert he
    _ = 2 * ∑ i ∈ s, ∑ j ∈ s, (if i < j then cov μ (X i) (X j) else 0) := by rw [hswap]; ring

theorem uncorrelated_variance (s : Finset I) (X : I → Ω → ℝ)
    (h : ∀ i ∈ s, MemLp (X i) 2 μ)
    (hc : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → cov μ (X i) (X j) = 0) :
    variance (∑ i ∈ s, X i) μ = ∑ i ∈ s, variance (X i) μ := by
  classical
  rw [covariance_diagonal_split μ s X h]
  have ho : offCov μ s X = 0 := by
    unfold offCov
    apply Finset.sum_eq_zero
    intro i hi
    apply Finset.sum_eq_zero
    intro j hj
    by_cases he : i = j
    · simp [he]
    · simp [he, hc i hi j hj he]
  rw [ho, add_zero]

theorem independent_variance (s : Finset I) (X : I → Ω → ℝ)
    (h : ∀ i ∈ s, MemLp (X i) 2 μ)
    (hi : Set.Pairwise (↑s : Set I) (fun i j => IndepFun (X i) (X j) μ)) :
    variance (∑ i ∈ s, X i) μ = ∑ i ∈ s, variance (X i) μ :=
  IndepFun.variance_sum h hi

-- Constant deterministic coefficients, not random attention weights.
theorem center_scale (a : ℝ) (X : Ω → ℝ) (w : Ω) :
    center μ (fun x => a * X x) w = a * center μ X w := by
  unfold center
  rw [integral_const_mul]
  ring

theorem cov_scale (a b : ℝ) (X Y : Ω → ℝ) :
    cov μ (fun w => a * X w) (fun w => b * Y w) = a*b*cov μ X Y := by
  unfold cov
  rw [← integral_const_mul]
  apply integral_congr_ae
  exact ae_of_all _ (fun w => by dsimp only; rw [center_scale μ, center_scale μ]; ring)

theorem weighted_variance (s : Finset I) (a : I → ℝ) (X : I → Ω → ℝ)
    (h : ∀ i ∈ s, MemLp (X i) 2 μ) :
    variance (∑ i ∈ s, (fun w => a i * X i w)) μ =
      ∑ i ∈ s, ∑ j ∈ s, (a i*a j*cov μ (X i) (X j)) := by
  rw [cov_sum_double μ s (fun i w => a i * X i w) (fun i hi => (h i hi).const_mul _)]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  exact cov_scale μ _ _ _ _

theorem weighted_uncorrelated (s : Finset I) (a : I → ℝ) (X : I → Ω → ℝ)
    (h : ∀ i ∈ s, MemLp (X i) 2 μ)
    (hc : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → cov μ (X i) (X j) = 0) :
    variance (∑ i ∈ s, (fun w => a i * X i w)) μ =
      ∑ i ∈ s, (a i)^2 * variance (X i) μ := by
  rw [uncorrelated_variance μ s (fun i w => a i * X i w)
    (fun i hi => (h i hi).const_mul _) (fun i hi j hj hij => by rw [cov_scale μ, hc i hi j hj hij]; ring)]
  apply Finset.sum_congr rfl
  intro i _
  exact variance_mul _ _ _

theorem average_uncorrelated {m : ℕ} (hm : 0 < m) (X : Fin m → Ω → ℝ) (v : ℝ)
    (h : ∀ i, MemLp (X i) 2 μ) (hv : ∀ i, variance (X i) μ = v)
    (hc : ∀ i j, i ≠ j → cov μ (X i) (X j) = 0) :
    variance (fun w => (∑ i : Fin m, X i w)/(m:ℝ)) μ = v/(m:ℝ) := by
  have he : (fun w => (∑ i : Fin m, X i w)/(m:ℝ)) =
      ∑ i : Fin m, (fun w => (1/(m:ℝ))*X i w) := by
    funext w
    simp only [Finset.sum_apply, ← Finset.mul_sum]
    ring
  rw [he, weighted_uncorrelated μ Finset.univ (fun _ => 1/(m:ℝ)) X
    (fun i _ => h i) (fun i _ j _ hij => hc i j hij)]
  simp only [hv, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [show (m:ℝ) ≠ 0 by exact_mod_cast hm.ne'] <;> ring

theorem common_sum (m : ℕ) (X : Ω → ℝ) :
    variance (∑ _i : Fin m, X) μ = (m:ℝ)^2 * variance X μ := by
  have he : (∑ _i : Fin m, X) = fun w => (m:ℝ)*X w := by
    funext w
    simp [Finset.sum_const, nsmul_eq_mul, Finset.sum_apply]
  rw [he, variance_mul]

theorem common_average {m : ℕ} (hm : 0 < m) (X : Ω → ℝ) :
    (fun w => (∑ _i : Fin m, X w)/(m:ℝ)) = X := by
  funext w
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [show (m:ℝ) ≠ 0 by exact_mod_cast hm.ne']

theorem cov_shared_parameter (a b : ℝ) (X Y : Ω → ℝ)
    (h : cov μ X Y = 0) :
    cov μ (fun w => a*X w) (fun w => b*Y w) = 0 := by
  rw [cov_scale μ,h,mul_zero]

theorem cov_negative_copy (X : Ω → ℝ) (hX : MemLp X 2 μ) :
    cov μ X (fun w => -X w) = -variance X μ := by
  have he : (fun w => -X w) = fun w => (-1:ℝ)*X w := by funext w; ring
  have h1 : (fun w => (1:ℝ)*X w) = X := by simp
  calc
    _ = cov μ (fun w => (1:ℝ)*X w) (fun w => (-1:ℝ)*X w) := by rw [h1, ← he]
    _ = _ := by rw [cov_scale μ, cov_self μ hX]; ring

theorem repeated_cancellation (m : ℕ) (X : Ω → ℝ) :
    (fun w => ∑ _i : Fin m, (X w + (-X w))) = 0 := by
  funext w
  simp

-- Constructive sums are possible, not necessary for a finite alphabet.
theorem repeated_cancellation_variance (m : ℕ) (X : Ω → ℝ) :
    variance (fun w => ∑ _i : Fin m, (X w + (-X w))) μ = 0 := by
  rw [repeated_cancellation m X, variance_zero]

theorem equicorrelated_variance (s : Finset I) (X : I → Ω → ℝ) (v ρ : ℝ)
    (h : ∀ i ∈ s, MemLp (X i) 2 μ)
    (hv : ∀ i ∈ s, variance (X i) μ = v)
    (hc : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → cov μ (X i) (X j) = ρ*v) :
    variance (∑ i ∈ s, X i) μ = v*((s.card:ℝ)+ρ*(s.card:ℝ)*((s.card:ℝ)-1)) := by
  classical
  rw [cov_sum_double μ s X h]
  have hr : ∀ i ∈ s, (∑ j ∈ s, cov μ (X i) (X j)) =
      v + ((s.card:ℝ)-1)*(ρ*v) := by
    intro i hi
    have he : (∑ j ∈ s, cov μ (X i) (X j)) =
        ∑ j ∈ s, ((if j = i then v-ρ*v else 0)+ρ*v) := by
      apply Finset.sum_congr rfl
      intro j hj
      by_cases e : j = i
      · subst j
        rw [cov_self μ (h i hi), hv i hi]
        simp
      · simp [e,hc i hi j hj (Ne.symm e)]
    rw [he, Finset.sum_add_distrib]
    have hs : (∑ j ∈ s, (if j = i then v-ρ*v else 0)) = v-ρ*v := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hj
        simp [hj]
      · intro hn
        exact (hn hi).elim
    rw [hs, Finset.sum_const, nsmul_eq_mul]
    ring
  calc
    (∑ i ∈ s, ∑ j ∈ s, cov μ (X i) (X j)) =
        ∑ _i ∈ s, (v+((s.card:ℝ)-1)*(ρ*v)) :=
      Finset.sum_congr rfl hr
    _ = _ := by rw [Finset.sum_const,nsmul_eq_mul]; ring

theorem equicorrelation_lower (s : Finset I) (X : I → Ω → ℝ) (v ρ : ℝ)
    (h : ∀ i ∈ s, MemLp (X i) 2 μ) (hv0 : 0 < v) (hm : 2 ≤ s.card)
    (hv : ∀ i ∈ s, variance (X i) μ = v)
    (hc : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → cov μ (X i) (X j) = ρ*v) :
    -1/((s.card:ℝ)-1) ≤ ρ := by
  have hn := variance_nonneg (∑ i ∈ s, X i) μ
  rw [equicorrelated_variance μ s X v ρ h hv hc] at hn
  have hm' : (2:ℝ) ≤ s.card := by exact_mod_cast hm
  have hp : 0 < v*(s.card:ℝ) := by positivity
  have he : v*((s.card:ℝ)+ρ*(s.card:ℝ)*((s.card:ℝ)-1)) =
      (v*(s.card:ℝ))*(1+ρ*((s.card:ℝ)-1)) := by ring
  rw [he] at hn
  have hn' : 0 ≤ 1+ρ*((s.card:ℝ)-1) := nonneg_of_mul_nonneg_right hn hp
  apply (div_le_iff₀ (by linarith : 0 < (s.card:ℝ)-1)).2
  linarith

theorem equicorrelation_upper {X Y : Ω → ℝ} (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ)
    {v ρ : ℝ} (hv : 0 < v) (hx : variance X μ = v) (hy : variance Y μ = v)
    (hc : cov μ X Y = ρ*v) : ρ ≤ 1 := by
  have hI := cov_integrable μ hX hY
  have hpos : 0 ≤ ∫ w, (center μ X w - center μ Y w)^2 ∂μ :=
    integral_nonneg (fun _ => sq_nonneg _)
  have he : (fun w => (center μ X w-center μ Y w)^2) =
      fun w => (center μ X w)^2 + (center μ Y w)^2 - 2*(center μ X w*center μ Y w) := by
    funext w; ring
  rw [he, integral_sub (f := fun w => (center μ X w)^2 + (center μ Y w)^2) (g := fun w => 2*(center μ X w*center μ Y w))
      ((center_memLp μ hX).integrable_sq.add (center_memLp μ hY).integrable_sq) (hI.const_mul 2),
    integral_add (center_memLp μ hX).integrable_sq (center_memLp μ hY).integrable_sq,
    integral_const_mul] at hpos
  rw [variance_eq_integral hX.1.aemeasurable] at hx
  rw [variance_eq_integral hY.1.aemeasurable] at hy
  change (∫ w, (center μ X w)^2 ∂μ) = v at hx
  change (∫ w, (center μ Y w)^2 ∂μ) = v at hy
  change (∫ w, center μ X w * center μ Y w ∂μ) = ρ*v at hc
  rw [hx,hy,hc] at hpos
  by_contra hn
  have hp := mul_pos (sub_pos.mpr (lt_of_not_ge hn)) hv
  nlinarith

end Covariance

-- Positive two-sided power bounds; no claim of asymptotic ratio 1.
def PowerOrder (f : ℝ → ℝ) (β : ℝ) : Prop :=
  ∃ a b : ℝ, 0 < a ∧ 0 < b ∧
    ∀ᶠ c in atTop, a*c^β ≤ f c ∧ f c ≤ b*c^β

def PowerUpper (f : ℝ → ℝ) (β : ℝ) : Prop :=
  ∃ b : ℝ, 0 < b ∧ ∀ᶠ c in atTop, f c ≤ b*c^β

def A4 (v : ℝ → ℝ) (sigma alpha : ℝ) : Prop :=
  0 < sigma ∧ 0 < alpha ∧ ∀ c > 0, v c = Accuracy.varianceLaw sigma alpha c

def A4Nat (v : ℕ → ℝ) (sigma alpha : ℝ) : Prop :=
  0 < sigma ∧ 0 < alpha ∧ ∀ c : ℕ, 0 < c → v c = Accuracy.varianceLaw sigma alpha c

theorem A4_implies_order {v : ℝ → ℝ} {sigma alpha : ℝ} (h : A4 v sigma alpha) :
    PowerOrder v (2*alpha) := by
  refine ⟨sigma^2,sigma^2,pow_pos h.1 2,pow_pos h.1 2,?_⟩
  filter_upwards [eventually_gt_atTop (0:ℝ)] with c hc
  rw [h.2.2 c hc]
  exact ⟨le_rfl,le_rfl⟩

-- Comparable variance and a comparable number of contributions.
theorem linear_order {v m : ℝ → ℝ} {a b l u : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hl : 0 < l) (hu : 0 < u)
    (hm : ∀ᶠ c in atTop, a*c ≤ m c ∧ m c ≤ b*c)
    (hv : ∀ᶠ c in atTop, l*m c ≤ v c ∧ v c ≤ u*m c) :
    PowerOrder v (2*(1/2:ℝ)) := by
  refine ⟨l*a,u*b,mul_pos hl ha,mul_pos hu hb,?_⟩
  filter_upwards [hm,hv] with c hc hvc
  have h1 := mul_le_mul_of_nonneg_left hc.1 hl.le
  have h2 := mul_le_mul_of_nonneg_left hc.2 hu.le
  norm_num [Real.rpow_one]
  constructor <;> nlinarith [hvc.1,hvc.2]

theorem quadratic_order {v m : ℝ → ℝ} {a b l u : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hl : 0 < l) (hu : 0 < u)
    (hm : ∀ᶠ c in atTop, a*c ≤ m c ∧ m c ≤ b*c)
    (hv : ∀ᶠ c in atTop, l*(m c)^2 ≤ v c ∧ v c ≤ u*(m c)^2) :
    PowerOrder v (2*(1:ℝ)) := by
  refine ⟨l*a^2,u*b^2,by positivity,by positivity,?_⟩
  filter_upwards [hm,hv,eventually_ge_atTop (0:ℝ)] with c hc hvc hc0
  have hm0 : 0 ≤ m c := (mul_nonneg ha.le hc0).trans hc.1
  have h1 : (a*c)^2 ≤ (m c)^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hc.1) (add_nonneg hm0 (mul_nonneg ha.le hc0))]
  have h2 : (m c)^2 ≤ (b*c)^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hc.2) (add_nonneg hm0 (mul_nonneg hb.le hc0))]
  have h3 := mul_le_mul_of_nonneg_left h1 hl.le
  have h4 := mul_le_mul_of_nonneg_left h2 hu.le
  norm_num [Real.rpow_two]
  constructor <;> nlinarith [hvc.1,hvc.2]

theorem equicorrelation_positive_bounds {m v ρ : ℝ}
    (hm : 1 ≤ m) (hv : 0 < v) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) :
    v*ρ*m^2 ≤ v*(m+ρ*m*(m-1)) ∧
      v*(m+ρ*m*(m-1)) ≤ v*m^2 := by
  have h1 := mul_nonneg (sub_nonneg.mpr hρ1) (show 0 ≤ m by linarith)
  have h2 := mul_nonneg (sub_nonneg.mpr hρ1) (mul_nonneg (show 0 ≤ m by linarith) (sub_nonneg.mpr hm))
  constructor
  · nlinarith [mul_nonneg hv.le h1]
  · nlinarith [mul_nonneg hv.le h2]

-- Off-diagonal total, not simply the existence of some correlation.
theorem positive_covariance_bounds {m diag off l u v : ℝ}
    (hm : 1 ≤ m) (hd : 0 ≤ diag) (hdu : diag ≤ u*m)
    (hl : 0 < l) (hu : 0 ≤ u) (ho : l*m^2 ≤ off)
    (hou : off ≤ v*m^2) :
    l*m^2 ≤ diag+off ∧ diag+off ≤ (u+v)*m^2 := by
  have h := mul_nonneg hu (mul_nonneg (show 0 ≤ m by linarith) (sub_nonneg.mpr hm))
  constructor <;> nlinarith

theorem no_positive_power_bounded {f : ℝ → ℝ} {β B : ℝ}
    (hβ : 0 < β) (h : ∀ᶠ c in atTop, f c ≤ B) :
    ¬ PowerOrder f β := by
  rintro ⟨a,b,ha,hb,hscale⟩
  have hp : Tendsto (fun c : ℝ => c^β) atTop atTop :=
    tendsto_rpow_atTop hβ
  have ht : ∀ᶠ c : ℝ in atTop, B/a < c^β :=
    hp.eventually (eventually_gt_atTop (B/a))
  have he : ∀ᶠ c : ℝ in atTop, False := by
    filter_upwards [h,hscale,ht] with c hc hs ht
    have hz := (div_lt_iff₀ ha).1 ht
    nlinarith [hs.1]
  exact he.exists.elim (fun _ hfalse => hfalse)


-- Direct links from the L² ensemble hypotheses to the two-sided order.
theorem linear_ensemble_order {Ω I : Type*} [MeasurableSpace Ω]
    (μ : ℝ → Measure Ω) (hμ : ∀ c, IsProbabilityMeasure (μ c))
    (s : ℝ → Finset I) (X : ℝ → I → Ω → ℝ) {a b l u : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hl : 0 < l) (hu : 0 < u)
    (hm : ∀ᶠ c in atTop, a*c ≤ ((s c).card:ℝ) ∧ ((s c).card:ℝ) ≤ b*c)
    (hL2 : ∀ᶠ c in atTop, ∀ i ∈ s c, MemLp (X c i) 2 (μ c))
    (hc : ∀ᶠ c in atTop, ∀ i ∈ s c, ∀ j ∈ s c, i ≠ j → cov (μ c) (X c i) (X c j) = 0)
    (hv : ∀ᶠ c in atTop, ∀ i ∈ s c, l ≤ variance (X c i) (μ c) ∧ variance (X c i) (μ c) ≤ u) :
    PowerOrder (fun c => variance (∑ i ∈ s c, X c i) (μ c)) (2*(1/2:ℝ)) := by
  apply linear_order ha hb hl hu hm
  filter_upwards [hL2,hc,hv] with c hL hc' hv'
  letI := hμ c
  rw [uncorrelated_variance (μ c) (s c) (X c) hL hc']
  constructor
  · calc
      l*((s c).card:ℝ) = ∑ _i ∈ s c, l := by rw [Finset.sum_const,nsmul_eq_mul,mul_comm]
      _ ≤ _ := Finset.sum_le_sum (fun i hi => (hv' i hi).1)
  · calc
      _ ≤ ∑ _i ∈ s c, u := Finset.sum_le_sum (fun i hi => (hv' i hi).2)
      _ = u*((s c).card:ℝ) := by rw [Finset.sum_const,nsmul_eq_mul,mul_comm]

theorem quadratic_ensemble_order {Ω I : Type*} [MeasurableSpace Ω]
    (μ : ℝ → Measure Ω) (hμ : ∀ c, IsProbabilityMeasure (μ c))
    (s : ℝ → Finset I) (X : ℝ → I → Ω → ℝ) {a b l u v : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hl : 0 < l) (hu : 0 ≤ u) (hv : 0 < v)
    (hm : ∀ᶠ c in atTop, a*c ≤ ((s c).card:ℝ) ∧ ((s c).card:ℝ) ≤ b*c)
    (hm1 : ∀ᶠ c in atTop, 1 ≤ ((s c).card:ℝ))
    (hL2 : ∀ᶠ c in atTop, ∀ i ∈ s c, MemLp (X c i) 2 (μ c))
    (hdiag : ∀ᶠ c in atTop, (∑ i ∈ s c, variance (X c i) (μ c)) ≤ u*((s c).card:ℝ))
    (hoff : ∀ᶠ c in atTop, l*((s c).card:ℝ)^2 ≤ offCov (μ c) (s c) (X c) ∧
      offCov (μ c) (s c) (X c) ≤ v*((s c).card:ℝ)^2) :
    PowerOrder (fun c => variance (∑ i ∈ s c, X c i) (μ c)) (2*(1:ℝ)) := by
  apply quadratic_order ha hb hl (show 0 < u+v by linarith) hm
  filter_upwards [hm1,hL2,hdiag,hoff] with c hm' hL hd ho
  letI := hμ c
  rw [covariance_diagonal_split (μ c) (s c) (X c) hL]
  exact positive_covariance_bounds hm' (Finset.sum_nonneg (fun i _ => variance_nonneg (X c i) (μ c)))
    hd hl hu ho.1 ho.2

-- A fixed negative common correlation cannot survive unbounded counts.
theorem fixed_equicorrelation_nonnegative (m : ℝ → ℝ) (ρ : ℝ)
    (hm : Tendsto m atTop atTop)
    (h : ∀ᶠ c in atTop, 1 < m c ∧ -1/(m c-1) ≤ ρ) :
    0 ≤ ρ := by
  by_contra hn
  have hρ : ρ < 0 := lt_of_not_ge hn
  have hp : 0 < -ρ := neg_pos.mpr hρ
  have ht : ∀ᶠ c in atTop, 1+1/(-ρ) < m c :=
    hm.eventually (eventually_gt_atTop (1+1/(-ρ)))
  have hz : ∀ᶠ c : ℝ in atTop, False := by
    filter_upwards [h,ht] with c hc ht'
    have h1 := (div_le_iff₀ (sub_pos.mpr hc.1)).1 hc.2
    have h2 : 1/(-ρ) < m c-1 := by linarith
    have h3 := (div_lt_iff₀ hp).1 h2
    nlinarith
  exact hz.exists.elim (fun _ hfalse => hfalse)

-- Two-sided order alone is strictly weaker than an exact constant power law.
theorem order_not_exact_A4 :
    PowerOrder (fun c : ℝ => c+1) (2*(1/2:ℝ)) ∧
    ∀ sigma : ℝ, ¬ A4 (fun c : ℝ => c+1) sigma (1/2) := by
  constructor
  · refine ⟨1,2,by norm_num,by norm_num,?_⟩
    filter_upwards [eventually_ge_atTop (1:ℝ)] with c hc
    norm_num [Real.rpow_one]
    first | (constructor <;> linarith) | linarith
  · intro sigma h
    have h1 := h.2.2 1 (by norm_num)
    have h2 := h.2.2 2 (by norm_num)
    norm_num [Accuracy.varianceLaw,Real.rpow_one] at h1 h2
    nlinarith

end LTIntRelease.VarianceScaling
