/- Training risk and causal use.
Related numbered paper statements: 264, 266, 272, 273, 275, 308, 311, 314. -/
import Mathlib

open scoped BigOperators

namespace LTIntRelease.LTInt.P04

-- Algebraic log sum, also for unnormalized weights. For probability
-- laws use the support bridge to LadderInformation.finiteKL in Transfer.

/- Paper statements 264 (partial), 272 (partial). -/
noncomputable def cutLogSum {ι : Type*} [Fintype ι]
    (p q : ι → ℝ) : ℝ :=
  ∑ i, p i * Real.log (p i / q i)

/- Paper statements 264 (partial), 266 (partial). -/
theorem finiteKL_split {ι : Type*} [Fintype ι]
    (p m q : ι → ℝ)
    (hm : ∀ i, p i ≠ 0 → m i ≠ 0)
    (hq : ∀ i, p i ≠ 0 → q i ≠ 0) :
    cutLogSum p q =
      cutLogSum p m + ∑ i, p i * Real.log (m i / q i) := by
  unfold cutLogSum
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hp : p i = 0
  · simp [hp]
  · rw [Real.log_div hp (hq i hp), Real.log_div hp (hm i hp),
      Real.log_div (hm i hp) (hq i hp)]
    ring

/- Paper statements 264 (partial), 273 (partial), 308 (partial). -/
theorem finiteKL_nonnegative {ι : Type*} [Fintype ι]
    (p q : ι → ℝ) (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i)
    (hs : ∀ i, 0 < p i → 0 < q i)
    (hpMass : ∑ i, p i = 1) (hqMass : ∑ i, q i = 1) :
    0 ≤ cutLogSum p q := by
  have hpoint : ∀ i, p i - q i ≤ p i * Real.log (p i / q i) := by
    intro i
    by_cases hpi : p i = 0
    · simp [hpi, hq i]
    · have hpos : 0 < p i := lt_of_le_of_ne (hp i) (Ne.symm hpi)
      have hqpos := hs i hpos
      have hlog := Real.log_le_sub_one_of_pos (div_pos hqpos hpos)
      have hmul := mul_le_mul_of_nonneg_left hlog (hp i)
      have heq : p i * (q i / p i - 1) = q i - p i := by
        field_simp [hpi]
      rw [heq, Real.log_div (ne_of_gt hqpos) hpi] at hmul
      rw [Real.log_div hpi (ne_of_gt hqpos)]
      nlinarith only [hmul]
  have hmass : (∑ i, (p i - q i)) = 0 := by
    rw [Finset.sum_sub_distrib, hpMass, hqMass]
    norm_num
  calc
    0 = ∑ i, (p i - q i) := hmass.symm
    _ ≤ cutLogSum p q := Finset.sum_le_sum (fun i _ => hpoint i)

-- The same log identity is reused at every actual cut. The
-- conditional-distribution and grouping step is identified in the plan.

/- Paper statements 264 (partial), 272 (partial), 273 (partial). -/
theorem finiteKL_weighted_compensation {ι : Type*} [Fintype ι]
    (p p' m q : ι → ℝ) (a b : ℝ)
    (hm : ∀ i, p i ≠ 0 → m i ≠ 0)
    (hm' : ∀ i, p' i ≠ 0 → m i ≠ 0)
    (hq : ∀ i, p i ≠ 0 → q i ≠ 0)
    (hq' : ∀ i, p' i ≠ 0 → q i ≠ 0)
    (hmix : ∀ i, a * p i + b * p' i = (a + b) * m i) :
    a * cutLogSum p q + b * cutLogSum p' q =
    a * cutLogSum p m + b * cutLogSum p' m +
      (a+b) * cutLogSum m q := by
  have hsum :
      a * (∑ i, p i * Real.log (m i / q i)) +
      b * (∑ i, p' i * Real.log (m i / q i)) =
        (a+b) * cutLogSum m q := by
    unfold cutLogSum
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    calc
      a * (p i * Real.log (m i / q i)) + b * (p' i * Real.log (m i / q i)) =
          (a * p i + b * p' i) * Real.log (m i / q i) := by ring
      _ = (a+b) * (m i * Real.log (m i / q i)) := by rw [hmix i]; ring
  rw [finiteKL_split p m q hm hq, finiteKL_split p' m q hm' hq']
  calc
    _ = a * cutLogSum p m + b * cutLogSum p' m +
        (a * (∑ i, p i * Real.log (m i / q i)) +
         b * (∑ i, p' i * Real.log (m i / q i))) := by ring
    _ = _ := by rw [hsum]

/- Paper statement 273 (partial). -/
theorem collision_metric_numerator (a b L d J delta : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hL : 0 ≤ L) (hd : 0 ≤ d)
    (h1 : J - b*L*d ≤ delta) (h2 : J - a*L*d ≤ delta) :
    max 0 (J-delta) ≤ min a b * L * d := by
  rcases le_total a b with hab | hba
  · rw [min_eq_left hab]
    exact max_le (mul_nonneg (mul_nonneg ha hL) hd) (by linarith only [h2])
  · rw [min_eq_right hba]
    exact max_le (mul_nonneg (mul_nonneg hb hL) hd) (by linarith only [h1])

/- Paper statements 273 (partial), 275 (partial). -/
theorem collision_metric_distance (a b L d J delta : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hL : 0 < L) (hd : 0 ≤ d)
    (h1 : J - b*L*d ≤ delta) (h2 : J - a*L*d ≤ delta) :
    max 0 (J-delta) / (min a b * L) ≤ d := by
  have hp : 0 < min a b * L := mul_pos (lt_min ha hb) hL
  apply (div_le_iff₀ hp).2
  simpa only [mul_comm d (min a b * L)] using
    collision_metric_numerator a b L d J delta ha.le hb.le hL.le hd h1 h2

/- Paper statement 275 (partial). -/
theorem actual_pair_separation {Y : Type*} [PseudoMetricSpace Y]
    (p q p' q' : Y) (e e' : ℝ)
    (he : dist p q ≤ e) (he' : dist p' q' ≤ e') :
    dist p p' - e - e' ≤ dist q q' := by
  have h1 := dist_triangle p q p'
  have h2 := dist_triangle q q' p'
  rw [dist_comm q' p'] at h2
  linarith only [h1, h2, he, he']

/- Paper statements 311 (partial), 314 (partial). -/
theorem two_phase_population_bounds (D D1 D2 : ℝ)
    (h1 : 0 ≤ D1) (h2 : 0 ≤ D2) (h : D1 + D2/4 ≤ D) :
    D1 ≤ D ∧ D2 ≤ 4*D := by
  constructor <;> linarith only [h, h1, h2]

end LTIntRelease.LTInt.P04

