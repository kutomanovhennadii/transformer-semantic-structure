/- Training risk and causal use.
Related numbered paper statements: 278, 282, 309, 312, 313, 314, 315, 316, 318, 319. -/
import Mathlib

open scoped BigOperators

namespace LTIntRelease.LTInt.P04

-- q2 is the squared norm of the class contrast, V the conditional
-- residual energy. The preceding independent conditional-pair/Jensen
-- computation supplies ha,hb, not the conclusion itself.

/- Paper statement 312 (partial). -/
theorem energy_residual_bound (alpha beta q2 V R2 Ln La : ℝ)
    (hLn : 0 < Ln) (hR : q2+V ≤ R2)
    (ha : alpha^2 ≤ Ln^2*(q2+V/2))
    (hb : beta^2 ≤ La^2*(V/2)) :
    beta^2 ≤ La^2*(R2-alpha^2/Ln^2) := by
  have hp : 0 < Ln^2 := by positivity
  have h1 : alpha^2/Ln^2 ≤ q2+V/2 := (div_le_iff₀ hp).2 (by nlinarith only [ha])
  have h2 : V/2 ≤ R2-alpha^2/Ln^2 := by linarith only [h1,hR]
  exact hb.trans (mul_le_mul_of_nonneg_left h2 (sq_nonneg La))

/- Paper statements 312 (partial), 313 (partial). -/
theorem energy_common_bound (alpha beta q2 V R2 L : ℝ)
    (hR : q2+V ≤ R2) (ha : alpha^2 ≤ L^2*(q2+V/2))
    (hb : beta^2 ≤ L^2*(V/2)) :
    alpha^2+beta^2 ≤ L^2*R2 := by
  have hc := mul_le_mul_of_nonneg_left hR (sq_nonneg L)
  nlinarith only [ha,hb,hc]

/- Paper statement 313 (partial). -/
theorem weighted_cut_cauchy {ι : Type*} [Fintype ι]
    (c r a : ι → ℝ) (ha : ∀ i, 0 < a i) :
    (∑ i, c i*r i)^2 ≤ (∑ i, c i^2/a i)*(∑ i, a i*r i^2) := by
  let f : ι → ℝ := fun i => c i / Real.sqrt (a i)
  let g : ι → ℝ := fun i => Real.sqrt (a i)*r i
  have hfg : ∀ i, f i*g i = c i*r i := by
    intro i
    dsimp [f,g]
    field_simp [ne_of_gt (Real.sqrt_pos.2 (ha i))]
    ring
  have hf : ∀ i, f i^2 = c i^2/a i := by
    intro i
    dsimp [f]
    rw [div_pow, Real.sq_sqrt (ha i).le]
  have hg : ∀ i, g i^2 = a i*r i^2 := by
    intro i
    dsimp [g]
    rw [mul_pow, Real.sq_sqrt (ha i).le]
  simpa only [hfg,hf,hg] using
    Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ι) f g

/- Paper statement 313 (partial). -/
theorem weighted_cut_positive_attainment {ι : Type*} [Fintype ι]
    (c r : ι → ℝ) (hc : ∀ i, 0 < c i) (hr : ∀ i, 0 < r i) :
    (∑ i, c i^2/(c i/r i))*(∑ i, (c i/r i)*r i^2) = (∑ i, c i*r i)^2 := by
  have h1 : ∀ i, c i^2/(c i/r i) = c i*r i := by
    intro i
    field_simp [ne_of_gt (hc i), ne_of_gt (hr i)]
    ring
  have h2 : ∀ i, (c i/r i)*r i^2 = c i*r i := by
    intro i
    field_simp [ne_of_gt (hr i)]
    ring
  simp only [h1,h2]
  ring

/- Paper statement 314 (partial). -/
theorem cut_margin_lower (alpha beta C : ℝ)
    (h : alpha^2+beta^2 ≤ C^2) :
    alpha-Real.sqrt (C^2-alpha^2) ≤ alpha-beta := by
  have hb : beta ≤ Real.sqrt (C^2-alpha^2) :=
    Real.le_sqrt_of_sq_le (by linarith only [h])
  linarith only [hb]

/- Paper statements 282 (partial), 314 (partial), 315 (partial). -/
theorem cut_budget_E228 (alpha beta C s : ℝ)
    (hs : 0 < s) (ha : s ≤ alpha) (h : alpha^2+beta^2 ≤ C^2)
    (hc : C^2 < 2*s^2) :
    0 < alpha-beta := by
  by_contra! hn
  have hb : alpha ≤ beta := by linarith only [hn]
  have h1 := mul_nonneg (sub_nonneg.mpr ha) (show 0 ≤ alpha+s by linarith only [ha,hs])
  have h2 := mul_nonneg (sub_nonneg.mpr hb) (show 0 ≤ beta+alpha by linarith only [ha,hb,hs])
  nlinarith only [h,hc,h1,h2]

/- Paper statements 278 (partial), 312 (partial), 313 (partial), 314 (partial), 315 (partial). -/
theorem cut_budget_E236 (alpha beta C s : ℝ)
    (hs : 0 < s) (ha : s ≤ alpha) (h : alpha^2+beta^2 ≤ C^2)
    (hc : 4*C^2 < 5*s^2) :
    beta < alpha/2 := by
  by_contra! hn
  have h1 := mul_nonneg (sub_nonneg.mpr ha) (show 0 ≤ alpha+s by linarith only [ha,hs])
  have h2 := mul_nonneg (show 0 ≤ 2*beta-alpha by linarith only [hn])
    (show 0 ≤ 2*beta+alpha by linarith only [hn,ha,hs])
  nlinarith only [h,hc,h1,h2]

-- Finite strict reserve under the already proved transfer
-- estimates. No reachability assertion is encoded as an axiom.

/- Paper statements 309 (partial), 316 (partial), 318 (partial). -/
theorem reserve_stability (alpha beta alpha0 beta0 ea eb : ℝ)
    (ha : |alpha-alpha0| ≤ ea) (hb : |beta-beta0| ≤ eb) :
    alpha0/2-beta0-ea/2-eb ≤ alpha/2-beta := by
  have h1 := (abs_le.mp ha).1
  have h2 := (abs_le.mp hb).2
  linarith only [h1,h2]

-- The actual addressed spectral multiplier, not the width theorem.

/- Paper statement 319 (partial). -/
theorem cyclic_class_reserve (k d kappa alpha : ℝ)
    (hk : 0 < k) (hd : 0 < d) (ha : 0 < alpha)
    (h : kappa^2 < k*d^2) :
    0 < alpha/2 - (kappa^2/(k*d^2+kappa^2))*alpha := by
  have hden : 0 < k*d^2+kappa^2 := by positivity
  have hratio : kappa^2/(k*d^2+kappa^2) < 1/2 :=
    (div_lt_iff₀ hden).2 (by nlinarith only [h])
  have hh := mul_lt_mul_of_pos_right hratio ha
  linarith only [hh]

-- The parameter tube with all marked ports included.

/- Paper statement 315 (partial). -/
theorem parameter_cut_upper {ι : Type*} [Fintype ι]
    (L R L0 R0 A B : ι → ℝ) (d : ℝ)
    (hL : ∀ i, L i ≤ L0 i+B i*d)
    (hR : ∀ i, R i ≤ R0 i+A i*d)
    (hRn : ∀ i, 0 ≤ R i) (hLn : ∀ i, 0 ≤ L0 i+B i*d) :
    (∑ i, L i*R i) ≤ ∑ i, (L0 i+B i*d)*(R0 i+A i*d) :=
  Finset.sum_le_sum (fun i _ => mul_le_mul (hL i) (hR i) (hRn i) (hLn i))

end LTIntRelease.LTInt.P04

