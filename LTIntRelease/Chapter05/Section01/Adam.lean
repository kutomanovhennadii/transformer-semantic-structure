/- The method Adam in Section 5.1 of the paper: the step in each coordinate is bounded. -/
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

namespace LTIntRelease.LTInt.Ch5
open Finset
noncomputable section

/-! ### The method Adam -/

/-- The bias-corrected mean of the first `n` values with the coefficient `β`. -/
def adamMean (β : ℝ) (g : ℕ → ℝ) (n : ℕ) : ℝ :=
  (1 - β) * (∑ i ∈ range n, β ^ (n - 1 - i) * g i) / (1 - β ^ n)

/-- The step of Adam in one coordinate after `n` gradients: the corrected mean of the gradients
divided by the root of the corrected mean of their squares plus `ε`. -/
def adamStep (β₁ β₂ ε : ℝ) (g : ℕ → ℝ) (n : ℕ) : ℝ :=
  adamMean β₁ g n / (Real.sqrt (adamMean β₂ (fun i => g i ^ 2) n) + ε)

/-- A finite sum of the powers of `q < 1` in the reversed order is at most `1 / (1 - q)`. -/
theorem adam_geometric (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q < 1) (n : ℕ) :
    ∑ i ∈ range n, q ^ (n - 1 - i) ≤ 1 / (1 - q) := by
  rw [Finset.sum_range_reflect (fun i => q ^ i) n, one_div]
  exact (hasSum_geometric_of_lt_one hq0 hq1).summable.sum_le_tsum _ (fun i _ => pow_nonneg hq0 i)
    |>.trans (hasSum_geometric_of_lt_one hq0 hq1).tsum_eq.le

/-- The square of the corrected mean of the gradients is bounded by the corrected mean of their
squares. -/
theorem adam_mean_sq (β₁ β₂ : ℝ) (h1 : 0 ≤ β₁) (h1' : β₁ < 1) (h2 : 0 < β₂) (h2' : β₂ < 1)
    (h12 : β₁ ^ 2 < β₂) (g : ℕ → ℝ) (n : ℕ) (hn : 0 < n) :
    adamMean β₁ g n ^ 2 ≤
      1 / ((1 - β₂) * (1 - β₁ ^ 2 / β₂)) * adamMean β₂ (fun i => g i ^ 2) n := by
  have hq0 : 0 ≤ β₁ ^ 2 / β₂ := by positivity
  have hq1 : β₁ ^ 2 / β₂ < 1 := (div_lt_one h2).2 h12
  obtain ⟨S₁, hS₁⟩ : ∃ S₁, S₁ = ∑ i ∈ range n, β₁ ^ (n - 1 - i) * g i := ⟨_, rfl⟩
  obtain ⟨S₂, hS₂⟩ : ∃ S₂, S₂ = ∑ i ∈ range n, β₂ ^ (n - 1 - i) * g i ^ 2 := ⟨_, rfl⟩
  have hS₂0 : 0 ≤ S₂ := hS₂ ▸ Finset.sum_nonneg fun i _ => by positivity
  have hCS : S₁ ^ 2 ≤ 1 / (1 - β₁ ^ 2 / β₂) * S₂ := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (range n)
      (fun i => Real.sqrt ((β₁ ^ 2 / β₂) ^ (n - 1 - i)))
      (fun i => Real.sqrt (β₂ ^ (n - 1 - i)) * g i)
    have e1 : ∀ i, Real.sqrt ((β₁ ^ 2 / β₂) ^ (n - 1 - i)) *
        (Real.sqrt (β₂ ^ (n - 1 - i)) * g i) = β₁ ^ (n - 1 - i) * g i := by
      intro i
      rw [← mul_assoc, ← Real.sqrt_mul (pow_nonneg hq0 _), ← mul_pow,
        div_mul_cancel₀ _ h2.ne', ← pow_mul, mul_comm 2, pow_mul,
        Real.sqrt_sq (pow_nonneg h1 _)]
    have e2 : ∀ i, Real.sqrt ((β₁ ^ 2 / β₂) ^ (n - 1 - i)) ^ 2 = (β₁ ^ 2 / β₂) ^ (n - 1 - i) :=
      fun i => Real.sq_sqrt (pow_nonneg hq0 _)
    have e3 : ∀ i, (Real.sqrt (β₂ ^ (n - 1 - i)) * g i) ^ 2 = β₂ ^ (n - 1 - i) * g i ^ 2 :=
      fun i => by rw [mul_pow, Real.sq_sqrt (pow_nonneg h2.le _)]
    simp only [e1, e2, e3] at h
    rw [hS₁, hS₂]
    rw [hS₂] at hS₂0
    exact h.trans (mul_le_mul_of_nonneg_right (adam_geometric _ hq0 hq1 n) hS₂0)
  have hb1 : 1 - β₁ ≤ 1 - β₁ ^ n := by
    have := pow_le_of_le_one h1 h1'.le hn.ne'
    linarith
  have hb2 : 0 < 1 - β₂ ^ n := by
    have := pow_le_of_le_one h2.le h2'.le hn.ne'
    linarith
  have hb2' : 1 - β₂ ^ n ≤ 1 := by linarith [pow_nonneg h2.le n]
  have hc1 : 0 < 1 - β₁ := by linarith
  have hc2 : 0 < 1 - β₂ := by linarith
  have hcq : 0 < 1 - β₁ ^ 2 / β₂ := by linarith
  have hm : adamMean β₁ g n ^ 2 ≤ S₁ ^ 2 := by
    unfold adamMean
    rw [← hS₁, div_pow, mul_pow, div_le_iff₀ (pow_pos (lt_of_lt_of_le hc1 hb1) 2)]
    have h3 : (1 - β₁) ^ 2 ≤ (1 - β₁ ^ n) ^ 2 := pow_le_pow_left₀ hc1.le hb1 2
    nlinarith [mul_le_mul_of_nonneg_right h3 (sq_nonneg S₁)]
  have hv : (1 - β₂) * S₂ ≤ adamMean β₂ (fun i => g i ^ 2) n := by
    unfold adamMean
    rw [← hS₂, le_div_iff₀ hb2]
    nlinarith [mul_nonneg hc2.le hS₂0]
  calc adamMean β₁ g n ^ 2 ≤ 1 / (1 - β₁ ^ 2 / β₂) * S₂ := hm.trans hCS
    _ = 1 / ((1 - β₂) * (1 - β₁ ^ 2 / β₂)) * ((1 - β₂) * S₂) := by
        obtain ⟨K, hK⟩ : ∃ K, K = 1 - β₁ ^ 2 / β₂ := ⟨_, rfl⟩
        obtain ⟨J, hJ⟩ : ∃ J, J = 1 - β₂ := ⟨_, rfl⟩
        rw [← hK, ← hJ]
        rw [← hK] at hcq
        rw [← hJ] at hc2
        field_simp
        ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hv (by positivity)

/-- The step of Adam in one coordinate is bounded by a constant that depends only on the
coefficients of the method: `|m̂ / (√v̂ + ε)| ≤ ((1 - β₂) (1 - β₁² / β₂))^(-1/2)`. -/
theorem adam_step_bounded (β₁ β₂ ε : ℝ) (h1 : 0 ≤ β₁) (h1' : β₁ < 1) (h2 : 0 < β₂) (h2' : β₂ < 1)
    (h12 : β₁ ^ 2 < β₂) (hε : 0 < ε) (g : ℕ → ℝ) (n : ℕ) (hn : 0 < n) :
    |adamStep β₁ β₂ ε g n| ≤ Real.sqrt (1 / ((1 - β₂) * (1 - β₁ ^ 2 / β₂))) := by
  have hm := adam_mean_sq β₁ β₂ h1 h1' h2 h2' h12 g n hn
  obtain ⟨C, hC⟩ : ∃ C, C = 1 / ((1 - β₂) * (1 - β₁ ^ 2 / β₂)) := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v, v = adamMean β₂ (fun i => g i ^ 2) n := ⟨_, rfl⟩
  have hC0 : 0 ≤ C := by
    have h3 : 0 < 1 - β₁ ^ 2 / β₂ := by linarith [(div_lt_one h2).2 h12]
    rw [hC]
    exact div_nonneg zero_le_one (mul_nonneg (by linarith) h3.le)
  rw [← hC, ← hv] at hm
  unfold adamStep
  rw [← hC, ← hv, abs_div]
  have hs : 0 < Real.sqrt v + ε := by linarith [Real.sqrt_nonneg v]
  rw [abs_of_pos hs, div_le_iff₀ hs]
  have h4 : |adamMean β₁ g n| ≤ Real.sqrt C * Real.sqrt v := by
    rw [← Real.sqrt_mul hC0]
    exact Real.abs_le_sqrt hm
  nlinarith [mul_nonneg (Real.sqrt_nonneg C) hε.le]

end
end LTIntRelease.LTInt.Ch5
