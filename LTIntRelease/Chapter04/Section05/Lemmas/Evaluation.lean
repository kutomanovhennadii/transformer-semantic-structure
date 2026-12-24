/- Auxiliary lemmas for the proofs of Section 4.5 of the paper (Theorem 399, items 4 and 5). They are
not statements of the paper; the statements are in `Section05.lean`. -/
import LTIntRelease.Chapter04.Section05.Definitions

namespace LTIntRelease.LTInt.Ch4
open Finset
noncomputable section

section Evaluation

variable {H F : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

theorem evalDist_nonneg (E : H →ₗ[ℝ] F) (U : Submodule ℝ H) (v : H) : 0 ≤ evalDist E U v :=
  Real.iInf_nonneg fun _ => norm_nonneg _

theorem evalDist_le (E : H →ₗ[ℝ] F) (U : Submodule ℝ H) (v : H) {u : H} (hu : u ∈ U) :
    evalDist E U v ≤ ‖E (v - u)‖ :=
  ciInf_le (f := fun u : U => ‖E (v - u)‖) ⟨0, by rintro _ ⟨u, rfl⟩; exact norm_nonneg _⟩ ⟨u, hu⟩

theorem evalDist_mono (E : H →ₗ[ℝ] F) {U U' : Submodule ℝ H} (h : U ≤ U') (v : H) :
    evalDist E U' v ≤ evalDist E U v :=
  le_ciInf fun u => evalDist_le E U' v (h u.2)

/-- Theorem 399, item 4: the two-sided bound passes to the squared distances to a subspace. -/
theorem evalDist_sq_bounds {E : H →ₗ[ℝ] F} {W : Submodule ℝ H} {η : ℝ} (hE : TwoSidedBound E W η)
    {v : H} (hv : v ∈ W) {U : Submodule ℝ H} (hU : U ≤ W) :
    (1 - η) * Metric.infDist v (U : Set H) ^ 2 ≤ evalDist E U v ^ 2 ∧
      evalDist E U v ^ 2 ≤ (1 + η) * Metric.infDist v (U : Set H) ^ 2 := by
  obtain ⟨hη0, hη1, hb⟩ := hE
  have key : ∀ u : U, (1 - η) * ‖v - u‖ ^ 2 ≤ ‖E (v - u)‖ ^ 2 ∧
      ‖E (v - u)‖ ^ 2 ≤ (1 + η) * ‖v - u‖ ^ 2 :=
    fun u => hb (v - u) (W.sub_mem hv (hU u.2))
  have hne : ((U : Set H)).Nonempty := ⟨0, U.zero_mem⟩
  set d := Metric.infDist v (U : Set H) with hd
  set e := evalDist E U v with he
  have hd0 : 0 ≤ d := Metric.infDist_nonneg
  have he0 : 0 ≤ e := evalDist_nonneg E U v
  have hs1 : 0 < Real.sqrt (1 + η) := Real.sqrt_pos.2 (by linarith)
  have hs2 : 0 ≤ Real.sqrt (1 - η) := Real.sqrt_nonneg _
  have hs1sq : Real.sqrt (1 + η) ^ 2 = 1 + η := Real.sq_sqrt (by linarith)
  have hs2sq : Real.sqrt (1 - η) ^ 2 = 1 - η := Real.sq_sqrt (by linarith)
  constructor
  · -- lower bound
    have h1 : Real.sqrt (1 - η) * d ≤ e := by
      refine le_ciInf fun u => ?_
      have hdu : d ≤ ‖v - u‖ := by
        have := Metric.infDist_le_dist_of_mem (x := v) (show (u : H) ∈ (U : Set H) from u.2)
        rwa [dist_eq_norm] at this
      have h2 : Real.sqrt (1 - η) * ‖v - u‖ ≤ ‖E (v - u)‖ := by
        refine le_of_sq_le_sq ?_ (norm_nonneg _)
        rw [mul_pow, hs2sq]
        exact (key u).1
      exact (mul_le_mul_of_nonneg_left hdu hs2).trans h2
    have h3 : (Real.sqrt (1 - η) * d) ^ 2 ≤ e ^ 2 :=
      pow_le_pow_left (mul_nonneg hs2 hd0) h1 2
    rwa [mul_pow, hs2sq] at h3
  · -- upper bound
    have h1 : e / Real.sqrt (1 + η) ≤ d := by
      rw [hd, Metric.le_infDist hne]
      intro y hy
      have hy' : y ∈ U := hy
      have h2 : ‖E (v - y)‖ ≤ Real.sqrt (1 + η) * ‖v - y‖ := by
        refine le_of_sq_le_sq ?_ (mul_nonneg hs1.le (norm_nonneg _))
        rw [mul_pow, hs1sq]
        exact (key ⟨y, hy'⟩).2
      have h3 : e ≤ ‖E (v - y)‖ := evalDist_le E U v hy'
      rw [dist_eq_norm, div_le_iff₀ hs1]
      linarith
    have h4 : e ≤ Real.sqrt (1 + η) * d := by
      rw [div_le_iff₀ hs1] at h1
      linarith
    have h5 : e ^ 2 ≤ (Real.sqrt (1 + η) * d) ^ 2 := pow_le_pow_left he0 h4 2
    rwa [mul_pow, hs1sq] at h5

/-- A real inequality behind Theorem 399, item 5. -/
theorem ratio_diff_le {n m n' m' η : ℝ} (hη0 : 0 ≤ η) (hη1 : η < 1) (hm : 0 < m) (hn0 : 0 ≤ n)
    (hnm : n ≤ m) (hnm' : n' ≤ m') (hn1 : (1 - η) * n ≤ n') (hn2 : n' ≤ (1 + η) * n)
    (hm1 : (1 - η) * m ≤ m') (hm2 : m' ≤ (1 + η) * m) :
    |n' / m' - n / m| ≤ 2 * η / (1 + η) := by
  have hn'0 : 0 ≤ n' := le_trans (mul_nonneg (by linarith) hn0) hn1
  have hm'pos : 0 < m' := lt_of_lt_of_le (mul_pos (by linarith) hm) hm1
  have hR0 : 0 ≤ n / m := div_nonneg hn0 hm.le
  have hR1 : n / m ≤ 1 := (div_le_one hm).2 hnm
  have hR'0 : 0 ≤ n' / m' := div_nonneg hn'0 hm'pos.le
  have hR'1 : n' / m' ≤ 1 := (div_le_one hm'pos).2 hnm'
  set a := (1 - η) / (1 + η) with ha
  set c := (1 + η) / (1 - η) with hc
  have h1η : 0 < 1 + η := by linarith
  have h1η' : 0 < 1 - η := by linarith
  have hac : a * c = 1 := by
    rw [ha, hc]
    field_simp
  have ha0 : 0 < a := div_pos h1η' h1η
  have hc1 : 1 ≤ c := by
    rw [hc, le_div_iff₀ h1η']
    linarith
  have h1a : 1 - a = 2 * η / (1 + η) := by
    rw [ha]
    field_simp
    ring
  have hlow : a * (n / m) ≤ n' / m' := by
    rw [ha, div_mul_div_comm, div_le_div_iff₀ (by positivity) hm'pos]
    have e1 : (1 - η) * n * m' ≤ n' * m' := mul_le_mul_of_nonneg_right hn1 hm'pos.le
    have e2 : n' * m' ≤ n' * ((1 + η) * m) := mul_le_mul_of_nonneg_left hm2 hn'0
    nlinarith
  have hup : n' / m' ≤ c * (n / m) := by
    rw [hc, div_mul_div_comm, div_le_div_iff₀ hm'pos (by positivity)]
    have e1 : n' * ((1 - η) * m) ≤ n' * m' := mul_le_mul_of_nonneg_left hm1 hn'0
    have e2 : n' * m' ≤ (1 + η) * n * m' := mul_le_mul_of_nonneg_right hn2 hm'pos.le
    nlinarith
  rw [← h1a, abs_le]
  constructor
  · -- n / m - n' / m' ≤ 1 - a
    nlinarith
  · -- n' / m' - n / m ≤ 1 - a
    by_cases hRa : n / m ≤ a
    · have hca : (c - 1) * (n / m) ≤ (c - 1) * a := mul_le_mul_of_nonneg_left hRa (by linarith)
      nlinarith
    · push_neg at hRa
      linarith

end Evaluation

end
end LTIntRelease.LTInt.Ch4
