/- Auxiliary lemmas for the proofs of Section 4.5 of the paper (Theorem 405). They are not statements
of the paper; the statements are in `Section05.lean`. -/
import LTIntRelease.Chapter04.Section05.Definitions

namespace LTIntRelease.LTInt.Ch4
open Finset
open scoped Classical
noncomputable section

section Variability

variable {D A V V' : Type*} [Fintype D] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup V'] [InnerProductSpace ℝ V']

theorem classMass_nonneg (ν : D → ℝ) (hν : ∀ d, 0 ≤ ν d) {Z : Type*} (f : D → Z) (z : Z) :
    0 ≤ classMass ν f z :=
  Finset.sum_nonneg fun d _ => hν d

theorem le_classMass (ν : D → ℝ) (hν : ∀ d, 0 ≤ ν d) (I : D → A) (d : D) :
    ν d ≤ classMass ν I (I d) := by
  unfold classMass
  exact Finset.single_le_sum (f := ν) (fun d' _ => hν d') (by simp)

/-- The within-class variance as a weighted sum of squared pairwise distances in one class. -/
theorem fiberVariability_eq_pairs (ν : D → ℝ) (hν : ∀ d, 0 ≤ ν d) (I : D → A) (W : D → V) :
    fiberVariability ν I W = ∑ d, ∑ d' ∈ univ.filter (fun d' => I d' = I d),
      ν d * ν d' / (2 * classMass ν I (I d)) * ‖W d - W d'‖ ^ 2 := by
  have hcl : ∀ d d', I d' = I d →
      univ.filter (fun x => I x = I d') = univ.filter (fun x => I x = I d) := by
    intro d d' h
    ext x
    simp [h]
  have hc_eq : ∀ d d', I d' = I d → classMass ν I (I d') = classMass ν I (I d) := by
    intro d d' h
    unfold classMass
    rw [hcl d d' h]
  have hμ_eq : ∀ d d', I d' = I d → condMean ν I W d' = condMean ν I W d := by
    intro d d' h
    unfold condMean
    rw [hc_eq d d' h, hcl d d' h]
  set c : D → ℝ := fun d => classMass ν I (I d) with hc
  set μ : D → V := fun d => condMean ν I W d with hμ
  have hνc : ∀ d, ν d / (2 * c d) * c d = ν d / 2 := by
    intro d
    by_cases h0 : c d = 0
    · have : ν d = 0 := le_antisymm (h0 ▸ le_classMass ν hν I d) (hν d)
      simp [this, h0]
    · field_simp
      ring
  have hνc2 : ∀ d, ν d * (c d / (2 * c d)) = ν d / 2 := by
    intro d
    by_cases h0 : c d = 0
    · have : ν d = 0 := le_antisymm (h0 ▸ le_classMass ν hν I d) (hν d)
      simp [this]
    · field_simp
      ring
  have hsum0 : ∀ d, ∑ d' ∈ univ.filter (fun d' => I d' = I d), ν d' • (W d' - μ d) = 0 := by
    intro d
    by_cases h0 : c d = 0
    · refine Finset.sum_eq_zero fun d' hd' => ?_
      have hd'' : I d' = I d := by simpa using hd'
      have : ν d' = 0 := by
        refine le_antisymm ?_ (hν d')
        have := le_classMass ν hν I d'
        rw [hc_eq d d' hd''] at this
        exact h0 ▸ this
      simp [this]
    · simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul]
      have : (∑ d' ∈ univ.filter (fun d' => I d' = I d), ν d') = c d := rfl
      rw [this]
      simp only [hμ, condMean, hc, smul_smul]
      rw [mul_inv_cancel₀ h0, one_smul, sub_self]
  have hpair : ∀ d, ∀ d' ∈ univ.filter (fun d' => I d' = I d),
      ‖W d - W d'‖ ^ 2 = ‖W d - μ d‖ ^ 2 + ‖W d' - μ d'‖ ^ 2 -
        2 * @inner ℝ V _ (W d - μ d) (W d' - μ d') := by
    intro d d' hd'
    have hd'' : I d' = I d := by simpa using hd'
    have h1 : μ d' = μ d := hμ_eq d d' hd''
    have h2 : W d - W d' = (W d - μ d) - (W d' - μ d') := by
      rw [h1]
      abel
    rw [h2, norm_sub_sq_real, h1]
    ring
  simp only [fiberVariability]
  have hR : ∀ d, ∑ d' ∈ univ.filter (fun d' => I d' = I d),
      ν d * ν d' / (2 * classMass ν I (I d)) * ‖W d - W d'‖ ^ 2 =
      ∑ d' ∈ univ.filter (fun d' => I d' = I d), (ν d / (2 * c d) * ν d' * ‖W d - μ d‖ ^ 2 +
        ν d / (2 * c d) * (ν d' * ‖W d' - μ d'‖ ^ 2) -
        2 * (ν d / (2 * c d)) * @inner ℝ V _ (W d - μ d) (ν d' • (W d' - μ d))) := by
    intro d
    refine Finset.sum_congr rfl fun d' hd' => ?_
    have hd'' : I d' = I d := by simpa using hd'
    have h1 : μ d' = μ d := hμ_eq d d' hd''
    rw [hpair d d' hd', h1, real_inner_smul_right]
    simp only [hc]
    ring
  simp_rw [hR]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  -- the three double sums
  have T1 : ∑ d, ∑ d' ∈ univ.filter (fun d' => I d' = I d),
      ν d / (2 * c d) * ν d' * ‖W d - μ d‖ ^ 2 = (∑ d, ν d * ‖W d - μ d‖ ^ 2) / 2 := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [← Finset.sum_mul, ← Finset.mul_sum]
    have : (∑ d' ∈ univ.filter (fun d' => I d' = I d), ν d') = c d := rfl
    rw [this]
    calc ν d / (2 * c d) * c d * ‖W d - μ d‖ ^ 2 = ν d / 2 * ‖W d - μ d‖ ^ 2 := by rw [hνc d]
      _ = ν d * ‖W d - μ d‖ ^ 2 / 2 := by ring
  have T2 : ∑ d, ∑ d' ∈ univ.filter (fun d' => I d' = I d),
      ν d / (2 * c d) * (ν d' * ‖W d' - μ d'‖ ^ 2) = (∑ d, ν d * ‖W d - μ d‖ ^ 2) / 2 := by
    rw [Finset.sum_comm' (t' := univ) (s' := fun d' => univ.filter (fun d => I d = I d'))
      (by intro d d'; simp [eq_comm])]
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun d' _ => ?_
    have : ∀ d ∈ univ.filter (fun d => I d = I d'),
        ν d / (2 * c d) * (ν d' * ‖W d' - μ d'‖ ^ 2) =
          ν d / (2 * c d') * (ν d' * ‖W d' - μ d'‖ ^ 2) := by
      intro d hd
      have hd'' : I d' = I d := (Finset.mem_filter.1 hd).2.symm
      show ν d / (2 * classMass ν I (I d)) * _ = ν d / (2 * classMass ν I (I d')) * _
      rw [hc_eq d d' hd'']
    rw [Finset.sum_congr rfl this, ← Finset.sum_mul]
    have e : (∑ d ∈ univ.filter (fun d => I d = I d'), ν d / (2 * c d')) = c d' / (2 * c d') := by
      rw [← Finset.sum_div]
      rfl
    rw [e]
    calc c d' / (2 * c d') * (ν d' * ‖W d' - μ d'‖ ^ 2)
        = (ν d' * (c d' / (2 * c d'))) * ‖W d' - μ d'‖ ^ 2 := by ring
      _ = ν d' * ‖W d' - μ d'‖ ^ 2 / 2 := by rw [hνc2 d']; ring
  have T3 : ∑ d, ∑ d' ∈ univ.filter (fun d' => I d' = I d),
      2 * (ν d / (2 * c d)) * @inner ℝ V _ (W d - μ d) (ν d' • (W d' - μ d)) = 0 := by
    refine Finset.sum_eq_zero fun d _ => ?_
    rw [← Finset.mul_sum, ← inner_sum, hsum0 d, inner_zero_right, mul_zero]
  rw [T1, T2, T3]
  ring

theorem fiberVariability_pairs_mono (ν : D → ℝ) (hν : ∀ d, 0 ≤ ν d) (I : D → A) (W : D → V) (W' : D → V')
    (c : ℝ) (h : ∀ d d', I d = I d' → ‖W' d - W' d'‖ ^ 2 ≤ c * ‖W d - W d'‖ ^ 2) :
    fiberVariability ν I W' ≤ c * fiberVariability ν I W := by
  rw [fiberVariability_eq_pairs ν hν I W', fiberVariability_eq_pairs ν hν I W, Finset.mul_sum]
  refine Finset.sum_le_sum fun d _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun d' hd' => ?_
  have hd'' : I d = I d' := (Finset.mem_filter.1 hd').2.symm
  have hco : 0 ≤ ν d * ν d' / (2 * classMass ν I (I d)) := by
    have := classMass_nonneg ν hν I (I d)
    have := hν d
    have := hν d'
    positivity
  calc ν d * ν d' / (2 * classMass ν I (I d)) * ‖W' d - W' d'‖ ^ 2
      ≤ ν d * ν d' / (2 * classMass ν I (I d)) * (c * ‖W d - W d'‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (h d d' hd'') hco
    _ = c * (ν d * ν d' / (2 * classMass ν I (I d)) * ‖W d - W d'‖ ^ 2) := by ring

theorem fiberVariability_pairs_mono' (ν : D → ℝ) (hν : ∀ d, 0 ≤ ν d) (I : D → A) (W : D → V) (W' : D → V')
    (c : ℝ) (h : ∀ d d', I d = I d' → c * ‖W d - W d'‖ ^ 2 ≤ ‖W' d - W' d'‖ ^ 2) :
    c * fiberVariability ν I W ≤ fiberVariability ν I W' := by
  rw [fiberVariability_eq_pairs ν hν I W', fiberVariability_eq_pairs ν hν I W, Finset.mul_sum]
  refine Finset.sum_le_sum fun d _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun d' hd' => ?_
  have hd'' : I d = I d' := (Finset.mem_filter.1 hd').2.symm
  have hco : 0 ≤ ν d * ν d' / (2 * classMass ν I (I d)) := by
    have := classMass_nonneg ν hν I (I d)
    have := hν d
    have := hν d'
    positivity
  calc c * (ν d * ν d' / (2 * classMass ν I (I d)) * ‖W d - W d'‖ ^ 2)
      = ν d * ν d' / (2 * classMass ν I (I d)) * (c * ‖W d - W d'‖ ^ 2) := by ring
    _ ≤ ν d * ν d' / (2 * classMass ν I (I d)) * ‖W' d - W' d'‖ ^ 2 :=
        mul_le_mul_of_nonneg_left (h d d' hd'') hco

end Variability

end
end LTIntRelease.LTInt.Ch4
