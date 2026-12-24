/- Chapter 7, Section 7.3: auxiliary lemmas (weighted sums over couplings and the maximal coupling). -/
import LTIntRelease.Chapter07.Core.ExactReduction
import LTIntRelease.Chapter05.Core.LadderInformation
import LTIntRelease.Chapter06.Core.SignedKR

namespace LTIntRelease.LTInt.Ch7
open Finset
noncomputable section
universe u v w

/-- The triangle inequality for root-mean-square values with nonnegative weights. -/
theorem weighted_triangle {ι : Type u} (s : Finset ι) (κ a b c : ι → ℝ) (hκ : ∀ i ∈ s, 0 ≤ κ i)
    (ha : ∀ i ∈ s, κ i * a i ^ 2 ≤ κ i * (b i + c i) ^ 2) :
    Real.sqrt (∑ i ∈ s, κ i * a i ^ 2) ≤
      Real.sqrt (∑ i ∈ s, κ i * b i ^ 2) + Real.sqrt (∑ i ∈ s, κ i * c i ^ 2) := by
  have hB : 0 ≤ ∑ i ∈ s, κ i * b i ^ 2 := sum_nonneg fun i hi => mul_nonneg (hκ i hi) (sq_nonneg _)
  have hC : 0 ≤ ∑ i ∈ s, κ i * c i ^ 2 := sum_nonneg fun i hi => mul_nonneg (hκ i hi) (sq_nonneg _)
  have h1 : (∑ i ∈ s, κ i * (b i * c i)) ^ 2 ≤ (∑ i ∈ s, κ i * b i ^ 2) * ∑ i ∈ s, κ i * c i ^ 2 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq s (fun i => Real.sqrt (κ i) * b i) fun i => Real.sqrt (κ i) * c i
    have e1 : ∑ i ∈ s, Real.sqrt (κ i) * b i * (Real.sqrt (κ i) * c i) = ∑ i ∈ s, κ i * (b i * c i) :=
      sum_congr rfl fun i hi => by
        have := Real.mul_self_sqrt (hκ i hi)
        calc Real.sqrt (κ i) * b i * (Real.sqrt (κ i) * c i) =
            Real.sqrt (κ i) * Real.sqrt (κ i) * (b i * c i) := by ring
          _ = _ := by rw [this]
    have e2 : ∀ f : ι → ℝ, ∑ i ∈ s, (Real.sqrt (κ i) * f i) ^ 2 = ∑ i ∈ s, κ i * f i ^ 2 := fun f =>
      sum_congr rfl fun i hi => by rw [mul_pow, Real.sq_sqrt (hκ i hi)]
    rw [e1, e2, e2] at h
    exact h
  have h2 : ∑ i ∈ s, κ i * (b i * c i) ≤
      Real.sqrt (∑ i ∈ s, κ i * b i ^ 2) * Real.sqrt (∑ i ∈ s, κ i * c i ^ 2) := by
    rw [← Real.sqrt_mul hB]
    exact Real.le_sqrt_of_sq_le h1
  refine Real.sqrt_le_iff.2 ⟨add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _), ?_⟩
  calc ∑ i ∈ s, κ i * a i ^ 2 ≤ ∑ i ∈ s, κ i * (b i + c i) ^ 2 := sum_le_sum ha
    _ = ∑ i ∈ s, κ i * b i ^ 2 + 2 * ∑ i ∈ s, κ i * (b i * c i) + ∑ i ∈ s, κ i * c i ^ 2 := by
        rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]
        exact sum_congr rfl fun i _ => by ring
    _ ≤ _ := by
        rw [add_sq, Real.sq_sqrt hB, Real.sq_sqrt hC]
        linarith

/-- For equal total masses the positive part of the difference has half the mass of its modulus. -/
theorem half_mass {Z : Type u} [Fintype Z] {p q : Z → ℝ} (h : ∑ z, p z = ∑ z, q z) :
    ∑ z, (p z - min (p z) (q z)) = (∑ z, |p z - q z|) / 2 := by
  have e : ∀ z, p z - min (p z) (q z) = (|p z - q z| + (p z - q z)) / 2 := fun z => by
    rcases le_total (p z) (q z) with h1 | h1
    · rw [min_eq_left h1, abs_of_nonpos (sub_nonpos.2 h1)]
      ring
    · rw [min_eq_right h1, abs_of_nonneg (sub_nonneg.2 h1)]
      ring
  rw [sum_congr rfl fun z _ => e z, ← sum_div, sum_add_distrib, sum_sub_distrib, h, sub_self, add_zero]

open Classical in
/-- The maximal coupling of two masses with equal totals: the unequal pairs have the mass of the total
variation, and no coupling has a smaller mass of unequal pairs. -/
theorem maximal_coupling {Z : Type u} [Fintype Z] {p q : Z → ℝ} (hp : ∀ z, 0 ≤ p z) (hq : ∀ z, 0 ≤ q z)
    (h : ∑ z, p z = ∑ z, q z) :
    (∃ κ : P05.FiniteCoupling p q,
      (∑ z, ∑ z', if z = z' then 0 else κ.mass z z') = (∑ z, |p z - q z|) / 2) ∧
    ∀ κ : P05.FiniteCoupling p q,
      (∑ z, |p z - q z|) / 2 ≤ ∑ z, ∑ z', if z = z' then 0 else κ.mass z z' := by
  have lower : ∀ κ : P05.FiniteCoupling p q,
      (∑ z, |p z - q z|) / 2 ≤ ∑ z, ∑ z', if z = z' then 0 else κ.mass z z' := fun κ => by
    rw [← half_mass h]
    refine sum_le_sum fun z _ => ?_
    have h1 : κ.mass z z ≤ min (p z) (q z) := by
      refine le_min ?_ ?_
      · rw [← κ.left z]
        exact single_le_sum (fun z' _ => κ.nonneg z z') (mem_univ z)
      · rw [← κ.right z]
        exact single_le_sum (f := fun z' => κ.mass z' z) (fun z' _ => κ.nonneg z' z) (mem_univ z)
    have h2 : (∑ z', if z = z' then 0 else κ.mass z z') = p z - κ.mass z z := by
      have h3 : ∀ z', (if z = z' then 0 else κ.mass z z') = κ.mass z z' - if z = z' then κ.mass z z' else 0 :=
        fun z' => by
          by_cases hz : z = z'
          · rw [if_pos hz, if_pos hz, sub_self]
          · rw [if_neg hz, if_neg hz, sub_zero]
      rw [sum_congr rfl fun z' _ => h3 z', sum_sub_distrib, κ.left z, sum_ite_eq, if_pos (mem_univ z)]
    rw [h2]
    linarith
  refine ⟨?_, lower⟩
  have hp' : ∀ z, 0 ≤ p z - min (p z) (q z) := fun z => sub_nonneg.2 (min_le_left _ _)
  have hq' : ∀ z, 0 ≤ q z - min (p z) (q z) := fun z => sub_nonneg.2 (min_le_right _ _)
  have hm : ∑ z, (p z - min (p z) (q z)) = ∑ z, (q z - min (p z) (q z)) := by
    rw [sum_sub_distrib, sum_sub_distrib, h]
  obtain ⟨γ⟩ : Nonempty (P05.FiniteCoupling (fun z => p z - min (p z) (q z)) fun z => q z - min (p z) (q z)) :=
    ⟨P05.equalMassCoupling _ _ hp' hq' hm⟩
  obtain ⟨κ, hκ⟩ : ∃ κ : P05.FiniteCoupling p q,
      ∀ z z', κ.mass z z' = (if z = z' then min (p z) (q z) else 0) + γ.mass z z' := by
    refine ⟨⟨fun z z' => (if z = z' then min (p z) (q z) else 0) + γ.mass z z', fun z z' => ?_, fun z => ?_,
      fun z' => ?_⟩, fun _ _ => rfl⟩
    · refine add_nonneg ?_ (γ.nonneg z z')
      split_ifs
      · exact le_min (hp z) (hq z)
      · exact le_rfl
    · rw [sum_add_distrib, sum_ite_eq, if_pos (mem_univ z), γ.left z]
      ring
    · have e : ∀ z, (if z = z' then min (p z) (q z) else 0) = if z = z' then min (p z') (q z') else 0 :=
        fun z => by
          by_cases hz : z = z'
          · rw [if_pos hz, if_pos hz, hz]
          · rw [if_neg hz, if_neg hz]
      rw [sum_add_distrib, sum_congr rfl fun z _ => e z, sum_ite_eq', if_pos (mem_univ z'), γ.right z']
      ring
  refine ⟨κ, le_antisymm ?_ (lower κ)⟩
  rw [← half_mass h]
  refine sum_le_sum fun z _ => ?_
  rw [← γ.left z]
  refine sum_le_sum fun z' _ => ?_
  by_cases hz : z = z'
  · rw [if_pos hz]
    exact γ.nonneg z z'
  · rw [if_neg hz, hκ, if_neg hz, zero_add]

/-- Pinsker's inequality for the squared distance of two laws in the sum norm. -/
theorem law_distance_le {O : Type u} [Fintype O] {p q : O → ℝ} (hp : ∀ o, 0 ≤ p o) (hq : ∀ o, 0 < q o)
    (hp1 : ∑ o, p o = 1) (hq1 : ∑ o, q o = 1) : (∑ o, |q o - p o|) ^ 2 ≤ 2 * P04.finiteKL p q := by
  have h := P04.finite_pinsker p q hp hq hp1 hq1
  have e : ∑ o, |q o - p o| = 2 * P04.totalVariation p q := by
    unfold P04.totalVariation
    rw [mul_div_cancel₀ _ (two_ne_zero' ℝ)]
    exact sum_congr rfl fun o _ => abs_sub_comm _ _
  rw [e]
  nlinarith

end
end LTIntRelease.LTInt.Ch7
