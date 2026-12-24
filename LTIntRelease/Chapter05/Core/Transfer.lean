/- Training risk and causal use.
In the paper: Sections 5.3, 5.4, 5.8.
Related paper statements: Theorem 462, Proposition 464, Theorem 476, Corollary 477, Theorem 530. -/
import LTIntRelease.Chapter05.Core.Risk

import LTIntRelease.Chapter05.Core.LadderBridge

import LTIntRelease.Chapter04.Core.Suffix

namespace LTIntRelease.LTInt.P04

open scoped BigOperators InnerProductSpace

open InformationTheory

-- The raw log sum in the cut algebra and the canonical finite KL agree
-- on equal masses with support inclusion, even at a common zero.

/- Paper: Theorem 462 "Two components of the error" (Section 5.3). -/
theorem cutLogSum_eq_finiteKL {I : Type*} [Fintype I] (p q : I → ℝ)
    (hs : ∀ i, q i = 0 → p i = 0) (hm : ∑ i, p i = ∑ i, q i) :
    cutLogSum p q = finiteKL p q := by
  symm
  unfold finiteKL cutLogSum
  calc
    _ = ∑ i, (p i * Real.log (p i / q i) + q i - p i) := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases h : q i = 0
      · simp [h, hs i h]
      · rw [klFun_apply]
        field_simp [h]
    _ = _ := by rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, hm]; ring

-- Transfer of the excess risk at a common response q. The two weighted terms are part of
-- the actual excess. The bound is derived, not an input about a collision.

/- Paper: Theorem 476 "Obstruction to merging" (Section 5.4);
   Corollary 477 "Number of recoverable classes" (Section 5.4). -/
theorem common_response_price {I : Type*} [Fintype I] (p r m q : I → ℝ)
    (a b loss : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hp : ∀ i, 0 ≤ p i) (hr : ∀ i, 0 ≤ r i)
    (hq : ∀ i, 0 ≤ q i) (hm : ∀ i, 0 ≤ m i)
    (hms : ∑ i, m i = 1) (hqs : ∑ i, q i = 1)
    (hs : ∀ i, 0 < m i → 0 < q i)
    (hmix : ∀ i, a * p i + b * r i = (a + b) * m i)
    (hpair : a * cutLogSum p q + b * cutLogSum r q ≤ loss) :
    a * cutLogSum p m + b * cutLogSum r m ≤ loss := by
  have h1 : ∀ i, p i ≠ 0 → 0 < m i := by
    intro i hi
    have h := add_pos_of_pos_of_nonneg (mul_pos ha (lt_of_le_of_ne (hp i) (Ne.symm hi)))
      (mul_nonneg hb.le (hr i))
    rw [hmix i] at h
    exact pos_of_mul_pos_right h (add_pos ha hb).le
  have h2 : ∀ i, r i ≠ 0 → 0 < m i := by
    intro i hi
    have h := add_pos_of_nonneg_of_pos (mul_nonneg ha.le (hp i))
      (mul_pos hb (lt_of_le_of_ne (hr i) (Ne.symm hi)))
    rw [hmix i] at h
    exact pos_of_mul_pos_right h (add_pos ha hb).le
  rw [finiteKL_weighted_compensation p r m q a b (fun i h => (h1 i h).ne')
    (fun i h => (h2 i h).ne') (fun i h => (hs i (h1 i h)).ne')
    (fun i h => (hs i (h2 i h)).ne') hmix] at hpair
  exact (le_add_of_nonneg_right (mul_nonneg (add_pos ha hb).le
    (finiteKL_nonnegative m q hm hq hs hms hqs))).trans hpair

section SufficientFactor

variable {A Z : Type*} [Fintype A] [Fintype Z]

-- The diagonal has zero cost. D is a squared distance and d2
-- is its minimum off the diagonal. Do not assume a bound on Bayes error.

/- Paper: Proposition 464 "Sufficient boundary" (Section 5.3). -/
theorem posterior_pair_bound (p : A → ℝ) (D : A → A → ℝ) (d2 : ℝ)
    (hp : ∀ a, 0 ≤ p a) (hm : ∑ a, p a = 1)
    (hdiag : ∀ a, D a a = 0) (hd : ∀ a b, a ≠ b → d2 ≤ D a b) :
    d2 * (1 - ∑ a, (p a)^2) ≤ ∑ a, p a * ∑ b, p b * D a b := by
  classical
  calc
    _ = ∑ a, p a * (d2 - p a * d2) := by
      symm
      calc
        _ = ∑ a, (p a * d2 - (p a)^2 * d2) := by
          apply Finset.sum_congr rfl
          intro a _
          ring
        _ = _ := by
          rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul, hm]
          ring
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro a _
      apply mul_le_mul_of_nonneg_left _ (hp a)
      calc
        _ = ∑ b, (p b * d2 - if b = a then p b * d2 else 0) := by
          rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hm]
          simp
        _ ≤ _ := by
          apply Finset.sum_le_sum
          intro b _
          by_cases h : b = a
          · subst b
            simp [hdiag]
          · rw [if_neg h, sub_zero]
            exact mul_le_mul_of_nonneg_left (hd a b (Ne.symm h)) (hp b)

/- Paper: Proposition 464 "Sufficient boundary" (Section 5.3). -/
theorem posterior_error_le (p : A → ℝ) (M : ℝ)
    (hp : ∀ a, 0 ≤ p a) (hm : ∑ a, p a = 1) (hb : ∀ a, p a ≤ M) :
    1 - M ≤ 1 - ∑ a, (p a)^2 := by
  apply sub_le_sub_left
  calc
    _ ≤ ∑ a, p a * M := by
      apply Finset.sum_le_sum
      intro a _
      rw [sq]
      exact mul_le_mul_of_nonneg_left (hb a) (hp a)
    _ = _ := by rw [← Finset.sum_mul, hm, one_mul]

/- Paper: Proposition 464 "Sufficient boundary" (Section 5.3). -/
theorem posterior_risk_lower (w : Z → ℝ) (p : Z → A → ℝ) (M : Z → ℝ)
    (D : A → A → ℝ) (d2 loss : ℝ) (hw : ∀ z, 0 ≤ w z)
    (hp : ∀ z a, 0 ≤ p z a) (hm : ∀ z, ∑ a, p z a = 1)
    (hb : ∀ z a, p z a ≤ M z) (h0 : 0 < d2)
    (hdiag : ∀ a, D a a = 0) (hd : ∀ a b, a ≠ b → d2 ≤ D a b)
    (hvar : (∑ z, w z * (∑ a, p z a * ∑ b, p z b * D a b)) ≤ 4 * loss) :
    d2 / 4 * (∑ z, w z * (1 - M z)) ≤
      d2 / 4 * (∑ z, w z * (1 - ∑ a, (p z a)^2)) ∧
    d2 / 4 * (∑ z, w z * (1 - ∑ a, (p z a)^2)) ≤ loss := by
  constructor
  · apply mul_le_mul_of_nonneg_left _ (by positivity : 0 ≤ d2 / 4)
    apply Finset.sum_le_sum
    intro z _
    exact mul_le_mul_of_nonneg_left (posterior_error_le _ _ (hp z) (hm z) (hb z)) (hw z)
  · have h : d2 * (∑ z, w z * (1 - ∑ a, (p z a)^2)) ≤ 4 * loss := by
      apply le_trans _ hvar
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro z _
      rw [mul_left_comm d2]
      exact mul_le_mul_of_nonneg_left (posterior_pair_bound _ _ _ (hp z) (hm z) hdiag hd) (hw z)
    linarith only [h]

/- Paper: Proposition 464 "Sufficient boundary" (Section 5.3). -/
theorem fano_input_cap (d2 loss pe n : ℝ) (hd : 0 < d2)
    (h : d2 / 4 * pe ≤ loss) (hu : pe ≤ 1 - 1 / n) :
    pe ≤ min (4 * loss / d2) (1 - 1 / n) := by
  exact le_min ((le_div_iff₀ hd).2 (by linarith only [h])) hu

end SufficientFactor

section Score

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

-- E is the centered space. The admissible residuals need only meet each ray.

/- Paper: Theorem 530 "Tangent directions of the prediction" (Section 5.8). -/
theorem score_cover_iff (S W : Submodule ℝ E) (A : Set E)
    (hr : ∀ u : E, ∃ t : ℝ, 0 < t ∧ t • u ∈ A) :
    (∀ r ∈ A, r ∈ Sᗮ → r ∈ Wᗮ) ↔ W ≤ S := by
  constructor
  · intro h
    have hperp : Sᗮ ≤ Wᗮ := by
      intro u hu
      obtain ⟨t, ht, ha⟩ := hr u
      exact ((Wᗮ).smul_mem_iff ht.ne').mp (h _ ha ((Sᗮ).smul_mem t hu))
    have hh := Submodule.orthogonal_le hperp
    rwa [Submodule.orthogonal_orthogonal, Submodule.orthogonal_orthogonal] at hh
  · intro h _ _ hu
    exact Submodule.orthogonal_le h hu

/- Paper: Theorem 530 "Tangent directions of the prediction" (Section 5.8). -/
theorem score_equivalence_iff (S W : Submodule ℝ E) (A : Set E)
    (hr : ∀ u : E, ∃ t : ℝ, 0 < t ∧ t • u ∈ A) :
    (∀ r ∈ A, r ∈ Sᗮ ↔ r ∈ Wᗮ) ↔ S = W := by
  constructor
  · intro h
    exact le_antisymm ((score_cover_iff W S A hr).mp fun r ha => (h r ha).mpr)
      ((score_cover_iff S W A hr).mp fun r ha => (h r ha).mp)
  · rintro rfl r _
    exact Iff.rfl

variable {X Y : Type*} [Fintype X] [Fintype Y]

-- The same positive t works at all inputs and all outputs.

/- Paper: Theorem 530 "Tangent directions of the prediction" (Section 5.8). -/
theorem positive_residual_ray (q : X → Y → ℝ) (hq : ∀ x y, 0 < q x y)
    (hm : ∀ x, ∑ y, q x y = 1) (ev : E →ₗ[ℝ] (X → Y → ℝ))
    (hc : ∀ u x, ∑ y, q x y * ev u x y = 0) (u : E) :
    ∃ t : ℝ, 0 < t ∧ ∃ p : X → Y → ℝ, (∀ x y, 0 < p x y) ∧
      (∀ x, ∑ y, p x y = 1) ∧ ∀ x y, ev (t • u) x y = p x y / q x y - 1 := by
  obtain ⟨B, hB⟩ := (Set.finite_range (fun z : X × Y => -ev u z.1 z.2)).bddAbove
  let M := max B 0 + 1
  have hM : 0 < M := by unfold M; linarith [le_max_right B (0:ℝ)]
  refine ⟨M⁻¹, inv_pos.mpr hM, fun x y => q x y * (1 + M⁻¹ * ev u x y), ?_, ?_, ?_⟩
  · intro x y
    have h : -ev u x y ≤ B := hB ⟨(x,y), rfl⟩
    have ha : 0 < M + ev u x y := by unfold M; linarith [le_max_left B (0:ℝ)]
    apply mul_pos (hq x y)
    have he : 1 + M⁻¹ * ev u x y = (M + ev u x y) / M := by
      field_simp [hM.ne']
    rw [he]
    exact div_pos ha hM
  · intro x
    simp_rw [mul_add, mul_one, mul_left_comm (q x _) M⁻¹]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hc, hm, mul_zero, add_zero]
  · intro x y
    rw [map_smul]
    change M⁻¹ * ev u x y = q x y * (1 + M⁻¹ * ev u x y) / q x y - 1
    field_simp [(hq x y).ne']
    ring

/- Paper: Theorem 530 "Tangent directions of the prediction" (Section 5.8). -/
theorem score_laws_iff (S W : Submodule ℝ E)
    (q : X → Y → ℝ) (hq : ∀ x y, 0 < q x y) (hm : ∀ x, ∑ y, q x y = 1)
    (ev : E →ₗ[ℝ] (X → Y → ℝ)) (hc : ∀ u x, ∑ y, q x y * ev u x y = 0) :
    (∀ r : E, (∃ p : X → Y → ℝ, (∀ x y, 0 < p x y) ∧
      (∀ x, ∑ y, p x y = 1) ∧ ∀ x y, ev r x y = p x y / q x y - 1) →
      r ∈ Sᗮ → r ∈ Wᗮ) ↔ W ≤ S := by
  exact score_cover_iff S W {r | ∃ p : X → Y → ℝ, (∀ x y, 0 < p x y) ∧
    (∀ x, ∑ y, p x y = 1) ∧ ∀ x y, ev r x y = p x y / q x y - 1}
    (positive_residual_ray q hq hm ev hc)

/- Paper: Theorem 530 "Tangent directions of the prediction" (Section 5.8). -/
theorem score_ratio_iff (p q a b : ℝ) (ha : 0 < a) (hb : 0 < b) (hq : 0 < q) :
    (p / q - 1) - (a / b - 1) = 0 ↔ p / a = q / b := by
  have h : (p / q - 1) - (a / b - 1) = 0 ↔ p / q = a / b := by
    constructor <;> intro he <;> linarith
  rw [h, div_eq_div_iff hq.ne' hb.ne', div_eq_div_iff ha.ne' hb.ne', mul_comm a q]

end Score

section Suffix

open LTIntRelease.LTInt.P03.Suffix

variable {X A Y H : Type*}

-- Only a collision price for the actual observable response is acceptable.

/- Paper: Corollary 477 "Number of recoverable classes" (Section 5.4). -/
theorem collision_reads (I : X → A) (O : X → Set Y) (p : A → H)
    (J : X → X → ℝ) (loss : ℝ)
    (price : ∀ x z, p (I x) ≠ p (I z) → (O x ∩ O z).Nonempty → J x z ≤ loss)
    (budget : ∀ x z, p (I x) ≠ p (I z) → loss < J x z) :
    Reads (support I O) p := by
  rw [decode_iff]
  rintro a b ⟨y, ⟨x, rfl, hx⟩, z, rfl, hz⟩
  by_contra bad
  exact (not_le_of_gt (budget x z bad)) (price x z bad ⟨y, hx, hz⟩)

/- Paper: Corollary 477 "Number of recoverable classes" (Section 5.4). -/
theorem exact_collision_classes [Finite A] (I : X → A) (R : X → Y) (p : A → H)
    (J : X → X → ℝ) (loss : ℝ) (hp : Function.Surjective p)
    (price : ∀ x z, p (I x) ≠ p (I z) → R x = R z → J x z ≤ loss)
    (budget : ∀ x z, p (I x) ≠ p (I z) → loss < J x z) :
    Nat.card H ≤ Nat.card (Set.range (component (support I (fun x => {R x})))) := by
  refine required_bound _ p ?_ hp
  refine collision_reads I _ p J loss ?_ budget
  rintro x z bad ⟨y, hx, hz⟩
  exact price x z bad ((Set.mem_singleton_iff.mp hx).symm.trans (Set.mem_singleton_iff.mp hz))

end Suffix

end LTIntRelease.LTInt.P04

