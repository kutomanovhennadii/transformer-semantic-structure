/- Helper lemmas of Proposition 848: the separating direction, the uniqueness of a finite exponential sum, the recovery
of a multiset from its power sums by the Newton identities, and the nodes with equal lower power sums. -/
import LTIntRelease.AppendixH.Section02.Definitions
import LTIntRelease.Chapter07.Core.CacheIdentification
import LTIntRelease.Chapter06.Section09.Lemmas

namespace LTIntRelease.LTInt.AppH
open Finset Filter
open scoped Topology
noncomputable section

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E]

/-! ### Values of the measures and of the moments -/

open Classical in
theorem valueMeasure_apply {n : ℕ} (k : Fin n → K) (v : Fin n → E) (κ : K) :
    valueMeasure k v κ = ∑ i, if k i = κ then v i else 0 := by
  unfold valueMeasure
  rw [Finsupp.finset_sum_apply]
  exact sum_congr rfl fun i _ => Finsupp.single_apply

theorem cacheMeasure_eq {n : ℕ} (k : Fin n → K) : cacheMeasure k = valueMeasure k fun _ => (1 : ℝ) := rfl

theorem valueMeasure_outside {n : ℕ} (k : Fin n → K) (v : Fin n → E) {κ : K} (h : ∀ i, k i ≠ κ) :
    valueMeasure k v κ = 0 := by
  classical
  rw [valueMeasure_apply]
  exact sum_eq_zero fun i _ => if_neg (h i)

/-- Integration of a function by the vector measure of a cache. -/
theorem sum_valueMeasure {n : ℕ} (k : Fin n → K) (v : Fin n → E) (s : Finset K) (hs : ∀ i, k i ∈ s) (F : K → ℝ) :
    ∑ i, F (k i) • v i = ∑ κ ∈ s, F κ • valueMeasure k v κ := by
  classical
  have h1 : ∀ κ ∈ s, F κ • valueMeasure k v κ = ∑ i, if k i = κ then F (k i) • v i else 0 := by
    intro κ _
    rw [valueMeasure_apply, smul_sum]
    refine sum_congr rfl fun i _ => ?_
    by_cases h : k i = κ
    · rw [if_pos h, if_pos h, h]
    · rw [if_neg h, if_neg h, smul_zero]
  rw [sum_congr rfl h1, sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_ite_eq, if_pos (hs i)]

theorem tensorForm_diag (j : ℕ) (k u : K) : tensorForm j k (fun _ => u) = inner (𝕜 := ℝ) k u ^ j := by
  show ∏ _i : Fin j, inner (𝕜 := ℝ) k u = _
  rw [prod_const, card_univ, Fintype.card_fin]

theorem valueForm_diag (j : ℕ) (k u : K) (v : E) :
    valueForm j k v (fun _ => u) = inner (𝕜 := ℝ) k u ^ j • v := by
  show tensorForm j k (fun _ => u) • v = _
  rw [tensorForm_diag]

theorem scalarMoment_diag {n : ℕ} (k : Fin n → K) (j : ℕ) (u : K) :
    scalarMoment k j (fun _ => u) = ∑ i, inner (𝕜 := ℝ) (k i) u ^ j := by
  unfold scalarMoment
  rw [ContinuousMultilinearMap.sum_apply]
  exact sum_congr rfl fun i _ => tensorForm_diag j (k i) u

theorem vectorMoment_diag {n : ℕ} (k : Fin n → K) (v : Fin n → E) (j : ℕ) (u : K) :
    vectorMoment k v j (fun _ => u) = ∑ i, inner (𝕜 := ℝ) (k i) u ^ j • v i := by
  unfold vectorMoment
  rw [ContinuousMultilinearMap.sum_apply]
  exact sum_congr rfl fun i _ => valueForm_diag j (k i) u (v i)

/-! ### The separating direction -/

theorem exists_direction (s : Finset K) :
    ∃ u : K, ∀ p ∈ s, ∀ q ∈ s, inner (𝕜 := ℝ) p u = inner (𝕜 := ℝ) q u → p = q := by
  obtain ⟨c, hc⟩ := Ch6.exists_separating_combination (X := s × s) (r := s.card)
    fun i x => inner (𝕜 := ℝ) ((x.1 : K) - x.2) (s.equivFin.symm i : K)
  refine ⟨∑ i, c i • (s.equivFin.symm i : K), fun p hp q hq h => ?_⟩
  have h1 : ∑ i, c i * inner (𝕜 := ℝ) (p - q) (s.equivFin.symm i : K) = 0 := by
    have h2 : inner (𝕜 := ℝ) (p - q) (∑ i, c i • (s.equivFin.symm i : K)) = 0 := by
      rw [inner_sub_left, h, sub_self]
    rw [inner_sum] at h2
    rw [← h2]
    exact sum_congr rfl fun i _ => (real_inner_smul_right _ _ _).symm
  have h2 := hc (⟨p, hp⟩, ⟨q, hq⟩) h1
  have h3 : ∀ z ∈ s, inner (𝕜 := ℝ) (p - q) z = 0 := fun z hz => by
    have h4 := h2 (s.equivFin ⟨z, hz⟩)
    simp only [Equiv.symm_apply_apply] at h4
    exact h4
  have h4 : inner (𝕜 := ℝ) (p - q) (p - q) = 0 := by
    rw [inner_sub_right, h3 p hp, h3 q hq, sub_self]
  exact sub_eq_zero.1 (inner_self_eq_zero.1 h4)

/-! ### Uniqueness of a finite exponential sum -/

/-- If a finite exponential sum vanishes near zero, then all its moments vanish. -/
theorem exponential_moments (s : Finset K) (x : K → ℝ) (c : K → E)
    (h : ∀ᶠ t : ℝ in 𝓝 0, ∑ κ ∈ s, Real.exp (t * x κ) • c κ = 0) (j : ℕ) :
    ∀ᶠ t : ℝ in 𝓝 0, ∑ κ ∈ s, Real.exp (t * x κ) • (x κ ^ j • c κ) = 0 := by
  induction j with
  | zero => simpa using h
  | succ j ih =>
    refine ih.eventually_nhds.mono fun t ht => ?_
    have h1 : HasDerivAt (fun t : ℝ => ∑ κ ∈ s, Real.exp (t * x κ) • (x κ ^ j • c κ))
        (∑ κ ∈ s, (Real.exp (t * x κ) * x κ) • (x κ ^ j • c κ)) t := by
      refine HasDerivAt.sum fun κ _ => ?_
      have h2 : HasDerivAt (fun t : ℝ => t * x κ) (x κ) t := by
        simpa using (hasDerivAt_id' t).mul_const (x κ)
      exact h2.exp.smul_const _
    have h2 : HasDerivAt (fun t : ℝ => ∑ κ ∈ s, Real.exp (t * x κ) • (x κ ^ j • c κ)) 0 t :=
      (hasDerivAt_const t (0 : E)).congr_of_eventuallyEq ht
    rw [← h1.unique h2]
    refine sum_congr rfl fun κ _ => ?_
    rw [smul_smul, smul_smul, pow_succ]
    congr 1
    ring

/-- Two measures with finite support coincide if their exponential integrals coincide on an open set. -/
theorem measure_unique (ν ν' : K →₀ E) {O : Set K} (hO : IsOpen O) (hne : O.Nonempty)
    (h : ∀ q ∈ O, cacheN ν q = cacheN ν' q) : ν = ν' := by
  classical
  obtain ⟨q₀, hq₀⟩ := hne
  obtain ⟨u, hu⟩ := exists_direction (ν.support ∪ ν'.support)
  let s := ν.support ∪ ν'.support
  let c : K → E := fun κ => Real.exp (inner (𝕜 := ℝ) q₀ κ) • (ν κ - ν' κ)
  have hsum : ∀ (η : K →₀ E), η.support ⊆ s → ∀ q, cacheN η q = ∑ κ ∈ s, Real.exp (inner (𝕜 := ℝ) q κ) • η κ :=
    fun η hη q => Finsupp.sum_of_support_subset η hη _ fun κ _ => smul_zero _
  have h0 : ∀ᶠ t : ℝ in 𝓝 0, ∑ κ ∈ s, Real.exp (t * inner (𝕜 := ℝ) κ u) • c κ = 0 := by
    have hc : Continuous fun t : ℝ => q₀ + t • u := continuous_const.add (continuous_id.smul continuous_const)
    have h1 : ∀ᶠ t : ℝ in 𝓝 0, q₀ + t • u ∈ O :=
      hc.continuousAt.eventually_mem (hO.mem_nhds (by simpa using hq₀))
    refine h1.mono fun t ht => ?_
    have h2 := h _ ht
    rw [hsum ν subset_union_left, hsum ν' subset_union_right, ← sub_eq_zero, ← sum_sub_distrib] at h2
    rw [← h2]
    refine sum_congr rfl fun κ _ => ?_
    show Real.exp (t * inner (𝕜 := ℝ) κ u) • Real.exp (inner (𝕜 := ℝ) q₀ κ) • (ν κ - ν' κ) = _
    rw [← smul_sub, smul_smul, ← Real.exp_add, inner_add_left, real_inner_smul_left, real_inner_comm κ u, add_comm]
  have h1 := P06.finite_moments_identify s (fun κ => inner (𝕜 := ℝ) κ u) c (fun _ => 0) hu fun j _ => by
    have h2 := (exponential_moments s (fun κ => inner (𝕜 := ℝ) κ u) c h0 j).self_of_nhds
    simp only [zero_mul, Real.exp_zero, one_smul] at h2
    rw [h2]
    exact (sum_eq_zero fun κ _ => smul_zero _).symm
  refine Finsupp.ext fun κ => ?_
  by_cases hκ : κ ∈ s
  · have h2 : Real.exp (inner (𝕜 := ℝ) q₀ κ) • (ν κ - ν' κ) = 0 := h1 κ hκ
    exact sub_eq_zero.1 ((smul_eq_zero.1 h2).resolve_left (Real.exp_ne_zero _))
  · rw [Finsupp.not_mem_support_iff.1 fun h' => hκ (mem_union_left _ h'),
      Finsupp.not_mem_support_iff.1 fun h' => hκ (mem_union_right _ h')]

/-! ### Recovery of a multiset from its power sums -/

theorem power_sums_determine {n : ℕ} (x y : Fin n → ℝ) (h : ∀ j ≤ n, ∑ i, x i ^ j = ∑ i, y i ^ j) :
    (univ : Finset (Fin n)).val.map x = (univ : Finset (Fin n)).val.map y := by
  have hp : ∀ (z : Fin n → ℝ) (j : ℕ), MvPolynomial.aeval z (MvPolynomial.psum (Fin n) ℝ j) = ∑ i, z i ^ j := by
    intro z j
    unfold MvPolynomial.psum
    rw [map_sum]
    exact sum_congr rfl fun i _ => by rw [map_pow, MvPolynomial.aeval_X]
  have he : ∀ j, j ≤ n → MvPolynomial.aeval x (MvPolynomial.esymm (Fin n) ℝ j) =
      MvPolynomial.aeval y (MvPolynomial.esymm (Fin n) ℝ j) := by
    intro j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
      intro hj
      rcases Nat.eq_zero_or_pos j with rfl | hpos
      · rw [MvPolynomial.esymm_zero, map_one, map_one]
      · have hN : ∀ z : Fin n → ℝ, (j : ℝ) * MvPolynomial.aeval z (MvPolynomial.esymm (Fin n) ℝ j) =
            (-1) ^ (j + 1) * ∑ a ∈ (antidiagonal j).filter (fun a => a.1 < j),
              (-1) ^ a.1 * MvPolynomial.aeval z (MvPolynomial.esymm (Fin n) ℝ a.1) * ∑ i, z i ^ a.2 := by
          intro z
          have h1 := congrArg (MvPolynomial.aeval z) (MvPolynomial.mul_esymm_eq_sum (Fin n) ℝ j)
          rw [map_mul, map_natCast, map_mul, map_pow, map_neg, map_one, map_sum] at h1
          rw [h1]
          congr 1
          refine sum_congr rfl fun a _ => ?_
          rw [map_mul, map_mul, map_pow, map_neg, map_one, hp]
        have h2 : (j : ℝ) * MvPolynomial.aeval x (MvPolynomial.esymm (Fin n) ℝ j) =
            (j : ℝ) * MvPolynomial.aeval y (MvPolynomial.esymm (Fin n) ℝ j) := by
          rw [hN x, hN y]
          congr 1
          refine sum_congr rfl fun a ha => ?_
          obtain ⟨ha1, ha2⟩ := mem_filter.1 ha
          have ha3 := mem_antidiagonal.1 ha1
          rw [ih a.1 ha2 (by omega), h a.2 (by omega)]
        exact mul_left_cancel₀ (by exact_mod_cast hpos.ne') h2
  have hP : ((univ : Finset (Fin n)).val.map x |>.map fun t => Polynomial.X - Polynomial.C t).prod =
      ((univ : Finset (Fin n)).val.map y |>.map fun t => Polynomial.X - Polynomial.C t).prod := by
    rw [Multiset.prod_X_sub_X_eq_sum_esymm, Multiset.prod_X_sub_X_eq_sum_esymm]
    have hcx : Multiset.card ((univ : Finset (Fin n)).val.map x) = n := by simp
    have hcy : Multiset.card ((univ : Finset (Fin n)).val.map y) = n := by simp
    rw [hcx, hcy]
    refine sum_congr rfl fun j hj => ?_
    have h1 := he j (by have := mem_range.1 hj; omega)
    rw [MvPolynomial.aeval_esymm_eq_multiset_esymm, MvPolynomial.aeval_esymm_eq_multiset_esymm] at h1
    rw [h1]
  have hR := congrArg Polynomial.roots hP
  rwa [Polynomial.roots_multiset_prod_X_sub_C, Polynomial.roots_multiset_prod_X_sub_C] at hR

/-! ### Two sets of nodes with equal power sums of orders below `n` -/

/-- The sums over the rotated points of the unit circle do not depend on the rotation. -/
theorem circle_sums {n : ℕ} {w : ℂ} (hw : IsPrimitiveRoot w n) {j : ℕ} (hj : j < n) {z : ℂ} (hz : z ≠ 0) :
    ∑ i ∈ range n, (z * w ^ i + (z * w ^ i)⁻¹) ^ j =
      ∑ m ∈ range (j + 1), (if m = j - m then (n : ℂ) else 0) * (j.choose m : ℂ) := by
  have hw0 : w ≠ 0 := hw.ne_zero (by omega)
  have h1 : ∀ i ∈ range n, (z * w ^ i + (z * w ^ i)⁻¹) ^ j = ∑ m ∈ range (j + 1),
      z ^ m * (z⁻¹) ^ (j - m) * (w ^ m * (w⁻¹) ^ (j - m)) ^ i * (j.choose m : ℂ) := by
    intro i _
    rw [add_pow]
    refine sum_congr rfl fun m _ => ?_
    congr 1
    rw [mul_inv, mul_pow, mul_pow, mul_pow, ← inv_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul,
      mul_comm i m, mul_comm i (j - m)]
    ring
  rw [sum_congr rfl h1, sum_comm]
  refine sum_congr rfl fun m hm => ?_
  have hmj : m ≤ j := by have := mem_range.1 hm; omega
  rw [← sum_mul, ← mul_sum]
  congr 1
  by_cases h : m = j - m
  · rw [if_pos h, ← h, ← mul_pow, ← mul_pow, mul_inv_cancel₀ hz, mul_inv_cancel₀ hw0, one_pow, one_mul]
    simp
  · rw [if_neg h]
    have hr : w ^ m * (w⁻¹) ^ (j - m) ≠ 1 := by
      intro h2
      rw [inv_pow, mul_inv_eq_one₀ (pow_ne_zero _ hw0)] at h2
      exact h (hw.pow_inj (by omega) (by omega) h2)
    have hr' : (w ^ m * (w⁻¹) ^ (j - m)) ^ n = 1 := by
      rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm m n, mul_comm (j - m) n, pow_mul, pow_mul, inv_pow, hw.pow_eq_one,
        inv_one, one_pow, one_pow, one_mul]
    rw [geom_sum_eq hr, hr', sub_self, zero_div, mul_zero]

/-- The nodes `cos((φ + 2πi)/n)`. -/
def circleNode (n : ℕ) (φ : ℝ) (i : ℕ) : ℝ := Real.cos ((φ + 2 * Real.pi * i) / n)

theorem circleNode_sums {n j : ℕ} (hj : j < n) (φ ψ : ℝ) :
    ∑ i ∈ range n, circleNode n φ i ^ j = ∑ i ∈ range n, circleNode n ψ i ^ j := by
  have hn : (n : ℂ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hw := Complex.isPrimitiveRoot_exp n (by omega)
  have key : ∀ φ : ℝ, ((∑ i ∈ range n, circleNode n φ i ^ j : ℝ) : ℂ) =
      (∑ m ∈ range (j + 1), (if m = j - m then (n : ℂ) else 0) * (j.choose m : ℂ)) / 2 ^ j := by
    intro φ
    rw [← circle_sums hw hj (Complex.exp_ne_zero ((φ : ℂ) * Complex.I / n)), sum_div, Complex.ofReal_sum]
    refine sum_congr rfl fun i _ => ?_
    have h1 : ((circleNode n φ i : ℝ) : ℂ) = (Complex.exp ((φ : ℂ) * Complex.I / n) *
        Complex.exp (2 * Real.pi * Complex.I / n) ^ i +
        (Complex.exp ((φ : ℂ) * Complex.I / n) * Complex.exp (2 * Real.pi * Complex.I / n) ^ i)⁻¹) / 2 := by
      have h2 : Complex.exp ((φ : ℂ) * Complex.I / n) * Complex.exp (2 * Real.pi * Complex.I / n) ^ i =
          Complex.exp ((((φ + 2 * Real.pi * i) / n : ℝ) : ℂ) * Complex.I) := by
        rw [← Complex.exp_nat_mul, ← Complex.exp_add]
        congr 1
        push_cast
        field_simp
        ring
      rw [h2, ← Complex.exp_neg, ← neg_mul]
      unfold circleNode
      rw [Complex.ofReal_cos]
      rfl
    rw [Complex.ofReal_pow, h1, div_pow]
  exact_mod_cast (key φ).trans (key ψ).symm

theorem circleNode_zero (n : ℕ) : circleNode n 0 0 = 1 := by
  unfold circleNode
  simp

theorem circleNode_pi {n : ℕ} (hn : 0 < n) (i : ℕ) : circleNode n Real.pi i ≠ 1 := by
  intro h
  obtain ⟨m, hm⟩ := (Real.cos_eq_one_iff _).1 h
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [eq_div_iff hn'] at hm
  have h1 : Real.pi * (2 * m * n) = Real.pi * (1 + 2 * i) := by linarith
  have h2 : (2 * m * n : ℝ) = 1 + 2 * i := mul_left_cancel₀ Real.pi_ne_zero h1
  have h3 : (2 * m * n : ℤ) = 1 + 2 * i := by exact_mod_cast h2
  have h4 : 2 * (m * n) = 1 + 2 * (i : ℤ) := by rw [← h3]; ring
  omega

end
end LTIntRelease.LTInt.AppH
