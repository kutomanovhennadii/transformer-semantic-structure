/- Section H.2 (Measures of the cache and their identification): Proposition 848. -/
import LTIntRelease.AppendixH.Section02.Lemmas

namespace LTIntRelease.LTInt.AppH
open Finset
noncomputable section

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E]

/-! ### Proposition 848. Identification of the measures from the numerator and the denominator -/

/-- Proposition 848 (Identification of the measures from the numerator and the denominator). Items: coincidence of
`D` and `N` on an open set of queries; coincidence of the tensor moments of `μ` of orders `0, …, n` and of `ν` of
orders `0, …, n-1` for two caches of the same length `n`; sharpness of the order `n` for `μ` (one-dimensional keys);
the order `r-1` for `ν` on a known support of `r` distinct keys; sharpness of this order for any one-dimensional
support. -/
theorem identification_of_the_measures :
    (∀ {n n' : ℕ} (k : Fin n → K) (v : Fin n → E) (k' : Fin n' → K) (v' : Fin n' → E) (O : Set K), IsOpen O →
      O.Nonempty → (∀ q ∈ O, cacheD (cacheMeasure k) q = cacheD (cacheMeasure k') q) →
      (∀ q ∈ O, cacheN (valueMeasure k v) q = cacheN (valueMeasure k' v') q) →
      cacheMeasure k = cacheMeasure k' ∧ valueMeasure k v = valueMeasure k' v') ∧
    (∀ {n : ℕ} (k : Fin n → K) (v : Fin n → E) (k' : Fin n → K) (v' : Fin n → E),
      (∀ j ≤ n, scalarMoment k j = scalarMoment k' j) → (∀ j < n, vectorMoment k v j = vectorMoment k' v' j) →
      cacheMeasure k = cacheMeasure k' ∧ valueMeasure k v = valueMeasure k' v') ∧
    (∀ n : ℕ, 0 < n → ∃ k k' : Fin n → ℝ, (∀ j < n, scalarMoment k j = scalarMoment k' j) ∧
      cacheMeasure k ≠ cacheMeasure k') ∧
    (∀ {r : ℕ} (key : Fin r → K) (c c' : Fin r → E), Function.Injective key →
      (∀ j < r, vectorMoment key c j = vectorMoment key c' j) → valueMeasure key c = valueMeasure key c') ∧
    ∀ (r : ℕ), 0 < r → ∀ key : Fin r → ℝ, Function.Injective key → ∀ e : E, e ≠ 0 → ∃ c c' : Fin r → E,
      (∀ j < r - 1, vectorMoment key c j = vectorMoment key c' j) ∧ valueMeasure key c ≠ valueMeasure key c' := by
  classical
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro n n' k v k' v' O hO hne hD hN
    exact ⟨measure_unique (cacheMeasure k) (cacheMeasure k') hO hne hD, measure_unique _ _ hO hne hN⟩
  · intro n k v k' v' hμ hν
    obtain ⟨s, hs⟩ : ∃ s : Finset K, s = univ.image k ∪ univ.image k' := ⟨_, rfl⟩
    have hk : ∀ i, k i ∈ s := fun i => by rw [hs]; exact mem_union_left _ (mem_image_of_mem k (mem_univ i))
    have hk' : ∀ i, k' i ∈ s := fun i => by rw [hs]; exact mem_union_right _ (mem_image_of_mem k' (mem_univ i))
    obtain ⟨u, hu⟩ := exists_direction s
    have h1 := power_sums_determine (fun i => inner (𝕜 := ℝ) (k i) u) (fun i => inner (𝕜 := ℝ) (k' i) u) fun j hj => by
      rw [← scalarMoment_diag, ← scalarMoment_diag, hμ j hj]
    have hcount : ∀ (l : Fin n → K), (∀ i, l i ∈ s) → ∀ κ ∈ s, cacheMeasure l κ =
        (Multiset.count (inner (𝕜 := ℝ) κ u) ((univ : Finset (Fin n)).val.map fun i => inner (𝕜 := ℝ) (l i) u) : ℝ) := by
      intro l hl κ hκ
      rw [cacheMeasure_eq, valueMeasure_apply, Multiset.count_map, sum_boole]
      have h2 : (univ.filter fun i => l i = κ) = univ.filter fun i => inner (𝕜 := ℝ) κ u = inner (𝕜 := ℝ) (l i) u := by
        ext i
        simp only [mem_filter, mem_univ, true_and]
        exact ⟨fun h => by rw [h], fun h => (hu κ hκ (l i) (hl i) h).symm⟩
      rw [h2]
      rfl
    have hμμ : cacheMeasure k = cacheMeasure k' := by
      refine Finsupp.ext fun κ => ?_
      by_cases hκ : κ ∈ s
      · rw [hcount k hk κ hκ, hcount k' hk' κ hκ, h1]
      · rw [cacheMeasure_eq, cacheMeasure_eq, valueMeasure_outside (κ := κ) k _ fun i h => hκ (by rw [← h]; exact hk i),
          valueMeasure_outside (κ := κ) k' _ fun i h => hκ (by rw [← h]; exact hk' i)]
    refine ⟨hμμ, ?_⟩
    -- the common support has at most `n` keys
    have hpos : ∀ (l : Fin n → K) (κ : K), cacheMeasure l κ = 0 ↔ ∀ i, l i ≠ κ := by
      intro l κ
      constructor
      · intro h i hi
        rw [cacheMeasure_eq, valueMeasure_apply, sum_boole] at h
        have h2 : (univ.filter fun i => l i = κ).card = 0 := by exact_mod_cast h
        rw [card_eq_zero] at h2
        exact not_mem_empty i (h2 ▸ mem_filter.2 ⟨mem_univ i, hi⟩)
      · exact fun h => by rw [cacheMeasure_eq]; exact valueMeasure_outside l _ h
    have hin : ∀ i, k' i ∈ univ.image k := by
      intro i
      refine Classical.byContradiction fun hn => ?_
      have h2 : cacheMeasure k (k' i) = 0 :=
        (hpos k _).2 fun j hj => hn (by rw [← hj]; exact mem_image_of_mem k (mem_univ j))
      rw [hμμ] at h2
      exact (hpos k' _).1 h2 i rfl
    have hin' : ∀ i, k i ∈ univ.image k := fun i => mem_image_of_mem k (mem_univ i)
    have hcard : (univ.image k).card ≤ n := card_image_le.trans (by rw [card_univ, Fintype.card_fin])
    have hss : ∀ p ∈ univ.image k, p ∈ s := fun p hp => by rw [hs]; exact mem_union_left _ hp
    have h2 := P06.finite_moments_identify (univ.image k) (fun κ => inner (𝕜 := ℝ) κ u) (fun κ => valueMeasure k v κ)
      (fun κ => valueMeasure k' v' κ) (fun p hp q hq => hu p (hss p hp) q (hss q hq)) fun j hj => by
        have h3 := congrArg (fun f => f fun _ => u) (hν j (hj.trans_le hcard))
        simp only [vectorMoment_diag] at h3
        rw [sum_valueMeasure k v _ hin' fun κ => inner (𝕜 := ℝ) κ u ^ j,
          sum_valueMeasure k' v' _ hin fun κ => inner (𝕜 := ℝ) κ u ^ j] at h3
        exact h3
    refine Finsupp.ext fun κ => ?_
    by_cases hκ : κ ∈ univ.image k
    · exact h2 κ hκ
    · rw [valueMeasure_outside (κ := κ) k v fun i h => hκ (by rw [← h]; exact hin' i),
        valueMeasure_outside (κ := κ) k' v' fun i h => hκ (by rw [← h]; exact hin i)]
  · intro n hn
    refine ⟨fun i => circleNode n 0 i, fun i => circleNode n Real.pi i, fun j hj => ?_, fun h => ?_⟩
    · have h1 : ∀ (x : Fin n → ℝ) (q : Fin j → ℝ), scalarMoment x j q = (∑ i, x i ^ j) * ∏ l, q l := by
        intro x q
        unfold scalarMoment
        rw [ContinuousMultilinearMap.sum_apply, sum_mul]
        refine sum_congr rfl fun i _ => ?_
        have h2 : tensorForm j (x i) q = ∏ l, x i * q l := by
          show ∏ l, inner (𝕜 := ℝ) (x i) (q l) = _
          exact prod_congr rfl fun l _ => by simp [mul_comm]
        rw [h2, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]
      refine ContinuousMultilinearMap.ext fun q => ?_
      rw [h1, h1, Fin.sum_univ_eq_sum_range (fun i => circleNode n 0 i ^ j) n,
        Fin.sum_univ_eq_sum_range (fun i => circleNode n Real.pi i ^ j) n, circleNode_sums hj 0 Real.pi]
    · have h1 : cacheMeasure (fun i : Fin n => circleNode n Real.pi i) 1 = 0 := by
        rw [cacheMeasure_eq]
        exact valueMeasure_outside _ _ fun i => circleNode_pi hn i
      rw [← h, cacheMeasure_eq, valueMeasure_apply, sum_boole] at h1
      have h2 : (univ.filter fun i : Fin n => circleNode n 0 i = 1).card = 0 := by exact_mod_cast h1
      rw [card_eq_zero] at h2
      have h3 : (⟨0, hn⟩ : Fin n) ∈ univ.filter fun i : Fin n => circleNode n 0 i = 1 :=
        mem_filter.2 ⟨mem_univ _, circleNode_zero n⟩
      rw [h2] at h3
      exact not_mem_empty _ h3
  · intro r key c c' hkey h
    obtain ⟨u, hu⟩ := exists_direction (univ.image key)
    have h1 := P06.finite_moments_identify univ (fun i => inner (𝕜 := ℝ) (key i) u) c c'
      (fun i _ j _ hij => hkey (hu _ (mem_image_of_mem key (mem_univ i)) _ (mem_image_of_mem key (mem_univ j)) hij))
      fun j hj => by
        have h2 := congrArg (fun f => f fun _ => u) (h j (by rwa [card_univ, Fintype.card_fin] at hj))
        simp only [vectorMoment_diag] at h2
        exact h2
    rw [show c = c' from funext fun i => h1 i (mem_univ i)]
  · intro r hr key hkey e he
    let T : (Fin r → ℝ) →ₗ[ℝ] (Fin (r - 1) → ℝ) := Matrix.mulVecLin fun j i => key i ^ (j : ℕ)
    have hT : LinearMap.ker T ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by
      rw [Module.finrank_fin_fun, Module.finrank_fin_fun]
      omega)
    obtain ⟨a, haT, ha⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hT
    refine ⟨fun i => a i • e, fun _ => 0, fun j hj => ?_, fun h => ?_⟩
    · have h1 : ∑ i, key i ^ j * a i = 0 := congrFun (LinearMap.mem_ker.1 haT) ⟨j, hj⟩
      refine ContinuousMultilinearMap.ext fun q => ?_
      unfold vectorMoment
      rw [ContinuousMultilinearMap.sum_apply, ContinuousMultilinearMap.sum_apply]
      have h2 : ∀ i, valueForm j (key i) (a i • e) q = (key i ^ j * a i) • (∏ l, q l) • e := by
        intro i
        have h3 : tensorForm j (key i) q = ∏ l, key i * q l := by
          show ∏ l, inner (𝕜 := ℝ) (key i) (q l) = _
          exact prod_congr rfl fun l _ => by simp [mul_comm]
        show tensorForm j (key i) q • a i • e = _
        rw [h3, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, smul_smul, smul_smul]
        congr 1
        ring
      rw [sum_congr rfl fun i _ => h2 i, ← sum_smul, h1, zero_smul]
      exact (sum_eq_zero fun i _ => smul_zero _).symm
    · refine ha (funext fun i => ?_)
      have h1 := DFunLike.congr_fun h (key i)
      rw [valueMeasure_apply, valueMeasure_apply, sum_eq_single i (fun b _ hb => if_neg fun h2 => hb (hkey h2))
        fun h2 => (h2 (mem_univ i)).elim, if_pos rfl, sum_eq_zero fun b _ => ite_self _] at h1
      exact (smul_eq_zero.1 h1).resolve_right he

end
end LTIntRelease.LTInt.AppH
