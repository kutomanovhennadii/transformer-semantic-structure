/- Section C.2 (The coefficient space of causal mixing): Proposition 810 and Lemma 811. -/
import Mathlib
import LTIntRelease.Chapter04.Core.CausalCoefficientCompletion

namespace LTIntRelease.LTInt.AppC
open Finset
noncomputable section

/-- The normalized causal matrix of the relative potentials `a_0, …, a_{N-1}`: `A(a)_{ij} = a_{i-j} / ∑_{l ≤ i} a_l`
for `j ≤ i` and zero for `j > i` (the positions are numbered from zero). On a shorter length it is given by the same
formula with the same potentials. -/
def lagMatrix {N : ℕ} (a : Fin N → ℝ) : Fin N → Fin N → ℝ := fun i j =>
  if j ≤ i then a ⟨(i : ℕ) - j, lt_of_le_of_lt (Nat.sub_le _ _) i.2⟩ / ∑ l ∈ univ.filter (· ≤ i), a l else 0

/-- The space `T_N` of lower triangular matrices with one common row sum. -/
def commonRowSum (N : ℕ) : Submodule ℝ (Fin N → Fin N → ℝ) where
  carrier := {M | (∀ i j, i < j → M i j = 0) ∧ ∀ i k, ∑ j, M i j = ∑ j, M k j}
  zero_mem' := ⟨fun _ _ _ => rfl, fun _ _ => rfl⟩
  add_mem' := by
    rintro M Q ⟨hM, hM'⟩ ⟨hQ, hQ'⟩
    refine ⟨fun i j h => ?_, fun i k => ?_⟩
    · show M i j + Q i j = 0
      rw [hM i j h, hQ i j h, add_zero]
    · show ∑ j, (M i j + Q i j) = ∑ j, (M k j + Q k j)
      rw [sum_add_distrib, sum_add_distrib, hM' i k, hQ' i k]
  smul_mem' := by
    rintro c M ⟨hM, hM'⟩
    refine ⟨fun i j h => ?_, fun i k => ?_⟩
    · show c * M i j = 0
      rw [hM i j h, mul_zero]
    · show ∑ j, c * M i j = ∑ j, c * M k j
      rw [← mul_sum, ← mul_sum, hM' i k]

/-! ### Proposition 810. Coefficient image of causal mixing -/

/-- Proposition 810 (Coefficient image of causal mixing). `A h` are the fixed causal matrices, `O h` the independent
linear output maps. The correction is a combination of the values with the coefficients `B_{ij} = ∑_h A^h_{ij} O_h`;
the space of these tables is `T ⊗ Hom(ℝ^r, E)`, that is, the span of the tables `M ⊗ φ` with `M ∈ T`. -/
theorem coefficient_image_of_causal_mixing {H E X : Type*} [Fintype H] [AddCommGroup E] [Module ℝ E] {N r : ℕ}
    (A : H → Fin N → Fin N → ℝ) (hA : ∀ h i j, i < j → A h i j = 0) :
    (∀ (O : H → ((Fin r → ℝ) →ₗ[ℝ] E)) (v : X → Fin r → ℝ) (x : Fin N → X) (i : Fin N),
      ∑ h, O h (∑ j, A h i j • v (x j)) = ∑ j ∈ univ.filter (· ≤ i), (∑ h, A h i j • O h) (v (x j))) ∧
    {B : Fin N → Fin N → ((Fin r → ℝ) →ₗ[ℝ] E) | ∃ O : H → ((Fin r → ℝ) →ₗ[ℝ] E), ∀ i j, B i j = ∑ h, A h i j • O h} =
      (Submodule.span ℝ {B | ∃ M ∈ Submodule.span ℝ (Set.range A), ∃ φ : (Fin r → ℝ) →ₗ[ℝ] E,
        B = fun i j => M i j • φ} : Set (Fin N → Fin N → ((Fin r → ℝ) →ₗ[ℝ] E))) := by
  constructor
  · intro O v x i
    have h1 : ∀ j ∉ univ.filter (· ≤ i), (∑ h, A h i j • O h) (v (x j)) = 0 := by
      intro j hj
      have hij : i < j := not_le.1 fun h => hj (mem_filter.2 ⟨mem_univ _, h⟩)
      rw [LinearMap.sum_apply]
      refine sum_eq_zero fun h _ => ?_
      rw [LinearMap.smul_apply, hA h i j hij, zero_smul]
    rw [sum_subset (filter_subset _ univ) fun j _ hj => h1 j hj]
    have h2 : ∀ h, O h (∑ j, A h i j • v (x j)) = ∑ j, A h i j • O h (v (x j)) := fun h => by
      rw [map_sum]
      exact sum_congr rfl fun j _ => map_smul _ _ _
    rw [sum_congr rfl fun h _ => h2 h, sum_comm]
    refine sum_congr rfl fun j _ => ?_
    rw [LinearMap.sum_apply]
    exact sum_congr rfl fun h _ => (LinearMap.smul_apply _ _ _).symm
  · apply Set.Subset.antisymm
    · rintro B ⟨O, hO⟩
      have h1 : B = ∑ h, fun i j => A h i j • O h := by
        funext i j
        rw [hO, Finset.sum_apply, Finset.sum_apply]
      rw [h1]
      exact Submodule.sum_mem _ fun h _ =>
        Submodule.subset_span ⟨A h, Submodule.subset_span ⟨h, rfl⟩, O h, rfl⟩
    · intro B hB
      refine Submodule.span_induction (p := fun B _ => ∃ O : H → ((Fin r → ℝ) →ₗ[ℝ] E), ∀ i j,
        B i j = ∑ h, A h i j • O h) ?_ ?_ ?_ ?_ hB
      · rintro _ ⟨M, hM, φ, rfl⟩
        obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hM
        refine ⟨fun h => c h • φ, fun i j => ?_⟩
        have h2 : M i j = ∑ h, c h * A h i j := by
          rw [← hc, Finset.sum_apply, Finset.sum_apply]
          rfl
        show M i j • φ = _
        rw [h2, sum_smul]
        refine sum_congr rfl fun h _ => ?_
        rw [smul_smul, mul_comm]
      · exact ⟨fun _ => 0, fun i j => (sum_eq_zero fun h _ => smul_zero _).symm⟩
      · rintro B B' _ _ ⟨O, hO⟩ ⟨O', hO'⟩
        refine ⟨fun h => O h + O' h, fun i j => ?_⟩
        show B i j + B' i j = _
        rw [hO, hO', ← sum_add_distrib]
        exact sum_congr rfl fun h _ => (smul_add _ _ _).symm
      · rintro c B _ ⟨O, hO⟩
        refine ⟨fun h => c • O h, fun i j => ?_⟩
        show c • B i j = _
        rw [hO, smul_sum]
        exact sum_congr rfl fun h _ => smul_comm _ _ _

/-! ### Lemma 811. Sufficient condition for completeness of the causal coefficient space -/

/-- Lemma 811 (Sufficient condition for completeness of the causal coefficient space). The context limit is
`N = n + 1 ≥ 1`; `lo`, `hi` bound the open rectangle of positive potentials in which every tuple is reachable, and one
head is one tuple of potentials, the same on all lengths. -/
theorem completeness_of_the_causal_coefficient_space {n : ℕ} (lo hi : Fin (n + 1) → ℝ) (hlo : ∀ j, 0 ≤ lo j)
    (hbox : ∀ j, lo j < hi j) :
    ∃ a : Fin (1 + (n + 1) * n / 2) → Fin (n + 1) → ℝ, (∀ h j, lo j < a h j ∧ a h j < hi j) ∧
      Submodule.span ℝ (Set.range fun h => lagMatrix (a h)) = commonRowSum (n + 1) := by
  obtain ⟨t, ht, hcard, hspan, -⟩ := P03.finiteLag_basis_exists lo hi hlo hbox
  have h1 : ∀ M : t, ∃ a : Fin (n + 1) → ℝ, (∀ j, lo j < a j ∧ a j < hi j) ∧ lagMatrix a = M.1 := by
    rintro ⟨M, hM⟩
    obtain ⟨Q, ⟨a, ha, rfl⟩, hQ⟩ := ht hM
    refine ⟨a, ha, ?_⟩
    show lagMatrix a = M
    rw [← hQ]
    funext i j
    rw [P03.lagPositionEquiv_table]
    unfold lagMatrix P03.lagPrefixSum
    rw [sum_filter]
    by_cases h : j ≤ i
    · rw [if_pos h, dif_pos h]
    · rw [if_neg h, dif_neg h]
  choose a ha haM using h1
  let e : Fin (1 + (n + 1) * n / 2) ≃ t := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hcard])).symm
  refine ⟨fun h => a (e h), fun h j => ha (e h) j, ?_⟩
  have h2 : (Set.range fun h => lagMatrix (a (e h))) = (t : Set (Fin (n + 1) → Fin (n + 1) → ℝ)) := by
    ext M
    constructor
    · rintro ⟨h, rfl⟩
      show lagMatrix (a (e h)) ∈ (t : Set _)
      rw [haM]
      exact (e h).2
    · intro hM
      refine ⟨e.symm ⟨M, hM⟩, ?_⟩
      show lagMatrix (a (e (e.symm ⟨M, hM⟩))) = M
      rw [e.apply_symm_apply, haM]
  rw [h2, hspan]
  rfl

end
end LTIntRelease.LTInt.AppC
