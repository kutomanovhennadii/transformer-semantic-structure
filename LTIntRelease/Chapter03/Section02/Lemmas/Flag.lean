/- Helper lemmas of Section 3.2 "Functional invariants" (Chapter 3): the causal flag of Definition 247
is an increasing flag from the zero subspace to the whole space, the invertible block lower-triangular
maps are exactly the invertible maps that preserve this flag, and block lower-triangular maps are the
two-sided causal maps of Definition 24. -/
import LTIntRelease.Chapter03.Section02.Lemmas.Basic

namespace LTIntRelease.LTInt.Ch3
open LTIntRelease.LTabs
noncomputable section
universe u v w

section CausalFlagLemmas
variable {n : ℕ} (E : Fin n → Type v) [∀ j, AddCommGroup (E j)] [∀ j, Module ℝ (E j)]

/-- The suffix kernels decrease with the order: more vanishing blocks give a smaller subspace. -/
theorem suffixKernel_anti {i j : ℕ} (h : i ≤ j) : suffixKernel E j ≤ suffixKernel E i := by
  intro x hx
  rw [mem_suffixKernel_iff] at hx ⊢
  exact fun k hk => hx k (lt_of_lt_of_le hk h)

/-- Definition 247. The causal flag starts at the zero subspace: `F_0 = 0`. -/
theorem causalFlag_zero : causalFlag E 0 = ⊥ := by
  ext x
  rw [causalFlag, Nat.sub_zero, mem_suffixKernel_iff, Submodule.mem_bot]
  constructor
  · intro h
    funext j
    exact h j j.2
  · intro h j _
    rw [h]
    rfl

/-- Definition 247. The causal flag ends at the whole space: `F_n = X`. -/
theorem causalFlag_last : causalFlag E n = ⊤ := by
  rw [eq_top_iff]
  intro x _
  rw [causalFlag, Nat.sub_self, mem_suffixKernel_iff]
  exact fun j hj => absurd hj (Nat.not_lt_zero _)

/-- Definition 247. The causal flag increases: `F_k ⊆ F_l` for `k ≤ l`. -/
theorem causalFlag_mono {k l : ℕ} (h : k ≤ l) : causalFlag E k ≤ causalFlag E l :=
  suffixKernel_anti E (Nat.sub_le_sub_left h n)

/-- The order of a suffix kernel matters only up to `n`: the suffix kernel of the order `m` is that of
the order `min m n`. -/
theorem suffixKernel_eq_min (m : ℕ) : suffixKernel E (min m n) = suffixKernel E m := by
  ext x
  rw [mem_suffixKernel_iff, mem_suffixKernel_iff]
  constructor
  · intro h j hj
    exact h j (lt_min hj j.2)
  · intro h j hj
    exact h j (lt_of_lt_of_le hj (min_le_left _ _))

/-- Theorem 256, the causal case. The invertible linear maps `A` of the sequences that preserve the
causal flag of Definition 247, `A F_k = F_k` for `k = 0, …, n`, are exactly the maps with a block
lower-triangular matrix of Theorem 246 (the spaces of the positions are finite-dimensional). -/
theorem isBlockLowerTriangular_iff_map_causalFlag [∀ j, FiniteDimensional ℝ (E j)]
    (A : ((j : Fin n) → E j) ≃ₗ[ℝ] ((j : Fin n) → E j)) :
    IsBlockLowerTriangular A.toLinearMap ↔
      ∀ k ≤ n, (causalFlag E k).map A.toLinearMap = causalFlag E k := by
  constructor
  · intro hA k _
    have hle : (causalFlag E k).map A.toLinearMap ≤ causalFlag E k := by
      rintro _ ⟨y, hy, rfl⟩
      exact hA.mapsTo_suffixKernel A.toLinearMap (n - k) y hy
    exact Submodule.eq_of_le_of_finrank_eq hle (LinearEquiv.finrank_map_eq A _)
  · intro h
    apply isBlockLowerTriangular_of_mapsTo_suffixKernel
    intro m x hx
    have hx' : x ∈ suffixKernel E (min m n) := by
      rw [suffixKernel_eq_min]
      exact hx
    have hk : causalFlag E (n - min m n) = suffixKernel E (min m n) := by
      rw [causalFlag]
      congr 1
      have := min_le_right m n
      omega
    have hmem : x ∈ causalFlag E (n - min m n) := by
      rw [hk]
      exact hx'
    have hAx : A x ∈ causalFlag E (n - min m n) := by
      rw [← h (n - min m n) (Nat.sub_le _ _)]
      exact ⟨x, hmem, rfl⟩
    rw [hk, suffixKernel_eq_min] at hAx
    exact hAx

/-- Definitions 6 and 24. A map of the sequences with a block lower-triangular matrix is the same as
a two-sided causal map: the map and its inverse are causal for the full prefix dependence
(`A02.BiCausal`). -/
theorem isBlockLowerTriangular_iff_biCausal [∀ j, FiniteDimensional ℝ (E j)]
    (C : ((j : Fin n) → E j) ≃ₗ[ℝ] ((j : Fin n) → E j)) :
    A02.BiCausal (E := E) (F := E) C.toEquiv ↔ IsBlockLowerTriangular C.toLinearMap := by
  constructor
  · intro h
    exact isBlockLowerTriangular_of_causal C.toLinearMap
      (fun x y j hxy => h.1 x y trivial trivial j hxy)
  · intro hC
    exact ⟨fun x y _ _ i hxy => hC.apply_eq C.toLinearMap x y i hxy,
      fun x y _ _ i hxy => (IsBlockLowerTriangular.symm C hC).apply_eq C.symm.toLinearMap x y i hxy⟩

end CausalFlagLemmas

end

end LTIntRelease.LTInt.Ch3
