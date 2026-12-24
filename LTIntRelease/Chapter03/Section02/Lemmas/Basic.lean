/- Helper lemmas of Section 3.2 "Functional invariants" (Chapter 3): prefix spaces, block
lower-triangular maps and the suffix kernels of Definition 247. -/
import LTIntRelease.Chapter03.Section02.Definitions

namespace LTIntRelease.LTInt.Ch3
noncomputable section
universe u v w

section Prefix
variable {n : ℕ} (E : Fin n → Type v) [∀ j, AddCommGroup (E j)] [∀ j, Module ℝ (E j)]

/-- The states of the positions `j` with `j = i`: the block that is added to the prefix of length `i`
to obtain the prefix of length `i + 1`. -/
abbrev BlockState (E : Fin n → Type v) (i : ℕ) : Type v := (j : {j : Fin n // j.val = i}) → E j.1

/-- The prefix of length `i + 1` is the prefix of length `i` together with the block of the position
`i`. -/
def splitEquiv (i : ℕ) : PrefixState E (i + 1) ≃ₗ[ℝ] PrefixState E i × BlockState E i where
  toFun z := (PrefixState.restrict (Nat.le_succ i) z,
    fun j => z ⟨j.1, Nat.lt_succ_of_le (le_of_eq j.2)⟩)
  invFun p := fun j =>
    if h : j.1.val < i then p.1 ⟨j.1, h⟩
    else p.2 ⟨j.1, by have := j.2; omega⟩
  left_inv z := by
    funext j
    by_cases h : j.1.val < i
    · simp [h, PrefixState.restrict]
    · simp [h]
  right_inv p := by
    refine Prod.ext ?_ ?_
    · funext j
      simp [PrefixState.restrict, j.2]
    · funext j
      have h : ¬ (j.1.val < i) := by have := j.2; omega
      simp [h]
  map_add' z w := by
    refine Prod.ext ?_ ?_ <;> rfl
  map_smul' c z := by
    refine Prod.ext ?_ ?_ <;> rfl

/-- The extension of a state of the prefix of length `i` by zeros to the whole sequence. -/
def prefixExtension (i : ℕ) : PrefixState E i →ₗ[ℝ] ((j : Fin n) → E j) where
  toFun u j := if h : j.val < i then u ⟨j, h⟩ else 0
  map_add' u w := by
    funext j
    by_cases h : j.val < i <;> simp [h]
  map_smul' c u := by
    funext j
    by_cases h : j.val < i <;> simp [h]

theorem mem_suffixKernel_iff (i : ℕ) (x : (j : Fin n) → E j) :
    x ∈ suffixKernel E i ↔ ∀ j : Fin n, j.val < i → x j = 0 := by
  constructor
  · intro h j hj
    have := congrFun (LinearMap.mem_ker.1 h) ⟨j, hj⟩
    exact this
  · intro h
    apply LinearMap.mem_ker.2
    funext j
    exact h j.1 j.2

end Prefix

section Triangular
variable {n : ℕ} {E : Fin n → Type v} [∀ j, AddCommGroup (E j)] [∀ j, Module ℝ (E j)]

/-- The block `(j, k)` applied to a vector: the `j`-th component of the image of the vector placed
at the position `k`. -/
theorem blockOf_apply (C : ((j : Fin n) → E j) →ₗ[ℝ] ((j : Fin n) → E j)) (j k : Fin n)
    (v : E k) : blockOf C j k v = C (Pi.single k v) j := rfl

theorem apply_eq_sum_blockOf (C : ((j : Fin n) → E j) →ₗ[ℝ] ((j : Fin n) → E j))
    (x : (j : Fin n) → E j) (j : Fin n) : C x j = ∑ k : Fin n, blockOf C j k (x k) := by
  conv_lhs => rw [← Finset.univ_sum_single x]
  rw [map_sum]
  simp only [Finset.sum_apply, blockOf_apply]

/-- A block lower-triangular map is causal: the `j`-th component of the image depends only on the
components `k ≤ j` of the argument. -/
theorem IsBlockLowerTriangular.apply_eq (C : ((j : Fin n) → E j) →ₗ[ℝ] ((j : Fin n) → E j))
    (hC : IsBlockLowerTriangular C) (x y : (j : Fin n) → E j) (j : Fin n)
    (h : ∀ k, k ≤ j → x k = y k) : C x j = C y j := by
  rw [apply_eq_sum_blockOf, apply_eq_sum_blockOf]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases hk : k ≤ j
  · rw [h k hk]
  · have hjk : j < k := not_le.1 hk
    rw [hC j k hjk]
    simp

/-- The converse: a map whose `j`-th component of the image depends only on the components `k ≤ j`
of the argument has a block lower-triangular matrix. With `IsBlockLowerTriangular.apply_eq` it says
that a linear map has a block lower-triangular matrix if and only if it is causal for the full prefix
dependence (Definition 6). -/
theorem isBlockLowerTriangular_of_causal (C : ((j : Fin n) → E j) →ₗ[ℝ] ((j : Fin n) → E j))
    (h : ∀ (x y : (j : Fin n) → E j) (j : Fin n), (∀ k, k ≤ j → x k = y k) → C x j = C y j) :
    IsBlockLowerTriangular C := by
  intro j k hjk
  ext v
  rw [blockOf_apply]
  have := h (Pi.single k v) 0 j (fun k' hk' => by
    have : k' ≠ k := fun e => by subst e; exact absurd hjk (not_lt.2 hk')
    simp [this])
  simpa using this

/-- A block lower-triangular map preserves every suffix kernel. -/
theorem IsBlockLowerTriangular.mapsTo_suffixKernel
    (C : ((j : Fin n) → E j) →ₗ[ℝ] ((j : Fin n) → E j)) (hC : IsBlockLowerTriangular C)
    (m : ℕ) (x : (j : Fin n) → E j) (hx : x ∈ suffixKernel E m) : C x ∈ suffixKernel E m := by
  rw [mem_suffixKernel_iff] at hx ⊢
  intro j hj
  have := hC.apply_eq C x 0 j (fun k hk => by
    rw [hx k (lt_of_le_of_lt hk hj)]
    rfl)
  simpa using this

theorem isBlockLowerTriangular_of_mapsTo_suffixKernel
    (C : ((j : Fin n) → E j) →ₗ[ℝ] ((j : Fin n) → E j))
    (h : ∀ (m : ℕ) (x : (j : Fin n) → E j), x ∈ suffixKernel E m → C x ∈ suffixKernel E m) :
    IsBlockLowerTriangular C := by
  intro j k hjk
  ext v
  rw [blockOf_apply]
  have hm : (Pi.single k v : (j : Fin n) → E j) ∈ suffixKernel E k.val := by
    rw [mem_suffixKernel_iff]
    intro j' hj'
    have : j' ≠ k := fun e => by subst e; exact lt_irrefl _ hj'
    simp [this]
  have := (mem_suffixKernel_iff E k.val _).1 (h _ _ hm) j hjk
  simpa using this

/-- The inverse of an invertible block lower-triangular map is block lower-triangular (the spaces
of the positions are finite-dimensional). -/
theorem IsBlockLowerTriangular.symm [∀ j, FiniteDimensional ℝ (E j)]
    (A : ((j : Fin n) → E j) ≃ₗ[ℝ] ((j : Fin n) → E j))
    (hA : IsBlockLowerTriangular A.toLinearMap) : IsBlockLowerTriangular A.symm.toLinearMap := by
  apply isBlockLowerTriangular_of_mapsTo_suffixKernel
  intro m x hx
  have hle : (suffixKernel E m).map A.toLinearMap ≤ suffixKernel E m := by
    rintro _ ⟨y, hy, rfl⟩
    exact hA.mapsTo_suffixKernel A.toLinearMap m y hy
  have heq : (suffixKernel E m).map A.toLinearMap = suffixKernel E m :=
    Submodule.eq_of_le_of_finrank_eq hle (LinearEquiv.finrank_map_eq A _)
  have hx' : x ∈ (suffixKernel E m).map A.toLinearMap := by rw [heq]; exact hx
  obtain ⟨y, hy, hyx⟩ := hx'
  have : A.symm x = y := by rw [← hyx]; exact A.symm_apply_apply y
  show A.symm x ∈ suffixKernel E m
  rw [this]
  exact hy

end Triangular

end

end LTIntRelease.LTInt.Ch3
