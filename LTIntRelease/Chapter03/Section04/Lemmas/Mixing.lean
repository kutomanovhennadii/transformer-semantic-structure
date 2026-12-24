/- Helper lemmas of Section 3.4 (Chapter 3), Lemma 263 and Theorem 266, items 1 and 3: the
vector-valued flag as the image of the coefficient vectors supported on the first positions, and the
completeness of the flag for scalar causal mixing. -/
import LTIntRelease.Chapter03.Section04.Definitions

namespace LTIntRelease.LTInt.Ch3
set_option linter.unusedSectionVars false
open Matrix
noncomputable section
universe u v w

section Flag
variable {ρ : Type u} {n : ℕ}

/-- The coefficient vectors `c ∈ ℝ^n` that vanish at the positions `j ≥ i`: the combinations of
the first `i` columns. -/
def supportedBelow (n i : ℕ) : Submodule ℝ (Fin n → ℝ) where
  carrier := {c | ∀ j : Fin n, i ≤ j.val → c j = 0}
  add_mem' := fun {a b} ha hb j hj => by simp [ha j hj, hb j hj]
  zero_mem' := fun j _ => rfl
  smul_mem' := fun a c hc j hj => by simp [hc j hj]

/-- The vector-valued flag is the image of the coefficient vectors supported on the first `i`
positions under the table. -/
theorem vectorFlag_eq_map (M : Matrix ρ (Fin n) ℝ) (i : ℕ) :
    vectorFlag M i = (supportedBelow n i).map M.mulVecLin := by
  apply le_antisymm
  · apply Submodule.span_le.2
    rintro _ ⟨j, rfl⟩
    refine ⟨Pi.single j.1 1, fun k hk => ?_, ?_⟩
    · have hne : k ≠ j.1 := fun h => by have := j.2; rw [← h] at this; omega
      simp [Pi.single_apply, hne]
    · funext r
      simp [Matrix.mulVecLin_apply, Matrix.mulVec_single]
  · rintro _ ⟨c, hc, rfl⟩
    have h : M.mulVecLin c = ∑ j : Fin n, c j • (fun r => M r j) := by
      funext r
      simp [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]
    rw [h]
    refine Submodule.sum_mem _ fun j _ => ?_
    by_cases hj : j.val < i
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨j, hj⟩, rfl⟩)
    · rw [hc j (not_lt.1 hj), zero_smul]
      exact Submodule.zero_mem _

/-- An upper triangular matrix preserves the coefficient vectors supported on the first `i`
positions. -/
theorem mulVec_mem_supportedBelow {T : Matrix (Fin n) (Fin n) ℝ} (hT : T.BlockTriangular id)
    {i : ℕ} {c : Fin n → ℝ} (hc : c ∈ supportedBelow n i) : T.mulVec c ∈ supportedBelow n i := by
  intro k hk
  simp only [Matrix.mulVec, dotProduct]
  refine Finset.sum_eq_zero fun j _ => ?_
  by_cases hjk : j < k
  · rw [hT hjk, zero_mul]
  · have : i ≤ j.val := le_trans hk (not_lt.1 hjk)
    rw [hc j this, mul_zero]

/-- Multiplying the table on the right by an upper triangular matrix does not enlarge the flag. -/
theorem vectorFlag_mul_le (M : Matrix ρ (Fin n) ℝ) {T : Matrix (Fin n) (Fin n) ℝ}
    (hT : T.BlockTriangular id) (i : ℕ) : vectorFlag (M * T) i ≤ vectorFlag M i := by
  rw [vectorFlag_eq_map, vectorFlag_eq_map, Matrix.mulVecLin_mul, Submodule.map_comp]
  exact Submodule.map_mono (fun c hc => by
    obtain ⟨d, hd, rfl⟩ := hc
    exact (mulVec_mem_supportedBelow hT hd))

/-- Multiplying the table on the right by an invertible upper triangular matrix does not change the
flag. -/
theorem vectorFlag_mul_eq (M : Matrix ρ (Fin n) ℝ) {T : Matrix (Fin n) (Fin n) ℝ}
    (hT : T ∈ upperTriangularInvertible n) (i : ℕ) : vectorFlag (M * T) i = vectorFlag M i := by
  refine le_antisymm (vectorFlag_mul_le M hT.1 i) ?_
  haveI : Invertible T := Matrix.invertibleOfIsUnitDet T hT.2
  have hinv : (T⁻¹).BlockTriangular id := Matrix.blockTriangular_inv_of_blockTriangular hT.1
  have h := vectorFlag_mul_le (M * T) hinv i
  rwa [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hT.2, Matrix.mul_one] at h

/-- The flag of the table after a channel map is the image of the flag. -/
theorem vectorFlag_kron_mul {m d : ℕ} (C : Matrix (Fin d) (Fin d) ℝ)
    (M : Matrix (Fin m × Fin d) (Fin n) ℝ) (i : ℕ) :
    vectorFlag (channelKron C * M) i = (vectorFlag M i).map (Matrix.mulVecLin (channelKron C)) := by
  rw [vectorFlag_eq_map, vectorFlag_eq_map, Matrix.mulVecLin_mul, Submodule.map_comp]

/-- Equal flags up to the prefix `n` give the equal flags of all prefixes of the flags indexed from
`1`: the prefix of length `0` is zero for every table. -/
theorem vectorFlag_zero (M : Matrix ρ (Fin n) ℝ) : vectorFlag M 0 = ⊥ := by
  rw [vectorFlag_eq_map]
  have : supportedBelow n 0 = ⊥ := by
    ext c
    simp only [Submodule.mem_bot]
    constructor
    · intro hc
      funext j
      exact hc j (Nat.zero_le _)
    · rintro rfl j _
      rfl
  rw [this, Submodule.map_bot]

theorem supportedBelow_succ_le (i : Fin n) :
    supportedBelow n (i.val + 1) ≤
      supportedBelow n i.val ⊔ Submodule.span ℝ {Pi.single i (1 : ℝ)} := by
  intro c hc
  have h1 : c - c i • (Pi.single i (1 : ℝ) : Fin n → ℝ) ∈ supportedBelow n i.val := by
    intro j hj
    by_cases hji : j = i
    · subst hji; simp
    · have : i.val + 1 ≤ j.val := by
        have : i.val ≠ j.val := fun h => hji (Fin.ext h.symm)
        omega
      simp [hc j this, Pi.single_apply, hji]
  have h2 : c i • (Pi.single i (1 : ℝ) : Fin n → ℝ) ∈ Submodule.span ℝ {Pi.single i (1 : ℝ)} :=
    Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  have := Submodule.add_mem_sup h1 h2
  simpa using this

/-- The column `i` of the second table is a combination of the columns `j ≤ i` of the first table
with a nonzero coefficient of the column `i`, if the flags of the two tables coincide. -/
theorem exists_column_coefficients (M M' : Matrix ρ (Fin n) ℝ)
    (hflag : ∀ i ≤ n, vectorFlag M i = vectorFlag M' i) (i : Fin n) :
    ∃ c : Fin n → ℝ, (∀ j : Fin n, i < j → c j = 0) ∧ c i ≠ 0 ∧
      M.mulVec c = fun r => M' r i := by
  have hi1 : i.val + 1 ≤ n := i.2
  have hcol' : (fun r => M' r i) ∈ vectorFlag M' (i.val + 1) := by
    rw [vectorFlag_eq_map]
    refine ⟨Pi.single i 1, fun j hj => ?_, ?_⟩
    · have hne : j ≠ i := fun h => by rw [h] at hj; omega
      simp [Pi.single_apply, hne]
    · funext r
      simp [Matrix.mulVecLin_apply, Matrix.mulVec_single]
  rw [← hflag _ hi1, vectorFlag_eq_map] at hcol'
  obtain ⟨c₀, hc₀, hMc₀⟩ := hcol'
  have hMc : M.mulVec c₀ = fun r => M' r i := hMc₀
  by_cases hci : c₀ i = 0
  · -- the column of the second table lies in the previous flag, hence so does the column `i`
    have hc₀' : c₀ ∈ supportedBelow n i.val := by
      intro j hj
      by_cases hji : j = i
      · rw [hji]; exact hci
      · exact hc₀ j (by
          have : i.val ≠ j.val := fun h => hji (Fin.ext h.symm)
          omega)
    have hprev : (fun r => M' r i) ∈ vectorFlag M i.val := by
      rw [vectorFlag_eq_map]
      exact ⟨c₀, hc₀', hMc⟩
    have hcolM : (fun r => M r i) ∈ vectorFlag M (i.val + 1) := by
      rw [vectorFlag_eq_map]
      refine ⟨Pi.single i 1, fun j hj => ?_, ?_⟩
      · have hne : j ≠ i := fun h => by rw [h] at hj; omega
        simp [Pi.single_apply, hne]
      · funext r
        simp [Matrix.mulVecLin_apply, Matrix.mulVec_single]
    -- `ℒ_{i+1}(M') ≤ ℒ_i(M')`
    have hle : vectorFlag M' (i.val + 1) ≤ vectorFlag M' i.val := by
      rw [vectorFlag_eq_map, vectorFlag_eq_map]
      intro y hy
      obtain ⟨c, hc, rfl⟩ := hy
      obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.1 (supportedBelow_succ_le i hc)
      obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hb
      have h1 : M'.mulVecLin c = M'.mulVecLin a + t • (fun r => M' r i) := by
        rw [← hab, map_add, map_smul]
        congr 2
        funext r
        simp [Matrix.mulVecLin_apply, Matrix.mulVec_single]
      rw [h1]
      refine Submodule.add_mem _ ⟨a, ha, rfl⟩ ?_
      refine Submodule.smul_mem _ _ ?_
      have : (fun r => M' r i) ∈ vectorFlag M' i.val := by rw [← hflag _ (by omega)]; exact hprev
      rwa [vectorFlag_eq_map] at this
    have hcolM' : (fun r => M r i) ∈ vectorFlag M i.val := by
      rw [hflag _ (by omega)]
      exact hle (by rw [← hflag _ hi1]; exact hcolM)
    rw [vectorFlag_eq_map] at hcolM'
    obtain ⟨c₁, hc₁, hMc₁⟩ := hcolM'
    refine ⟨c₀ + (Pi.single i (1 : ℝ) : Fin n → ℝ) - c₁, fun j hj => ?_, ?_, ?_⟩
    · have h0 : c₀ j = 0 := hc₀ j (by omega)
      have h1 : c₁ j = 0 := hc₁ j (by omega)
      have hne : j ≠ i := fun h => by rw [h] at hj; exact lt_irrefl _ hj
      simp [h0, h1, Pi.single_apply, hne]
    · have h1 : c₁ i = 0 := hc₁ i le_rfl
      simp [hci, h1]
    · have e1 : M.mulVec (Pi.single i 1) = fun r => M r i := by
        funext r
        simp [Matrix.mulVec_single]
      have e2 : M.mulVec c₁ = fun r => M r i := hMc₁
      rw [Matrix.mulVec_sub, Matrix.mulVec_add, hMc, e1, e2]
      funext r
      simp
  · refine ⟨c₀, fun j hj => hc₀ j (by omega), hci, hMc⟩

end Flag

section Completeness
variable {ρ : Type u} {n : ℕ}

/-- Lemma 263, in the form of the coefficients: equal flags give an invertible upper triangular
matrix `T` with `M' = M T`. -/
theorem exists_upperTriangular_of_flags (M M' : Matrix ρ (Fin n) ℝ)
    (hflag : ∀ i ≤ n, vectorFlag M i = vectorFlag M' i) :
    ∃ T ∈ upperTriangularInvertible n, M' = M * T := by
  choose c hc0 hci hMc using exists_column_coefficients M M' hflag
  let T : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun j i => c i j
  have hT : T.BlockTriangular id := fun j i hji => hc0 i j hji
  have hdet : T.det = ∏ i, T i i := Matrix.det_of_upperTriangular hT
  refine ⟨T, ⟨hT, ?_⟩, ?_⟩
  · rw [hdet]
    exact (isUnit_iff_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun i _ => hci i))
  · funext r i
    have := congrFun (hMc i) r
    simp only [Matrix.mul_apply, T, Matrix.of_apply]
    rw [← this]
    simp [Matrix.mulVec, dotProduct]

theorem vectorFlag_eq_of_flag_succ (M M' : Matrix ρ (Fin n) ℝ)
    (h : ∀ i : Fin n, vectorFlag M (i.val + 1) = vectorFlag M' (i.val + 1)) :
    ∀ i ≤ n, vectorFlag M i = vectorFlag M' i := by
  intro i hi
  rcases Nat.eq_zero_or_pos i with rfl | hpos
  · rw [vectorFlag_zero, vectorFlag_zero]
  · have := h ⟨i - 1, by omega⟩
    simpa [Nat.sub_add_cancel hpos] using this

theorem scalarMixing_equivalent_iff (M M' : Matrix ρ (Fin n) ℝ) :
    (scalarMixing ρ n).Equivalent M M' ↔ ∃ T ∈ upperTriangularInvertible n, M' = M * T :=
  Iff.rfl

/-- Lemma 263: the flag is a complete invariant for scalar causal mixing. -/
theorem vectorFlag_completeInvariant :
    (scalarMixing ρ n).IsCompleteInvariant
      (fun M : Matrix ρ (Fin n) ℝ => fun i : Fin n => vectorFlag M (i.val + 1)) := by
  refine ⟨?_, ?_⟩
  · intro M M' h
    rw [scalarMixing_equivalent_iff] at h
    obtain ⟨T, hT, hal⟩ := h
    funext i
    show vectorFlag M (i.val + 1) = vectorFlag M' (i.val + 1)
    rw [hal]
    exact (vectorFlag_mul_eq M hT _).symm
  · intro M M' h
    have hf := vectorFlag_eq_of_flag_succ M M' (fun i => congrFun h i)
    rw [scalarMixing_equivalent_iff]
    exact exists_upperTriangular_of_flags M M' hf

end Completeness

section Joint
variable {m d n : ℕ}

theorem jointAction_equivalent_iff_matrix (G : Set (Matrix (Fin d) (Fin d) ℝ))
    (M M' : Matrix (Fin m × Fin d) (Fin n) ℝ) :
    (jointAction m d n G).Equivalent M M' ↔
      ∃ C : Matrix (Fin d) (Fin d) ℝ, ∃ T : Matrix (Fin n) (Fin n) ℝ,
        (C ∈ G ∧ IsUnit C.det ∧ T ∈ upperTriangularInvertible n) ∧
          M' = channelKron (m := m) C * M * T :=
  ⟨fun ⟨t, h1, h2⟩ => ⟨t.1, t.2, h1, h2⟩, fun ⟨C, T, h1, h2⟩ => ⟨(C, T), h1, h2⟩⟩

theorem jointActionWithSupports_equivalent_iff_matrix (s : ℕ)
    (G : Set (Matrix (Fin d) (Fin d) ℝ)) (M M' : Matrix (Fin m × Fin d) (Fin n) ℝ)
    (E E' : Matrix (Fin d) (Fin s) ℝ) :
    (jointActionWithSupports m d n s G).Equivalent (M, E) (M', E') ↔
      ∃ C : Matrix (Fin d) (Fin d) ℝ, ∃ T : Matrix (Fin n) (Fin n) ℝ,
        (C ∈ G ∧ IsUnit C.det ∧ T ∈ upperTriangularInvertible n) ∧
          (M' = channelKron (m := m) C * M * T ∧ E' = C * E) :=
  ⟨fun ⟨t, h1, h2⟩ => ⟨t.1, t.2, h1, h2⟩, fun ⟨C, T, h1, h2⟩ => ⟨(C, T), h1, h2⟩⟩

/-- Theorem 266, item 1 (without the group): the tables are equivalent if and only if one invertible
channel map `C ∈ G` carries the flags of one table to the flags of the other. -/
theorem jointAction_equivalent_iff (G : Set (Matrix (Fin d) (Fin d) ℝ))
    (M M' : Matrix (Fin m × Fin d) (Fin n) ℝ) :
    (jointAction m d n G).Equivalent M M' ↔
      ∃ C ∈ G, IsUnit C.det ∧ ∀ i : Fin n,
        vectorFlag M' (i.val + 1) =
          (vectorFlag M (i.val + 1)).map (Matrix.mulVecLin (channelKron C)) := by
  rw [jointAction_equivalent_iff_matrix]
  constructor
  · rintro ⟨C, T, ⟨hCG, hCu, hT⟩, hal⟩
    refine ⟨C, hCG, hCu, fun i => ?_⟩
    rw [hal, vectorFlag_mul_eq _ hT, vectorFlag_kron_mul]
  · rintro ⟨C, hCG, hCu, hfl⟩
    have hf : ∀ i : Fin n, vectorFlag (channelKron C * M) (i.val + 1) =
        vectorFlag M' (i.val + 1) := fun i => by
      rw [vectorFlag_kron_mul, hfl i]
    obtain ⟨T, hT, hMT⟩ := exists_upperTriangular_of_flags (channelKron C * M) M'
      (vectorFlag_eq_of_flag_succ _ _ hf)
    exact ⟨C, T, ⟨hCG, hCu, hT⟩, hMT⟩

/-- Theorem 266, item 3: in the presence of supports the condition `C E = E'` is added. -/
theorem jointActionWithSupports_equivalent_iff (s : ℕ) (G : Set (Matrix (Fin d) (Fin d) ℝ))
    (M M' : Matrix (Fin m × Fin d) (Fin n) ℝ) (E E' : Matrix (Fin d) (Fin s) ℝ) :
    (jointActionWithSupports m d n s G).Equivalent (M, E) (M', E') ↔
      ∃ C ∈ G, IsUnit C.det ∧ C * E = E' ∧ ∀ i : Fin n,
        vectorFlag M' (i.val + 1) =
          (vectorFlag M (i.val + 1)).map (Matrix.mulVecLin (channelKron C)) := by
  rw [jointActionWithSupports_equivalent_iff_matrix]
  constructor
  · rintro ⟨C, T, ⟨hCG, hCu, hT⟩, hal, hE⟩
    refine ⟨C, hCG, hCu, hE.symm, fun i => ?_⟩
    rw [hal, vectorFlag_mul_eq _ hT, vectorFlag_kron_mul]
  · rintro ⟨C, hCG, hCu, hCE, hfl⟩
    have hf : ∀ i : Fin n, vectorFlag (channelKron C * M) (i.val + 1) =
        vectorFlag M' (i.val + 1) := fun i => by
      rw [vectorFlag_kron_mul, hfl i]
    obtain ⟨T, hT, hMT⟩ := exists_upperTriangular_of_flags (channelKron C * M) M'
      (vectorFlag_eq_of_flag_succ _ _ hf)
    exact ⟨C, T, ⟨hCG, hCu, hT⟩, hMT, hCE.symm⟩

end Joint

end

end LTIntRelease.LTInt.Ch3
