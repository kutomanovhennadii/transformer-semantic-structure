/- Helper lemmas of Section 3.4 (Chapter 3), Theorem 266, items 2 and 4: words in a family of
matrices, the stabilization of the spans of words, and the passage from the traces of the short words
to the traces of all words. -/
import Mathlib
import LTIntRelease.Chapter03.Section04.Definitions

namespace LTIntRelease.LTInt.Ch3
set_option linter.unusedSectionVars false
open Matrix
noncomputable section
universe u v w

section Stabilization
variable {N : Type} [Fintype N] [DecidableEq N] {κ' : Type u}

theorem wordProduct_nil (F : κ' → Matrix N N ℝ) : wordProduct F [] = 1 := by
  simp [wordProduct]

theorem wordProduct_cons (F : κ' → Matrix N N ℝ) (a : κ') (w : List κ') :
    wordProduct F (a :: w) = F a * wordProduct F w := by
  simp [wordProduct]

theorem wordSpan_mono (F : κ' → Matrix N N ℝ) {k l : ℕ} (h : k ≤ l) :
    wordSpan F k ≤ wordSpan F l :=
  Submodule.span_mono fun _ ⟨w, hw, e⟩ => ⟨w, hw.trans h, e⟩

theorem mem_wordSpan (F : κ' → Matrix N N ℝ) (w : List κ') (k : ℕ) (h : w.length ≤ k) :
    wordProduct F w ∈ wordSpan F k :=
  Submodule.subset_span ⟨w, h, rfl⟩

theorem wordSpan_succ (F : κ' → Matrix N N ℝ) (k : ℕ) :
    wordSpan F (k + 1) =
      Submodule.span ℝ {(1 : Matrix N N ℝ)} ⊔ ⨆ a, (wordSpan F k).map (LinearMap.mulLeft ℝ (F a)) := by
  apply le_antisymm
  · apply Submodule.span_le.2
    rintro _ ⟨w, hw, rfl⟩
    cases w with
    | nil =>
      rw [wordProduct_nil]
      exact Submodule.mem_sup_left (Submodule.subset_span rfl)
    | cons a w =>
      rw [wordProduct_cons]
      refine Submodule.mem_sup_right (Submodule.mem_iSup_of_mem a ?_)
      exact ⟨wordProduct F w, mem_wordSpan F w k (by simpa using hw), rfl⟩
  · refine sup_le ?_ (iSup_le fun a => ?_)
    · rw [Submodule.span_le]
      rintro _ rfl
      have := mem_wordSpan F [] (k + 1) (by simp)
      rwa [wordProduct_nil] at this
    · rw [Submodule.map_le_iff_le_comap]
      apply Submodule.span_le.2
      rintro _ ⟨w, hw, rfl⟩
      show F a * wordProduct F w ∈ wordSpan F (k + 1)
      rw [← wordProduct_cons]
      exact mem_wordSpan F _ _ (by simpa using hw)

theorem wordSpan_stable (F : κ' → Matrix N N ℝ) {k : ℕ}
    (h : wordSpan F k = wordSpan F (k + 1)) : ∀ j, wordSpan F (k + j) = wordSpan F k := by
  intro j
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [← Nat.add_assoc, wordSpan_succ, ih, ← wordSpan_succ, ← h]

/-- If all the words lie in a subspace of dimension at most `D`, then the words of length at most
`D - 1` span all the words. -/
theorem wordProduct_mem_wordSpan [Nonempty N] (F : κ' → Matrix N N ℝ) (V : Submodule ℝ (Matrix N N ℝ))
    (hV : ∀ w, wordProduct F w ∈ V) (D : ℕ) (hD : Module.finrank ℝ V ≤ D) (w : List κ') :
    wordProduct F w ∈ wordSpan F (D - 1) := by
  have hle : ∀ k, wordSpan F k ≤ V := fun k => Submodule.span_le.2 (by
    rintro _ ⟨w, _, rfl⟩; exact hV w)
  have h0 : Module.finrank ℝ (wordSpan F 0) = 1 := by
    have : wordSpan F 0 = Submodule.span ℝ {(1 : Matrix N N ℝ)} := by
      apply le_antisymm
      · apply Submodule.span_le.2
        rintro _ ⟨w, hw, rfl⟩
        have : w = [] := List.length_eq_zero_iff.1 (Nat.le_zero.1 hw)
        subst this
        rw [wordProduct_nil]
        exact Submodule.subset_span rfl
      · apply Submodule.span_le.2
        rintro _ rfl
        have := mem_wordSpan F [] 0 (by simp)
        rwa [wordProduct_nil] at this
    rw [this]
    exact finrank_span_singleton one_ne_zero
  have key : ∀ k, (∃ j < k, wordSpan F j = wordSpan F (j + 1)) ∨
      k + 1 ≤ Module.finrank ℝ (wordSpan F k) := by
    intro k
    induction k with
    | zero => exact Or.inr (by omega)
    | succ k ih =>
      rcases ih with ⟨j, hj, hjj⟩ | hk
      · exact Or.inl ⟨j, by omega, hjj⟩
      · by_cases hst : wordSpan F k = wordSpan F (k + 1)
        · exact Or.inl ⟨k, by omega, hst⟩
        · right
          have hlt : wordSpan F k < wordSpan F (k + 1) :=
            lt_of_le_of_ne (wordSpan_mono F (Nat.le_succ k)) hst
          have := Submodule.finrank_lt_finrank_of_lt hlt
          omega
  have hDpos : 1 ≤ D := by
    have h1 : Module.finrank ℝ (wordSpan F 0) ≤ Module.finrank ℝ V := Submodule.finrank_mono (hle 0)
    omega
  rcases key D with ⟨j, hj, hjj⟩ | hD'
  · have hst := wordSpan_stable F hjj
    by_cases hlen : w.length ≤ D - 1
    · exact mem_wordSpan F w _ hlen
    · have h1 : wordSpan F w.length = wordSpan F j := by
        have := hst (w.length - j)
        rwa [Nat.add_sub_cancel' (by omega)] at this
      have h2 : wordSpan F (D - 1) = wordSpan F j := by
        have := hst (D - 1 - j)
        rwa [Nat.add_sub_cancel' (by omega)] at this
      have := mem_wordSpan F w w.length le_rfl
      rwa [h1, ← h2] at this
  · have := Submodule.finrank_mono (hle D)
    omega

end Stabilization

section Blocks
variable {d : ℕ} {κ' : Type u}

/-- The block diagonal matrix of two matrices of order `d`. -/
def blockDiag (X Y : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ :=
  Matrix.fromBlocks X 0 0 Y

theorem blockDiag_mul (X Y X' Y' : Matrix (Fin d) (Fin d) ℝ) :
    blockDiag X Y * blockDiag X' Y' = blockDiag (X * X') (Y * Y') := by
  simp [blockDiag, Matrix.fromBlocks_multiply]

theorem wordProduct_blockDiag (A B : κ' → Matrix (Fin d) (Fin d) ℝ) (w : List κ') :
    wordProduct (fun a => blockDiag (A a) (B a)) w = blockDiag (wordProduct A w) (wordProduct B w) := by
  induction w with
  | nil =>
    simp [wordProduct_nil, blockDiag, Matrix.fromBlocks_one]
  | cons a w ih =>
    rw [wordProduct_cons, ih, blockDiag_mul, ← wordProduct_cons, ← wordProduct_cons]

/-- The difference of the traces of the two diagonal blocks, a linear functional. -/
def blockTraceDiff (d : ℕ) : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ →ₗ[ℝ] ℝ where
  toFun Y := ∑ i, Y (Sum.inl i) (Sum.inl i) - ∑ i, Y (Sum.inr i) (Sum.inr i)
  map_add' Y Z := by
    simp only [Matrix.add_apply, Finset.sum_add_distrib]; ring
  map_smul' c Y := by
    simp only [Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum, RingHom.id_apply]; ring

theorem blockTraceDiff_blockDiag (X Y : Matrix (Fin d) (Fin d) ℝ) :
    blockTraceDiff d (blockDiag X Y) = X.trace - Y.trace := by
  simp [blockTraceDiff, blockDiag, Matrix.trace]

/-- The block diagonal matrices form the range of a linear map from the pairs. -/
def blockDiagLin (d : ℕ) :
    (Matrix (Fin d) (Fin d) ℝ × Matrix (Fin d) (Fin d) ℝ) →ₗ[ℝ]
      Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ where
  toFun p := blockDiag p.1 p.2
  map_add' p q := by simp [blockDiag, Matrix.fromBlocks_add]
  map_smul' c p := by simp [blockDiag, Matrix.fromBlocks_smul]

theorem finrank_blockDiag_range (d : ℕ) :
    Module.finrank ℝ (LinearMap.range (blockDiagLin d)) ≤ 2 * d ^ 2 := by
  have h := LinearMap.finrank_range_le (blockDiagLin d)
  have h2 : Module.finrank ℝ (Matrix (Fin d) (Fin d) ℝ × Matrix (Fin d) (Fin d) ℝ) = 2 * d ^ 2 := by
    rw [Module.finrank_prod, Module.finrank_matrix]
    simp [sq]; ring
  omega

end Blocks

section TraceAgreement
variable {d : ℕ} {κ : Type}

/-- The traces of the words of length at most `K` agree, and the words of length at most `K` span all
the words in the block diagonal family: the traces of all the words agree. -/
theorem traces_agree_all_of_span (A B : κ → Matrix (Fin d) (Fin d) ℝ) (K : ℕ)
    (hK : WordTracesAgree A B K)
    (hall : ∀ w : List (κ × Bool),
      wordProduct (fun l => blockDiag (letterMatrix A l) (letterMatrix B l)) w ∈
        wordSpan (fun l => blockDiag (letterMatrix A l) (letterMatrix B l)) K)
    (w : List (κ × Bool)) :
    (wordProduct (letterMatrix A) w).trace = (wordProduct (letterMatrix B) w).trace := by
  have hle : wordSpan (fun l => blockDiag (letterMatrix A l) (letterMatrix B l)) K ≤
      LinearMap.ker (blockTraceDiff d) := by
    apply Submodule.span_le.2
    rintro _ ⟨w', hw', rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, wordProduct_blockDiag, blockTraceDiff_blockDiag,
      hK w' hw', sub_self]
  have := hle (hall w)
  rw [LinearMap.mem_ker, wordProduct_blockDiag, blockTraceDiff_blockDiag] at this
  exact sub_eq_zero.1 this

theorem wordLengthBound_cases (d : ℕ) :
    wordLengthBound d = 2 * d ^ 2 - 1 ∨
    wordLengthBound d = ⌊2 * (2 * d : ℝ) * Real.logb 2 (2 * d) + 4 * (2 * d)⌋₊ ∨
    wordLengthBound d = ⌊2 * (2 * d : ℝ) * Real.logb 2 (2 * d) + 2 * (2 * d) - 4⌋₊ ∨
    wordLengthBound d = ⌊2 * (2 * d : ℝ) * Real.logb 2 (2 * d)
          - 2 * (2 * d) * Real.logb 2 (Real.logb 2 (2 * d)) + 5 * (2 * d)⌋₊ := by
  have key : ∀ a b c e : ℕ, min a (min b (min c e)) = a ∨ min a (min b (min c e)) = b ∨
      min a (min b (min c e)) = c ∨ min a (min b (min c e)) = e := by
    intro a b c e
    omega
  unfold wordLengthBound
  exact key _ _ _ _

/-- The passage from the traces of the words of length at most `L(d)` to the traces of all words, for
the families of matrices of order `d`. The published estimates of the length of words are the
hypotheses; the quadratic estimate is proved. -/
theorem traces_agree_all (hShitov : ShitovWordLength) (hSprung₁ : SprungWordLengthFirst)
    (hSprung₂ : SprungWordLengthSecond) (A B : κ → Matrix (Fin d) (Fin d) ℝ) [Fintype κ]
    (h : WordTracesAgree A B (wordLengthBound d)) (w : List (κ × Bool)) :
    (wordProduct (letterMatrix A) w).trace = (wordProduct (letterMatrix B) w).trace := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp [Matrix.trace]
  haveI : Nonempty (Fin d ⊕ Fin d) := ⟨Sum.inl ⟨0, hd⟩⟩
  set 𝔽 : κ × Bool → Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ :=
    fun l => blockDiag (letterMatrix A l) (letterMatrix B l) with h𝔽
  have hcard : ((Fintype.card (Fin d ⊕ Fin d) : ℕ) : ℝ) = 2 * d := by
    simp [Fintype.card_sum]; ring
  have hadj : ∀ w' : List (κ × Bool), wordProduct 𝔽 w' ∈
      Subalgebra.toSubmodule (Algebra.adjoin ℝ (Set.range 𝔽)) := by
    intro w'
    show (w'.map 𝔽).prod ∈ Algebra.adjoin ℝ (Set.range 𝔽)
    refine Subalgebra.list_prod_mem _ fun x hx => ?_
    obtain ⟨l, -, rfl⟩ := List.mem_map.1 hx
    exact Algebra.subset_adjoin ⟨l, rfl⟩
  apply traces_agree_all_of_span A B _ h _ w
  rcases wordLengthBound_cases d with hb | hb | hb | hb
  · rw [hb]
    intro w'
    refine wordProduct_mem_wordSpan 𝔽 (LinearMap.range (blockDiagLin d)) (fun w'' => ?_) (2 * d ^ 2)
      (finrank_blockDiag_range d) w'
    exact ⟨(wordProduct (letterMatrix A) w'', wordProduct (letterMatrix B) w''),
      (wordProduct_blockDiag _ _ w'').symm⟩
  · rw [hb]
    have := hShitov (Fin d ⊕ Fin d) (κ × Bool) 𝔽
    rw [hcard] at this
    intro w'
    rw [this]
    exact hadj w'
  · rw [hb]
    have := hSprung₁ (Fin d ⊕ Fin d) (κ × Bool) 𝔽
    rw [hcard] at this
    intro w'
    rw [this]
    exact hadj w'
  · rw [hb]
    have := hSprung₂ (Fin d ⊕ Fin d) (κ × Bool) 𝔽
    rw [hcard] at this
    intro w'
    rw [this]
    exact hadj w'

end TraceAgreement

end

end LTIntRelease.LTInt.Ch3
