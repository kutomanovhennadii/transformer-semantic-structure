/- Lemmas of Section 3.7 (Chapter 3): matrices of order `n` with an `m × m` block in the upper left corner
(`m ≤ n`), used for the embedding of pairs of matrices into elementary residual diagrams in the third item of
Theorem 302. -/
import Mathlib

namespace LTIntRelease.LTInt.Ch3
open Matrix
noncomputable section

/-- The `a × b` matrix whose upper left `m × m` block is `X` and whose other entries are zero. -/
def embBlock (m a b : ℕ) (X : Matrix (Fin m) (Fin m) ℝ) : Matrix (Fin a) (Fin b) ℝ :=
  Matrix.of fun i j => if h : i.val < m ∧ j.val < m then X ⟨i, h.1⟩ ⟨j, h.2⟩ else 0

lemma sum_fin_lt {n m : ℕ} (h : m ≤ n) (g : Fin m → ℝ) :
    ∑ l : Fin n, (if hl : l.val < m then g ⟨l, hl⟩ else 0) = ∑ l : Fin m, g l := by
  have e1 := Fin.sum_univ_eq_sum_range (fun i : ℕ => if hl : i < m then g ⟨i, hl⟩ else 0) n
  have e2 := Fin.sum_univ_eq_sum_range (fun i : ℕ => if hl : i < m then g ⟨i, hl⟩ else 0) m
  rw [e1]
  have e3 : ∑ i ∈ Finset.range n, (if hl : i < m then g ⟨i, hl⟩ else 0) =
      ∑ i ∈ Finset.range m, (if hl : i < m then g ⟨i, hl⟩ else 0) := by
    symm
    apply Finset.sum_subset (Finset.range_mono h)
    intro i _ hi
    have : ¬ i < m := fun h' => hi (Finset.mem_range.2 h')
    simp [this]
  rw [e3, ← e2]
  apply Finset.sum_congr rfl
  intro l _
  simp

lemma embBlock_mul {m a b c : ℕ} (h : m ≤ b) (X Y : Matrix (Fin m) (Fin m) ℝ) :
    embBlock m a b X * embBlock m b c Y = embBlock m a c (X * Y) := by
  ext i j
  simp only [Matrix.mul_apply, embBlock, Matrix.of_apply]
  by_cases hij : i.val < m ∧ j.val < m
  · rw [dif_pos hij]
    have key : ∀ l : Fin b,
        ((if h : i.val < m ∧ l.val < m then X ⟨i, h.1⟩ ⟨l, h.2⟩ else 0) *
          (if h : l.val < m ∧ j.val < m then Y ⟨l, h.1⟩ ⟨j, h.2⟩ else 0)) =
        if hl : l.val < m then X ⟨i, hij.1⟩ ⟨l, hl⟩ * Y ⟨l, hl⟩ ⟨j, hij.2⟩ else 0 := by
      intro l
      by_cases hl : l.val < m <;> simp [hl, hij.1, hij.2]
    rw [Finset.sum_congr rfl (fun l _ => key l)]
    exact sum_fin_lt h (fun l => X ⟨i, hij.1⟩ l * Y l ⟨j, hij.2⟩)
  · rw [dif_neg hij]
    apply Finset.sum_eq_zero
    intro l _
    by_cases h1 : i.val < m
    · by_cases h2 : l.val < m
      · have h3 : ¬ j.val < m := fun h3 => hij ⟨h1, h3⟩
        simp [h1, h2, h3]
      · simp [h2]
    · simp [h1]

lemma embBlock_one_mul_apply {m f d e : ℕ} (h : m ≤ d) (A : Matrix (Fin d) (Fin e) ℝ) (i : Fin f)
    (j : Fin e) :
    (embBlock m f d 1 * A) i j = if hi : i.val < m then A ⟨i, lt_of_lt_of_le hi h⟩ j else 0 := by
  simp only [Matrix.mul_apply, embBlock, Matrix.of_apply]
  by_cases hi : i.val < m
  · rw [dif_pos hi, Finset.sum_eq_single ⟨i, lt_of_lt_of_le hi h⟩]
    · simp [hi]
    · intro l _ hl
      by_cases hlm : l.val < m
      · have : (⟨i, hi⟩ : Fin m) ≠ ⟨l, hlm⟩ := by
          intro heq
          apply hl
          ext
          have := congrArg Fin.val heq
          simp at this
          simp [this]
        simp [hi, hlm, Matrix.one_apply, this]
      · simp [hlm]
    · simp
  · rw [dif_neg hi]
    apply Finset.sum_eq_zero
    intro l _
    simp [hi]

lemma mul_embBlock_one_apply {m f d e : ℕ} (h : m ≤ d) (C : Matrix (Fin e) (Fin d) ℝ) (i : Fin e)
    (j : Fin f) :
    (C * embBlock m d f 1) i j = if hj : j.val < m then C i ⟨j, lt_of_lt_of_le hj h⟩ else 0 := by
  simp only [Matrix.mul_apply, embBlock, Matrix.of_apply]
  by_cases hj : j.val < m
  · rw [dif_pos hj, Finset.sum_eq_single ⟨j, lt_of_lt_of_le hj h⟩]
    · simp [hj]
    · intro l _ hl
      by_cases hlm : l.val < m
      · have : (⟨l, hlm⟩ : Fin m) ≠ ⟨j, hj⟩ := by
          intro heq
          apply hl
          ext
          have := congrArg Fin.val heq
          simp at this
          simp [this]
        simp [hj, hlm, Matrix.one_apply, this]
      · simp [hlm]
    · simp
  · rw [dif_neg hj]
    apply Finset.sum_eq_zero
    intro l _
    simp [hj]

/-- The matrix `T ⊕ I` of order `n`: `T` in the upper left `m × m` block, the identity elsewhere. -/
def padBlock (m n : ℕ) (T : Matrix (Fin m) (Fin m) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  embBlock m n n T + (1 - embBlock m n n 1)

lemma embBlock_one_sq {m n : ℕ} (h : m ≤ n) :
    embBlock m n n 1 * embBlock m n n 1 = embBlock m n n (1 : Matrix (Fin m) (Fin m) ℝ) := by
  rw [embBlock_mul h]; simp

lemma padBlock_mul {m n : ℕ} (h : m ≤ n) (T S : Matrix (Fin m) (Fin m) ℝ) :
    padBlock m n T * padBlock m n S = padBlock m n (T * S) := by
  have hP := embBlock_one_sq h
  have e1 : embBlock m n n T * embBlock m n n 1 = embBlock m n n T := by
    rw [embBlock_mul h]; simp
  have e2 : embBlock m n n 1 * embBlock m n n S = embBlock m n n S := by
    rw [embBlock_mul h]; simp
  have e3 : embBlock m n n T * embBlock m n n S = embBlock m n n (T * S) := embBlock_mul h T S
  unfold padBlock
  simp only [mul_add, add_mul, mul_sub, sub_mul, mul_one, one_mul, e1, e2, e3, hP]
  abel

lemma padBlock_one {m n : ℕ} : padBlock m n (1 : Matrix (Fin m) (Fin m) ℝ) = 1 := by
  unfold padBlock
  abel

/-- The invertible matrix `T ⊕ I` of order `n` for an invertible `T` of order `m ≤ n`. -/
def padBlockGL {m n : ℕ} (h : m ≤ n) (T : Matrix.GeneralLinearGroup (Fin m) ℝ) :
    Matrix.GeneralLinearGroup (Fin n) ℝ where
  val := padBlock m n T.1
  inv := padBlock m n T⁻¹.1
  val_inv := by rw [padBlock_mul h, Units.mul_inv T, padBlock_one]
  inv_val := by rw [padBlock_mul h, Units.inv_mul T, padBlock_one]

/-- The reader relation: `R A = C R` for `R = (I_m ⊕ 0)`, `A = T ⊕ I`, `C = T ⊕ I`. -/
lemma reader_relation {m f d : ℕ} (hf : m ≤ f) (hd : m ≤ d) (T : Matrix (Fin m) (Fin m) ℝ) :
    embBlock m f d 1 * padBlock m d T = padBlock m f T * embBlock m f d 1 := by
  have e1 : embBlock m f d 1 * embBlock m d d T = embBlock m f d T := by
    rw [embBlock_mul hd]; simp
  have e2 : embBlock m f d 1 * embBlock m d d 1 = embBlock m f d 1 := by
    rw [embBlock_mul hd]; simp
  have e3 : embBlock m f f T * embBlock m f d 1 = embBlock m f d T := by
    rw [embBlock_mul hf]; simp
  have e4 : embBlock m f f 1 * embBlock m f d 1 = embBlock m f d 1 := by
    rw [embBlock_mul hf]; simp
  unfold padBlock
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.one_mul,
    Matrix.mul_one, e1, e2, e3, e4]

/-- The writer relation: `W' C = A W` for `W = X ⊕ 0`, `W' = X' ⊕ 0` and `X' T = T X`. -/
lemma writer_relation {m f d : ℕ} (hf : m ≤ f) (hd : m ≤ d) (T X X' : Matrix (Fin m) (Fin m) ℝ)
    (hX : X' * T = T * X) :
    embBlock m d f X' * padBlock m f T = padBlock m d T * embBlock m d f X := by
  have e1 : embBlock m d f X' * embBlock m f f T = embBlock m d f (X' * T) := embBlock_mul hf _ _
  have e2 : embBlock m d f X' * embBlock m f f 1 = embBlock m d f X' := by
    rw [embBlock_mul hf]; simp
  have e3 : embBlock m d d T * embBlock m d f X = embBlock m d f (T * X) := embBlock_mul hd _ _
  have e4 : embBlock m d d 1 * embBlock m d f X = embBlock m d f X := by
    rw [embBlock_mul hd]; simp
  unfold padBlock
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.one_mul,
    Matrix.mul_one, e1, e2, e3, e4, hX]
  abel

/-- The transfer of the reader `I_m ⊕ 0` by the maps `T ⊕ I`. -/
lemma reader_conj {m f d : ℕ} (hf : m ≤ f) (hd : m ≤ d) (T : Matrix.GeneralLinearGroup (Fin m) ℝ) :
    embBlock m f d (1 : Matrix (Fin m) (Fin m) ℝ) =
      (padBlockGL hf T).1 * embBlock m f d 1 * (padBlockGL hd T)⁻¹.1 := by
  have rel : embBlock m f d (1 : Matrix (Fin m) (Fin m) ℝ) * (padBlockGL hd T).1 =
      (padBlockGL hf T).1 * embBlock m f d 1 := reader_relation hf hd T.1
  calc embBlock m f d (1 : Matrix (Fin m) (Fin m) ℝ)
      = embBlock m f d 1 * (padBlockGL hd T).1 * (padBlockGL hd T)⁻¹.1 := by
        rw [Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
    _ = _ := by rw [rel]

/-- The transfer of the writer `X ⊕ 0` by the maps `T ⊕ I`. -/
lemma writer_conj {m f d : ℕ} (hf : m ≤ f) (hd : m ≤ d) (T : Matrix.GeneralLinearGroup (Fin m) ℝ)
    (X X' : Matrix (Fin m) (Fin m) ℝ) (hX : X' * T.1 = T.1 * X) :
    embBlock m d f X' = (padBlockGL hd T).1 * embBlock m d f X * (padBlockGL hf T)⁻¹.1 := by
  have rel : embBlock m d f X' * (padBlockGL hf T).1 = (padBlockGL hd T).1 * embBlock m d f X :=
    writer_relation hf hd T.1 X X' hX
  calc embBlock m d f X'
      = embBlock m d f X' * (padBlockGL hf T).1 * (padBlockGL hf T)⁻¹.1 := by
        rw [Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
    _ = _ := by rw [rel]

end

end LTIntRelease.LTInt.Ch3
