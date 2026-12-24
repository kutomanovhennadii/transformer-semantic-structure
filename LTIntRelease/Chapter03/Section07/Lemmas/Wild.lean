/- Lemmas of Section 3.7 (Chapter 3): the embedding of pairs of matrices into the elementary residual
diagrams of a scheme and the classification of the images (the third item of Theorem 302). -/
import Mathlib
import LTIntRelease.Chapter03.Section07.Lemmas.Rigidity
import LTIntRelease.Chapter03.Section07.Lemmas.Blocks

namespace LTIntRelease.LTInt.Ch3
open Matrix
noncomputable section

/-- The diagram `𝒢(X, Y)` of the proof of Theorem 302: the readers of the transport vertices `k₁, k₂` have
kernel of codimension `m`, the writers are `X ⊕ 0` and `Y ⊕ 0`, all other vertices and all marked data are
zero, and all scalar tables are equal to `t₀`. -/
def wildDiagram (S : ResidualScheme) (m : ℕ) (k₁ k₂ : S.Transport) (t₀ : S.Tab)
    (p : Matrix (Fin m) (Fin m) ℝ × Matrix (Fin m) (Fin m) ℝ) : ResidualDiagram S where
  reader k := if k = k₁ ∨ k = k₂ then embBlock m (S.dimT k) S.width 1 else 0
  writer k :=
    if k = k₁ then embBlock m S.width (S.dimT k) p.1
    else if k = k₂ then embBlock m S.width (S.dimT k) p.2 else 0
  readP _ := 0
  readQ _ := 0
  marks _ := 0
  tabT _ := t₀
  tabP _ := t₀

lemma reindex_fix_reader {S : ResidualScheme}
    (R : (c : S.Transport) → Matrix (Fin (S.dimT c)) (Fin S.width) ℝ)
    (a b : S.Transport) (hab : a = b) (h : S.dimT a = S.dimT b) :
    Matrix.reindex (finCongr h) (Equiv.refl _) (R a) = R b := by
  subst hab
  ext i j
  simp [Matrix.reindex_apply]

lemma reindex_fix_writer {S : ResidualScheme}
    (R : (c : S.Transport) → Matrix (Fin S.width) (Fin (S.dimT c)) ℝ)
    (a b : S.Transport) (hab : a = b) (h : S.dimT a = S.dimT b) :
    Matrix.reindex (Equiv.refl _) (finCongr h) (R a) = R b := by
  subst hab
  ext i j
  simp [Matrix.reindex_apply]

lemma reindex_fix_pair {S : ResidualScheme}
    (R : (c : S.Pair) → Matrix (Fin (S.dimP c)) (Fin S.width) ℝ)
    (a b : S.Pair) (hab : a = b) (h : S.dimP a = S.dimP b) :
    Matrix.reindex (finCongr h) (Equiv.refl _) (R a) = R b := by
  subst hab
  ext i j
  simp [Matrix.reindex_apply]

/-! ### The matrix `A` of an alignment has the block form -/

lemma block_of_reader {m f d : ℕ} (hf : m ≤ f) (hd : m ≤ d) {A : Matrix (Fin d) (Fin d) ℝ}
    {C : Matrix (Fin f) (Fin f) ℝ} (h : embBlock m f d 1 * A = C * embBlock m f d 1) :
    (∀ (i j : Fin d), i.val < m → m ≤ j.val → A i j = 0) ∧
    (∀ i j : Fin m, A (Fin.castLE hd i) (Fin.castLE hd j) = C (Fin.castLE hf i) (Fin.castLE hf j)) := by
  have key : ∀ (i : Fin f) (j : Fin d),
      (if hi : i.val < m then A ⟨i, lt_of_lt_of_le hi hd⟩ j else 0) =
        (if hj : j.val < m then C i ⟨j, lt_of_lt_of_le hj hf⟩ else 0) := by
    intro i j
    have := congrFun (congrFun h i) j
    rw [embBlock_one_mul_apply hd, mul_embBlock_one_apply hf] at this
    exact this
  refine ⟨?_, ?_⟩
  · intro i j hi hj
    have := key ⟨i, lt_of_lt_of_le hi hf⟩ j
    have hj' : ¬ j.val < m := not_lt.2 hj
    simpa [hi, hj'] using this
  · intro i j
    have := key (Fin.castLE hf i) (Fin.castLE hd j)
    simpa [Fin.castLE] using this

lemma block_unit {m f d : ℕ} (hf : m ≤ f) (hd : m ≤ d) {A : Matrix.GeneralLinearGroup (Fin d) ℝ}
    {C : Matrix.GeneralLinearGroup (Fin f) ℝ}
    (h : embBlock m f d 1 * A.1 = C.1 * embBlock m f d 1) :
    ∃ T : Matrix.GeneralLinearGroup (Fin m) ℝ,
      (∀ i j : Fin m, T.1 i j = A.1 (Fin.castLE hd i) (Fin.castLE hd j)) ∧
      (∀ i j : Fin m, T.1 i j = C.1 (Fin.castLE hf i) (Fin.castLE hf j)) := by
  have h' : embBlock m f d 1 * A⁻¹.1 = C⁻¹.1 * embBlock m f d 1 := by
    calc embBlock m f d 1 * A⁻¹.1 = C⁻¹.1 * (C.1 * embBlock m f d 1) * A⁻¹.1 := by
          rw [← Matrix.mul_assoc C⁻¹.1, Units.inv_mul, Matrix.one_mul]
      _ = C⁻¹.1 * embBlock m f d 1 := by
          rw [← h, Matrix.mul_assoc, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
  obtain ⟨hA0, hAC⟩ := block_of_reader hf hd h
  obtain ⟨hB0, hBD⟩ := block_of_reader hf hd h'
  -- the product of the blocks
  have prod : ∀ (M N : Matrix (Fin d) (Fin d) ℝ),
      (∀ (i j : Fin d), i.val < m → m ≤ j.val → M i j = 0) →
      ∀ i j : Fin m, (M * N) (Fin.castLE hd i) (Fin.castLE hd j) =
        ∑ l : Fin m, M (Fin.castLE hd i) (Fin.castLE hd l) * N (Fin.castLE hd l) (Fin.castLE hd j) := by
    intro M N hM i j
    rw [Matrix.mul_apply]
    have : ∀ l : Fin d, M (Fin.castLE hd i) l * N l (Fin.castLE hd j) =
        if hl : l.val < m then
          M (Fin.castLE hd i) (Fin.castLE hd ⟨l, hl⟩) * N (Fin.castLE hd ⟨l, hl⟩) (Fin.castLE hd j)
        else 0 := by
      intro l
      by_cases hl : l.val < m
      · simp [hl, Fin.castLE]
      · have := hM (Fin.castLE hd i) l i.2 (not_lt.1 hl)
        simp [hl, this]
    rw [Finset.sum_congr rfl (fun l _ => this l)]
    exact sum_fin_lt hd (fun l => M (Fin.castLE hd i) (Fin.castLE hd l) *
      N (Fin.castLE hd l) (Fin.castLE hd j))
  have e1 : (A.1 * A⁻¹.1) = 1 := Units.mul_inv A
  have e2 : (A⁻¹.1 * A.1) = 1 := Units.inv_mul A
  have hAB : ∀ i j : Fin m, ∑ l : Fin m,
      A.1 (Fin.castLE hd i) (Fin.castLE hd l) * A⁻¹.1 (Fin.castLE hd l) (Fin.castLE hd j) =
        (1 : Matrix (Fin m) (Fin m) ℝ) i j := by
    intro i j
    rw [← prod A.1 A⁻¹.1 hA0 i j, e1]
    simp [Matrix.one_apply, Fin.castLE, Fin.ext_iff]
  have hBA : ∀ i j : Fin m, ∑ l : Fin m,
      A⁻¹.1 (Fin.castLE hd i) (Fin.castLE hd l) * A.1 (Fin.castLE hd l) (Fin.castLE hd j) =
        (1 : Matrix (Fin m) (Fin m) ℝ) i j := by
    intro i j
    rw [← prod A⁻¹.1 A.1 hB0 i j, e2]
    simp [Matrix.one_apply, Fin.castLE, Fin.ext_iff]
  refine ⟨⟨Matrix.of fun i j => A.1 (Fin.castLE hd i) (Fin.castLE hd j),
    Matrix.of fun i j => A⁻¹.1 (Fin.castLE hd i) (Fin.castLE hd j), ?_, ?_⟩, ?_, ?_⟩
  · ext i j
    simpa [Matrix.mul_apply] using hAB i j
  · ext i j
    simpa [Matrix.mul_apply] using hBA i j
  · intro i j; rfl
  · intro i j
    exact hAC i j

/-- The writer relation gives the similarity of the blocks. -/
lemma block_writer {m f d : ℕ} (hf : m ≤ f) (hd : m ≤ d) {A : Matrix (Fin d) (Fin d) ℝ}
    {C : Matrix (Fin f) (Fin f) ℝ} (T : Matrix (Fin m) (Fin m) ℝ)
    (hTA : ∀ i j : Fin m, T i j = A (Fin.castLE hd i) (Fin.castLE hd j))
    (hTC : ∀ i j : Fin m, T i j = C (Fin.castLE hf i) (Fin.castLE hf j))
    (X X' : Matrix (Fin m) (Fin m) ℝ)
    (h : embBlock m d f X' * C = A * embBlock m d f X) : X' * T = T * X := by
  ext i j
  have := congrFun (congrFun h (Fin.castLE hd i)) (Fin.castLE hf j)
  simp only [Matrix.mul_apply] at this ⊢
  have e1 : ∀ l : Fin f, embBlock m d f X' (Fin.castLE hd i) l * C l (Fin.castLE hf j) =
      if hl : l.val < m then X' i ⟨l, hl⟩ * C l (Fin.castLE hf j) else 0 := by
    intro l
    by_cases hl : l.val < m
    · simp [embBlock, hl, i.2]
    · simp [embBlock, hl]
  have e2 : ∀ l : Fin d, A (Fin.castLE hd i) l * embBlock m d f X l (Fin.castLE hf j) =
      if hl : l.val < m then A (Fin.castLE hd i) l * X ⟨l, hl⟩ j else 0 := by
    intro l
    by_cases hl : l.val < m
    · simp [embBlock, hl, j.2]
    · simp [embBlock, hl]
  rw [Finset.sum_congr rfl (fun l _ => e1 l), Finset.sum_congr rfl (fun l _ => e2 l)] at this
  have s1 := sum_fin_lt hf (fun l => X' i l * C (Fin.castLE hf l) (Fin.castLE hf j))
  have s2 := sum_fin_lt hd (fun l => A (Fin.castLE hd i) (Fin.castLE hd l) * X l j)
  simp only [Fin.castLE] at s1 s2 this ⊢
  rw [s1, s2] at this
  exact (Finset.sum_congr rfl fun l _ => congrArg (X' i l * ·) (hTC l j)).trans
    (this.trans (Finset.sum_congr rfl fun l _ => congrArg (· * X l j) (hTA i l).symm))

lemma ne_zero_of_conj {a b : ℕ} (C : Matrix.GeneralLinearGroup (Fin a) ℝ)
    (B : Matrix.GeneralLinearGroup (Fin b) ℝ) {R : Matrix (Fin a) (Fin b) ℝ} (hR : R ≠ 0) :
    C.1 * R * B⁻¹.1 ≠ 0 := by
  intro h
  apply hR
  have e : R = C⁻¹.1 * (C.1 * R * B⁻¹.1) * B.1 := by
    rw [Matrix.mul_assoc C.1 R, ← Matrix.mul_assoc C⁻¹.1, Units.inv_mul, Matrix.one_mul,
      Matrix.mul_assoc, Units.inv_mul, Matrix.mul_one]
  exact e.trans (by rw [h, Matrix.mul_zero, Matrix.zero_mul])

lemma embBlock_one_ne_zero {m f d : ℕ} (hm : 0 < m) (hf : m ≤ f) (hd : m ≤ d) :
    embBlock m f d (1 : Matrix (Fin m) (Fin m) ℝ) ≠ 0 := by
  intro h
  have := congrFun (congrFun h ⟨0, lt_of_lt_of_le hm hf⟩) ⟨0, lt_of_lt_of_le hm hd⟩
  simp [embBlock, hm] at this

section Forward
variable {S : ResidualScheme}

lemma wild_forward (hN1 : NormContractN1 S.nu) (hN2 : NormContractN2 S.nu)
    (hnorm : Nonempty S.Norm) {m : ℕ} (hmd : m ≤ S.width) {k₁ k₂ : S.Transport}
    (hk : S.blockT k₁ ≠ S.blockT k₂) (h1 : m ≤ S.dimT k₁) (h2 : m ≤ S.dimT k₂) (t₀ : S.Tab)
    {p p' : Matrix (Fin m) (Fin m) ℝ × Matrix (Fin m) (Fin m) ℝ}
    (h : (wildDiagram S m k₁ k₂ t₀ p).Aligned (wildDiagram S m k₁ k₂ t₀ p')) :
    SimSimilar m p p' := by
  obtain ⟨ρ, hρ⟩ := h
  obtain ⟨A, -, hbnd, -, -, hwr, hno⟩ := rigidity_aux hN1 hN2 hnorm _ _ ρ hρ
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact ⟨1, Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩ := hρ
  have hk21 : k₂ ≠ k₁ := fun h => hk (congrArg S.blockT h.symm)
  -- the permutation fixes `k₁` and `k₂`
  have dimk : ∀ k, (k = k₁ ∨ k = k₂) → m ≤ S.dimT k := by
    rintro k (rfl | rfl)
    exacts [h1, h2]
  have fixk : ∀ k, (k = k₁ ∨ k = k₂) → ρ.sigma.1.1 k = k := by
    intro k hk'
    have hr := a4 k
    have hne := ne_zero_of_conj (ρ.gaugeT k) (ρ.normOut (S.normT k))
      (embBlock_one_ne_zero hm (dimk k hk') hmd)
    have hred : (wildDiagram S m k₁ k₂ t₀ p).reader k = embBlock m (S.dimT k) S.width 1 := by
      simp [wildDiagram, hk']
    rw [hred] at hr
    rw [← hr] at hne
    have hmem : ρ.sigma.1.1 k = k₁ ∨ ρ.sigma.1.1 k = k₂ := by
      by_contra hnot
      apply hne
      have : (wildDiagram S m k₁ k₂ t₀ p').reader (ρ.sigma.1.1 k) = 0 := by
        simp [wildDiagram, hnot]
      simp [ResidualDiagram.permute, this]
    have hb := S.symm_blockT ρ.sigma.1 ρ.sigma.2 k
    rcases hk' with rfl | rfl
    · rcases hmem with h | h
      · exact h
      · exfalso; rw [h] at hb; exact hk hb.symm
    · rcases hmem with h | h
      · exfalso; rw [h] at hb; exact hk hb
      · exact h
  -- the reader relation `R A = C R` at `k₁` and `k₂`
  have rel : ∀ k, (k = k₁ ∨ k = k₂) →
      embBlock m (S.dimT k) S.width 1 * A.1 = (ρ.gaugeT k).1 * embBlock m (S.dimT k) S.width 1 := by
    intro k hk'
    have hr := a4 k
    have hred : (wildDiagram S m k₁ k₂ t₀ p).reader k = embBlock m (S.dimT k) S.width 1 := by
      simp [wildDiagram, hk']
    have hperm : ((wildDiagram S m k₁ k₂ t₀ p').permute ρ.sigma).reader k =
        embBlock m (S.dimT k) S.width 1 := by
      have := reindex_fix_reader (S := S) (wildDiagram S m k₁ k₂ t₀ p').reader _ _ (fixk k hk')
        (S.symm_dimT ρ.sigma.1 ρ.sigma.2 k)
      simp only [ResidualDiagram.permute]
      rw [this]
      simp [wildDiagram, hk']
    rw [hperm, hred, hno] at hr
    have := congrArg (fun M => M * A.1) hr
    refine Eq.trans this ?_
    simp only [Matrix.mul_assoc, Units.inv_mul, Matrix.mul_one]
  -- the writer relation `W' C = A W` at `k₁` and `k₂`
  have wrel : ∀ k, (k = k₁ ∨ k = k₂) → ∀ X X' : Matrix (Fin m) (Fin m) ℝ,
      (wildDiagram S m k₁ k₂ t₀ p).writer k = embBlock m S.width (S.dimT k) X →
      (wildDiagram S m k₁ k₂ t₀ p').writer k = embBlock m S.width (S.dimT k) X' →
      embBlock m S.width (S.dimT k) X' * (ρ.gaugeT k).1 = A.1 * embBlock m S.width (S.dimT k) X := by
    intro k hk' X X' hX hX'
    have hw := a5 k
    have hperm : ((wildDiagram S m k₁ k₂ t₀ p').permute ρ.sigma).writer k =
        (wildDiagram S m k₁ k₂ t₀ p').writer k := by
      have := reindex_fix_writer (S := S) (wildDiagram S m k₁ k₂ t₀ p').writer _ _ (fixk k hk')
        (S.symm_dimT ρ.sigma.1 ρ.sigma.2 k)
      simpa only [ResidualDiagram.permute] using this
    rw [hperm, hX', hX, hwr] at hw
    have := congrArg (fun M => M * (ρ.gaugeT k).1) hw
    refine Eq.trans this ?_
    simp only [Matrix.mul_assoc, Units.inv_mul, Matrix.mul_one]
  obtain ⟨T, hTA, hTC1⟩ := block_unit h1 hmd (rel k₁ (Or.inl rfl))
  obtain ⟨T₂, hT2A, hTC2⟩ := block_unit h2 hmd (rel k₂ (Or.inr rfl))
  have hX1 := block_writer h1 hmd T.1 hTA hTC1 p.1 p'.1
    (wrel k₁ (Or.inl rfl) p.1 p'.1 (by simp [wildDiagram]) (by simp [wildDiagram]))
  have hX2 := block_writer h2 hmd T.1 hTA
    (fun i j => (hTA i j).trans ((hT2A i j).symm.trans (hTC2 i j)))
    p.2 p'.2
    (wrel k₂ (Or.inr rfl) p.2 p'.2 (by simp [wildDiagram, hk21]) (by simp [wildDiagram, hk21]))
  refine ⟨T, ?_, ?_⟩
  · calc p'.1 = p'.1 * T.1 * T⁻¹.1 := by rw [Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
      _ = T.1 * p.1 * T⁻¹.1 := by rw [hX1]
  · calc p'.2 = p'.2 * T.1 * T⁻¹.1 := by rw [Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
      _ = T.1 * p.2 * T⁻¹.1 := by rw [hX2]

end Forward

section Backward
variable {S : ResidualScheme}

lemma permute_one_reader (G : ResidualDiagram S) (k : S.Transport) :
    (G.permute (1 : S.symm)).reader k = G.reader k :=
  reindex_fix_reader G.reader _ _ rfl _

lemma permute_one_writer (G : ResidualDiagram S) (k : S.Transport) :
    (G.permute (1 : S.symm)).writer k = G.writer k :=
  reindex_fix_writer G.writer _ _ rfl _

lemma permute_one_readP (G : ResidualDiagram S) (k : S.Pair) :
    (G.permute (1 : S.symm)).readP k = G.readP k :=
  reindex_fix_pair G.readP _ _ rfl _

lemma permute_one_readQ (G : ResidualDiagram S) (k : S.Pair) :
    (G.permute (1 : S.symm)).readQ k = G.readQ k :=
  reindex_fix_pair G.readQ _ _ rfl _

/-- The recoding of the proof: the map `T ⊕ I` on all boundaries, writers and normalizations, the gauges
`T ⊕ I` of the transport vertices, `σ = id`. -/
def wildRecoding (S : ResidualScheme) (m : ℕ) (hmd : m ≤ S.width)
    (T : Matrix.GeneralLinearGroup (Fin m) ℝ) : Recoding S where
  bndLin _ := padBlockGL hmd T
  bndShift _ := 0
  blockOut _ := padBlockGL hmd T
  writerOut _ := padBlockGL hmd T
  normOut _ := padBlockGL hmd T
  gaugeT k := if h : m ≤ S.dimT k then padBlockGL h T else 1
  gaugeP _ := 1
  sigma := 1

lemma wild_backward (hSt : normStabilizer S.width S.nu = ⊤) {m : ℕ} (hmd : m ≤ S.width)
    {k₁ k₂ : S.Transport} (hk : S.blockT k₁ ≠ S.blockT k₂) (h1 : m ≤ S.dimT k₁)
    (h2 : m ≤ S.dimT k₂) (t₀ : S.Tab)
    {p p' : Matrix (Fin m) (Fin m) ℝ × Matrix (Fin m) (Fin m) ℝ} (h : SimSimilar m p p') :
    (wildDiagram S m k₁ k₂ t₀ p).Aligned (wildDiagram S m k₁ k₂ t₀ p') := by
  obtain ⟨T, hT1, hT2⟩ := h
  refine ⟨wildRecoding S m hmd T, ?_⟩
  have hk21 : k₂ ≠ k₁ := fun h => hk (congrArg S.blockT h.symm)
  have hsig : (wildRecoding S m hmd T).sigma = 1 := rfl
  have hAmem : padBlockGL hmd T ∈ normStabilizer S.width S.nu := by
    rw [hSt]; exact Subgroup.mem_top _
  have hX1 : p'.1 * T.1 = T.1 * p.1 := by
    rw [hT1, Matrix.mul_assoc, Units.inv_mul, Matrix.mul_one]
  have hX2 : p'.2 * T.1 = T.1 * p.2 := by
    rw [hT2, Matrix.mul_assoc, Units.inv_mul, Matrix.mul_one]
  unfold Recoding.Aligns
  dsimp only
  rw [hsig]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro ℓ x u
    simp [Recoding.bnd, wildRecoding, Matrix.mulVec_add]
  · intro ℓ w
    exact map_sum (Matrix.mulVecLin (padBlockGL hmd T).1) _ _
  · intro mm x
    have := hAmem x
    simpa [Recoding.bnd, wildRecoding] using this
  · intro k
    rw [permute_one_reader]
    by_cases hk' : k = k₁ ∨ k = k₂
    · have hm : m ≤ S.dimT k := by
        rcases hk' with rfl | rfl
        exacts [h1, h2]
      have hR : (wildDiagram S m k₁ k₂ t₀ p').reader k = embBlock m (S.dimT k) S.width 1 := by
        simp [wildDiagram, hk']
      have hR' : (wildDiagram S m k₁ k₂ t₀ p).reader k = embBlock m (S.dimT k) S.width 1 := by
        simp [wildDiagram, hk']
      rw [hR, hR']
      have hg : (wildRecoding S m hmd T).gaugeT k = padBlockGL hm T := dif_pos hm
      rw [hg]
      exact reader_conj hm hmd T
    · have : (wildDiagram S m k₁ k₂ t₀ p').reader k = 0 := by simp [wildDiagram, hk']
      have h' : (wildDiagram S m k₁ k₂ t₀ p).reader k = 0 := by simp [wildDiagram, hk']
      rw [this, h']
      simp
  · intro k
    rw [permute_one_writer]
    by_cases hk₁ : k = k₁
    · subst hk₁
      have hg : (wildRecoding S m hmd T).gaugeT k = padBlockGL h1 T := dif_pos h1
      rw [hg]
      have hW : (wildDiagram S m k k₂ t₀ p').writer k = embBlock m S.width (S.dimT k) p'.1 := by
        simp [wildDiagram]
      have hW' : (wildDiagram S m k k₂ t₀ p).writer k = embBlock m S.width (S.dimT k) p.1 := by
        simp [wildDiagram]
      rw [hW, hW']
      exact writer_conj h1 hmd T p.1 p'.1 hX1
    · by_cases hk₂ : k = k₂
      · subst hk₂
        have hg : (wildRecoding S m hmd T).gaugeT k = padBlockGL h2 T := dif_pos h2
        rw [hg]
        have hW : (wildDiagram S m k₁ k t₀ p').writer k = embBlock m S.width (S.dimT k) p'.2 := by
          simp [wildDiagram, hk₁]
        have hW' : (wildDiagram S m k₁ k t₀ p).writer k = embBlock m S.width (S.dimT k) p.2 := by
          simp [wildDiagram, hk₁]
        rw [hW, hW']
        exact writer_conj h2 hmd T p.2 p'.2 hX2
      · have : (wildDiagram S m k₁ k₂ t₀ p').writer k = 0 := by simp [wildDiagram, hk₁, hk₂]
        have h' : (wildDiagram S m k₁ k₂ t₀ p).writer k = 0 := by simp [wildDiagram, hk₁, hk₂]
        rw [this, h']
        simp
  · intro k
    rw [permute_one_readP]
    show (0 : Matrix _ _ ℝ) = _
    simp [wildRecoding, wildDiagram]
  · intro k
    rw [permute_one_readQ]
    show (0 : Matrix _ _ ℝ) = _
    simp [wildRecoding, wildDiagram]
  · intro a
    show (0 : Fin S.width → ℝ) = (wildRecoding S m hmd T).markMap a 0
    unfold Recoding.markMap
    split <;> simp [Recoding.bnd, wildRecoding]
  · intro k
    rfl
  · intro k
    rfl

end Backward

section Wildness
variable {S : ResidualScheme}

lemma embBlock_continuous (m a b : ℕ) : Continuous (embBlock m a b) := by
  refine continuous_matrix fun i j => ?_
  by_cases h : i.val < m ∧ j.val < m
  · simp only [embBlock, Matrix.of_apply, dif_pos h]
    exact (continuous_apply _).comp ((continuous_apply _).comp continuous_id)
  · simp only [embBlock, Matrix.of_apply, dif_neg h]
    exact continuous_const

lemma wild_continuous (m : ℕ) (k₁ k₂ : S.Transport) (t₀ : S.Tab) :
    Continuous (wildDiagram S m k₁ k₂ t₀) := by
  apply continuous_induced_rng.2
  refine Continuous.prodMk continuous_const (Continuous.prodMk ?_ (Continuous.prodMk
    continuous_const (Continuous.prodMk continuous_const (Continuous.prodMk continuous_const
    (Continuous.prodMk continuous_const continuous_const)))))
  refine continuous_pi fun k => ?_
  by_cases h1 : k = k₁
  · subst h1
    refine ((embBlock_continuous m S.width (S.dimT k)).comp (continuous_fst : Continuous
      (Prod.fst : Matrix (Fin m) (Fin m) ℝ × Matrix (Fin m) (Fin m) ℝ → _))).congr fun p => ?_
    simp [wildDiagram]
  · by_cases h2 : k = k₂
    · subst h2
      refine ((embBlock_continuous m S.width (S.dimT k)).comp (continuous_snd : Continuous
        (Prod.snd : Matrix (Fin m) (Fin m) ℝ × Matrix (Fin m) (Fin m) ℝ → _))).congr fun p => ?_
      simp [wildDiagram, h1]
    · simpa [wildDiagram, h1, h2] using continuous_const

/-- The pairs `(X, Y)` and `(X', Y')` of the embedding are aligned if and only if they are simultaneously
similar. -/
lemma wild_aligned_iff (hN1 : NormContractN1 S.nu) (hN2 : NormContractN2 S.nu)
    (hnorm : Nonempty S.Norm) (hSt : normStabilizer S.width S.nu = ⊤) {m : ℕ} (hmd : m ≤ S.width)
    {k₁ k₂ : S.Transport} (hk : S.blockT k₁ ≠ S.blockT k₂) (h1 : m ≤ S.dimT k₁)
    (h2 : m ≤ S.dimT k₂) (t₀ : S.Tab)
    (p p' : Matrix (Fin m) (Fin m) ℝ × Matrix (Fin m) (Fin m) ℝ) :
    (wildDiagram S m k₁ k₂ t₀ p).Aligned (wildDiagram S m k₁ k₂ t₀ p') ↔ SimSimilar m p p' :=
  ⟨wild_forward hN1 hN2 hnorm hmd hk h1 h2 t₀, wild_backward hSt hmd hk h1 h2 t₀⟩

/-- For `m ≥ 2` there is no continuous complete invariant with values in a Hausdorff space on the space
of diagrams. -/
theorem wild_no_invariant (hN1 : NormContractN1 S.nu) (hN2 : NormContractN2 S.nu)
    (hnorm : Nonempty S.Norm) (hSt : normStabilizer S.width S.nu = ⊤) {m : ℕ} (hm : 2 ≤ m)
    (hmd : m ≤ S.width) {k₁ k₂ : S.Transport} (hk : S.blockT k₁ ≠ S.blockT k₂)
    (h1 : m ≤ S.dimT k₁) (h2 : m ≤ S.dimT k₂) (t₀ : S.Tab) {Y : Type*} [TopologicalSpace Y]
    [T2Space Y] :
    ¬ ∃ f : ResidualDiagram S → Y, Continuous f ∧
      (∀ G G' : ResidualDiagram S, G.Aligned G' → f G = f G') ∧
      (∀ G G' : ResidualDiagram S, f G = f G' → G.Aligned G') := by
  rintro ⟨f, hf, hinv, hcomp⟩
  set J : Matrix (Fin m) (Fin m) ℝ :=
    Matrix.of fun i j => if i.val = 0 ∧ j.val = 1 then 1 else 0 with hJ
  have hJne : J ≠ 0 := by
    intro h
    have := congrFun (congrFun h ⟨0, by omega⟩) ⟨1, by omega⟩
    simp [hJ] at this
  set γ : ℝ → ResidualDiagram S := fun t => wildDiagram S m k₁ k₂ t₀ (t • J, 0) with hγ
  have hγc : Continuous γ :=
    (wild_continuous m k₁ k₂ t₀).comp ((continuous_id.smul continuous_const).prodMk continuous_const)
  -- for `t ≠ 0` the diagrams `γ t` and `γ 1` are aligned
  have hconst : ∀ t : ℝ, t ≠ 0 → f (γ t) = f (γ 1) := by
    intro t ht
    set a : Fin m → ℝ := fun i => if i.val = 0 then t else 1 with ha
    set b : Fin m → ℝ := fun i => if i.val = 0 then t⁻¹ else 1 with hb
    have hab : Matrix.diagonal a * Matrix.diagonal b = 1 := by
      rw [Matrix.diagonal_mul_diagonal]
      refine (congrArg Matrix.diagonal (funext fun i => ?_)).trans Matrix.diagonal_one
      by_cases hi : i.val = 0 <;> simp [ha, hb, hi, ht]
    have hba : Matrix.diagonal b * Matrix.diagonal a = 1 := by
      rw [Matrix.diagonal_mul_diagonal]
      refine (congrArg Matrix.diagonal (funext fun i => ?_)).trans Matrix.diagonal_one
      by_cases hi : i.val = 0 <;> simp [ha, hb, hi, ht]
    let D : Matrix.GeneralLinearGroup (Fin m) ℝ := ⟨Matrix.diagonal a, Matrix.diagonal b, hab, hba⟩
    have hsim : SimSimilar m ((1 : ℝ) • J, 0) (t • J, 0) := by
      refine ⟨D, ?_, by simp⟩
      show t • J = Matrix.diagonal a * ((1 : ℝ) • J) * Matrix.diagonal b
      ext i j
      rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
      by_cases hc : i.val = 0 ∧ j.val = 1
      · have hj : j.val ≠ 0 := by omega
        simp [hJ, ha, hb, hc, hj]
      · simp [hJ, hc]
    exact (hinv _ _ ((wild_aligned_iff hN1 hN2 hnorm hSt hmd hk h1 h2 t₀ _ _).2 hsim)).symm
  have hlim1 : Filter.Tendsto (f ∘ γ) (nhdsWithin 0 {0}ᶜ) (nhds (f (γ 0))) :=
    ((hf.comp hγc).tendsto 0).mono_left nhdsWithin_le_nhds
  have hlim2 : Filter.Tendsto (f ∘ γ) (nhdsWithin 0 {0}ᶜ) (nhds (f (γ 1))) :=
    tendsto_const_nhds.congr' (by
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact (hconst t (by simpa using ht)).symm)
  have h0 : f (γ 0) = f (γ 1) := tendsto_nhds_unique hlim1 hlim2
  obtain ⟨T, hT, -⟩ := (wild_aligned_iff hN1 hN2 hnorm hSt hmd hk h1 h2 t₀
    ((0 : ℝ) • J, 0) ((1 : ℝ) • J, 0)).1 (hcomp _ _ h0)
  apply hJne
  simpa using hT

end Wildness

end

end LTIntRelease.LTInt.Ch3
