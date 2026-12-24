/- Helper lemmas of Section 3.4 (Chapter 3), Theorem 266, items 2 and 4: the orthogonal projectors of
the flags, the channel map `I_m ⊗ C` acting on the blocks, the traces of words under conjugation, and
the choice of the sign in the presence of supports. -/
import Mathlib
import LTIntRelease.Chapter03.Section04.Definitions
import LTIntRelease.Chapter03.Section04.Lemmas.Mixing
import LTIntRelease.Chapter03.Section04.Lemmas.Words

namespace LTIntRelease.LTInt.Ch3
set_option linter.unusedSectionVars false
open Matrix
noncomputable section
universe u

/-! ### Orthogonal projectors -/

section Projectors
variable {ι : Type u} [Fintype ι] [DecidableEq ι]

theorem isProj_iff {K : Submodule ℝ (ι → ℝ)} {P : Matrix ι ι ℝ} :
    IsOrthogonalProjectorMatrix K P ↔ (∀ u, P *ᵥ u ∈ K) ∧ (∀ u ∈ K, P *ᵥ u = u) ∧
      ∀ u w, (P *ᵥ u) ⬝ᵥ w = u ⬝ᵥ (P *ᵥ w) := by
  unfold IsOrthogonalProjectorMatrix IsOrthogonalProjectorOnto
  simp only [Matrix.toLin'_apply]

theorem mulVec_dot (K : Matrix ι ι ℝ) (x w : ι → ℝ) : (K *ᵥ x) ⬝ᵥ w = x ⬝ᵥ (Kᵀ *ᵥ w) := by
  rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm]

/-- The orthogonal projector onto a subspace is unique. -/
theorem projector_unique {K : Submodule ℝ (ι → ℝ)} {P P2 : Matrix ι ι ℝ}
    (h : IsOrthogonalProjectorMatrix K P) (h2 : IsOrthogonalProjectorMatrix K P2) : P = P2 := by
  rw [isProj_iff] at h h2
  obtain ⟨hP1, hP2, hP3⟩ := h
  obtain ⟨hQ1, hQ2, hQ3⟩ := h2
  have hperp : ∀ (R : Matrix ι ι ℝ), (∀ u, R *ᵥ u ∈ K) → (∀ u ∈ K, R *ᵥ u = u) →
      (∀ u w, (R *ᵥ u) ⬝ᵥ w = u ⬝ᵥ (R *ᵥ w)) → ∀ u, ∀ w ∈ K, (u - R *ᵥ u) ⬝ᵥ w = 0 := by
    intro R _ h2 h3 u w hw
    rw [sub_dotProduct, h3, h2 w hw, sub_self]
  have key : ∀ u, P *ᵥ u = P2 *ᵥ u := by
    intro u
    have hab : P *ᵥ u - P2 *ᵥ u ∈ K := K.sub_mem (hP1 u) (hQ1 u)
    have e1 := hperp P hP1 hP2 hP3 u _ hab
    have e2 := hperp P2 hQ1 hQ2 hQ3 u _ hab
    have h0 : (P *ᵥ u - P2 *ᵥ u) ⬝ᵥ (P *ᵥ u - P2 *ᵥ u) = 0 := by
      have e3 : (P *ᵥ u - P2 *ᵥ u) ⬝ᵥ (P *ᵥ u - P2 *ᵥ u) =
          (u - P2 *ᵥ u) ⬝ᵥ (P *ᵥ u - P2 *ᵥ u) - (u - P *ᵥ u) ⬝ᵥ (P *ᵥ u - P2 *ᵥ u) := by
        rw [← sub_dotProduct]
        congr 1
        abel
      rw [e3, e2, e1, sub_zero]
    exact sub_eq_zero.1 (dotProduct_self_eq_zero.1 h0)
  ext i j
  have := congrFun (key (Pi.single j 1)) i
  rw [Matrix.mulVec_single_one, Matrix.mulVec_single_one] at this
  exact this

/-- The image of an orthogonal projector under an orthogonal map. -/
theorem isProj_conj {K : Submodule ℝ (ι → ℝ)} {P : Matrix ι ι ℝ}
    (hP : IsOrthogonalProjectorMatrix K P) (Q : Matrix ι ι ℝ) (hQ : Qᵀ * Q = 1) :
    IsOrthogonalProjectorMatrix (K.map (Matrix.mulVecLin Q)) (Q * P * Qᵀ) := by
  rw [isProj_iff] at hP ⊢
  obtain ⟨h1, h2, h3⟩ := hP
  refine ⟨fun u => ?_, ?_, fun u w => ?_⟩
  · rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    exact ⟨_, h1 _, rfl⟩
  · rintro _ ⟨v, hv, rfl⟩
    have h4 : (Q * P * Qᵀ) * Q = Q * P := by rw [Matrix.mul_assoc, hQ, Matrix.mul_one]
    show (Q * P * Qᵀ) *ᵥ (Q *ᵥ v) = Q *ᵥ v
    rw [Matrix.mulVec_mulVec, h4, ← Matrix.mulVec_mulVec, h2 v hv]
  · have hL : ∀ x y, (Q *ᵥ x) ⬝ᵥ y = x ⬝ᵥ (Qᵀ *ᵥ y) := mulVec_dot Q
    have hR : ∀ y x, y ⬝ᵥ (Q *ᵥ x) = (Qᵀ *ᵥ y) ⬝ᵥ x := fun y x => by
      rw [dotProduct_comm, mulVec_dot, dotProduct_comm]
    simp only [← Matrix.mulVec_mulVec]
    rw [hL, hR, h3]

/-- An orthogonal map carries the subspace `K` onto `K'` if and only if it conjugates the orthogonal
projector onto `K` into the orthogonal projector onto `K'`. -/
theorem map_eq_iff_proj {K K' : Submodule ℝ (ι → ℝ)} {P P' : Matrix ι ι ℝ}
    (hP : IsOrthogonalProjectorMatrix K P) (hP' : IsOrthogonalProjectorMatrix K' P')
    (Q : Matrix ι ι ℝ) (hQ : Qᵀ * Q = 1) :
    K.map (Matrix.mulVecLin Q) = K' ↔ P' = Q * P * Qᵀ := by
  constructor
  · rintro rfl
    exact projector_unique hP' (isProj_conj hP Q hQ)
  · intro h
    rw [isProj_iff] at hP hP'
    apply le_antisymm
    · rintro _ ⟨x, hx, rfl⟩
      have h5 : P' *ᵥ (Q *ᵥ x) = Q *ᵥ x := by
        have h4 : (Q * P * Qᵀ) * Q = Q * P := by rw [Matrix.mul_assoc, hQ, Matrix.mul_one]
        rw [h, Matrix.mulVec_mulVec, h4, ← Matrix.mulVec_mulVec, hP.2.1 x hx]
      have hmem : P' *ᵥ (Q *ᵥ x) ∈ K' := hP'.1 _
      rw [h5] at hmem
      exact hmem
    · intro u hu
      refine ⟨P *ᵥ (Qᵀ *ᵥ u), hP.1 _, ?_⟩
      show Q *ᵥ (P *ᵥ (Qᵀ *ᵥ u)) = u
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← h]
      exact hP'.2.1 u hu

end Projectors

/-! ### The channel map `I_m ⊗ C` -/

section Kron
variable {m d : ℕ}

theorem channelKron_apply (C : Matrix (Fin d) (Fin d) ℝ) (x y : Fin m × Fin d) :
    channelKron C x y = (if x.1 = y.1 then (1 : ℝ) else 0) * C x.2 y.2 := by
  simp [channelKron, Matrix.kroneckerMap_apply, Matrix.one_apply]

theorem sum_kron_left (a : Fin m) (g : Fin d → ℝ) (f : Fin m × Fin d → ℝ) :
    ∑ y : Fin m × Fin d, (if a = y.1 then (1 : ℝ) else 0) * g y.2 * f y =
      ∑ c1, g c1 * f (a, c1) := by
  rw [Fintype.sum_prod_type, Finset.sum_eq_single a]
  · simp
  · intro b _ hb
    simp [Ne.symm hb]
  · intro h
    exact absurd (Finset.mem_univ a) h

theorem kron_mul_apply (C : Matrix (Fin d) (Fin d) ℝ) (P : Matrix (Fin m × Fin d) (Fin m × Fin d) ℝ)
    (a : Fin m) (c : Fin d) (x : Fin m × Fin d) :
    (channelKron (m := m) C * P : Matrix (Fin m × Fin d) (Fin m × Fin d) ℝ) (a, c) x =
      ∑ c1, C c c1 * P (a, c1) x := by
  rw [Matrix.mul_apply, ← sum_kron_left a (C c) (fun y => P y x)]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [channelKron_apply]

theorem channelKron_mul (A B : Matrix (Fin d) (Fin d) ℝ) :
    channelKron (m := m) A * channelKron B = channelKron (A * B) := by
  ext ⟨a, c⟩ ⟨b, c'⟩
  rw [kron_mul_apply]
  simp only [channelKron_apply, Matrix.mul_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c1 _ => ?_
  ring

theorem channelKron_transpose (C : Matrix (Fin d) (Fin d) ℝ) :
    (channelKron (m := m) C)ᵀ = channelKron Cᵀ := by
  ext x y
  rw [Matrix.transpose_apply, channelKron_apply, channelKron_apply, Matrix.transpose_apply]
  by_cases h : x.1 = y.1
  · simp [h]
  · have h' : ¬ y.1 = x.1 := fun e => h e.symm
    simp [h, h']

theorem channelKron_one : channelKron (m := m) (1 : Matrix (Fin d) (Fin d) ℝ) = 1 := by
  ext ⟨a, c⟩ ⟨b, c'⟩
  by_cases hab : a = b <;> by_cases hcc : c = c' <;>
    simp [channelKron_apply, Matrix.one_apply, hab, hcc]

theorem channelKron_orthogonal (C : Matrix (Fin d) (Fin d) ℝ) (hC : Cᵀ * C = 1) :
    (channelKron (m := m) C)ᵀ * channelKron C = 1 := by
  rw [channelKron_transpose, channelKron_mul, hC, channelKron_one]

theorem kron_conj_apply (C : Matrix (Fin d) (Fin d) ℝ)
    (P : Matrix (Fin m × Fin d) (Fin m × Fin d) ℝ) (a b : Fin m) (c c' : Fin d) :
    (channelKron (m := m) C * P * (channelKron (m := m) C)ᵀ :
        Matrix (Fin m × Fin d) (Fin m × Fin d) ℝ) (a, c) (b, c') =
      ∑ c2, C c' c2 * ∑ c1, C c c1 * P (a, c1) (b, c2) := by
  rw [Matrix.mul_apply]
  have h1 : ∀ x : Fin m × Fin d, (channelKron (m := m) C * P :
      Matrix (Fin m × Fin d) (Fin m × Fin d) ℝ) (a, c) x * (channelKron (m := m) C)ᵀ x (b, c') =
      (if b = x.1 then (1 : ℝ) else 0) * C c' x.2 * ∑ c1, C c c1 * P (a, c1) x := by
    intro x
    simp only [kron_mul_apply, Matrix.transpose_apply, channelKron_apply]
    ring
  rw [Finset.sum_congr rfl fun x _ => h1 x]
  rw [sum_kron_left b (C c') (fun x => ∑ c1, C c c1 * P (a, c1) x)]

/-- The block of the conjugate by `I_m ⊗ C` is the conjugate of the block. -/
theorem kron_conj_block (C : Matrix (Fin d) (Fin d) ℝ)
    (P : Matrix (Fin m × Fin d) (Fin m × Fin d) ℝ) (a b : Fin m) :
    projectionBlock (channelKron C * P * (channelKron C)ᵀ) a b = C * projectionBlock P a b * Cᵀ := by
  ext c c'
  have h := kron_conj_apply C P a b c c'
  show (channelKron (m := m) C * P * (channelKron (m := m) C)ᵀ :
    Matrix (Fin m × Fin d) (Fin m × Fin d) ℝ) (a, c) (b, c') = _
  rw [h, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun c2 _ => ?_
  rw [Matrix.mul_apply, Matrix.transpose_apply, mul_comm]
  rfl

theorem matrix_eq_of_blocks (X Y : Matrix (Fin m × Fin d) (Fin m × Fin d) ℝ)
    (h : ∀ a b, projectionBlock X a b = projectionBlock Y a b) : X = Y := by
  ext ⟨a, c⟩ ⟨b, c'⟩
  exact congrFun (congrFun (h a b) c) c'

theorem orth_isUnit_det {C : Matrix (Fin d) (Fin d) ℝ} (hC : Cᵀ * C = 1) : IsUnit C.det :=
  Matrix.isUnit_det_of_left_inverse hC

/-- The flags are carried by `I_m ⊗ C` if and only if the blocks of the projectors are conjugated by
`C`. -/
theorem flags_iff_blocks {n : ℕ} (C : Matrix (Fin d) (Fin d) ℝ) (hC : Cᵀ * C = 1)
    (M M' : Matrix (Fin m × Fin d) (Fin n) ℝ)
    (P P' : Fin n → Matrix (Fin m × Fin d) (Fin m × Fin d) ℝ)
    (hP : ∀ i : Fin n, IsOrthogonalProjectorMatrix (vectorFlag M (i.val + 1)) (P i))
    (hP' : ∀ i : Fin n, IsOrthogonalProjectorMatrix (vectorFlag M' (i.val + 1)) (P' i)) :
    (∀ i : Fin n, vectorFlag M' (i.val + 1) =
        (vectorFlag M (i.val + 1)).map (Matrix.mulVecLin (channelKron C))) ↔
      ∀ (i : Fin n) (a b : Fin m),
        projectionBlock (P' i) a b = C * projectionBlock (P i) a b * Cᵀ := by
  have hK := channelKron_orthogonal (m := m) C hC
  constructor
  · intro hfl i a b
    have h := (map_eq_iff_proj (hP i) (hP' i) _ hK).1 (hfl i).symm
    rw [h, kron_conj_block]
  · intro hb i
    refine ((map_eq_iff_proj (hP i) (hP' i) _ hK).2 ?_).symm
    apply matrix_eq_of_blocks
    intro a b
    rw [kron_conj_block]
    exact hb i a b

end Kron

/-! ### Traces of words under conjugation -/

section Conj
variable {N : Type} [Fintype N] [DecidableEq N] {κ : Type}

theorem letterMatrix_conj (A B : κ → Matrix N N ℝ) (Q : Matrix N N ℝ)
    (h : ∀ x, B x = Q * A x * Qᵀ) (l : κ × Bool) :
    letterMatrix B l = Q * letterMatrix A l * Qᵀ := by
  obtain ⟨x, b⟩ := l
  cases b
  · exact h x
  · show (B x)ᵀ = Q * (A x)ᵀ * Qᵀ
    rw [h x]
    simp [Matrix.transpose_mul, Matrix.mul_assoc]

theorem wordProduct_conj (A B : κ → Matrix N N ℝ) (Q : Matrix N N ℝ) (hQ : Qᵀ * Q = 1)
    (h : ∀ x, B x = Q * A x * Qᵀ) (w : List (κ × Bool)) :
    wordProduct (letterMatrix B) w = Q * wordProduct (letterMatrix A) w * Qᵀ := by
  have hQ' : Q * Qᵀ = 1 := Matrix.mul_eq_one_comm.1 hQ
  induction w with
  | nil => simp [wordProduct_nil, hQ']
  | cons l w ih =>
    rw [wordProduct_cons, wordProduct_cons, ih, letterMatrix_conj A B Q h]
    calc (Q * letterMatrix A l * Qᵀ) * (Q * wordProduct (letterMatrix A) w * Qᵀ)
        = Q * letterMatrix A l * (Qᵀ * Q) * wordProduct (letterMatrix A) w * Qᵀ := by
          simp only [Matrix.mul_assoc]
      _ = Q * (letterMatrix A l * wordProduct (letterMatrix A) w) * Qᵀ := by
          rw [hQ, Matrix.mul_one]
          simp only [Matrix.mul_assoc]

theorem trace_conj (Q X : Matrix N N ℝ) (hQ : Qᵀ * Q = 1) : (Q * X * Qᵀ).trace = X.trace := by
  rw [Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc, hQ, Matrix.mul_one]

/-- The traces of all words are invariant under simultaneous orthogonal similarity. -/
theorem wordTraces_of_conj (A B : κ → Matrix N N ℝ) (Q : Matrix N N ℝ) (hQ : Qᵀ * Q = 1)
    (h : ∀ x, B x = Q * A x * Qᵀ) (K : ℕ) : WordTracesAgree A B K := by
  intro w _
  rw [wordProduct_conj A B Q hQ h w, trace_conj Q _ hQ]

end Conj

/-! ### Supports: the choice of the sign -/

section Supports
variable {d s : ℕ}

theorem conj_vecMulVec (Q : Matrix (Fin d) (Fin d) ℝ) (u v : Fin d → ℝ) :
    Q * Matrix.vecMulVec u v * Qᵀ = Matrix.vecMulVec (Q *ᵥ u) (Q *ᵥ v) := by
  ext c c'
  simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.transpose_apply, Matrix.mulVec,
    dotProduct, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
  ring

/-- If the rank one matrices `u_y u_zᵀ` and `e'_y e'_zᵀ` coincide for all `y, z`, then the families
coincide up to one common sign. -/
theorem sign_fix (u e' : Fin s → Fin d → ℝ)
    (h : ∀ y z, Matrix.vecMulVec (u y) (u z) = Matrix.vecMulVec (e' y) (e' z)) :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∀ y, σ • u y = e' y := by
  by_cases hz : ∀ y, e' y = 0
  · refine ⟨1, Or.inl rfl, fun y => ?_⟩
    funext c
    have := congrFun (congrFun (h y y) c) c
    simp only [Matrix.vecMulVec_apply, hz y, Pi.zero_apply, mul_zero, mul_self_eq_zero] at this
    simp [this, hz y]
  · push_neg at hz
    obtain ⟨y0, hy0⟩ := hz
    obtain ⟨c0, hc0⟩ := Function.ne_iff.1 hy0
    have hw : e' y0 c0 ≠ 0 := hc0
    have hsq : u y0 c0 * u y0 c0 = e' y0 c0 * e' y0 c0 := by
      have := congrFun (congrFun (h y0 y0) c0) c0
      simpa [Matrix.vecMulVec_apply] using this
    have hcase : u y0 c0 = e' y0 c0 ∨ u y0 c0 = -e' y0 c0 := by
      have : (u y0 c0 - e' y0 c0) * (u y0 c0 + e' y0 c0) = 0 := by linear_combination hsq
      rcases mul_eq_zero.1 this with h1 | h1
      · exact Or.inl (sub_eq_zero.1 h1)
      · exact Or.inr (eq_neg_of_add_eq_zero_left h1)
    obtain ⟨σ, hσ, hF⟩ : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ σ * u y0 c0 = e' y0 c0 := by
      rcases hcase with h1 | h1
      · exact ⟨1, Or.inl rfl, by rw [h1]; ring⟩
      · exact ⟨-1, Or.inr rfl, by rw [h1]; ring⟩
    have hS : σ * σ = 1 := by
      rcases hσ with rfl | rfl <;> norm_num
    refine ⟨σ, hσ, fun y => ?_⟩
    funext c
    have hE := congrFun (congrFun (h y y0) c) c0
    simp only [Matrix.vecMulVec_apply] at hE
    show σ * u y c = e' y c
    refine mul_right_cancel₀ hw ?_
    linear_combination (-(σ * u y c)) * hF + (u y c * u y0 c0) * hS + hE

end Supports

/-! ### Items 2 and 4 of Theorem 266 -/

section Assembly
variable {m d n : ℕ}

theorem joint_orthogonal_iff (hJing : OrthogonalSimilarityCriterion) (hShitov : ShitovWordLength)
    (hSprung₁ : SprungWordLengthFirst) (hSprung₂ : SprungWordLengthSecond)
    (M M' : Matrix (Fin m × Fin d) (Fin n) ℝ)
    (P P' : Fin n → Matrix (Fin m × Fin d) (Fin m × Fin d) ℝ)
    (hP : ∀ i : Fin n, IsOrthogonalProjectorMatrix (vectorFlag M (i.val + 1)) (P i))
    (hP' : ∀ i : Fin n, IsOrthogonalProjectorMatrix (vectorFlag M' (i.val + 1)) (P' i)) :
    (jointAction m d n (orthogonalMatrices d)).Equivalent M M' ↔
      WordTracesAgree (blockFamily P) (blockFamily P') (wordLengthBound d) := by
  rw [jointAction_equivalent_iff]
  constructor
  · rintro ⟨C, hC, -, hfl⟩
    have hb := (flags_iff_blocks C hC M M' P P' hP hP').1 hfl
    exact wordTraces_of_conj (blockFamily P) (blockFamily P') C hC
      (fun x => hb x.1 x.2.1 x.2.2) _
  · intro h
    obtain ⟨Q, hQ, hQA⟩ := hJing d (Fin n × Fin m × Fin m) (blockFamily P) (blockFamily P')
      (traces_agree_all hShitov hSprung₁ hSprung₂ _ _ h)
    refine ⟨Q, hQ, orth_isUnit_det hQ, ?_⟩
    rw [flags_iff_blocks Q hQ M M' P P' hP hP']
    intro i a b
    exact (hQA (i, a, b)).symm

theorem joint_supports_iff (hJing : OrthogonalSimilarityCriterion) (hShitov : ShitovWordLength)
    (hSprung₁ : SprungWordLengthFirst) (hSprung₂ : SprungWordLengthSecond) {s : ℕ}
    (M M' : Matrix (Fin m × Fin d) (Fin n) ℝ) (E E' : Matrix (Fin d) (Fin s) ℝ)
    (P P' : Fin n → Matrix (Fin m × Fin d) (Fin m × Fin d) ℝ)
    (hP : ∀ i : Fin n, IsOrthogonalProjectorMatrix (vectorFlag M (i.val + 1)) (P i))
    (hP' : ∀ i : Fin n, IsOrthogonalProjectorMatrix (vectorFlag M' (i.val + 1)) (P' i)) :
    (jointActionWithSupports m d n s (orthogonalMatrices d)).Equivalent (M, E) (M', E') ↔
      WordTracesAgree (blockFamilyWithSupports P E) (blockFamilyWithSupports P' E')
        (wordLengthBound d) := by
  rw [jointActionWithSupports_equivalent_iff]
  constructor
  · rintro ⟨C, hC, -, hCE, hfl⟩
    have hb := (flags_iff_blocks C hC M M' P P' hP hP').1 hfl
    refine wordTraces_of_conj (blockFamilyWithSupports P E) (blockFamilyWithSupports P' E') C hC
      ?_ _
    rintro (x | ⟨y, z⟩)
    · exact hb x.1 x.2.1 x.2.2
    · show Matrix.vecMulVec (fun c => E' c y) (fun c => E' c z) =
        C * Matrix.vecMulVec (fun c => E c y) (fun c => E c z) * Cᵀ
      rw [conj_vecMulVec, ← hCE]
      rfl
  · intro h
    obtain ⟨Q, hQ, hQA⟩ := hJing d _ (blockFamilyWithSupports P E) (blockFamilyWithSupports P' E')
      (traces_agree_all hShitov hSprung₁ hSprung₂ _ _ h)
    have hsup : ∀ y z, Matrix.vecMulVec (Q *ᵥ fun c => E c y) (Q *ᵥ fun c => E c z) =
        Matrix.vecMulVec (fun c => E' c y) (fun c => E' c z) := by
      intro y z
      have h1 := hQA (Sum.inr (y, z))
      change Q * Matrix.vecMulVec (fun c => E c y) (fun c => E c z) * Qᵀ =
        Matrix.vecMulVec (fun c => E' c y) (fun c => E' c z) at h1
      rwa [conj_vecMulVec] at h1
    obtain ⟨σ, hσ, hσE⟩ := sign_fix (fun y => Q *ᵥ fun c => E c y) (fun y => fun c => E' c y) hsup
    have hS : σ * σ = 1 := by
      rcases hσ with rfl | rfl <;> norm_num
    have hCo : (σ • Q)ᵀ * (σ • Q) = 1 := by
      rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hQ, hS, one_smul]
    refine ⟨σ • Q, hCo, orth_isUnit_det hCo, ?_, ?_⟩
    · ext c y
      have h2 := congrFun (hσE y) c
      rw [Matrix.smul_mul, Matrix.smul_apply]
      exact h2
    · rw [flags_iff_blocks (σ • Q) hCo M M' P P' hP hP']
      intro i a b
      have h1 : Q * projectionBlock (P i) a b * Qᵀ = projectionBlock (P' i) a b :=
        hQA (Sum.inl (i, a, b))
      rw [← h1]
      simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.transpose_smul, smul_smul, hS, one_smul]

end Assembly

end

end LTIntRelease.LTInt.Ch3
