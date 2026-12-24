/- Auxiliary lemmas for the proofs of Section 4.5 of the paper (Theorem 401, the algebraic items 1
to 6). They are not statements of the paper; the statements are in `Section05.lean`. -/
import LTIntRelease.Chapter04.Section05.Lemmas.Metric

namespace LTIntRelease.LTInt.Ch4
open Finset
open scoped Matrix
noncomputable section

section Algebra

variable {ι n o σ : Type*} [Fintype ι] [Fintype n] [DecidableEq n] [Fintype o] [DecidableEq o]
  [Fintype σ]

theorem sqrt_transpose {G : Matrix o o ℝ} (hG : G.PosSemidef) : (hG.sqrt)ᵀ = hG.sqrt := by
  have h : (hG.sqrt)ᴴ = hG.sqrt := hG.posSemidef_sqrt.1.eq
  rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at h

theorem sqrt_transpose_mul_self {G : Matrix o o ℝ} (hG : G.PosSemidef) :
    (hG.sqrt)ᵀ * hG.sqrt = G := by
  rw [sqrt_transpose]
  exact hG.sqrt_mul_self

theorem gram_apply {a : Type*} [Fintype a] (M : Matrix a n ℝ) (j k : n) :
    (Mᵀ * M) j k = ∑ i, M i j * M i k := by
  simp [Matrix.mul_apply]

theorem sqrtJ_gram {G : Matrix o o ℝ} (hG : G.PosSemidef) (J : Matrix o ι ℝ) (X : Matrix ι n ℝ) :
    (hG.sqrt * J * X)ᵀ * (hG.sqrt * J * X) = Xᵀ * (Jᵀ * G * J) * X := by
  have h := sqrt_transpose_mul_self hG
  calc (hG.sqrt * J * X)ᵀ * (hG.sqrt * J * X)
      = Xᵀ * (Jᵀ * ((hG.sqrt)ᵀ * hG.sqrt) * J) * X := by
        simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    _ = Xᵀ * (Jᵀ * G * J) * X := by rw [h]

theorem responseMat_gram (w : σ → ℝ) (hw : ∀ s, 0 ≤ w s) (G : σ → Matrix o o ℝ)
    (hG : ∀ s, (G s).PosSemidef) (J : σ → Matrix o ι ℝ) (X : Matrix ι n ℝ) :
    (responseMat w G hG J X)ᵀ * responseMat w G hG J X =
      ∑ s, w s • (Xᵀ * ((J s)ᵀ * G s * J s) * X) := by
  ext j k
  have key : ∀ s, ∑ o', responseMat w G hG J X (s, o') j * responseMat w G hG J X (s, o') k =
      w s * (Xᵀ * ((J s)ᵀ * G s * J s) * X) j k := by
    intro s
    rw [← sqrtJ_gram (hG s) (J s) X, gram_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun o' _ => ?_
    simp only [responseMat, Matrix.of_apply]
    calc Real.sqrt (w s) * ((hG s).sqrt * J s * X) o' j *
          (Real.sqrt (w s) * ((hG s).sqrt * J s * X) o' k)
        = (Real.sqrt (w s) * Real.sqrt (w s)) *
            (((hG s).sqrt * J s * X) o' j * ((hG s).sqrt * J s * X) o' k) := by ring
      _ = _ := by rw [Real.mul_self_sqrt (hw s)]
  rw [gram_apply, Fintype.sum_prod_type, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [key s]
  simp [Matrix.smul_apply]

theorem sensitivityForm_eq {m : Type*} [Fintype m] (L : Matrix m n ℝ) {PB : Matrix n n ℝ}
    (hPB : PBᵀ = PB) : sensitivityForm L PB = PB * (Lᵀ * L) * PB := by
  unfold sensitivityForm
  rw [Matrix.transpose_mul, hPB]
  simp only [Matrix.mul_assoc]

theorem sensitivityForm_formula (w : σ → ℝ) (hw : ∀ s, 0 ≤ w s) (G : σ → Matrix o o ℝ)
    (hG : ∀ s, (G s).PosSemidef) (J : σ → Matrix o ι ℝ) (X : Matrix ι n ℝ) {PB : Matrix n n ℝ}
    (hPB : PBᵀ = PB) :
    sensitivityForm (responseMat w G hG J X) PB =
      PB * Xᵀ * (∑ s, w s • ((J s)ᵀ * G s * J s)) * X * PB := by
  rw [sensitivityForm_eq _ hPB, responseMat_gram w hw G hG J X]
  simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]

theorem sensitivityForm_sum (w : σ → ℝ) (hw : ∀ s, 0 ≤ w s) (G : σ → Matrix o o ℝ)
    (hG : ∀ s, (G s).PosSemidef) (J : σ → Matrix o ι ℝ) (X : Matrix ι n ℝ) {PB : Matrix n n ℝ}
    (hPB : PBᵀ = PB) :
    sensitivityForm (responseMat w G hG J X) PB =
      ∑ s, w s • ((J s * X * PB)ᵀ * G s * (J s * X * PB)) := by
  rw [sensitivityForm_eq _ hPB, responseMat_gram w hw G hG J X]
  simp only [Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.transpose_mul, hPB, Matrix.mul_assoc]

/-- Item 3 of Theorem 401, the algebraic part: the form is unchanged when the data are transported
by `J' A = T J`, `T^T G' T = G` and `X' P_B = A X P_B`. -/
theorem sensitivityForm_transport {o' : Type*} [Fintype o'] [DecidableEq o'] (w : σ → ℝ)
    (hw : ∀ s, 0 ≤ w s) (G : σ → Matrix o o ℝ) (hG : ∀ s, (G s).PosSemidef)
    (J : σ → Matrix o ι ℝ) (X : Matrix ι n ℝ) (G' : σ → Matrix o' o' ℝ)
    (hG' : ∀ s, (G' s).PosSemidef) (J' : σ → Matrix o' ι ℝ) (X' : Matrix ι n ℝ)
    (A : Matrix ι ι ℝ) (T : σ → Matrix o' o ℝ) {PB : Matrix n n ℝ} (hPB : PBᵀ = PB)
    (hX' : X' * PB = A * X * PB) (hJ : ∀ s, J' s * A = T s * J s)
    (hT : ∀ s, (T s)ᵀ * G' s * T s = G s) :
    sensitivityForm (responseMat w G' hG' J' X') PB =
      sensitivityForm (responseMat w G hG J X) PB := by
  rw [sensitivityForm_sum w hw G' hG' J' X' hPB, sensitivityForm_sum w hw G hG J X hPB]
  refine Finset.sum_congr rfl fun s _ => ?_
  have h1 : J' s * X' * PB = T s * (J s * X * PB) := by
    calc J' s * X' * PB = J' s * (X' * PB) := Matrix.mul_assoc _ _ _
      _ = J' s * (A * X * PB) := by rw [hX']
      _ = (J' s * A) * X * PB := by simp only [Matrix.mul_assoc]
      _ = T s * (J s * X * PB) := by rw [hJ s]; simp only [Matrix.mul_assoc]
  rw [h1]
  congr 1
  calc (T s * (J s * X * PB))ᵀ * G' s * (T s * (J s * X * PB))
      = (J s * X * PB)ᵀ * ((T s)ᵀ * G' s * T s) * (J s * X * PB) := by
        simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    _ = (J s * X * PB)ᵀ * G s * (J s * X * PB) := by rw [hT s]

theorem sensitivityForm_posSemidef {m : Type*} [Fintype m] (L : Matrix m n ℝ) (PB : Matrix n n ℝ) :
    (sensitivityForm L PB).PosSemidef := by
  have := Matrix.posSemidef_conjTranspose_mul_self (L * PB)
  rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at this

theorem dot_quad (J : Matrix o ι ℝ) (G : Matrix o o ℝ) (v : ι → ℝ) :
    v ⬝ᵥ ((Jᵀ * G * J) *ᵥ v) = (J *ᵥ v) ⬝ᵥ (G *ᵥ (J *ᵥ v)) := by
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec v Jᵀ (G *ᵥ (J *ᵥ v)), Matrix.vecMul_transpose J v]

theorem dot_conj {PB : Matrix n n ℝ} (hPB : PBᵀ = PB) {f : n → ℝ} (hf : PB *ᵥ f = f)
    (X : Matrix ι n ℝ) (M : Matrix ι ι ℝ) :
    f ⬝ᵥ ((PB * Xᵀ * M * X * PB) *ᵥ f) = (X *ᵥ f) ⬝ᵥ (M *ᵥ (X *ᵥ f)) := by
  have e : (PB * Xᵀ * M * X * PB) *ᵥ f = PB *ᵥ (Xᵀ *ᵥ (M *ᵥ (X *ᵥ f))) := by
    simp only [← Matrix.mulVec_mulVec, hf]
  rw [e, Matrix.dotProduct_mulVec f PB _, ← Matrix.mulVec_transpose PB f, hPB, hf,
    Matrix.dotProduct_mulVec f Xᵀ _, Matrix.vecMul_transpose X f]

theorem dot_sum_right {κ : Type*} (t : Finset κ) (v : n → ℝ) (u : κ → n → ℝ) :
    v ⬝ᵥ (∑ s ∈ t, u s) = ∑ s ∈ t, v ⬝ᵥ u s := by
  simp only [dotProduct, Finset.sum_apply, Finset.mul_sum]
  exact Finset.sum_comm

theorem sensitivity_quad (w : σ → ℝ) (hw : ∀ s, 0 ≤ w s) (G : σ → Matrix o o ℝ)
    (hG : ∀ s, (G s).PosSemidef) (J : σ → Matrix o ι ℝ) (X : Matrix ι n ℝ) {PB : Matrix n n ℝ}
    (hPB : PBᵀ = PB) {f : n → ℝ} (hf : PB *ᵥ f = f) :
    f ⬝ᵥ ((sensitivityForm (responseMat w G hG J X) PB) *ᵥ f) =
      ∑ s, w s * ((J s *ᵥ (X *ᵥ f)) ⬝ᵥ (G s *ᵥ (J s *ᵥ (X *ᵥ f)))) := by
  classical
  have hs : (∑ s, w s • ((J s)ᵀ * G s * J s)) *ᵥ (X *ᵥ f) =
      ∑ s, (w s • ((J s)ᵀ * G s * J s)) *ᵥ (X *ᵥ f) :=
    map_sum (Matrix.mulVec.addMonoidHomLeft (X *ᵥ f)) _ _
  rw [sensitivityForm_formula w hw G hG J X hPB, dot_conj hPB hf, hs, dot_sum_right]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Matrix.smul_mulVec_assoc, dotProduct_smul, smul_eq_mul, dot_quad]

theorem sqrt_dot_self {G : Matrix o o ℝ} (hG : G.PosSemidef) (u : o → ℝ) :
    (hG.sqrt *ᵥ u) ⬝ᵥ (hG.sqrt *ᵥ u) = u ⬝ᵥ (G *ᵥ u) := by
  conv_rhs => rw [← sqrt_transpose_mul_self hG, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    Matrix.vecMul_transpose]

theorem sqrt_sum_sq {G : Matrix o o ℝ} (hG : G.PosSemidef) (u : o → ℝ) :
    ∑ i, (hG.sqrt *ᵥ u) i ^ 2 = u ⬝ᵥ (G *ᵥ u) := by
  rw [← sqrt_dot_self hG u]
  simp [dotProduct, sq]

theorem dot_nonneg_of_posSemidef {G : Matrix o o ℝ} (hG : G.PosSemidef) (u : o → ℝ) :
    0 ≤ u ⬝ᵥ (G *ᵥ u) := by
  have := hG.2 u
  simpa using this

theorem dot_eq_zero_iff {G : Matrix o o ℝ} (hG : G.PosSemidef) (u : o → ℝ) :
    u ⬝ᵥ (G *ᵥ u) = 0 ↔ G *ᵥ u = 0 := by
  have := hG.dotProduct_mulVec_zero_iff u
  simpa using this

theorem eq_zero_of_posDef {G : Matrix o o ℝ} (hG : G.PosDef) {u : o → ℝ} (h : G *ᵥ u = 0) :
    u = 0 := by
  by_contra hu
  have := hG.2 u hu
  simp [h] at this

/-- Item 4 of Theorem 401: the kernel of the form of sensitivity on the relative space. -/
theorem sensitivity_kernel (w : σ → ℝ) (hw : ∀ s, 0 < w s) (G : σ → Matrix o o ℝ)
    (hG : ∀ s, (G s).PosSemidef) (J : σ → Matrix o ι ℝ) (X : Matrix ι n ℝ) {PB : Matrix n n ℝ}
    (hPB : PBᵀ = PB) {f : n → ℝ} (hf : PB *ᵥ f = f) :
    (sensitivityForm (responseMat w G hG J X) PB) *ᵥ f = 0 ↔
      ∀ s, G s *ᵥ (J s *ᵥ (X *ᵥ f)) = 0 := by
  have hK := sensitivityForm_posSemidef (responseMat w G hG J X) PB
  have h1 : (sensitivityForm (responseMat w G hG J X) PB) *ᵥ f = 0 ↔
      f ⬝ᵥ ((sensitivityForm (responseMat w G hG J X) PB) *ᵥ f) = 0 := by
    have := hK.dotProduct_mulVec_zero_iff f
    simpa using this.symm
  rw [h1, sensitivity_quad w (fun s => (hw s).le) G hG J X hPB hf]
  have hnn : ∀ s ∈ univ, 0 ≤ w s * ((J s *ᵥ (X *ᵥ f)) ⬝ᵥ (G s *ᵥ (J s *ᵥ (X *ᵥ f)))) :=
    fun s _ => mul_nonneg (hw s).le (dot_nonneg_of_posSemidef (hG s) _)
  rw [Finset.sum_eq_zero_iff_of_nonneg hnn]
  refine forall_congr' fun s => ?_
  rw [← dot_eq_zero_iff (hG s)]
  constructor
  · intro h
    rcases mul_eq_zero.1 (h (mem_univ s)) with h0 | h0
    · exact absurd h0 (hw s).ne'
    · exact h0
  · intro h _
    rw [h, mul_zero]

end Algebra

/-! ### Remainder table and the relative space -/

section Remainder

variable {ι n : Type*} [Fintype ι] [Fintype n] [DecidableEq n]

theorem P0_mul_relativeProj {X : Matrix ι n ℝ} {P0 : Matrix n n ℝ} (hP0 : IsOrthProj P0) :
    P0 * relativeProj (remainderTable X P0) = 0 := by
  rw [relativeProj_eq_transpose_mul]
  have h : P0 * (remainderTable X P0)ᵀ = 0 := by
    unfold remainderTable
    rw [Matrix.transpose_mul, Matrix.transpose_sub, Matrix.transpose_one, hP0.1, ← Matrix.mul_assoc,
      Matrix.mul_sub, Matrix.mul_one, hP0.2, sub_self, Matrix.zero_mul]
  rw [← Matrix.mul_assoc, h, Matrix.zero_mul]

theorem rows_mul_relativeProj {X S : Matrix ι n ℝ} {P0 : Matrix n n ℝ} (hP0 : IsOrthProj P0)
    (hS : ∀ i, (fun j => S i j) ∈ LinearMap.range P0.mulVecLin) :
    S * relativeProj (remainderTable X P0) = 0 := by
  rw [← rows_mul_eq_self hP0 hS, Matrix.mul_assoc, P0_mul_relativeProj hP0, Matrix.mul_zero]

theorem affine_mul_relativeProj {X S : Matrix ι n ℝ} {P0 : Matrix n n ℝ} (A : Matrix ι ι ℝ)
    (hP0 : IsOrthProj P0) (hS : ∀ i, (fun j => S i j) ∈ LinearMap.range P0.mulVecLin) :
    (A * X + S) * relativeProj (remainderTable X P0) = A * X * relativeProj (remainderTable X P0) := by
  rw [Matrix.add_mul, rows_mul_relativeProj hP0 hS, add_zero]

theorem mulVec_eq_of_mem_relativeSpace {X : Matrix ι n ℝ} {P0 : Matrix n n ℝ} (hP0 : IsOrthProj P0)
    {f : n → ℝ} (hf : f ∈ relativeSpace (remainderTable X P0)) :
    X *ᵥ f = remainderTable X P0 *ᵥ f := by
  have h := relativeProj_mulVec_of_mem hf
  have h2 : P0 *ᵥ f = 0 := by
    rw [← h, Matrix.mulVec_mulVec, P0_mul_relativeProj hP0, Matrix.zero_mulVec]
  unfold remainderTable
  rw [← Matrix.mulVec_mulVec, Matrix.sub_mulVec, h2, Matrix.one_mulVec, sub_zero]

theorem sensitivity_pos {X : Matrix ι n ℝ} {P0 : Matrix n n ℝ} (hP0 : IsOrthProj P0)
    (Gs : Matrix ι ι ℝ) (hGs : Gs.PosDef) {f : n → ℝ}
    (hf : f ∈ relativeSpace (remainderTable X P0)) (hf0 : f ≠ 0) :
    0 < f ⬝ᵥ (relativeProj (remainderTable X P0) * Xᵀ * Gs * X *
      relativeProj (remainderTable X P0)) *ᵥ f := by
  rw [dot_conj (relativeProj_isOrthProj _).1 (relativeProj_mulVec_of_mem hf)]
  have hXf : X *ᵥ f ≠ 0 := by
    intro h0
    rw [mulVec_eq_of_mem_relativeSpace hP0 hf] at h0
    exact hf0 (eq_zero_of_mem_relativeSpace hf h0)
  have := hGs.2 (X *ᵥ f) hXf
  simpa using this

end Remainder

/-! ### Perturbation of the response operator (item 6) -/

section Perturbation

open scoped Matrix.L2OpNorm

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]

theorem sensitivityForm_perturb (L L' : Matrix m n ℝ) (PB : Matrix n n ℝ) (δ : ℝ)
    (h : ‖(L' - L) * PB‖ ≤ δ) :
    ‖sensitivityForm L' PB - sensitivityForm L PB‖ ≤ (2 * ‖L * PB‖ + δ) * δ := by
  classical
  have hL' : L' * PB = L * PB + (L' - L) * PB := by rw [Matrix.sub_mul]; abel
  have e : sensitivityForm L' PB - sensitivityForm L PB =
      (L * PB)ᵀ * ((L' - L) * PB) + ((L' - L) * PB)ᵀ * (L * PB) +
        ((L' - L) * PB)ᵀ * ((L' - L) * PB) := by
    unfold sensitivityForm
    rw [hL']
    simp only [Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add]
    abel
  have hT : ∀ M : Matrix m n ℝ, ‖Mᵀ‖ = ‖M‖ := fun M => by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact Matrix.l2_opNorm_conjTranspose M
  set A := L * PB with hA
  set D := (L' - L) * PB with hD
  have hA0 : 0 ≤ ‖A‖ := norm_nonneg _
  have hD0 : 0 ≤ ‖D‖ := norm_nonneg _
  have b1 : ‖Aᵀ * D‖ ≤ ‖A‖ * δ :=
    (Matrix.l2_opNorm_mul _ _).trans (by rw [hT]; exact mul_le_mul_of_nonneg_left h hA0)
  have b2 : ‖Dᵀ * A‖ ≤ δ * ‖A‖ :=
    (Matrix.l2_opNorm_mul _ _).trans (by rw [hT]; exact mul_le_mul_of_nonneg_right h hA0)
  have b3 : ‖Dᵀ * D‖ ≤ δ * δ :=
    (Matrix.l2_opNorm_mul _ _).trans (by
      rw [hT]; exact mul_le_mul h h hD0 (hD0.trans h))
  rw [e]
  calc ‖Aᵀ * D + Dᵀ * A + Dᵀ * D‖ ≤ ‖Aᵀ * D + Dᵀ * A‖ + ‖Dᵀ * D‖ := norm_add_le _ _
    _ ≤ ‖Aᵀ * D‖ + ‖Dᵀ * A‖ + ‖Dᵀ * D‖ := by gcongr; exact norm_add_le _ _
    _ ≤ (2 * ‖A‖ + δ) * δ := by nlinarith

end Perturbation

end
end LTIntRelease.LTInt.Ch4
