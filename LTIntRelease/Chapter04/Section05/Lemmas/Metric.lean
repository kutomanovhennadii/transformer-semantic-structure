/- Auxiliary lemmas for the proofs of Section 4.5 of the paper (Lemma 397, Theorem 401, items on the
relative space and the response operator). They are not statements of the paper; the statements are in
`Section05.lean`. -/
import LTIntRelease.Chapter04.Section05.Definitions

namespace LTIntRelease.LTInt.Ch4
open Finset
open scoped Matrix
noncomputable section

/-! ### Orthogonal projectors and the projector `Y⁺ Y` -/

section Projectors

variable {n : Type*} [Fintype n] [DecidableEq n]

theorem orthProj_mul_eq_of_ker {A B : Matrix n n ℝ} (hA : IsOrthProj A)
    (h : ∀ v, A *ᵥ v = 0 → B *ᵥ v = 0) : B = B * A := by
  have h0 : B * (1 - A) = 0 := by
    apply Matrix.ext_of_mulVec_single
    intro j
    rw [Matrix.zero_mulVec, ← Matrix.mulVec_mulVec]
    apply h
    rw [Matrix.mulVec_mulVec, Matrix.mul_sub, Matrix.mul_one, hA.2, sub_self, Matrix.zero_mulVec]
  rw [Matrix.mul_sub, Matrix.mul_one] at h0
  exact sub_eq_zero.1 h0

/-- Two orthogonal projectors with the same kernel are equal. -/
theorem orthProj_eq_of_ker {A B : Matrix n n ℝ} (hA : IsOrthProj A) (hB : IsOrthProj B)
    (h : ∀ v, A *ᵥ v = 0 ↔ B *ᵥ v = 0) : A = B := by
  have h1 := orthProj_mul_eq_of_ker hA (fun v => (h v).1)
  have h2 := orthProj_mul_eq_of_ker hB (fun v => (h v).2)
  have h3 : B = A * B := by
    have := congrArg Matrix.transpose h1
    rwa [Matrix.transpose_mul, hA.1, hB.1] at this
  exact h2.trans h3.symm

variable {m : Type*} [Fintype m]

theorem pinv_mul_isOrthProj (Y : Matrix m n ℝ) : IsOrthProj (Support.pinv Y * Y) := by
  have h := Support.pinv_spec Y
  refine ⟨h.domain_symm, ?_⟩
  calc Support.pinv Y * Y * (Support.pinv Y * Y)
      = (Support.pinv Y * Y * Support.pinv Y) * Y := by simp only [Matrix.mul_assoc]
    _ = Support.pinv Y * Y := by rw [h.right]

theorem pinv_mul_mulVec_eq_zero_iff (Y : Matrix m n ℝ) (v : n → ℝ) :
    (Support.pinv Y * Y) *ᵥ v = 0 ↔ Y *ᵥ v = 0 := by
  have h := Support.pinv_spec Y
  constructor
  · intro hv
    have e : Y *ᵥ ((Support.pinv Y * Y) *ᵥ v) = Y *ᵥ v := by
      rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, h.left]
    rw [hv, Matrix.mulVec_zero] at e
    exact e.symm
  · intro hv
    rw [← Matrix.mulVec_mulVec, hv, Matrix.mulVec_zero]

end Projectors

section Relative

variable {ι n : Type*} [Fintype ι] [Fintype n] [DecidableEq n]

theorem relativeProj_isOrthProj (Y : Matrix ι n ℝ) : IsOrthProj (relativeProj Y) :=
  pinv_mul_isOrthProj Y

theorem relativeProj_mul_transpose (Y : Matrix ι n ℝ) : relativeProj Y * Yᵀ = Yᵀ := by
  have h := Support.pinv_spec Y
  have h1 : (relativeProj Y)ᵀ = relativeProj Y := (relativeProj_isOrthProj Y).1
  calc relativeProj Y * Yᵀ = (relativeProj Y)ᵀ * Yᵀ := by rw [h1]
    _ = (Y * relativeProj Y)ᵀ := (Matrix.transpose_mul _ _).symm
    _ = Yᵀ := by
        unfold relativeProj
        rw [← Matrix.mul_assoc, h.left]

theorem relativeProj_eq_transpose_mul (Y : Matrix ι n ℝ) :
    relativeProj Y = Yᵀ * (Support.pinv Y)ᵀ := by
  have h1 : (relativeProj Y)ᵀ = relativeProj Y := (relativeProj_isOrthProj Y).1
  calc relativeProj Y = (relativeProj Y)ᵀ := h1.symm
    _ = Yᵀ * (Support.pinv Y)ᵀ := by
        unfold relativeProj
        rw [Matrix.transpose_mul]

theorem relativeProj_mulVec_of_mem {Y : Matrix ι n ℝ} {f : n → ℝ} (hf : f ∈ relativeSpace Y) :
    relativeProj Y *ᵥ f = f := by
  obtain ⟨z, rfl⟩ := hf
  rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, relativeProj_mul_transpose]

theorem eq_zero_of_mem_relativeSpace {Y : Matrix ι n ℝ} {f : n → ℝ} (hf : f ∈ relativeSpace Y)
    (h : Y *ᵥ f = 0) : f = 0 := by
  obtain ⟨z, rfl⟩ := hf
  rw [Matrix.mulVecLin_apply] at h ⊢
  have e : z ⬝ᵥ (Y *ᵥ (Yᵀ *ᵥ z)) = (Yᵀ *ᵥ z) ⬝ᵥ (Yᵀ *ᵥ z) := by
    rw [Matrix.dotProduct_mulVec z Y (Yᵀ *ᵥ z), ← Matrix.mulVec_transpose Y z]
  rw [h, dotProduct_zero] at e
  exact dotProduct_self_eq_zero.1 e.symm

/-- The rows of `S` lie in the denominator `D₀`: then `S (id - P₀) = 0`. -/
theorem rows_mul_eq_self {S : Matrix ι n ℝ} {P0 : Matrix n n ℝ} (hP0 : IsOrthProj P0)
    (hS : ∀ i, (fun j => S i j) ∈ LinearMap.range P0.mulVecLin) : S * P0 = S := by
  ext i j
  obtain ⟨z, hz⟩ := hS i
  have e1 : (fun j => S i j) = P0 *ᵥ z := by rw [← hz, Matrix.mulVecLin_apply]
  have e2 : (S * P0) i = (fun j => S i j) ᵥ* P0 := by
    ext j
    simp [Matrix.mul_apply, Matrix.vecMul, dotProduct]
  have e3 : (fun j => S i j) ᵥ* P0 = P0ᵀ *ᵥ (fun j => S i j) := (Matrix.mulVec_transpose _ _).symm
  have e4 : P0ᵀ *ᵥ (fun j => S i j) = (fun j => S i j) := by
    rw [hP0.1, e1, Matrix.mulVec_mulVec, hP0.2]
  have := congrFun (e2.trans (e3.trans e4)) j
  simpa using this

theorem remainderTable_add_of_rows {X S : Matrix ι n ℝ} {P0 : Matrix n n ℝ} (A : Matrix ι ι ℝ)
    (hP0 : IsOrthProj P0) (hS : ∀ i, (fun j => S i j) ∈ LinearMap.range P0.mulVecLin) :
    remainderTable (A * X + S) P0 = A * remainderTable X P0 := by
  have h := rows_mul_eq_self hP0 hS
  unfold remainderTable
  rw [Matrix.add_mul, ← Matrix.mul_assoc, Matrix.mul_sub S 1 P0, Matrix.mul_one, h, sub_self, add_zero]

end Relative

/-! ### Lemma 397 -/

section Transport

variable {ι n : Type*} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n]

theorem relativeSpace_mul_unit {A : Matrix ι ι ℝ} (hA : IsUnit A) (Y : Matrix ι n ℝ) :
    relativeSpace (A * Y) = relativeSpace Y := by
  have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).1 hA
  have hl : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A hdet
  ext f
  constructor
  · rintro ⟨z, rfl⟩
    refine ⟨Aᵀ *ᵥ z, ?_⟩
    rw [Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, Matrix.transpose_mul]
  · rintro ⟨z, rfl⟩
    refine ⟨(A⁻¹)ᵀ *ᵥ z, ?_⟩
    rw [Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, Matrix.transpose_mul,
      Matrix.mul_assoc, ← Matrix.transpose_mul, hl, Matrix.transpose_one, Matrix.mul_one]

theorem relativeProj_mul_unit {A : Matrix ι ι ℝ} (hA : IsUnit A) (Y : Matrix ι n ℝ) :
    relativeProj (A * Y) = relativeProj Y := by
  have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).1 hA
  have hl : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A hdet
  have hr : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A hdet
  apply orthProj_eq_of_ker (relativeProj_isOrthProj _) (relativeProj_isOrthProj _)
  intro v
  unfold relativeProj
  rw [pinv_mul_mulVec_eq_zero_iff, pinv_mul_mulVec_eq_zero_iff, ← Matrix.mulVec_mulVec]
  constructor
  · intro h
    calc Y *ᵥ v = (A⁻¹ * A) *ᵥ (Y *ᵥ v) := by rw [hl, Matrix.one_mulVec]
      _ = A⁻¹ *ᵥ (A *ᵥ (Y *ᵥ v)) := (Matrix.mulVec_mulVec _ _ _).symm
      _ = 0 := by rw [h, Matrix.mulVec_zero]
  · intro h
    rw [h, Matrix.mulVec_zero]

end Transport

end
end LTIntRelease.LTInt.Ch4
