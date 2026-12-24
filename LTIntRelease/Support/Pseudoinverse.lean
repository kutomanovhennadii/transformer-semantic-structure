/- Support: the Moore-Penrose pseudoinverse of a real matrix, the Frobenius norm and the operator
norm of a rectangular matrix. -/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Hermitian

namespace LTIntRelease.LTInt.Support
open Finset
noncomputable section
universe u v w

variable {m : Type u} [Fintype m] {n : Type v} [Fintype n]

/-- `P` is the Moore-Penrose pseudoinverse of `A`. -/
structure IsPseudoinverse (A : Matrix m n ℝ) (P : Matrix n m ℝ) : Prop where
  left : A * P * A = A
  right : P * A * P = P
  range_symm : (A * P).transpose = A * P
  domain_symm : (P * A).transpose = P * A

/-- The Penrose conditions determine the pseudoinverse uniquely. -/
theorem pseudoinverse_unique {A : Matrix m n ℝ} {P Q : Matrix n m ℝ}
    (hP : IsPseudoinverse A P) (hQ : IsPseudoinverse A Q) : P = Q := by
  have h1 : A * P = A * Q := by
    calc A * P = (A * Q * A) * P := by rw [hQ.left]
      _ = (A * Q) * (A * P) := by simp only [Matrix.mul_assoc]
      _ = (A * Q).transpose * (A * P).transpose := by rw [hQ.range_symm, hP.range_symm]
      _ = (A * P * (A * Q)).transpose := (Matrix.transpose_mul _ _).symm
      _ = (A * Q).transpose := by rw [← Matrix.mul_assoc, hP.left]
      _ = A * Q := hQ.range_symm
  have h2 : P * A = Q * A := by
    calc P * A = P * (A * Q * A) := by rw [hQ.left]
      _ = (P * A) * (Q * A) := by simp only [Matrix.mul_assoc]
      _ = (P * A).transpose * (Q * A).transpose := by rw [hQ.domain_symm, hP.domain_symm]
      _ = (Q * A * (P * A)).transpose := (Matrix.transpose_mul _ _).symm
      _ = (Q * A).transpose := by
          rw [Matrix.mul_assoc Q A (P * A), ← Matrix.mul_assoc A P A, hP.left]
      _ = Q * A := hQ.domain_symm
  calc P = P * A * P := hP.right.symm
    _ = Q * A * P := by rw [h2]
    _ = Q * (A * P) := Matrix.mul_assoc _ _ _
    _ = Q * (A * Q) := by rw [h1]
    _ = Q * A * Q := (Matrix.mul_assoc _ _ _).symm
    _ = Q := hQ.right

omit [Fintype m] in
/-- The matrix of a product is the composition of the Euclidean maps. -/
theorem pseudoinverse_toEuclideanLin_mul {l : Type*} [Fintype l] [DecidableEq l] [DecidableEq n]
    (A : Matrix m n ℝ) (B : Matrix n l ℝ) :
    Matrix.toEuclideanLin (A * B) = Matrix.toEuclideanLin A ∘ₗ Matrix.toEuclideanLin B := by
  refine LinearMap.ext fun x => ?_
  simp only [LinearMap.comp_apply, Matrix.toEuclideanLin_apply, Equiv.apply_symm_apply,
    Matrix.mulVec_mulVec]

/-- A square matrix whose Euclidean map is symmetric is symmetric. -/
theorem pseudoinverse_transpose_of_isSymmetric [DecidableEq m] (M : Matrix m m ℝ)
    (h : (Matrix.toEuclideanLin M).IsSymmetric) : M.transpose = M := by
  have h1 : M.IsHermitian := Matrix.isHermitian_iff_isSymmetric.2 h
  have h2 : M.conjTranspose = M := h1
  rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at h2

set_option maxHeartbeats 1000000 in
/-- A linear map between finite-dimensional real inner product spaces has a Moore-Penrose
inverse. -/
theorem pseudoinverse_exists_map {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] (f : E →ₗ[ℝ] F) :
    ∃ g : F →ₗ[ℝ] E, f ∘ₗ g ∘ₗ f = f ∧ g ∘ₗ f ∘ₗ g = g ∧ (f ∘ₗ g).IsSymmetric ∧
      (g ∘ₗ f).IsSymmetric := by
  classical
  let K : Submodule ℝ E := LinearMap.ker f
  let f' : Kᗮ →ₗ[ℝ] F := f ∘ₗ Kᗮ.subtype
  have hinj : Function.Injective f' := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro z hz
    have hzK : (z : E) ∈ K := LinearMap.mem_ker.2 hz
    have hmem : (z : E) ∈ K ⊓ Kᗮ := ⟨hzK, z.2⟩
    rw [Submodule.inf_orthogonal_eq_bot, Submodule.mem_bot] at hmem
    exact Subtype.ext hmem
  let R : Submodule ℝ F := LinearMap.range f'
  let e : Kᗮ ≃ₗ[ℝ] R := LinearEquiv.ofInjective f' hinj
  let g : F →ₗ[ℝ] E :=
    Kᗮ.subtype ∘ₗ e.symm.toLinearMap ∘ₗ (R.orthogonalProjection : F →L[ℝ] R).toLinearMap
  have he : ∀ z : Kᗮ, ((e z : R) : F) = f (z : E) := fun z => rfl
  have hproj : ∀ x : E, f (Kᗮ.orthogonalProjection x : E) = f x := by
    intro x
    have h1 : (Kᗮ.orthogonalProjection x : E) = x - K.orthogonalProjection x :=
      Submodule.orthogonalProjection_orthogonal_val x
    have h2 : f (K.orthogonalProjection x : E) = 0 :=
      LinearMap.mem_ker.1 (K.orthogonalProjection x).2
    rw [h1, map_sub, h2, sub_zero]
  have hfg : ∀ y, f (g y) = (R.orthogonalProjection y : F) := by
    intro y
    show f ((e.symm (R.orthogonalProjection y) : Kᗮ) : E) = _
    rw [← he, e.apply_symm_apply]
  have hgf : ∀ x, g (f x) = (Kᗮ.orthogonalProjection x : E) := by
    intro x
    have hmem : f x ∈ R :=
      LinearMap.mem_range.2 ⟨⟨(Kᗮ.orthogonalProjection x : E), (Kᗮ.orthogonalProjection x).2⟩,
        hproj x⟩
    have h3 : R.orthogonalProjection (f x) = ⟨f x, hmem⟩ :=
      Submodule.orthogonalProjection_mem_subspace_eq_self (⟨f x, hmem⟩ : R)
    have h4 : e.symm ⟨f x, hmem⟩ =
        ⟨(Kᗮ.orthogonalProjection x : E), (Kᗮ.orthogonalProjection x).2⟩ := by
      rw [LinearEquiv.symm_apply_eq]
      exact Subtype.ext (by rw [he]; exact (hproj x).symm)
    show ((e.symm (R.orthogonalProjection (f x)) : Kᗮ) : E) = _
    rw [h3, h4]
  refine ⟨g, ?_, ?_, ?_, ?_⟩
  · refine LinearMap.ext fun x => ?_
    show f (g (f x)) = f x
    rw [hgf, hproj]
  · refine LinearMap.ext fun y => ?_
    show g (f (g y)) = g y
    rw [hgf]
    exact Submodule.orthogonalProjection_eq_self_iff.2 (e.symm (R.orthogonalProjection y)).2
  · intro y z
    show @inner ℝ _ _ (f (g y)) z = @inner ℝ _ _ y (f (g z))
    rw [hfg, hfg]
    exact Submodule.inner_orthogonalProjection_left_eq_right R y z
  · intro x y
    show @inner ℝ _ _ (g (f x)) y = @inner ℝ _ _ x (g (f y))
    rw [hgf, hgf]
    exact Submodule.inner_orthogonalProjection_left_eq_right Kᗮ x y

/-- Every real matrix has a Moore-Penrose pseudoinverse. -/
theorem pseudoinverse_exists (A : Matrix m n ℝ) : ∃ P : Matrix n m ℝ, IsPseudoinverse A P := by
  classical
  obtain ⟨g, h1, h2, h3, h4⟩ := pseudoinverse_exists_map (Matrix.toEuclideanLin (𝕜 := ℝ) A)
  let P : Matrix n m ℝ := (Matrix.toEuclideanLin (𝕜 := ℝ)).symm g
  have hP : Matrix.toEuclideanLin (𝕜 := ℝ) P = g := LinearEquiv.apply_symm_apply _ _
  refine ⟨P, ?_, ?_, ?_, ?_⟩
  · apply Matrix.toEuclideanLin.injective
    rw [pseudoinverse_toEuclideanLin_mul, pseudoinverse_toEuclideanLin_mul, hP,
      LinearMap.comp_assoc]
    exact h1
  · apply Matrix.toEuclideanLin.injective
    rw [pseudoinverse_toEuclideanLin_mul, pseudoinverse_toEuclideanLin_mul, hP,
      LinearMap.comp_assoc]
    exact h2
  · apply pseudoinverse_transpose_of_isSymmetric
    rw [pseudoinverse_toEuclideanLin_mul, hP]
    exact h3
  · apply pseudoinverse_transpose_of_isSymmetric
    rw [pseudoinverse_toEuclideanLin_mul, hP]
    exact h4

/-- Every real matrix has exactly one Moore-Penrose pseudoinverse. -/
theorem exists_unique_pseudoinverse (A : Matrix m n ℝ) :
    ∃! P : Matrix n m ℝ, IsPseudoinverse A P := by
  obtain ⟨P, hP⟩ := pseudoinverse_exists A
  exact ⟨P, hP, fun Q hQ => pseudoinverse_unique hQ hP⟩

/-- `A⁺`: the Moore-Penrose pseudoinverse. -/
def pinv (A : Matrix m n ℝ) : Matrix n m ℝ := (exists_unique_pseudoinverse A).choose

theorem pinv_spec (A : Matrix m n ℝ) : IsPseudoinverse A (pinv A) :=
  (exists_unique_pseudoinverse A).choose_spec.1

/-- `‖A‖_F`: the Frobenius norm. -/
def frobNorm (A : Matrix m n ℝ) : ℝ := Real.sqrt (∑ i, ∑ j, A i j ^ 2)

/-- `‖A‖_op`: the operator norm with respect to the Euclidean norms. -/
def opNorm [DecidableEq n] (A : Matrix m n ℝ) : ℝ :=
  ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin A)‖

theorem frobNorm_nonneg (A : Matrix m n ℝ) : 0 ≤ frobNorm A := Real.sqrt_nonneg _

/-- The Frobenius norm is the Euclidean norm of the vector of the entries. -/
theorem frobNorm_eq_euclidean_norm (A : Matrix m n ℝ) :
    frobNorm A = ‖(WithLp.equiv 2 (m × n → ℝ)).symm (fun p => A p.1 p.2)‖ := by
  rw [EuclideanSpace.norm_eq, frobNorm, Fintype.sum_prod_type]
  simp [Real.norm_eq_abs, sq_abs]

/-- The triangle inequality for the Frobenius norm. -/
theorem frobNorm_add_le (A B : Matrix m n ℝ) : frobNorm (A + B) ≤ frobNorm A + frobNorm B := by
  have e : (WithLp.equiv 2 (m × n → ℝ)).symm (fun p => (A + B) p.1 p.2) =
      (WithLp.equiv 2 (m × n → ℝ)).symm (fun p => A p.1 p.2) +
        (WithLp.equiv 2 (m × n → ℝ)).symm (fun p => B p.1 p.2) := by
    ext p
    simp
  rw [frobNorm_eq_euclidean_norm (A + B), frobNorm_eq_euclidean_norm A,
    frobNorm_eq_euclidean_norm B, e]
  exact norm_add_le _ _

/-- The squared Euclidean norm as a sum of squares. -/
theorem frobNorm_mul_le_norm_sq {ι : Type*} [Fintype ι] (x : EuclideanSpace ℝ ι) :
    ‖x‖ ^ 2 = ∑ i, x i ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)]
  simp [Real.norm_eq_abs, sq_abs]

/-- The operator norm bounds the squared Euclidean norm of the image of a vector. -/
theorem frobNorm_mul_le_sum_sq_mulVec {k : Type w} [Fintype k] [DecidableEq k] (B : Matrix n k ℝ)
    (y : k → ℝ) : ∑ i, (B.mulVec y i) ^ 2 ≤ opNorm B ^ 2 * ∑ j, y j ^ 2 := by
  unfold opNorm
  have h := ContinuousLinearMap.le_opNorm
    (LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin B)) ((WithLp.equiv 2 (k → ℝ)).symm y)
  have e : (LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin B))
      ((WithLp.equiv 2 (k → ℝ)).symm y) = (WithLp.equiv 2 (n → ℝ)).symm (B.mulVec y) := rfl
  rw [e] at h
  have h2 := pow_le_pow_left₀ (norm_nonneg _) h 2
  have a1 := frobNorm_mul_le_norm_sq (ι := n) ((WithLp.equiv 2 (n → ℝ)).symm (B.mulVec y))
  have a2 := frobNorm_mul_le_norm_sq (ι := k) ((WithLp.equiv 2 (k → ℝ)).symm y)
  rw [mul_pow, a1, a2] at h2
  simpa using h2

/-- One row of the product: the row `a` of `A` is sent to the row `a B` of `A B`. -/
theorem frobNorm_mul_le_row {k : Type w} [Fintype k] [DecidableEq k] (B : Matrix n k ℝ)
    (a : n → ℝ) : ∑ j, (∑ l, a l * B l j) ^ 2 ≤ opNorm B ^ 2 * ∑ l, a l ^ 2 := by
  obtain ⟨y, hy⟩ : ∃ y : k → ℝ, ∀ j, y j = ∑ l, a l * B l j :=
    ⟨fun j => ∑ l, a l * B l j, fun _ => rfl⟩
  simp_rw [← hy]
  have key : ∑ j, y j ^ 2 = ∑ l, a l * (B.mulVec y) l := by
    calc ∑ j, y j ^ 2 = ∑ j, (∑ l, a l * B l j) * y j := by
          refine Finset.sum_congr rfl (fun j _ => ?_)
          rw [sq, ← hy j]
      _ = ∑ j, ∑ l, a l * (B l j * y j) := by
          refine Finset.sum_congr rfl (fun j _ => ?_)
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl (fun l _ => ?_)
          ring
      _ = ∑ l, ∑ j, a l * (B l j * y j) := Finset.sum_comm
      _ = ∑ l, a l * (B.mulVec y) l := by
          refine Finset.sum_congr rfl (fun l _ => ?_)
          simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
  have cs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a (B.mulVec y)
  rw [← key] at cs
  have hB := frobNorm_mul_le_sum_sq_mulVec B y
  have hA0 : 0 ≤ ∑ l, a l ^ 2 := Finset.sum_nonneg (fun l _ => sq_nonneg _)
  have hS0 : 0 ≤ ∑ j, y j ^ 2 := Finset.sum_nonneg (fun j _ => sq_nonneg _)
  have h3 : (∑ j, y j ^ 2) ^ 2 ≤ (∑ l, a l ^ 2) * (opNorm B ^ 2 * ∑ j, y j ^ 2) :=
    cs.trans (mul_le_mul_of_nonneg_left hB hA0)
  rcases eq_or_lt_of_le hS0 with h0 | hpos
  · rw [← h0]
    positivity
  · refine le_of_mul_le_mul_right ?_ hpos
    calc (∑ j, y j ^ 2) * ∑ j, y j ^ 2 = (∑ j, y j ^ 2) ^ 2 := by ring
      _ ≤ (∑ l, a l ^ 2) * (opNorm B ^ 2 * ∑ j, y j ^ 2) := h3
      _ = (opNorm B ^ 2 * ∑ l, a l ^ 2) * ∑ j, y j ^ 2 := by ring

/-- `‖A B‖_F ≤ ‖A‖_F ‖B‖_op`. -/
theorem frobNorm_mul_le {k : Type w} [Fintype k] [DecidableEq k] (A : Matrix m n ℝ)
    (B : Matrix n k ℝ) : frobNorm (A * B) ≤ frobNorm A * opNorm B := by
  have hop : 0 ≤ opNorm B := norm_nonneg _
  have hmain : ∑ i, ∑ j, (A * B) i j ^ 2 ≤ opNorm B ^ 2 * ∑ i, ∑ l, A i l ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum (fun i _ => ?_)
    have := frobNorm_mul_le_row B (A i)
    simp only [Matrix.mul_apply]
    exact this
  unfold frobNorm
  calc Real.sqrt (∑ i, ∑ j, (A * B) i j ^ 2)
      ≤ Real.sqrt (opNorm B ^ 2 * ∑ i, ∑ l, A i l ^ 2) := Real.sqrt_le_sqrt hmain
    _ = Real.sqrt (∑ i, ∑ l, A i l ^ 2) * opNorm B := by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hop]
        ring

/-- `A A⁺ B = B` exactly when the image of `B` lies in the image of `A`. -/
theorem pinv_covers_iff {k : Type w} [Fintype k] [DecidableEq m] (A : Matrix m n ℝ)
    (B : Matrix m k ℝ) : (1 - A * pinv A) * B = 0 ↔
      LinearMap.range B.mulVecLin ≤ LinearMap.range A.mulVecLin := by
  classical
  have hl := (pinv_spec A).left
  constructor
  · intro h
    have h' : B - A * pinv A * B = 0 := by
      rw [Matrix.sub_mul, Matrix.one_mul] at h
      exact h
    have hB : B = A * pinv A * B := sub_eq_zero.1 h'
    rintro _ ⟨x, rfl⟩
    refine ⟨Matrix.mulVec (pinv A * B) x, ?_⟩
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec]
    rw [← Matrix.mul_assoc, ← hB]
  · intro h
    have key : ∀ x : k → ℝ, Matrix.mulVec ((1 - A * pinv A) * B) x = 0 := by
      intro x
      obtain ⟨y, hy⟩ := h (LinearMap.mem_range_self B.mulVecLin x)
      simp only [Matrix.mulVecLin_apply] at hy
      rw [← Matrix.mulVec_mulVec, ← hy, Matrix.sub_mulVec, Matrix.one_mulVec,
        Matrix.mulVec_mulVec, hl, sub_self]
    exact Matrix.ext_of_mulVec_single fun j => by rw [key, Matrix.zero_mulVec]

end
end LTIntRelease.LTInt.Support
