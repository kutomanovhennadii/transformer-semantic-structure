/- Auxiliary lemmas for Proposition 613: derivatives of matrices by entries, the derivative of the inverse
matrix, and the projector onto the row space for full row rank. They are not statements of the paper. -/
import LTIntRelease.Chapter06.Section04.Definitions
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Data.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

namespace LTIntRelease.LTInt.Ch6
open scoped Topology
open Finset Filter Support
noncomputable section

section Entries
variable {a b c m : Type*} [Fintype a] [Fintype b] [Fintype c] [Fintype m] [DecidableEq m]
  {s : Set ℝ} {x : ℝ}

omit [Fintype a] [Fintype c] in
theorem entry_mul {F : ℝ → Matrix a b ℝ} {G : ℝ → Matrix b c ℝ} {F' : Matrix a b ℝ} {G' : Matrix b c ℝ}
    (hF : ∀ i j, HasDerivWithinAt (fun t => F t i j) (F' i j) s x)
    (hG : ∀ i j, HasDerivWithinAt (fun t => G t i j) (G' i j) s x) (i : a) (j : c) :
    HasDerivWithinAt (fun t => (F t * G t) i j) ((F' * G x + F x * G') i j) s x := by
  have h : HasDerivWithinAt (fun t => ∑ k, F t i k * G t k j)
      (∑ k, (F' i k * G x k j + F x i k * G' k j)) s x :=
    HasDerivWithinAt.sum fun k _ => (hF i k).mul (hG k j)
  have e : (F' * G x + F x * G') i j = ∑ k, (F' i k * G x k j + F x i k * G' k j) := by
    rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply, sum_add_distrib]
  rw [e]
  exact h

theorem det_differentiable {F : ℝ → Matrix m m ℝ}
    (hF : ∀ i j, DifferentiableWithinAt ℝ (fun t => F t i j) s x) :
    DifferentiableWithinAt ℝ (fun t => (F t).det) s x := by
  have h : (fun t => (F t).det) = fun t => ∑ σ : Equiv.Perm m,
      (((Equiv.Perm.sign σ : ℤˣ) : ℤ) : ℝ) * ∏ i, F t (σ i) i := funext fun t => Matrix.det_apply' _
  rw [h]
  exact DifferentiableWithinAt.sum fun σ _ =>
    (DifferentiableWithinAt.finset_prod fun i _ => hF _ _).const_mul _

/-- The derivative of the inverse matrix. -/
theorem entry_inv {F : ℝ → Matrix m m ℝ} {F' : Matrix m m ℝ} (hx : x ∈ s)
    (hu : UniqueDiffWithinAt ℝ s x) (hF : ∀ i j, HasDerivWithinAt (fun t => F t i j) (F' i j) s x)
    (hd : (F x).det ≠ 0) (i j : m) :
    HasDerivWithinAt (fun t => (F t)⁻¹ i j) ((-((F x)⁻¹ * F' * (F x)⁻¹)) i j) s x := by
  have hF1 : ∀ i j, DifferentiableWithinAt ℝ (fun t => F t i j) s x :=
    fun i j => (hF i j).differentiableWithinAt
  have hdet := det_differentiable hF1
  have hinv : ∀ i j, DifferentiableWithinAt ℝ (fun t => (F t)⁻¹ i j) s x := by
    intro i j
    have h : (fun t => (F t)⁻¹ i j) =
        fun t => (F t).det⁻¹ * ((F t).updateRow j (Pi.single i 1)).det := by
      funext t
      rw [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul, Matrix.adjugate_apply]
    rw [h]
    refine (hdet.inv hd).mul (det_differentiable fun k l => ?_)
    by_cases hk : k = j
    · subst hk
      simp only [Matrix.updateRow_self]
      exact differentiableWithinAt_const _
    · simp only [Matrix.updateRow_ne hk]
      exact hF1 k l
  obtain ⟨K', hK'⟩ : ∃ K' : Matrix m m ℝ, ∀ i j, K' i j = derivWithin (fun t => (F t)⁻¹ i j) s x :=
    ⟨Matrix.of fun i j => derivWithin (fun t => (F t)⁻¹ i j) s x, fun _ _ => rfl⟩
  have h1 : ∀ i j, HasDerivWithinAt (fun t => (F t)⁻¹ i j) (K' i j) s x := by
    intro i j
    rw [hK']
    exact (hinv i j).hasDerivWithinAt
  have hev : ∀ᶠ t in 𝓝[s] x, (F t).det ≠ 0 :=
    hdet.continuousWithinAt.tendsto.eventually (isOpen_ne.mem_nhds hd)
  have h2 : F' * (F x)⁻¹ + F x * K' = 0 := by
    ext k l
    refine hu.eq_deriv s (entry_mul hF h1 k l) ?_
    have h3 : HasDerivWithinAt (fun _ : ℝ => (1 : Matrix m m ℝ) k l) 0 s x :=
      hasDerivWithinAt_const _ _ _
    refine h3.congr_of_eventuallyEq_of_mem ?_ hx
    filter_upwards [hev] with t ht
    rw [Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 ht)]
  have h4 : K' = -((F x)⁻¹ * F' * (F x)⁻¹) := by
    have h5 : (F x)⁻¹ * (F' * (F x)⁻¹ + F x * K') = 0 := by rw [h2, Matrix.mul_zero]
    rw [Matrix.mul_add, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hd), Matrix.one_mul] at h5
    exact eq_neg_of_add_eq_zero_right h5
  rw [← h4]
  exact h1 i j

theorem det_of_rank {M : Matrix m m ℝ} (h : M.rank = Fintype.card m) : M.det ≠ 0 := by
  intro h0
  obtain ⟨v, hv, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
  have h1 := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
  have h2 : Module.finrank ℝ (LinearMap.range M.mulVecLin) = Fintype.card m := h
  rw [h2, Module.finrank_fintype_fun_eq_card] at h1
  have h3 : Module.finrank ℝ (LinearMap.ker M.mulVecLin) = 0 := by omega
  exact hv ((Submodule.eq_bot_iff _).1 (Submodule.finrank_eq_zero.1 h3) v (LinearMap.mem_ker.2 hv0))

end Entries

section FullRow
variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]

theorem gram_det_of_rank {H : Matrix m n ℝ} (h : H.rank = Fintype.card m) :
    (H * H.transpose).det ≠ 0 :=
  det_of_rank ((Matrix.rank_self_mul_transpose H).trans h)

theorem rank_of_gram_det {H : Matrix m n ℝ} (h : (H * H.transpose).det ≠ 0) :
    H.rank = Fintype.card m := by
  rw [← Matrix.rank_self_mul_transpose H]
  exact Matrix.rank_of_isUnit _ ((Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 h))

theorem gram_inv_symm (H : Matrix m n ℝ) :
    ((H * H.transpose)⁻¹).transpose = (H * H.transpose)⁻¹ := by
  rw [Matrix.transpose_nonsing_inv, Matrix.transpose_mul, Matrix.transpose_transpose]

/-- `H⁺ = H* (H H*)⁻¹` for full row rank. -/
theorem pinv_full_row {H : Matrix m n ℝ} (h : (H * H.transpose).det ≠ 0) :
    pinv H = H.transpose * (H * H.transpose)⁻¹ := by
  have hu : IsUnit (H * H.transpose).det := isUnit_iff_ne_zero.2 h
  have h1 : H * (H.transpose * (H * H.transpose)⁻¹) = 1 := by
    rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hu]
  refine pseudoinverse_unique (pinv_spec H) ⟨?_, ?_, ?_, ?_⟩
  · rw [h1, Matrix.one_mul]
  · rw [Matrix.mul_assoc, h1, Matrix.mul_one]
  · rw [h1, Matrix.transpose_one]
  · rw [Matrix.transpose_mul, Matrix.transpose_mul, gram_inv_symm, Matrix.transpose_transpose,
      Matrix.mul_assoc]

/-- The trace of the projector onto the row space is the number of rows. -/
theorem trace_rowProjector {H : Matrix m n ℝ} (h : (H * H.transpose).det ≠ 0) :
    (rowProjector H).trace = Fintype.card m := by
  have hu : IsUnit (H * H.transpose).det := isUnit_iff_ne_zero.2 h
  unfold rowProjector
  rw [Matrix.trace_mul_comm, pinv_full_row h, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hu,
    Matrix.trace_one]

/-- The derivative of the projector onto the row space. -/
theorem rowProjector_deriv [DecidableEq n] {H B : Matrix m n ℝ} (hd : (H * H.transpose).det ≠ 0)
    {T : ℝ → Matrix m n ℝ} (h0 : T 0 = H)
    (hT : ∀ i j, HasDerivWithinAt (fun δ => T δ i j) (B i j) (Set.Ici 0) 0) :
    (∀ᶠ δ in 𝓝[Set.Ici 0] 0, (T δ * (T δ).transpose).det ≠ 0) ∧
    ∀ i j, HasDerivWithinAt (fun δ => rowProjector (T δ) i j)
      ((pinv H * B * (1 - rowProjector H) +
        (1 - rowProjector H) * B.transpose * (pinv H).transpose : Matrix n n ℝ) i j) (Set.Ici 0) 0 := by
  have hx : (0 : ℝ) ∈ Set.Ici (0 : ℝ) := Set.mem_Ici.2 le_rfl
  have hu : UniqueDiffWithinAt ℝ (Set.Ici (0 : ℝ)) 0 := uniqueDiffOn_Ici 0 0 hx
  have hTt : ∀ i j, HasDerivWithinAt (fun δ => (T δ).transpose i j) (B.transpose i j) (Set.Ici 0) 0 :=
    fun i j => hT j i
  have hG := entry_mul hT hTt
  have hd0 : (T 0 * (T 0).transpose).det ≠ 0 := by rw [h0]; exact hd
  have hK := entry_inv hx hu hG hd0
  have hev : ∀ᶠ δ in 𝓝[Set.Ici 0] 0, (T δ * (T δ).transpose).det ≠ 0 :=
    (det_differentiable fun i j => (hG i j).differentiableWithinAt).continuousWithinAt.tendsto.eventually
      (isOpen_ne.mem_nhds hd0)
  refine ⟨hev, fun i j => ?_⟩
  have hP := entry_mul (entry_mul hTt hK) hT i j
  have hPe : ∀ δ, (T δ * (T δ).transpose).det ≠ 0 → rowProjector (T δ) =
      (T δ).transpose * (T δ * (T δ).transpose)⁻¹ * T δ := fun δ h => by
    unfold rowProjector
    rw [pinv_full_row h]
  have h1 := hP.congr_of_eventuallyEq_of_mem
    (hev.mono fun δ h => (congrFun (congrFun (hPe δ h) i) j : rowProjector (T δ) i j = _)) hx
  refine h1.congr_deriv (congrFun (congrFun ?_ i) j)
  rw [h0]
  unfold rowProjector
  rw [pinv_full_row hd, Matrix.transpose_mul, Matrix.transpose_transpose, gram_inv_symm]
  generalize (H * H.transpose)⁻¹ = K
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
    Matrix.one_mul, Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]
  abel

/-- The derivative of the accessibility. -/
theorem accessibility_deriv [DecidableEq n] {P : ℝ → Matrix n n ℝ} {X PS : Matrix n n ℝ}
    (hs : PS.transpose = PS)
    (hP : ∀ i j, HasDerivWithinAt (fun δ => P δ i j) ((X + X.transpose) i j) (Set.Ici 0) 0) :
    HasDerivWithinAt (fun δ => accessibility (P δ) PS) (2 * (PS * X).trace) (Set.Ici 0) 0 := by
  have hc : ∀ i j, HasDerivWithinAt (fun _ : ℝ => PS i j) ((0 : Matrix n n ℝ) i j) (Set.Ici 0) 0 :=
    fun i j => hasDerivWithinAt_const _ _ _
  have h1 : HasDerivWithinAt (fun δ => ∑ i, (P δ * PS) i i)
      (∑ i, ((X + X.transpose) * PS + P 0 * (0 : Matrix n n ℝ)) i i) (Set.Ici 0) 0 :=
    HasDerivWithinAt.sum fun i _ => entry_mul hP hc i i
  have h2 : ∑ i, ((X + X.transpose) * PS + P 0 * (0 : Matrix n n ℝ)) i i = 2 * (PS * X).trace := by
    show ((X + X.transpose) * PS + P 0 * (0 : Matrix n n ℝ)).trace = _
    have h3 : (X.transpose * PS).trace = (PS * X).trace := by
      rw [← Matrix.trace_transpose, Matrix.transpose_mul, Matrix.transpose_transpose, hs]
    rw [Matrix.mul_zero, add_zero, Matrix.add_mul, Matrix.trace_add, h3, Matrix.trace_mul_comm X PS]
    ring
  rw [← h2]
  exact h1

end FullRow

end
end LTIntRelease.LTInt.Ch6
