/- Helper lemmas of Section 5.6 (Theorems 503, 509, Proposition 512, Theorem 513): the Hilbert-Schmidt
norm of an operator between finite-dimensional Hilbert spaces. -/
import LTIntRelease.Chapter05.Section06.Operators

namespace LTIntRelease.LTInt.Ch5
open scoped InnerProductSpace
open Finset
noncomputable section

section HS
variable {F G K : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K] [FiniteDimensional ℝ K]

theorem strong_hs_nonneg (T : F →ₗ[ℝ] G) : 0 ≤ hsNorm T := Real.sqrt_nonneg _

/-- `∑_k ‖T s_k‖²` for an orthonormal basis `s` equals `∑_m ‖T^* c_m‖²` (the same for all bases). -/
theorem strong_sum_sq_adj (T : F →ₗ[ℝ] G) {κ : Type*} [Fintype κ] (s : OrthonormalBasis κ ℝ F) :
    ∑ k, ‖T (s k)‖ ^ 2 = ∑ m, ‖LinearMap.adjoint T (stdOrthonormalBasis ℝ G m)‖ ^ 2 := by
  have h1 : ∀ k, ‖T (s k)‖ ^ 2 =
      ∑ m, ⟪LinearMap.adjoint T (stdOrthonormalBasis ℝ G m), s k⟫_ℝ ^ 2 := by
    intro k
    rw [← (stdOrthonormalBasis ℝ G).sum_sq_norm_inner (T (s k))]
    refine Finset.sum_congr rfl (fun m _ => ?_)
    rw [LinearMap.adjoint_inner_left, Real.norm_eq_abs, sq_abs]
  rw [Finset.sum_congr rfl (fun k _ => h1 k), Finset.sum_comm]
  refine Finset.sum_congr rfl (fun m _ => ?_)
  rw [← s.sum_sq_norm_inner (LinearMap.adjoint T (stdOrthonormalBasis ℝ G m))]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [Real.norm_eq_abs, sq_abs, real_inner_comm]

/-- The squared Hilbert--Schmidt norm is the sum over any orthonormal basis. -/
theorem strong_hs_sq_basis (T : F →ₗ[ℝ] G) {κ : Type*} [Fintype κ] (s : OrthonormalBasis κ ℝ F) :
    hsNorm T ^ 2 = ∑ k, ‖T (s k)‖ ^ 2 := by
  unfold hsNorm
  rw [Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _)),
    strong_sum_sq_adj T (stdOrthonormalBasis ℝ F), strong_sum_sq_adj T s]

theorem strong_hs_adjoint (T : F →ₗ[ℝ] G) : hsNorm (LinearMap.adjoint T) = hsNorm T := by
  unfold hsNorm
  congr 1
  exact (strong_sum_sq_adj T (stdOrthonormalBasis ℝ F)).symm

theorem strong_norm_le_hs (T : F →ₗ[ℝ] G) (f : F) : ‖T f‖ ≤ hsNorm T * ‖f‖ := by
  have hf : T f = ∑ i, ⟪stdOrthonormalBasis ℝ F i, f⟫_ℝ • T (stdOrthonormalBasis ℝ F i) := by
    conv_lhs => rw [← (stdOrthonormalBasis ℝ F).sum_repr' f]
    simp only [map_sum, map_smul]
  have hnorm : ‖f‖ = Real.sqrt (∑ i, ⟪stdOrthonormalBasis ℝ F i, f⟫_ℝ ^ 2) := by
    have := (stdOrthonormalBasis ℝ F).sum_sq_norm_inner f
    simp only [Real.norm_eq_abs, sq_abs] at this
    rw [this, Real.sqrt_sq (norm_nonneg _)]
  calc ‖T f‖ = ‖∑ i, ⟪stdOrthonormalBasis ℝ F i, f⟫_ℝ • T (stdOrthonormalBasis ℝ F i)‖ := by
        rw [← hf]
    _ ≤ ∑ i, ‖⟪stdOrthonormalBasis ℝ F i, f⟫_ℝ • T (stdOrthonormalBasis ℝ F i)‖ := norm_sum_le _ _
    _ = ∑ i, |⟪stdOrthonormalBasis ℝ F i, f⟫_ℝ| * ‖T (stdOrthonormalBasis ℝ F i)‖ := by
        simp only [norm_smul, Real.norm_eq_abs]
    _ ≤ Real.sqrt (∑ i, |⟪stdOrthonormalBasis ℝ F i, f⟫_ℝ| ^ 2) *
          Real.sqrt (∑ i, ‖T (stdOrthonormalBasis ℝ F i)‖ ^ 2) :=
        Real.sum_mul_le_sqrt_mul_sqrt _ _ _
    _ = hsNorm T * ‖f‖ := by
        simp only [sq_abs]
        rw [hnorm]
        unfold hsNorm
        ring

theorem strong_norm_le_linOpNorm (T : F →ₗ[ℝ] G) (f : F) : ‖T f‖ ≤ linOpNorm T * ‖f‖ :=
  (LinearMap.toContinuousLinearMap T).le_opNorm f

theorem strong_linOpNorm_nonneg (T : F →ₗ[ℝ] G) : 0 ≤ linOpNorm T := norm_nonneg _

theorem strong_linOpNorm_le_of_bound (T : F →ₗ[ℝ] G) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ f, ‖T f‖ ≤ c * ‖f‖) : linOpNorm T ≤ c :=
  ContinuousLinearMap.opNorm_le_bound _ hc h

/-- Minkowski's inequality in `ℓ²`. -/
theorem strong_sqrt_sum_sq_add_le {κ : Type*} [Fintype κ] (a c : κ → ℝ) :
    Real.sqrt (∑ k, (a k + c k) ^ 2) ≤ Real.sqrt (∑ k, a k ^ 2) + Real.sqrt (∑ k, c k ^ 2) := by
  have hA : 0 ≤ ∑ k, a k ^ 2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hB : 0 ≤ ∑ k, c k ^ 2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  have h2 : ∑ k, (a k + c k) ^ 2 = ∑ k, a k ^ 2 + 2 * ∑ k, a k * c k + ∑ k, c k ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun k _ => by ring)
  have h3 := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ a c
  have h4 := Real.sq_sqrt hA
  have h5 := Real.sq_sqrt hB
  rw [h2]
  nlinarith [h3, h4, h5]

theorem strong_hs_add_le (S T : F →ₗ[ℝ] G) : hsNorm (S + T) ≤ hsNorm S + hsNorm T := by
  unfold hsNorm
  refine le_trans (Real.sqrt_le_sqrt ?_) (strong_sqrt_sum_sq_add_le
    (fun k => ‖S (stdOrthonormalBasis ℝ F k)‖) (fun k => ‖T (stdOrthonormalBasis ℝ F k)‖))
  refine Finset.sum_le_sum (fun k _ => ?_)
  have := norm_add_le (S (stdOrthonormalBasis ℝ F k)) (T (stdOrthonormalBasis ℝ F k))
  simp only [LinearMap.add_apply]
  exact pow_le_pow_left₀ (norm_nonneg _) this 2

theorem strong_hs_neg (T : F →ₗ[ℝ] G) : hsNorm (-T) = hsNorm T := by
  unfold hsNorm
  simp only [LinearMap.neg_apply, norm_neg]

theorem strong_hs_sub_le (S T : F →ₗ[ℝ] G) : hsNorm (S - T) ≤ hsNorm S + hsNorm T := by
  have := strong_hs_add_le S (-T)
  rwa [strong_hs_neg, ← sub_eq_add_neg] at this

/-- `‖Q T‖_HS ≤ ‖Q‖ ‖T‖_HS`. -/
theorem strong_hs_comp_left_le (T : F →ₗ[ℝ] G) (Q : G →ₗ[ℝ] K) :
    hsNorm (Q ∘ₗ T) ≤ linOpNorm Q * hsNorm T := by
  unfold hsNorm
  have hQ := strong_linOpNorm_nonneg Q
  have h : ∑ k, ‖(Q ∘ₗ T) (stdOrthonormalBasis ℝ F k)‖ ^ 2 ≤
      (linOpNorm Q) ^ 2 * ∑ k, ‖T (stdOrthonormalBasis ℝ F k)‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum (fun k _ => ?_)
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (strong_norm_le_linOpNorm Q _) 2
  calc Real.sqrt (∑ k, ‖(Q ∘ₗ T) (stdOrthonormalBasis ℝ F k)‖ ^ 2)
      ≤ Real.sqrt ((linOpNorm Q) ^ 2 * ∑ k, ‖T (stdOrthonormalBasis ℝ F k)‖ ^ 2) :=
        Real.sqrt_le_sqrt h
    _ = linOpNorm Q * Real.sqrt (∑ k, ‖T (stdOrthonormalBasis ℝ F k)‖ ^ 2) := by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hQ]

theorem strong_adjoint_of_symm {P : F →ₗ[ℝ] F} (hP : P.IsSymmetric) :
    LinearMap.adjoint P = P := by
  ext x
  apply ext_inner_left ℝ
  intro y
  rw [LinearMap.adjoint_inner_right]
  exact hP y x

/-- An orthogonal projector does not increase the norm. -/
theorem strong_proj_norm_le {P : F →ₗ[ℝ] F} (hP : IsOrthProjector P) (f : F) : ‖P f‖ ≤ ‖f‖ := by
  have h1 : ⟪P f, P f⟫_ℝ = ⟪P f, f⟫_ℝ := by
    have := hP.1 (P f) f
    rw [← this]
    have h2 : P (P f) = P f := by
      have := LinearMap.congr_fun hP.2 f
      simpa using this
    rw [h2]
  have h3 : ‖P f‖ ^ 2 ≤ ‖P f‖ * ‖f‖ := by
    calc ‖P f‖ ^ 2 = ⟪P f, P f⟫_ℝ := (real_inner_self_eq_norm_sq _).symm
      _ = ⟪P f, f⟫_ℝ := h1
      _ ≤ ‖P f‖ * ‖f‖ := real_inner_le_norm _ _
  by_cases h0 : ‖P f‖ = 0
  · rw [h0]; exact norm_nonneg _
  · have hpos : 0 < ‖P f‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    nlinarith

/-- `‖T P‖_HS ≤ ‖T‖_HS` for an orthogonal projector `P`. -/
theorem strong_hs_comp_proj_le (T : F →ₗ[ℝ] G) {P : F →ₗ[ℝ] F} (hP : IsOrthProjector P) :
    hsNorm (T ∘ₗ P) ≤ hsNorm T := by
  have hadj : LinearMap.adjoint (T ∘ₗ P) = P ∘ₗ LinearMap.adjoint T := by
    rw [LinearMap.adjoint_comp, strong_adjoint_of_symm hP.1]
  rw [← strong_hs_adjoint (T ∘ₗ P), hadj, ← strong_hs_adjoint T]
  refine le_trans (strong_hs_comp_left_le _ P) ?_
  have : linOpNorm P ≤ 1 :=
    strong_linOpNorm_le_of_bound P zero_le_one (fun f => by
      rw [one_mul]; exact strong_proj_norm_le hP f)
  exact mul_le_of_le_one_left (strong_hs_nonneg _) this

end HS

end
end LTIntRelease.LTInt.Ch5
