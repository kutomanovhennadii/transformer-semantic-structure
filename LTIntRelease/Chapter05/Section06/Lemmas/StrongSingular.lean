/- Helper lemmas of Section 5.6 (Theorems 503, 509, Proposition 512, Theorem 513): singular value
decompositions `SingularSystem` and the lower bounds on the spaces `V_k`, `W_k`. -/
import LTIntRelease.Chapter05.Section06.Lemmas.StrongHilbertSchmidt

namespace LTIntRelease.LTInt.Ch5
open scoped InnerProductSpace
open Finset
noncomputable section

theorem strong_le_of_sq_le {a b : ℝ} (hb : 0 ≤ b) (h : a ^ 2 ≤ b ^ 2) : a ≤ b :=
  calc a ≤ |a| := le_abs_self a
    _ = Real.sqrt (a ^ 2) := (Real.sqrt_sq_eq_abs a).symm
    _ ≤ Real.sqrt (b ^ 2) := Real.sqrt_le_sqrt h
    _ = b := Real.sqrt_sq hb

/-- The norm of a combination of orthonormal vectors. -/
theorem strong_norm_sq_orthonormal_sum {ι E' : Type*} [DecidableEq ι] [NormedAddCommGroup E']
    [InnerProductSpace ℝ E']
    (w : ι → E') (K : Finset ι) (hw : ∀ i ∈ K, ∀ j ∈ K, ⟪w i, w j⟫_ℝ = if i = j then 1 else 0)
    (c : ι → ℝ) : ‖∑ i ∈ K, c i • w i‖ ^ 2 = ∑ i ∈ K, c i ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  refine Finset.sum_congr rfl (fun i hi => ?_)
  rw [inner_sum, Finset.sum_eq_single_of_mem i hi]
  · rw [real_inner_smul_left, real_inner_smul_right, hw i hi i hi, if_pos rfl]
    ring
  · intro j hj hji
    rw [real_inner_smul_left, real_inner_smul_right, hw i hi j hj, if_neg (Ne.symm hji)]
    simp

namespace SingularSystem
variable {F G : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] {A : F →ₗ[ℝ] G} {n : ℕ} (S : SingularSystem A n)

theorem strong_apply_eq (f : F) : A f = ∑ i, (S.σ i * ⟪S.v i, f⟫_ℝ) • S.u i := by
  conv_lhs => rw [← S.v.sum_repr' f]
  rw [map_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [map_smul, S.apply_v, smul_smul, mul_comm]

theorem strong_norm_sq_apply (f : F) : ‖A f‖ ^ 2 = ∑ i, S.σ i ^ 2 * ⟪S.v i, f⟫_ℝ ^ 2 := by
  rw [strong_apply_eq S f, ← real_inner_self_eq_norm_sq, sum_inner]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [inner_sum, Finset.sum_eq_single i]
  · rw [real_inner_smul_left, real_inner_smul_right]
    by_cases hi : 0 < S.σ i
    · rw [S.u_orthonormal i i (Or.inl hi), if_pos rfl]; ring
    · have : S.σ i = 0 := le_antisymm (not_lt.1 hi) (S.σ_nonneg i)
      rw [this]; simp
  · intro j _ hji
    rw [real_inner_smul_left, real_inner_smul_right]
    by_cases hi : 0 < S.σ i
    · rw [S.u_orthonormal i j (Or.inl hi), if_neg (Ne.symm hji)]; simp
    · by_cases hj : 0 < S.σ j
      · rw [S.u_orthonormal i j (Or.inr hj), if_neg (Ne.symm hji)]; simp
      · have : S.σ i = 0 := le_antisymm (not_lt.1 hi) (S.σ_nonneg i)
        rw [this]; simp
  · intro h; exact absurd (Finset.mem_univ i) h

theorem strong_projRight_of_mem {k : ℕ} {f : F} (hf : f ∈ S.rightSpan k) : S.projRight k f = f := by
  have hle : S.rightSpan k ≤ LinearMap.ker (S.projRight k - LinearMap.id) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨j, hj, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero]
    show ∑ i ∈ univ.filter (fun i : Fin n => i.val < k), ⟪S.v i, S.v j⟫_ℝ • S.v i = S.v j
    rw [Finset.sum_eq_single_of_mem j (by simpa using hj)]
    · rw [real_inner_self_eq_norm_sq, S.v.orthonormal.1 j, one_pow, one_smul]
    · intro i _ hij
      rw [S.v.orthonormal.2 hij, zero_smul]
  have := hle hf
  rwa [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero] at this

theorem strong_norm_sq_projRight (k : ℕ) (g : F) :
    ‖S.projRight k g‖ ^ 2 = ∑ i ∈ univ.filter (fun i : Fin n => i.val < k), ⟪S.v i, g⟫_ℝ ^ 2 := by
  show ‖∑ i ∈ univ.filter (fun i : Fin n => i.val < k), ⟪S.v i, g⟫_ℝ • S.v i‖ ^ 2 = _
  refine strong_norm_sq_orthonormal_sum (fun i => S.v i) _ ?_ _
  intro i _ j _
  show ⟪S.v i, S.v j⟫_ℝ = if i = j then 1 else 0
  by_cases h : i = j
  · subst h
    rw [if_pos rfl, real_inner_self_eq_norm_sq, S.v.orthonormal.1 i, one_pow]
  · rw [if_neg h]
    exact S.v.orthonormal.2 h

/-- The numbers `σ_i` for the first `k` indices are at least `σ_k` (paper numbering). -/
theorem strong_sv_le {k : ℕ} (hk : 0 < S.sv k) {i : Fin n} (hi : i.val < k) : S.sv k ≤ S.σ i := by
  unfold sv at hk ⊢
  by_cases h : 1 ≤ k ∧ k ≤ n
  · rw [dif_pos h]
    exact S.σ_anti (by show i.val ≤ k - 1; omega)
  · rw [dif_neg h] at hk; exact absurd hk (lt_irrefl _)

/-- `σ_k ‖P_{V_k} g‖ ≤ ‖A g‖`. -/
theorem strong_lower_proj {k : ℕ} (hk : 0 < S.sv k) (g : F) :
    S.sv k * ‖S.projRight k g‖ ≤ ‖A g‖ := by
  refine strong_le_of_sq_le (norm_nonneg _) ?_
  rw [mul_pow, strong_norm_sq_projRight, strong_norm_sq_apply, Finset.mul_sum]
  calc ∑ i ∈ univ.filter (fun i : Fin n => i.val < k), S.sv k ^ 2 * ⟪S.v i, g⟫_ℝ ^ 2
      ≤ ∑ i ∈ univ.filter (fun i : Fin n => i.val < k), S.σ i ^ 2 * ⟪S.v i, g⟫_ℝ ^ 2 := by
        refine Finset.sum_le_sum (fun i hi => ?_)
        have hik := strong_sv_le S hk (Finset.mem_filter.1 hi).2
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hk.le hik 2) (sq_nonneg _)
    _ ≤ ∑ i, S.σ i ^ 2 * ⟪S.v i, g⟫_ℝ ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun i _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))

/-- `σ_k ‖f‖ ≤ ‖A f‖` on `V_k`. -/
theorem strong_lower_rightSpan {k : ℕ} (hk : 0 < S.sv k) {f : F} (hf : f ∈ S.rightSpan k) :
    S.sv k * ‖f‖ ≤ ‖A f‖ := by
  have := strong_lower_proj S hk f
  rwa [strong_projRight_of_mem S hf] at this

/-- The dual bound `σ_k ‖g‖ ≤ ‖A^* g‖` on `W_k`. -/
theorem strong_lower_leftSpan [FiniteDimensional ℝ F] [FiniteDimensional ℝ G] {k : ℕ}
    (hk : 0 < S.sv k) {g : G} (hg : g ∈ S.leftSpan k) :
    S.sv k * ‖g‖ ≤ ‖LinearMap.adjoint A g‖ := by
  classical
  let K : Finset (Fin n) := univ.filter (fun i : Fin n => i.val < k)
  have hortho : ∀ i ∈ K, ∀ j ∈ K, ⟪S.u i, S.u j⟫_ℝ = if i = j then 1 else 0 := by
    intro i hi j _
    exact S.u_orthonormal i j (Or.inl (lt_of_lt_of_le hk (strong_sv_le S hk (Finset.mem_filter.1 hi).2)))
  let Lm : (Fin n → ℝ) →ₗ[ℝ] G := ∑ i ∈ K, (LinearMap.proj i : (Fin n → ℝ) →ₗ[ℝ] ℝ).smulRight (S.u i)
  have hLm : ∀ c, Lm c = ∑ i ∈ K, c i • S.u i := by
    intro c
    simp [Lm, LinearMap.sum_apply]
  have hle : S.leftSpan k ≤ LinearMap.range Lm := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨j, hj, rfl⟩
    refine ⟨Pi.single j 1, ?_⟩
    rw [hLm, Finset.sum_eq_single_of_mem j (by simpa [K] using hj)]
    · simp
    · intro i _ hij; simp [Pi.single_apply, hij]
  obtain ⟨c, hc⟩ := hle hg
  rw [hLm] at hc
  have hgn : ‖g‖ ^ 2 = ∑ i ∈ K, c i ^ 2 := by
    rw [← hc]; exact strong_norm_sq_orthonormal_sum _ K hortho c
  have hinner : ∀ j ∈ K, ⟪S.u j, g⟫_ℝ = c j := by
    intro j hj
    rw [← hc, inner_sum, Finset.sum_eq_single_of_mem j hj]
    · rw [real_inner_smul_right, hortho j hj j hj, if_pos rfl, mul_one]
    · intro i hi hij
      rw [real_inner_smul_right, hortho j hj i hi, if_neg (Ne.symm hij), mul_zero]
  refine strong_le_of_sq_le (norm_nonneg _) ?_
  have hA : ‖LinearMap.adjoint A g‖ ^ 2 = ∑ j, S.σ j ^ 2 * ⟪S.u j, g⟫_ℝ ^ 2 := by
    rw [← S.v.sum_sq_norm_inner (LinearMap.adjoint A g)]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [Real.norm_eq_abs, sq_abs, LinearMap.adjoint_inner_right, S.apply_v, real_inner_smul_left]
    ring
  rw [mul_pow, hgn, hA, Finset.mul_sum]
  calc ∑ i ∈ K, S.sv k ^ 2 * c i ^ 2
      ≤ ∑ i ∈ K, S.σ i ^ 2 * ⟪S.u i, g⟫_ℝ ^ 2 := by
        refine Finset.sum_le_sum (fun i hi => ?_)
        rw [hinner i hi]
        exact mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ hk.le (strong_sv_le S hk (Finset.mem_filter.1 hi).2) 2) (sq_nonneg _)
    _ ≤ ∑ j, S.σ j ^ 2 * ⟪S.u j, g⟫_ℝ ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun i _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))

end SingularSystem

end
end LTIntRelease.LTInt.Ch5
