/- Helper lemmas of Section 5.6 (Proposition 512): the last boundary, the factorization `T = W_E J` and the
comparison of singular values. -/
import LTIntRelease.Chapter05.Section06.Lemmas
import LTIntRelease.Chapter05.Section06.Lemmas.TransferNatural

namespace LTIntRelease.LTInt.Ch5
open scoped InnerProductSpace
open Finset
noncomputable section

section Compare
variable {F G K : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K] [FiniteDimensional ℝ K]

/-- `‖T C‖_HS ≤ ‖T‖_HS ‖C‖`. -/
theorem strong_hs_comp_right_le (T : F →ₗ[ℝ] G) (C : K →ₗ[ℝ] F) :
    hsNorm (T ∘ₗ C) ≤ hsNorm T * linOpNorm C := by
  rw [← strong_hs_adjoint (T ∘ₗ C), LinearMap.adjoint_comp, ← strong_hs_adjoint T,
    mul_comm (hsNorm (LinearMap.adjoint T))]
  refine (strong_hs_comp_left_le _ _).trans (mul_le_mul_of_nonneg_right ?_ (strong_hs_nonneg _))
  exact strong_linOpNorm_le_of_bound _ (strong_linOpNorm_nonneg C) (strong_adjoint_norm_le C)

/-- The min-max comparison: if `‖A f‖ ≤ e ‖f‖ + w ‖B f‖`, then `σ_i(A) ≤ e + w σ_i(B)`. -/
theorem SingularSystem.sv_compare {A : F →ₗ[ℝ] G} {B : F →ₗ[ℝ] K} {n : ℕ} (SA : SingularSystem A n)
    (SB : SingularSystem B n) {e w : ℝ} (hw : 0 ≤ w) (h : ∀ f, ‖A f‖ ≤ e * ‖f‖ + w * ‖B f‖)
    (i : Fin n) : SA.σ i ≤ e + w * SB.σ i := by
  classical
  let v : Fin (i.val + 1) → F := fun k => SA.v ⟨k.val, lt_of_lt_of_le k.2 (Nat.succ_le_of_lt i.2)⟩
  let Lc : (Fin (i.val + 1) → ℝ) →ₗ[ℝ] F :=
    ∑ k, (LinearMap.proj k : (Fin (i.val + 1) → ℝ) →ₗ[ℝ] ℝ).smulRight (v k)
  have hLc : ∀ c, Lc c = ∑ k, c k • v k := by
    intro c
    simp [Lc, LinearMap.sum_apply]
  let Θ : (Fin (i.val + 1) → ℝ) →ₗ[ℝ] (Fin i.val → ℝ) := LinearMap.pi fun j =>
    (innerSL ℝ (SB.v ⟨j.val, lt_trans j.2 i.2⟩)).toLinearMap ∘ₗ Lc
  have hk : LinearMap.ker Θ ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by simp)
  obtain ⟨c, hc, hc0⟩ := (Submodule.ne_bot_iff _).1 hk
  obtain ⟨f, hf⟩ : ∃ f, f = Lc c := ⟨_, rfl⟩
  have hB : ∀ l : Fin n, l.val < i.val → ⟪SB.v l, f⟫_ℝ = 0 := by
    intro l hl
    rw [hf]
    exact congrFun (LinearMap.mem_ker.1 hc) ⟨l.val, hl⟩
  have hA : ∀ l : Fin n, i.val < l.val → ⟪SA.v l, f⟫_ℝ = 0 := by
    intro l hl
    rw [hf, hLc, inner_sum]
    refine Finset.sum_eq_zero fun k _ => ?_
    have h0 : ⟪SA.v l, v k⟫_ℝ = 0 := SA.v.inner_eq_zero fun e =>
      absurd (congrArg Fin.val e) (Nat.ne_of_gt (lt_of_le_of_lt (Nat.le_of_lt_succ k.2) hl))
    rw [real_inner_smul_right, h0, mul_zero]
  have hne : f ≠ 0 := by
    intro h0
    apply hc0
    funext k
    have h1 : ⟪v k, f⟫_ℝ = c k := by
      rw [hf, hLc, inner_sum, Finset.sum_eq_single k]
      · have h2 : ⟪v k, v k⟫_ℝ = 1 := by
          rw [real_inner_self_eq_norm_sq, SA.v.orthonormal.1, one_pow]
        rw [real_inner_smul_right, h2, mul_one]
      · intro b _ hb
        have h2 : ⟪v k, v b⟫_ℝ = 0 := SA.v.inner_eq_zero fun e =>
          hb (Fin.ext (congrArg Fin.val e).symm)
        rw [real_inner_smul_right, h2, mul_zero]
      · intro h
        exact absurd (Finset.mem_univ k) h
    rw [h0, inner_zero_right] at h1
    exact h1.symm
  have hn : ∀ S : OrthonormalBasis (Fin n) ℝ F, ∑ l, ⟪S l, f⟫_ℝ ^ 2 = ‖f‖ ^ 2 := by
    intro S
    rw [← S.sum_sq_norm_inner f]
    exact Finset.sum_congr rfl fun l _ => by rw [Real.norm_eq_abs, sq_abs]
  have h1 : SA.σ i * ‖f‖ ≤ ‖A f‖ := by
    refine strong_le_of_sq_le (norm_nonneg _) ?_
    rw [mul_pow, ← hn SA.v, SA.strong_norm_sq_apply, Finset.mul_sum]
    refine Finset.sum_le_sum fun l _ => ?_
    by_cases hl : i.val < l.val
    · rw [hA l hl]
      simp
    · exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (SA.σ_nonneg i)
        (SA.σ_anti (show l ≤ i from not_lt.1 hl)) 2) (sq_nonneg _)
  have h2 : ‖B f‖ ≤ SB.σ i * ‖f‖ := by
    refine strong_le_of_sq_le (mul_nonneg (SB.σ_nonneg i) (norm_nonneg _)) ?_
    rw [mul_pow, ← hn SB.v, SB.strong_norm_sq_apply, Finset.mul_sum]
    refine Finset.sum_le_sum fun l _ => ?_
    by_cases hl : l.val < i.val
    · rw [hB l hl]
      simp
    · exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (SB.σ_nonneg l)
        (SB.σ_anti (show i ≤ l from not_lt.1 hl)) 2) (sq_nonneg _)
  have h3 := h f
  have h5 := mul_le_mul_of_nonneg_left h2 hw
  have h4 : SA.σ i * ‖f‖ ≤ (e + w * SB.σ i) * ‖f‖ := by
    rw [add_mul, mul_assoc]
    linarith
  exact le_of_mul_le_mul_right h4 (norm_pos_iff.2 hne)

end Compare

/-! ### Mean operators of affine tables -/

section Mean
variable {Ξ : Type*} [Fintype Ξ] (π : FinWeight Ξ) (U : Submodule ℝ (WL2 π ℝ))
  {V V' : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup V'] [Module ℝ V']

theorem meanOp_sub (τ τ' : WL2 π V) : meanOp π U (τ - τ') = meanOp π U τ - meanOp π U τ' := by
  refine LinearMap.ext fun f => ?_
  show ∑ ξ, (π.mass ξ * (f : WL2 π ℝ) ξ) • (τ - τ') ξ =
    ∑ ξ, (π.mass ξ * (f : WL2 π ℝ) ξ) • τ ξ - ∑ ξ, (π.mass ξ * (f : WL2 π ℝ) ξ) • τ' ξ
  simp only [WL2.sub_apply, smul_sub, Finset.sum_sub_distrib]

theorem meanOp_comp (M : V →ₗ[ℝ] V') (τ : WL2 π V) :
    meanOp π U (WL2.mk π fun ξ => M (τ ξ)) = M ∘ₗ meanOp π U τ := by
  refine LinearMap.ext fun f => ?_
  show ∑ ξ, (π.mass ξ * (f : WL2 π ℝ) ξ) • M (τ ξ) = M (∑ ξ, (π.mass ξ * (f : WL2 π ℝ) ξ) • τ ξ)
  simp only [map_sum, map_smul]

theorem meanOp_affine (M : V →ₗ[ℝ] V') (v : V') (τ : WL2 π V) (f : U)
    (hf : ∑ ξ, π.mass ξ * (f : WL2 π ℝ) ξ = 0) :
    meanOp π U (WL2.mk π fun ξ => M (τ ξ) + v) f = M (meanOp π U τ f) := by
  show ∑ ξ, (π.mass ξ * (f : WL2 π ℝ) ξ) • (M (τ ξ) + v) =
    M (∑ ξ, (π.mass ξ * (f : WL2 π ℝ) ξ) • τ ξ)
  simp only [smul_add, Finset.sum_add_distrib, ← Finset.sum_smul, hf, zero_smul, add_zero, map_sum,
    map_smul]

end Mean

/-- The projection onto `E` annihilates the common shift of the logits. -/
theorem projE_log_softmax {A : Type*} [Fintype A] [DecidableEq A] (S : Finset A)
    (ℓ : EuclideanSpace ℝ A) :
    projE S (logOn S (softmax fun a => ℓ a)) = projE S ℓ := by
  ext i
  haveI : Nonempty A := ⟨i⟩
  show (if i ∈ S then (if i ∈ S then Real.log (softmax (fun a => ℓ a) i) else 0) -
      (∑ j ∈ S, (if j ∈ S then Real.log (softmax (fun a => ℓ a) j) else 0)) / (S.card : ℝ) else 0) =
    (if i ∈ S then ℓ i - (∑ j ∈ S, ℓ j) / (S.card : ℝ) else 0)
  by_cases hi : i ∈ S
  · have hs : ∑ j ∈ S, (if j ∈ S then Real.log (softmax (fun a => ℓ a) j) else 0) =
        ∑ j ∈ S, ℓ j - S.card * Real.log (∑ β, Real.exp (ℓ β)) := by
      have h1 : ∀ j ∈ S, (if j ∈ S then Real.log (softmax (fun a => ℓ a) j) else 0) =
          ℓ j - Real.log (∑ β, Real.exp (ℓ β)) := fun j hj => by
        rw [if_pos hj, natcanc_log_softmax]
      rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    have hc : (S.card : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Finset.card_ne_zero_of_mem hi)
    simp only [hi, if_true]
    rw [hs, natcanc_log_softmax, sub_div, mul_div_cancel_left₀ _ hc]
    ring
  · simp only [hi, if_false]

/-! ### The last boundary -/

namespace LastBoundary
variable {Ξ A Zs : Type*} [Fintype Ξ] [Fintype A] [DecidableEq A] [NormedAddCommGroup Zs]
  [InnerProductSpace ℝ Zs] (L : LastBoundary Ξ A Zs)

theorem Ytab_eq : L.Ytab =
    WL2.mk L.law fun ξ => L.WE ((WL2.mk L.law L.z) ξ) + projE L.S L.b := by
  funext ξ
  show projE L.S (logOn L.S (softmax fun a => (L.W (L.z ξ) + L.b) a)) =
    projE L.S (L.W (L.z ξ)) + projE L.S L.b
  rw [projE_log_softmax, map_add]

theorem factor : L.Tact = L.WE ∘ₗ L.Jop := by
  refine LinearMap.ext fun f => ?_
  show meanOp L.law L.U0 L.Ytab f = L.WE (meanOp L.law L.U0 (WL2.mk L.law L.z) f)
  rw [Ytab_eq]
  exact meanOp_affine _ _ _ _ _ f (L.U0_mean f f.2)

theorem error : hsNorm (L.Tact - L.Tstar) ≤ L.eErr := by
  have h : L.Tact - L.Tstar = meanOp L.law L.U0 (L.Ytab - L.toLastTarget.Fstab) :=
    (meanOp_sub _ _ _ _).symm
  rw [h, strong_hs_meanOp]
  exact strong_projU_norm_le _ _ _

variable [FiniteDimensional ℝ Zs]

theorem bound (f : L.U0) : ‖L.Tstar f‖ ≤ L.eErr * ‖f‖ + L.wNorm * ‖L.Jop f‖ := by
  have h1 : L.Tstar f = L.WE (L.Jop f) - (L.Tact - L.Tstar) f := by
    rw [LinearMap.sub_apply, L.factor, LinearMap.comp_apply, sub_sub_cancel]
  have h2 : ‖L.WE (L.Jop f)‖ ≤ L.wNorm * ‖L.Jop f‖ := strong_norm_le_linOpNorm L.WE _
  have h3 : ‖(L.Tact - L.Tstar) f‖ ≤ L.eErr * ‖f‖ :=
    (strong_norm_le_hs _ f).trans (mul_le_mul_of_nonneg_right L.error (norm_nonneg _))
  rw [h1]
  linarith [norm_sub_le (L.WE (L.Jop f)) ((L.Tact - L.Tstar) f)]

theorem hs_bound : hsNorm L.Tstar ≤ L.eErr + L.wNorm * hsNorm L.Jop := by
  have h1 : L.Tstar = L.WE ∘ₗ L.Jop - (L.Tact - L.Tstar) := by rw [← L.factor, sub_sub_cancel]
  have h2 : hsNorm (L.WE ∘ₗ L.Jop) ≤ L.wNorm * hsNorm L.Jop := strong_hs_comp_left_le _ _
  have h3 := strong_hs_sub_le (L.WE ∘ₗ L.Jop) (L.Tact - L.Tstar)
  rw [← h1] at h3
  linarith [L.error]

/-- After the removal of `U` the projection of the table vanishes. -/
theorem minus_eq_zero (U : Submodule ℝ (WL2 L.law ℝ)) (hU : U ≤ L.U0) :
    projU L.law U (L.Yminus U) = 0 := by
  have hY : L.Yminus U = WL2.mk L.law fun ξ => L.WE (L.Zminus U ξ) + projE L.S L.b := by
    funext ξ
    show projE L.S (logOn L.S (softmax fun a => (L.W (L.Zminus U ξ) + L.b) a)) =
      projE L.S (L.W (L.Zminus U ξ)) + projE L.S L.b
    rw [projE_log_softmax, map_add]
  have h0 : ∀ k, meanOp L.law U (L.Yminus U) (stdOrthonormalBasis ℝ U k) = 0 := by
    intro k
    have h1 : meanOp L.law U (L.Zminus U) (stdOrthonormalBasis ℝ U k) = 0 := by
      show meanOp L.law U (WL2.mk L.law L.z - projU L.law U (WL2.mk L.law L.z)) _ = 0
      rw [meanOp_sub, LinearMap.sub_apply, strong_meanOp_projU, sub_self]
    rw [hY, meanOp_affine _ _ _ _ _ _ (L.U0_mean _ (hU (stdOrthonormalBasis ℝ U k).2)), h1, map_zero]
  have h1 : ‖projU L.law U (L.Yminus U)‖ ^ 2 = 0 := by
    rw [strong_norm_sq_projU]
    exact Finset.sum_eq_zero fun k _ => by rw [h0 k, norm_zero, zero_pow two_ne_zero]
  exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h1)

/-- `‖T_* P_U‖_HS = ‖P_U F_*‖`. -/
theorem hs_Tstar_proj (U : Submodule ℝ (WL2 L.law ℝ)) (hU : U ≤ L.U0) :
    hsNorm (L.Tstar ∘ₗ projSub L.law L.U0 U hU) = ‖projU L.law U L.toLastTarget.Fstab‖ := by
  have h1 := transfer_hs_projSub L.law L.U0 U hU L.Tstar (stdOrthonormalBasis ℝ U)
  have h2 := strong_meanOp_sq L.law U L.toLastTarget.Fstab (stdOrthonormalBasis ℝ U)
  exact (sq_eq_sq₀ (strong_hs_nonneg _) (norm_nonneg _)).1 (h1.trans h2)

end LastBoundary

end
end LTIntRelease.LTInt.Ch5
