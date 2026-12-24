/- Helper lemmas of Section 5.6 (Theorem 503, Theorem 509): the operators of the reader `R`:
`A - M_l = K_{Y - lin}`, the Hilbert-Schmidt bounds and the norms of the projectors `P_{V_k}`. -/
import LTIntRelease.Chapter05.Section06.Lemmas.StrongTables

namespace LTIntRelease.LTInt.Ch5
open scoped InnerProductSpace
open Finset
noncomputable section

section Generic
variable {F G : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]

/-- `∑_i σ_i² ‖P v_i‖² = ‖A P‖_HS²` for a singular system of `A` and a symmetric `P`. -/
theorem strong_hs_sq_comp_sv {A : F →ₗ[ℝ] G} {n : ℕ} (S : SingularSystem A n) {P : F →ₗ[ℝ] F}
    (hP : P.IsSymmetric) : hsNorm (A ∘ₗ P) ^ 2 = ∑ i, S.σ i ^ 2 * ‖P (S.v i)‖ ^ 2 := by
  rw [strong_hs_sq_basis (A ∘ₗ P) S.v]
  have h1 : ∀ i, ‖(A ∘ₗ P) (S.v i)‖ ^ 2 = ∑ j, S.σ j ^ 2 * ⟪S.v j, P (S.v i)⟫_ℝ ^ 2 :=
    fun i => S.strong_norm_sq_apply _
  rw [Finset.sum_congr rfl (fun i _ => h1 i), Finset.sum_comm]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [← Finset.mul_sum, ← S.v.sum_sq_norm_inner (P (S.v j))]
  congr 1
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Real.norm_eq_abs, sq_abs, ← hP (S.v j) (S.v i), real_inner_comm (S.v i) (P (S.v j))]

theorem strong_projRight_symm {A : F →ₗ[ℝ] G} {n : ℕ} (S : SingularSystem A n) (k : ℕ) :
    (S.projRight k).IsSymmetric := by
  intro f g
  show ⟪∑ i ∈ univ.filter (fun i : Fin n => i.val < k), ⟪S.v i, f⟫_ℝ • S.v i, g⟫_ℝ =
    ⟪f, ∑ i ∈ univ.filter (fun i : Fin n => i.val < k), ⟪S.v i, g⟫_ℝ • S.v i⟫_ℝ
  rw [sum_inner, inner_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [real_inner_smul_left, real_inner_smul_right, real_inner_comm (S.v i) f]
  ring

theorem strong_adjoint_norm_le (T : F →ₗ[ℝ] G) (y : G) :
    ‖LinearMap.adjoint T y‖ ≤ linOpNorm T * ‖y‖ := by
  have h1 : ‖LinearMap.adjoint T y‖ ^ 2 ≤ (linOpNorm T * ‖y‖) * ‖LinearMap.adjoint T y‖ := by
    calc ‖LinearMap.adjoint T y‖ ^ 2 = ⟪LinearMap.adjoint T y, LinearMap.adjoint T y⟫_ℝ :=
          (real_inner_self_eq_norm_sq _).symm
      _ = ⟪T (LinearMap.adjoint T y), y⟫_ℝ := by rw [LinearMap.adjoint_inner_right]
      _ ≤ ‖T (LinearMap.adjoint T y)‖ * ‖y‖ := real_inner_le_norm _ _
      _ ≤ (linOpNorm T * ‖LinearMap.adjoint T y‖) * ‖y‖ :=
          mul_le_mul_of_nonneg_right (strong_norm_le_linOpNorm T _) (norm_nonneg _)
      _ = (linOpNorm T * ‖y‖) * ‖LinearMap.adjoint T y‖ := by ring
  by_cases h0 : ‖LinearMap.adjoint T y‖ = 0
  · rw [h0]; exact mul_nonneg (strong_linOpNorm_nonneg T) (norm_nonneg _)
  · have hpos : 0 < ‖LinearMap.adjoint T y‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    nlinarith

end Generic

section Tab
variable {X C : Type*} [Fintype X] [Fintype C] {E : Type*} [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (μ : FinWeight X) (ν : FinWeight C)

theorem strong_hs_tabOp_le (H : Submodule ℝ (WL2 μ ℝ)) (T : WL2 (μ.prod ν) E) :
    hsNorm (tabOp μ ν H T) ≤ ‖T‖ := by
  have h := strong_tabOp_sq μ ν H H le_rfl T (stdOrthonormalBasis ℝ H)
  have h2 := strong_hs_sq_basis (tabOp μ ν H T) (stdOrthonormalBasis ℝ H)
  have : hsNorm (tabOp μ ν H T) ^ 2 ≤ ‖T‖ ^ 2 := by
    rw [h2]
    calc ∑ k, ‖tabOp μ ν H T (stdOrthonormalBasis ℝ H k)‖ ^ 2
        = ‖Qop μ ν H T‖ ^ 2 := h
      _ ≤ ‖T‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (strong_Qop_norm_le μ ν H T) 2
  exact strong_le_of_sq_le (norm_nonneg _) this

theorem strong_tabOp_sub (H : Submodule ℝ (WL2 μ ℝ)) (T₁ T₂ : WL2 (μ.prod ν) E) :
    tabOp μ ν H (T₁ - T₂) = tabOp μ ν H T₁ - tabOp μ ν H T₂ := by
  refine LinearMap.ext (fun f => Subtype.ext ?_)
  funext c
  show (∑ y, (μ.mass y * (f : WL2 μ ℝ) y) • (T₁ - T₂) (y, c)) -
      ∑ c', ν.mass c' • ∑ y, (μ.mass y * (f : WL2 μ ℝ) y) • (T₁ - T₂) (y, c') =
    ((∑ y, (μ.mass y * (f : WL2 μ ℝ) y) • T₁ (y, c)) -
      ∑ c', ν.mass c' • ∑ y, (μ.mass y * (f : WL2 μ ℝ) y) • T₁ (y, c')) -
    ((∑ y, (μ.mass y * (f : WL2 μ ℝ) y) • T₂ (y, c)) -
      ∑ c', ν.mass c' • ∑ y, (μ.mass y * (f : WL2 μ ℝ) y) • T₂ (y, c'))
  simp only [WL2.sub_apply, smul_sub, Finset.sum_sub_distrib]
  abel

end Tab

section Reader
variable {X C ι : Type*} [Fintype X] [Fintype C] [Fintype ι]
  {Zi : ι → Type*} [∀ i, NormedAddCommGroup (Zi i)] [∀ i, InnerProductSpace ℝ (Zi i)]
  {Bs E : Type*} [AddCommGroup Bs] [Module ℝ Bs] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (R : JointReader X C ι Zi Bs E)

/-- The table `G_c(z_l) + DG_c(z_l)(Z(x) - z_l)` of the linear part of the expansion. -/
def JointReader.linTab (DG : C → (PiLp 2 Zi →ₗ[ℝ] E)) : WL2 (R.μ.prod R.ν) E :=
  WL2.mk (R.μ.prod R.ν) fun p => R.Gc p.2 R.z0 + DG p.2 (R.Z p.1 - R.z0)

theorem strong_remTab_eq (DG : C → (PiLp 2 Zi →ₗ[ℝ] E)) : R.remTab DG = R.Y - R.linTab DG := by
  funext p
  show R.Gc p.2 (R.Z p.1) - R.Gc p.2 R.z0 - DG p.2 (R.Z p.1 - R.z0) =
    R.Gc p.2 (R.Z p.1) - (R.Gc p.2 R.z0 + DG p.2 (R.Z p.1 - R.z0))
  abel

theorem strong_tabOp_linTab (DG : C → (PiLp 2 Zi →ₗ[ℝ] E)) (f : R.H) :
    tabOp R.μ R.ν R.H (R.linTab DG) f = R.opDl DG (R.Jop f) := by
  have hsum : ∑ y, R.μ.mass y * (f : WL2 R.μ ℝ) y = 0 := R.H_centered f f.2
  have hJ : ∑ y, (R.μ.mass y * (f : WL2 R.μ ℝ) y) • (R.Z y - R.z0) = R.Jop f := by
    simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hsum, zero_smul, sub_zero]
    rfl
  have hkey : ∀ c, ∑ y, (R.μ.mass y * (f : WL2 R.μ ℝ) y) • R.linTab DG (y, c) = DG c (R.Jop f) := by
    intro c
    have : ∀ y, R.linTab DG (y, c) = R.Gc c R.z0 + DG c (R.Z y - R.z0) := fun y => rfl
    simp only [this, smul_add, Finset.sum_add_distrib, ← Finset.sum_smul, hsum, zero_smul, zero_add]
    rw [← hJ, map_sum]
    exact Finset.sum_congr rfl (fun y _ => by rw [map_smul])
  refine Subtype.ext ?_
  funext c
  show (∑ y, (R.μ.mass y * (f : WL2 R.μ ℝ) y) • R.linTab DG (y, c)) -
      ∑ c', R.ν.mass c' • ∑ y, (R.μ.mass y * (f : WL2 R.μ ℝ) y) • R.linTab DG (y, c') =
    DG c (R.Jop f) - ∑ c', R.ν.mass c' • DG c' (R.Jop f)
  simp only [hkey]

theorem strong_opMl_eq (DG : C → (PiLp 2 Zi →ₗ[ℝ] E)) :
    R.opMl DG = tabOp R.μ R.ν R.H (R.linTab DG) :=
  LinearMap.ext (fun f => (strong_tabOp_linTab R DG f).symm)

variable [FiniteDimensional ℝ E]

/-- `A_* - M_l = K_{F_* - lin}`: the Hilbert--Schmidt norm is at most `e + ‖remainder‖`. -/
theorem strong_factor (DG : C → (PiLp 2 Zi →ₗ[ℝ] E)) :
    hsNorm (R.opAstar - R.opMl DG) ≤ R.e + ‖R.remTab DG‖ := by
  have h1 : R.opAstar - R.opMl DG = tabOp R.μ R.ν R.H (R.Fs - R.linTab DG) := by
    rw [strong_opMl_eq, strong_tabOp_sub]
    rfl
  have h2 : R.Fs - R.linTab DG = (R.Fs - R.Y) + R.remTab DG := by
    rw [strong_remTab_eq]; abel
  rw [h1]
  refine (strong_hs_tabOp_le R.μ R.ν R.H _).trans ?_
  rw [h2]
  refine (norm_add_le _ _).trans ?_
  rw [norm_sub_rev R.Fs R.Y]
  rfl

end Reader

end
end LTIntRelease.LTInt.Ch5
