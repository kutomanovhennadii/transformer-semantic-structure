/- Helper lemmas of Section 5.6 (Theorems 503, 509, Proposition 512, Theorem 513): Parseval's identity for
the operators of tables, `K_T`, and the mean operators `meanOp`. -/
import LTIntRelease.Chapter05.Section06.Lemmas.StrongSingular

namespace LTIntRelease.LTInt.Ch5
open scoped InnerProductSpace
open Finset
noncomputable section

/-! ### The weighted spaces -/

theorem wl2_inner_eq {X E : Type*} [Fintype X] {m : FinWeight X} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (f g : WL2 m E) : ⟪f, g⟫_ℝ = ∑ x, m.mass x * ⟪f x, g x⟫_ℝ := rfl

theorem wl2_norm_sq {X E : Type*} [Fintype X] {m : FinWeight X} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (f : WL2 m E) : ‖f‖ ^ 2 = ∑ x, m.mass x * ‖f x‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, wl2_inner_eq]
  exact Finset.sum_congr rfl (fun x _ => by rw [real_inner_self_eq_norm_sq])

theorem wl2_real_inner {X : Type*} [Fintype X] {m : FinWeight X} (f g : WL2 m ℝ) :
    ⟪f, g⟫_ℝ = ∑ x, m.mass x * (f x * g x) := by
  rw [wl2_inner_eq]
  exact Finset.sum_congr rfl (fun x _ => by rw [RCLike.inner_apply', conj_trivial])

/-! ### Parseval's identity for the mean operators -/

section Parseval
variable {Ξ : Type*} [Fintype Ξ] {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  (π : FinWeight Ξ) (U : Submodule ℝ (WL2 π ℝ))

theorem strong_projU_apply (τ : WL2 π V) (x : Ξ) :
    projU π U τ x = ∑ k, (stdOrthonormalBasis ℝ U k : WL2 π ℝ) x •
      meanOp π U τ (stdOrthonormalBasis ℝ U k) := rfl

theorem strong_orthonormal_sum (k k' : Fin (Module.finrank ℝ U)) :
    ∑ x, π.mass x * ((stdOrthonormalBasis ℝ U k : WL2 π ℝ) x * (stdOrthonormalBasis ℝ U k' : WL2 π ℝ) x) =
      if k = k' then 1 else 0 := by
  have := orthonormal_iff_ite.1 (stdOrthonormalBasis ℝ U).orthonormal k k'
  rw [← wl2_real_inner]
  exact this

theorem strong_inner_projU (τ g : WL2 π V) :
    ⟪projU π U τ, g⟫_ℝ = ∑ k, ⟪meanOp π U τ (stdOrthonormalBasis ℝ U k),
      meanOp π U g (stdOrthonormalBasis ℝ U k)⟫_ℝ := by
  rw [wl2_inner_eq]
  have h1 : ∀ x, π.mass x * ⟪projU π U τ x, g x⟫_ℝ =
      ∑ k, π.mass x * ((stdOrthonormalBasis ℝ U k : WL2 π ℝ) x *
        ⟪meanOp π U τ (stdOrthonormalBasis ℝ U k), g x⟫_ℝ) := by
    intro x
    rw [strong_projU_apply, sum_inner, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [real_inner_smul_left]
  have h2 : ∀ k, ⟪meanOp π U τ (stdOrthonormalBasis ℝ U k),
      meanOp π U g (stdOrthonormalBasis ℝ U k)⟫_ℝ =
      ∑ x, π.mass x * ((stdOrthonormalBasis ℝ U k : WL2 π ℝ) x *
        ⟪meanOp π U τ (stdOrthonormalBasis ℝ U k), g x⟫_ℝ) := by
    intro k
    show ⟪meanOp π U τ (stdOrthonormalBasis ℝ U k),
      ∑ y, (π.mass y * (stdOrthonormalBasis ℝ U k : WL2 π ℝ) y) • g y⟫_ℝ = _
    rw [inner_sum]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    rw [real_inner_smul_right]
    ring
  rw [Finset.sum_congr rfl (fun x _ => h1 x), Finset.sum_comm]
  exact Finset.sum_congr rfl (fun k _ => (h2 k).symm)

theorem strong_meanOp_projU (τ : WL2 π V) (k : Fin (Module.finrank ℝ U)) :
    meanOp π U (projU π U τ) (stdOrthonormalBasis ℝ U k) =
      meanOp π U τ (stdOrthonormalBasis ℝ U k) := by
  show ∑ y, (π.mass y * (stdOrthonormalBasis ℝ U k : WL2 π ℝ) y) • projU π U τ y = _
  simp only [strong_projU_apply, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  have : ∀ k', ∑ y, (π.mass y * (stdOrthonormalBasis ℝ U k : WL2 π ℝ) y *
      (stdOrthonormalBasis ℝ U k' : WL2 π ℝ) y) • meanOp π U τ (stdOrthonormalBasis ℝ U k') =
      (if k = k' then (1 : ℝ) else 0) • meanOp π U τ (stdOrthonormalBasis ℝ U k') := by
    intro k'
    rw [← Finset.sum_smul]
    congr 1
    rw [← strong_orthonormal_sum π U k k']
    exact Finset.sum_congr rfl (fun y _ => by ring)
  rw [Finset.sum_congr rfl (fun k' _ => this k')]
  simp

theorem strong_norm_sq_projU (τ : WL2 π V) :
    ‖projU π U τ‖ ^ 2 = ∑ k, ‖meanOp π U τ (stdOrthonormalBasis ℝ U k)‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, strong_inner_projU]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [strong_meanOp_projU, real_inner_self_eq_norm_sq]

theorem strong_inner_projU_self (τ : WL2 π V) :
    ⟪projU π U τ, τ⟫_ℝ = ‖projU π U τ‖ ^ 2 := by
  rw [strong_inner_projU, strong_norm_sq_projU]
  exact Finset.sum_congr rfl (fun k _ => by rw [real_inner_self_eq_norm_sq])

/-- `P_U` does not increase the norm (Bessel's inequality). -/
theorem strong_projU_norm_le (τ : WL2 π V) : ‖projU π U τ‖ ≤ ‖τ‖ := by
  have h : ‖projU π U τ‖ ^ 2 ≤ ‖projU π U τ‖ * ‖τ‖ := by
    calc ‖projU π U τ‖ ^ 2 = ⟪projU π U τ, τ⟫_ℝ := (strong_inner_projU_self π U τ).symm
      _ ≤ ‖projU π U τ‖ * ‖τ‖ := real_inner_le_norm _ _
  by_cases h0 : ‖projU π U τ‖ = 0
  · rw [h0]; exact norm_nonneg _
  · have hpos : 0 < ‖projU π U τ‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    nlinarith

/-- Parseval's identity: for every orthonormal basis `f` of `U`. -/
theorem strong_meanOp_sq [FiniteDimensional ℝ V] (τ : WL2 π V) {κ : Type*} [Fintype κ]
    (f : OrthonormalBasis κ ℝ U) :
    ∑ j, ‖meanOp π U τ (f j)‖ ^ 2 = ‖projU π U τ‖ ^ 2 := by
  rw [← strong_hs_sq_basis (meanOp π U τ) f, strong_norm_sq_projU,
    strong_hs_sq_basis (meanOp π U τ) (stdOrthonormalBasis ℝ U)]

theorem strong_hs_meanOp [FiniteDimensional ℝ V] (τ : WL2 π V) :
    hsNorm (meanOp π U τ) = ‖projU π U τ‖ := by
  have h := strong_meanOp_sq π U τ (stdOrthonormalBasis ℝ U)
  have h2 := strong_hs_sq_basis (meanOp π U τ) (stdOrthonormalBasis ℝ U)
  have : hsNorm (meanOp π U τ) ^ 2 = ‖projU π U τ‖ ^ 2 := by rw [h2, h]
  exact (sq_eq_sq₀ (strong_hs_nonneg _) (norm_nonneg _)).1 this

end Parseval

/-! ### Tables over `X × C` and their rows -/

section Tables
variable {X C : Type*} [Fintype X] [Fintype C] {E : Type*} [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] (μ : FinWeight X) (ν : FinWeight C)

/-- The table `T(x, c)` as a function of `x` with values in `L²(ν; E)`. -/
def tabRows (T : WL2 (μ.prod ν) E) : WL2 μ (WL2 ν E) :=
  WL2.mk μ fun x => WL2.mk ν fun c => T (x, c)

theorem strong_tabRows_norm (T : WL2 (μ.prod ν) E) : ‖tabRows μ ν T‖ = ‖T‖ := by
  have h : ‖tabRows μ ν T‖ ^ 2 = ‖T‖ ^ 2 := by
    rw [wl2_norm_sq, wl2_norm_sq, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [wl2_norm_sq, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun c _ => ?_)
    show μ.mass x * (ν.mass c * ‖T (x, c)‖ ^ 2) = (μ.mass x * ν.mass c) * ‖T (x, c)‖ ^ 2
    ring
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h

theorem strong_projU_tabRows (U : Submodule ℝ (WL2 μ ℝ)) (T : WL2 (μ.prod ν) E) :
    projU μ U (tabRows μ ν T) = tabRows μ ν (projTab μ ν U T) := by
  funext x
  funext c
  simp only [tabRows, WL2.mk_apply, strong_projU_apply, projTab]
  rw [wl2_sum_apply (m := ν) (E := E)]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  simp only [WL2.smul_apply, meanOp, LinearMap.coe_mk, AddHom.coe_mk, WL2.mk_apply]
  rw [wl2_sum_apply (m := ν) (E := E)]
  simp only [WL2.smul_apply]
  rfl

/-- Subtracting the mean over the context does not increase the norm. -/
theorem strong_center_norm_le (w : WL2 ν E) :
    ‖w - WL2.mk ν (fun _ => ∑ c, ν.mass c • w c)‖ ≤ ‖w‖ := by
  set m : E := ∑ c, ν.mass c • w c with hm
  have hinner : ∑ c, ν.mass c * ⟪w c, m⟫_ℝ = ‖m‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    conv_rhs => rw [hm, sum_inner]
    exact Finset.sum_congr rfl (fun c _ => by rw [real_inner_smul_left])
  have h : ‖w - WL2.mk ν (fun _ => m)‖ ^ 2 = ‖w‖ ^ 2 - ‖m‖ ^ 2 := by
    rw [wl2_norm_sq, wl2_norm_sq]
    have : ∀ c, ν.mass c * ‖(w - WL2.mk ν (fun _ => m)) c‖ ^ 2 =
        ν.mass c * ‖w c‖ ^ 2 - 2 * (ν.mass c * ⟪w c, m⟫_ℝ) + ν.mass c * ‖m‖ ^ 2 := by
      intro c
      simp only [WL2.sub_apply, WL2.mk_apply, norm_sub_sq_real]
      ring
    rw [Finset.sum_congr rfl (fun c _ => this c), Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.sum_mul, hinner, ν.sum_one]
    ring
  have h2 : ‖w - WL2.mk ν (fun _ => m)‖ ^ 2 ≤ ‖w‖ ^ 2 := by
    rw [h]; nlinarith [sq_nonneg ‖m‖]
  exact strong_le_of_sq_le (norm_nonneg _) h2

theorem strong_centerC_norm_le (T : WL2 (μ.prod ν) E) : ‖centerC μ ν T‖ ≤ ‖T‖ := by
  rw [← strong_tabRows_norm μ ν T, ← strong_tabRows_norm μ ν (centerC μ ν T)]
  refine strong_le_of_sq_le (norm_nonneg _) ?_
  rw [wl2_norm_sq, wl2_norm_sq]
  refine Finset.sum_le_sum (fun x _ => ?_)
  refine mul_le_mul_of_nonneg_left ?_ (μ.pos x).le
  have hx : (tabRows μ ν (centerC μ ν T)) x =
      (tabRows μ ν T) x - WL2.mk ν (fun _ => ∑ c, ν.mass c • (tabRows μ ν T) x c) := by
    funext c
    simp [tabRows, centerC]
  rw [hx]
  exact pow_le_pow_left₀ (norm_nonneg _) (strong_center_norm_le ν _) 2

theorem strong_Qop_norm_le (U : Submodule ℝ (WL2 μ ℝ)) (T : WL2 (μ.prod ν) E) :
    ‖Qop μ ν U T‖ ≤ ‖T‖ := by
  have h1 : ‖Qop μ ν U T‖ ≤ ‖centerC μ ν T‖ := by
    show ‖projTab μ ν U (centerC μ ν T)‖ ≤ _
    rw [← strong_tabRows_norm μ ν (projTab μ ν U (centerC μ ν T)),
      ← strong_projU_tabRows, ← strong_tabRows_norm μ ν (centerC μ ν T)]
    exact strong_projU_norm_le μ U _
  exact h1.trans (strong_centerC_norm_le μ ν T)

/-- `K_T f` is the mean operator of the centered rows of `T`. -/
theorem strong_tabOp_coe (H : Submodule ℝ (WL2 μ ℝ)) (T : WL2 (μ.prod ν) E) (f : H) :
    ((tabOp μ ν H T f : zeroMean ν E) : WL2 ν E) =
      meanOp μ H (tabRows μ ν (centerC μ ν T)) f := by
  funext c
  show (∑ y, (μ.mass y * (f : WL2 μ ℝ) y) • T (y, c)) -
      ∑ c', ν.mass c' • ∑ y, (μ.mass y * (f : WL2 μ ℝ) y) • T (y, c') = _
  show _ = (∑ y, (μ.mass y * (f : WL2 μ ℝ) y) • (tabRows μ ν (centerC μ ν T)) y) c
  rw [wl2_sum_apply (m := ν) (E := E)]
  simp only [WL2.smul_apply, tabRows, WL2.mk_apply, centerC, LinearMap.coe_mk, AddHom.coe_mk,
    smul_sub, Finset.sum_sub_distrib, Finset.smul_sum]
  congr 1
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun y _ => Finset.sum_congr rfl (fun c' _ => smul_comm _ _ _))

set_option maxHeartbeats 800000 in
/-- Parseval's identity for the operator `K_T` on `U ≤ H`: `∑_j ‖K_T f_j‖² = ‖Q_U T‖²`. -/
theorem strong_tabOp_sq [FiniteDimensional ℝ E] (H U : Submodule ℝ (WL2 μ ℝ)) (hUH : U ≤ H)
    (T : WL2 (μ.prod ν) E) {κ : Type*} [Fintype κ] (f : OrthonormalBasis κ ℝ U) :
    ∑ j, ‖tabOp μ ν H T ⟨f j, hUH (f j).2⟩‖ ^ 2 = ‖Qop μ ν U T‖ ^ 2 := by
  have h1 : ∀ j, ‖tabOp μ ν H T ⟨f j, hUH (f j).2⟩‖ =
      ‖meanOp μ U (tabRows μ ν (centerC μ ν T)) (f j)‖ := by
    intro j
    have h2 := strong_tabOp_coe μ ν H T ⟨f j, hUH (f j).2⟩
    have h3 : ∀ τ : WL2 μ (WL2 ν E),
        meanOp μ H τ ⟨f j, hUH (f j).2⟩ = meanOp μ U τ (f j) := fun τ => rfl
    rw [h3] at h2
    exact (Submodule.coe_norm _).trans (congrArg (fun w : WL2 ν E => ‖w‖) h2)
  rw [Finset.sum_congr rfl (fun j _ => by rw [h1 j]), strong_meanOp_sq μ U _ f,
    strong_projU_tabRows, strong_tabRows_norm]
  rfl

end Tables

end
end LTIntRelease.LTInt.Ch5
