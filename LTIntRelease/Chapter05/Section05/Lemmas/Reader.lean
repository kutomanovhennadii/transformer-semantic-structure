/- Auxiliary lemmas for Section 5.5 of the paper: the state after the removal and the remainder table (Definitions 484-487). -/
import LTIntRelease.Chapter05.Section05.Lemmas.Projectors
import LTIntRelease.Chapter05.Core.CausalUse

namespace LTIntRelease.LTInt.Ch5
open scoped InnerProductSpace
open Finset
noncomputable section

/-! ### The reader: the state after the removal and the remainder table -/

/-- The projection of the direct sum of the ports onto the port `i`, as a linear map. -/
def portProj {ι : Type*} [Fintype ι] {Zi : ι → Type*} [∀ i, NormedAddCommGroup (Zi i)]
    [∀ i, InnerProductSpace ℝ (Zi i)] (i : ι) : PiLp 2 Zi →ₗ[ℝ] Zi i where
  toFun z := z i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem norm_apply_le_div {X V : Type*} [Fintype X] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (μ : FinWeight X) (f : WL2 μ V) (M : ℝ) (hM : ‖f‖ ≤ M) (x : X) :
    ‖f x‖ ≤ M / Real.sqrt μ.minMass := by
  have h0 := μ.minMass_pos
  have hM0 : 0 ≤ M := (norm_nonneg _).trans hM
  have h1 : μ.minMass * ‖f x‖ ^ 2 ≤ M ^ 2 := by
    calc μ.minMass * ‖f x‖ ^ 2 ≤ μ.mass x * ‖f x‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (μ.minMass_le x) (sq_nonneg _)
      _ ≤ ‖f‖ ^ 2 := WL2.norm_mass_mul_sq_le f x
      _ ≤ M ^ 2 := by nlinarith [norm_nonneg f]
  rw [le_div_iff₀ (Real.sqrt_pos.2 h0)]
  refine le_of_sq_le_sq_nonneg hM0 ?_
  rw [mul_pow, Real.sq_sqrt h0.le]
  nlinarith

section Reader
variable {X C ι : Type*} [Fintype X] [Fintype C] [Fintype ι]
  {Zi : ι → Type*} [∀ i, NormedAddCommGroup (Zi i)] [∀ i, InnerProductSpace ℝ (Zi i)]
  {Bs E : Type*} [AddCommGroup Bs] [Module ℝ Bs] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (R : JointReader X C ι Zi Bs E)

theorem JointReader.projU_Zt_apply (U : Submodule ℝ (WL2 R.μ ℝ)) (x : X) (i : ι) :
    projU R.μ U R.Zt x i = projU R.μ U (WL2.mk R.μ fun x => R.Z x i) x :=
  (congrFun (projU_comp_linear R.μ U (portProj i) R.Zt) x).symm

theorem JointReader.Zminus_apply (U : Submodule ℝ (WL2 R.μ ℝ))
    (hU : ∀ f ∈ U, ∑ x, R.μ.mass x * f x = 0) (x : X) :
    R.Zminus U x = R.z0 + R.Rvec U x := by
  refine PiLp.ext (fun i => ?_)
  have hc : projU R.μ U (WL2.mk R.μ fun x => R.Z x i - R.zi0 i) =
      projU R.μ U (WL2.mk R.μ fun x => R.Z x i) := by
    have : (WL2.mk R.μ fun x => R.Z x i - R.zi0 i) =
        WL2.mk R.μ (fun x => R.Z x i) - WL2.mk R.μ fun _ => R.zi0 i := rfl
    rw [this, map_sub, projU_const R.μ U hU, sub_zero]
  show R.Z x i - projU R.μ U R.Zt x i = R.zi0 i + (R.Z x i - R.zi0 i -
    projU R.μ U (WL2.mk R.μ fun x => R.Z x i - R.zi0 i) x)
  rw [hc, JointReader.projU_Zt_apply]
  abel

theorem JointReader.Yminus_apply (U : Submodule ℝ (WL2 R.μ ℝ))
    (hU : ∀ f ∈ U, ∑ x, R.μ.mass x * f x = 0) (x : X) (c : C) :
    R.Yminus U (x, c) = R.Gc c (R.z0 + R.Rvec U x) := by
  show R.Gc c (R.Zminus U x) = _
  rw [R.Zminus_apply U hU x]

theorem JointReader.projU_Rvec (U : Submodule ℝ (WL2 R.μ ℝ)) :
    projU R.μ U (WL2.mk R.μ (R.Rvec U)) = 0 := by
  refine WL2.ext (fun x => ?_)
  refine PiLp.ext (fun i => ?_)
  have h1 := projU_comp_linear R.μ U (portProj i) (WL2.mk R.μ (R.Rvec U))
  have h3 : projU R.μ U (R.Rport U i) = 0 := by
    unfold JointReader.Rport
    rw [map_sub, projU_idem, sub_self]
  have h4 : (WL2.mk R.μ fun x => portProj i ((WL2.mk R.μ (R.Rvec U)) x)) = R.Rport U i := rfl
  rw [h4, h3] at h1
  exact (congrFun h1 x).symm

theorem JointReader.coefU_Rvec (U : Submodule ℝ (WL2 R.μ ℝ)) (k : Fin (Module.finrank ℝ U)) :
    coefU R.μ U k (WL2.mk R.μ (R.Rvec U)) = 0 :=
  coefU_eq_zero_of_projU _ _ _ (R.projU_Rvec U) k

theorem JointReader.S_nonneg (i : ι) : 0 ≤ R.S i := Real.sqrt_nonneg _

theorem JointReader.norm_Zport_sub_eq (i : ι) :
    ‖WL2.mk R.μ fun x => R.Z x i - R.zi0 i‖ = R.S i := by
  have h := WL2.norm_sq_eq (WL2.mk R.μ fun x => R.Z x i - R.zi0 i)
  have h2 : R.S i = Real.sqrt (‖WL2.mk R.μ fun x => R.Z x i - R.zi0 i‖ ^ 2) :=
    congrArg Real.sqrt h.symm
  rw [h2, Real.sqrt_sq (norm_nonneg _)]

theorem JointReader.norm_Rport_le (U : Submodule ℝ (WL2 R.μ ℝ)) (i : ι) :
    ‖R.Rport U i‖ ≤ R.S i := by
  rw [← R.norm_Zport_sub_eq i]
  exact norm_sub_projU_le R.μ U _

theorem JointReader.Z_mem_D (Dm : MessageDomains R) (x : X) (i : ι) : R.Z x i ∈ Dm.D i := by
  refine Dm.ball i ?_
  rw [Metric.mem_closedBall, dist_eq_norm]
  exact norm_apply_le_div R.μ (WL2.mk R.μ fun x => R.Z x i - R.zi0 i) (R.S i)
    (R.norm_Zport_sub_eq i).le x

theorem JointReader.zi0_add_Rport_mem (Dm : MessageDomains R) (U : Submodule ℝ (WL2 R.μ ℝ))
    (x : X) (i : ι) : R.zi0 i + R.Rport U i x ∈ Dm.D i := by
  refine Dm.ball i ?_
  rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left]
  exact norm_apply_le_div R.μ (R.Rport U i) (R.S i) (R.norm_Rport_le U i) x

theorem JointReader.Tik_nonneg (U : Submodule ℝ (WL2 R.μ ℝ)) (i k : ι) : 0 ≤ R.Tik U i k :=
  Real.sqrt_nonneg _

theorem JointReader.Tik_le (U : Submodule ℝ (WL2 R.μ ℝ)) (i k : ι) :
    R.Tik U i k ≤ R.S i * R.S k / Real.sqrt R.μ.minMass := by
  have h0 := R.μ.minMass_pos
  unfold JointReader.Tik
  rw [Real.sqrt_le_iff]
  refine ⟨div_nonneg (mul_nonneg (R.S_nonneg i) (R.S_nonneg k)) (Real.sqrt_nonneg _), ?_⟩
  have hβ : ∀ x, ‖R.Rport U k x‖ ^ 2 ≤ (R.S k / Real.sqrt R.μ.minMass) ^ 2 := by
    intro x
    have h := norm_apply_le_div R.μ (R.Rport U k) _ (R.norm_Rport_le U k) x
    nlinarith [norm_nonneg (R.Rport U k x)]
  have hi : ‖R.Rport U i‖ ^ 2 ≤ R.S i ^ 2 := by
    have := R.norm_Rport_le U i
    nlinarith [norm_nonneg (R.Rport U i)]
  calc ∑ x, R.μ.mass x * (‖R.Rport U i x‖ ^ 2 * ‖R.Rport U k x‖ ^ 2)
      ≤ ∑ x, R.μ.mass x * (‖R.Rport U i x‖ ^ 2 * (R.S k / Real.sqrt R.μ.minMass) ^ 2) :=
        Finset.sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (hβ x) (sq_nonneg _)) (R.μ.pos x).le)
    _ = (R.S k / Real.sqrt R.μ.minMass) ^ 2 * ‖R.Rport U i‖ ^ 2 := by
        rw [WL2.norm_sq_eq (R.Rport U i), Finset.mul_sum]
        refine Finset.sum_congr rfl (fun x _ => ?_)
        ring
    _ ≤ (R.S k / Real.sqrt R.μ.minMass) ^ 2 * R.S i ^ 2 :=
        mul_le_mul_of_nonneg_left hi (sq_nonneg _)
    _ = (R.S i * R.S k / Real.sqrt R.μ.minMass) ^ 2 := by
        rw [div_pow, div_pow, mul_pow]
        ring

theorem JointReader.BU_nonneg (Dm : MessageDomains R) (U : Submodule ℝ (WL2 R.μ ℝ)) :
    0 ≤ R.BU Dm U :=
  mul_nonneg (by norm_num) (Real.sqrt_nonneg _)

theorem JointReader.BU_le_B0 (Dm : MessageDomains R) (U : Submodule ℝ (WL2 R.μ ℝ)) :
    R.BU Dm U ≤ R.B0 Dm := by
  have h0 := R.μ.minMass_pos
  have hs0 := Real.sqrt_pos.2 h0
  set q : C → ℝ := fun c => ∑ i, ∑ k, Dm.M i k c * (R.S i * R.S k) with hq
  have hT : ∀ c, ∑ i, ∑ k, Dm.M i k c * R.Tik U i k ≤ q c / Real.sqrt R.μ.minMass := by
    intro c
    simp only [hq, Finset.sum_div]
    refine Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun k _ => ?_))
    calc Dm.M i k c * R.Tik U i k ≤ Dm.M i k c * (R.S i * R.S k / Real.sqrt R.μ.minMass) :=
          mul_le_mul_of_nonneg_left (R.Tik_le U i k) (Dm.M_nonneg i k c)
      _ = Dm.M i k c * (R.S i * R.S k) / Real.sqrt R.μ.minMass := by ring
  have hT0 : ∀ c, 0 ≤ ∑ i, ∑ k, Dm.M i k c * R.Tik U i k := fun c =>
    Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun k _ =>
      mul_nonneg (Dm.M_nonneg i k c) (R.Tik_nonneg U i k)))
  have hA : ∑ c, R.ν.mass c * (∑ i, ∑ k, Dm.M i k c * R.Tik U i k) ^ 2 ≤
      (∑ c, R.ν.mass c * q c ^ 2) / R.μ.minMass := by
    rw [Finset.sum_div]
    refine Finset.sum_le_sum (fun c _ => ?_)
    have h1 := hT c
    have h2 : (∑ i, ∑ k, Dm.M i k c * R.Tik U i k) ^ 2 ≤ (q c / Real.sqrt R.μ.minMass) ^ 2 := by
      nlinarith [hT0 c]
    rw [div_pow, Real.sq_sqrt h0.le] at h2
    calc R.ν.mass c * (∑ i, ∑ k, Dm.M i k c * R.Tik U i k) ^ 2
        ≤ R.ν.mass c * (q c ^ 2 / R.μ.minMass) :=
          mul_le_mul_of_nonneg_left h2 (R.ν.pos c).le
      _ = R.ν.mass c * q c ^ 2 / R.μ.minMass := by ring
  have hB0 : 0 ≤ ∑ c, R.ν.mass c * q c ^ 2 :=
    Finset.sum_nonneg (fun c _ => mul_nonneg (R.ν.pos c).le (sq_nonneg _))
  unfold JointReader.BU JointReader.B0
  have hsq : Real.sqrt (∑ c, R.ν.mass c * (∑ i, ∑ k, Dm.M i k c * R.Tik U i k) ^ 2) ≤
      Real.sqrt (∑ c, R.ν.mass c * q c ^ 2) / Real.sqrt R.μ.minMass := by
    rw [← Real.sqrt_div hB0]
    exact Real.sqrt_le_sqrt hA
  calc 1 / 2 * Real.sqrt (∑ c, R.ν.mass c * (∑ i, ∑ k, Dm.M i k c * R.Tik U i k) ^ 2)
      ≤ 1 / 2 * (Real.sqrt (∑ c, R.ν.mass c * q c ^ 2) / Real.sqrt R.μ.minMass) :=
        mul_le_mul_of_nonneg_left hsq (by norm_num)
    _ = 1 / (2 * Real.sqrt R.μ.minMass) * Real.sqrt (∑ c, R.ν.mass c * q c ^ 2) := by
        field_simp

/-- The Taylor remainder table: `G_c(z_0 + R_U(x)) - G_c(z_0) - DG_c(z_0) R_U(x)`. -/
def JointReader.taylorRem (Dm : MessageDomains R) (U : Submodule ℝ (WL2 R.μ ℝ)) :
    WL2 (R.μ.prod R.ν) E :=
  WL2.mk (R.μ.prod R.ν) fun p =>
    R.Gc p.2 (R.z0 + R.Rvec U p.1) - R.Gc p.2 R.z0 - Dm.DG p.2 (R.Rvec U p.1)

theorem JointReader.norm_w (U : Submodule ℝ (WL2 R.μ ℝ)) (i k : ι) :
    ‖WL2.mk R.μ fun x => ‖R.Rport U i x‖ * ‖R.Rport U k x‖‖ = R.Tik U i k := by
  have h := WL2.norm_sq_eq (WL2.mk R.μ fun x => ‖R.Rport U i x‖ * ‖R.Rport U k x‖)
  have h2 : R.Tik U i k =
      Real.sqrt (‖WL2.mk R.μ fun x => ‖R.Rport U i x‖ * ‖R.Rport U k x‖‖ ^ 2) := by
    rw [h]
    unfold JointReader.Tik
    congr 1
    refine Finset.sum_congr rfl (fun x _ => ?_)
    simp only [WL2.mk_apply, norm_mul, norm_norm, mul_pow]
  rw [h2, Real.sqrt_sq (norm_nonneg _)]

theorem JointReader.remTab_slice_norm_le (Dm : MessageDomains R) (U : Submodule ℝ (WL2 R.μ ℝ))
    (c : C) : ‖slice R.μ R.ν (R.taylorRem Dm U) c‖ ≤
      (1 / 2) * ∑ i, ∑ k, Dm.M i k c * R.Tik U i k := by
  set w : ι → ι → WL2 R.μ ℝ := fun i k =>
    WL2.mk R.μ fun x => ‖R.Rport U i x‖ * ‖R.Rport U k x‖ with hw
  set g : WL2 R.μ ℝ := (1 / 2 : ℝ) • ∑ i, ∑ k, Dm.M i k c • w i k with hg
  have hpt : ∀ x, ‖slice R.μ R.ν (R.taylorRem Dm U) c x‖ ≤ g x := by
    intro x
    have hmem : ∀ i, R.zi0 i + R.Rvec U x i ∈ Dm.D i := fun i => R.zi0_add_Rport_mem Dm U x i
    have h := Dm.remainder c (R.Rvec U x) hmem
    have hgx : g x = (1 / 2) * ∑ i, ∑ k, Dm.M i k c * (‖R.Rport U i x‖ * ‖R.Rport U k x‖) := by
      simp only [hg, hw, WL2.smul_apply, WL2.sum_apply, smul_eq_mul, WL2.mk_apply]
    rw [hgx]
    exact h
  have h1 := WL2.norm_le_of_le _ g hpt
  refine h1.trans ?_
  rw [hg, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun i _ => ?_))
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun k _ => ?_))
  rw [norm_smul, Real.norm_of_nonneg (Dm.M_nonneg i k c), hw]
  exact le_of_eq (by rw [R.norm_w U i k])

theorem JointReader.remTab_norm_le (Dm : MessageDomains R) (U : Submodule ℝ (WL2 R.μ ℝ)) :
    ‖R.taylorRem Dm U‖ ≤ R.BU Dm U := by
  refine le_of_sq_le_sq_nonneg (R.BU_nonneg Dm U) ?_
  rw [norm_sq_tab_slice R.μ R.ν (R.taylorRem Dm U)]
  have hA0 : 0 ≤ ∑ c, R.ν.mass c * (∑ i, ∑ k, Dm.M i k c * R.Tik U i k) ^ 2 :=
    Finset.sum_nonneg (fun c _ => mul_nonneg (R.ν.pos c).le (sq_nonneg _))
  have hB : (R.BU Dm U) ^ 2 =
      ∑ c, R.ν.mass c * ((1 / 2) * ∑ i, ∑ k, Dm.M i k c * R.Tik U i k) ^ 2 := by
    unfold JointReader.BU
    rw [mul_pow, Real.sq_sqrt hA0, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun c _ => ?_)
    ring
  rw [hB]
  refine Finset.sum_le_sum (fun c _ => mul_le_mul_of_nonneg_left ?_ (R.ν.pos c).le)
  have h := R.remTab_slice_norm_le Dm U c
  nlinarith [norm_nonneg (slice R.μ R.ν (R.taylorRem Dm U) c)]

/-- The table `(x, c) ↦ G_c(z_0)`. -/
def JointReader.baseTab : WL2 (R.μ.prod R.ν) E :=
  WL2.mk (R.μ.prod R.ν) fun p => R.Gc p.2 R.z0

/-- The table `(x, c) ↦ DG_c(z_0) R_U(x)`. -/
def JointReader.taylorLin (Dm : MessageDomains R) (U : Submodule ℝ (WL2 R.μ ℝ)) :
    WL2 (R.μ.prod R.ν) E :=
  WL2.mk (R.μ.prod R.ν) fun p => Dm.DG p.2 (R.Rvec U p.1)

theorem JointReader.Yminus_taylor (Dm : MessageDomains R) (U : Submodule ℝ (WL2 R.μ ℝ))
    (hU : ∀ f ∈ U, ∑ x, R.μ.mass x * f x = 0) :
    R.readTab (R.Zt - projU R.μ U R.Zt) = R.baseTab + R.taylorLin Dm U + R.taylorRem Dm U := by
  refine WL2.ext (fun p => ?_)
  obtain ⟨x, c⟩ := p
  have h := R.Yminus_apply U hU x c
  show R.Yminus U (x, c) = R.Gc c R.z0 + Dm.DG c (R.Rvec U x) +
    (R.Gc c (R.z0 + R.Rvec U x) - R.Gc c R.z0 - Dm.DG c (R.Rvec U x))
  rw [h]
  abel

theorem JointReader.Qop_baseTab (U : Submodule ℝ (WL2 R.μ ℝ))
    (hU : ∀ f ∈ U, ∑ x, R.μ.mass x * f x = 0) : Qop R.μ R.ν U R.baseTab = 0 :=
  Qop_const_x R.μ R.ν U hU _ (fun c => R.Gc c R.z0) (fun _ _ => rfl)

theorem JointReader.Qop_linTab (Dm : MessageDomains R) (U : Submodule ℝ (WL2 R.μ ℝ)) :
    Qop R.μ R.ν U (R.taylorLin Dm U) = 0 :=
  Qop_linear_kill R.μ R.ν U (fun c => (Dm.DG c).toLinearMap) (R.Rvec U) (R.coefU_Rvec U)

theorem JointReader.Qop_Cu (U : Submodule ℝ (WL2 R.μ ℝ)) :
    Qop R.μ R.ν U (R.Cu U) = Qop R.μ R.ν U R.Y - Qop R.μ R.ν U (R.Yminus U) := by
  have h : R.Cu U = (R.Y - R.Yminus U) - WL2.mk (R.μ.prod R.ν)
      (fun p => R.G (R.Z p.1) R.barB - R.G (R.Zminus U p.1) R.barB) := by
    refine WL2.ext fun p => ?_
    show R.G (R.Z p.1) (R.B p.2) - R.G (R.Zminus U p.1) (R.B p.2) - R.G (R.Z p.1) R.barB +
      R.G (R.Zminus U p.1) R.barB = (R.G (R.Z p.1) (R.B p.2) - R.G (R.Zminus U p.1) (R.B p.2)) -
      (R.G (R.Z p.1) R.barB - R.G (R.Zminus U p.1) R.barB)
    abel
  rw [h, map_sub, map_sub,
    Qop_const_c R.μ R.ν U (WL2.mk (R.μ.prod R.ν)
      (fun p => R.G (R.Z p.1) R.barB - R.G (R.Zminus U p.1) R.barB))
      (fun x => R.G (R.Z x) R.barB - R.G (R.Zminus U x) R.barB)
      (fun _ _ => rfl), sub_zero]

theorem JointReader.jU_eq (U : Submodule ℝ (WL2 R.μ ℝ)) (hpos : 0 < R.a U) :
    R.jU U = ‖Qop R.μ R.ν U R.Y‖ - ⟪(‖Qop R.μ R.ν U R.Y‖⁻¹ : ℝ) • Qop R.μ R.ν U R.Y,
      Qop R.μ R.ν U (R.Yminus U)⟫_ℝ := by
  unfold JointReader.jU
  rw [R.Qop_Cu U]
  exact (P04.directedUse_eq_inner (Qop R.μ R.ν U R.Y) (Qop R.μ R.ν U (R.Yminus U)) hpos).symm

theorem JointReader.readTab_lip (Dm : MessageDomains R) (L : ℝ) (hL : 0 < L)
    (hLip : ∀ (c : C) (z z' : PiLp 2 Zi), (∀ i, z i ∈ Dm.D i) → (∀ i, z' i ∈ Dm.D i) →
      ‖R.Gc c z - R.Gc c z'‖ ≤ L * ‖z - z'‖)
    (z z' : WL2 R.μ (PiLp 2 Zi)) (hz : ∀ x i, z x i ∈ Dm.D i) (hz' : ∀ x i, z' x i ∈ Dm.D i) :
    ‖R.readTab z - R.readTab z'‖ ≤ L * ‖z - z'‖ := by
  refine le_of_sq_le_sq_nonneg (mul_nonneg hL.le (norm_nonneg _)) ?_
  rw [norm_sq_tab R.μ R.ν (R.readTab z - R.readTab z'), mul_pow, WL2.norm_sq_eq (z - z'),
    Finset.mul_sum]
  refine Finset.sum_le_sum (fun x _ => ?_)
  have h1 : ∀ c, ‖(R.readTab z - R.readTab z') (x, c)‖ ^ 2 ≤ L ^ 2 * ‖(z - z') x‖ ^ 2 := by
    intro c
    have h := hLip c (z x) (z' x) (hz x) (hz' x)
    have h2 : ‖(R.readTab z - R.readTab z') (x, c)‖ ≤ L * ‖(z - z') x‖ := h
    nlinarith [norm_nonneg ((R.readTab z - R.readTab z') (x, c)), norm_nonneg ((z - z') x)]
  have h3 : ∑ c, R.ν.mass c * ‖(R.readTab z - R.readTab z') (x, c)‖ ^ 2 ≤
      L ^ 2 * ‖(z - z') x‖ ^ 2 := by
    calc ∑ c, R.ν.mass c * ‖(R.readTab z - R.readTab z') (x, c)‖ ^ 2
        ≤ ∑ c, R.ν.mass c * (L ^ 2 * ‖(z - z') x‖ ^ 2) :=
          Finset.sum_le_sum (fun c _ => mul_le_mul_of_nonneg_left (h1 c) (R.ν.pos c).le)
      _ = L ^ 2 * ‖(z - z') x‖ ^ 2 := by rw [← Finset.sum_mul, R.ν.sum_one, one_mul]
  calc R.μ.mass x * ∑ c, R.ν.mass c * ‖(R.readTab z - R.readTab z') (x, c)‖ ^ 2
      ≤ R.μ.mass x * (L ^ 2 * ‖(z - z') x‖ ^ 2) := mul_le_mul_of_nonneg_left h3 (R.μ.pos x).le
    _ = L ^ 2 * (R.μ.mass x * ‖(z - z') x‖ ^ 2) := by ring

end Reader

end
end LTIntRelease.LTInt.Ch5
