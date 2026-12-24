/- Auxiliary lemmas for Section 5.5 of the paper: the consequences of a bound for the remainder
(Theorem 488) and the directional estimate of the remainder (Theorem 489). -/
import LTIntRelease.Chapter05.Section05.Lemmas.Reader

namespace LTIntRelease.LTInt.Ch5
open scoped InnerProductSpace
open Finset
noncomputable section

/-! ### The consequences of a bound for the remainder -/

section Forced
variable {X C ι : Type*} [Fintype X] [Fintype C] [Fintype ι]
  {Zi : ι → Type*} [∀ i, NormedAddCommGroup (Zi i)] [∀ i, InnerProductSpace ℝ (Zi i)]
  {Bs E : Type*} [AddCommGroup Bs] [Module ℝ Bs] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (R : JointReader X C ι Zi Bs E)

theorem JointReader.remainder_le (Dm : MessageDomains R) (U : Submodule ℝ (WL2 R.μ ℝ))
    (hU : ∀ f ∈ U, ∑ x, R.μ.mass x * f x = 0) :
    ‖Qop R.μ R.ν U (R.Yminus U)‖ ≤ R.BU Dm U := by
  have h : R.Yminus U = R.baseTab + R.taylorLin Dm U + R.taylorRem Dm U := R.Yminus_taylor Dm U hU
  have h2 : Qop R.μ R.ν U (R.Yminus U) = Qop R.μ R.ν U (R.taylorRem Dm U) := by
    rw [h, map_add, map_add, R.Qop_baseTab U hU, R.Qop_linTab Dm U, zero_add, zero_add]
  rw [h2]
  exact (norm_Qop_le R.μ R.ν U _).trans (R.remTab_norm_le Dm U)

theorem JointReader.target_lower (U : Submodule ℝ (WL2 R.μ ℝ)) : R.astar U - R.e ≤ R.a U := by
  have h : Qop R.μ R.ν U R.Fs = Qop R.μ R.ν U R.Y - Qop R.μ R.ν U (R.Y - R.Fs) := by
    rw [map_sub, sub_sub_cancel]
  have h1 := norm_sub_le (Qop R.μ R.ν U R.Y) (Qop R.μ R.ν U (R.Y - R.Fs))
  rw [← h] at h1
  have h2 := norm_Qop_le R.μ R.ν U (R.Y - R.Fs)
  unfold JointReader.astar JointReader.a JointReader.e
  linarith

/-- The conclusions of Theorem 488 for any upper bound `β` of the remainder. -/
theorem JointReader.forced_of_bound (U : Submodule ℝ (WL2 R.μ ℝ)) (β : ℝ)
    (hβ : ‖Qop R.μ R.ν U (R.Yminus U)‖ ≤ β) (hgap : R.e + β < R.astar U) :
    (R.astar U - R.e - β ≤ R.jU U ∧ 0 < R.astar U - R.e - β ∧ 0 < R.a U) ∧
      projU R.μ U R.Zt ≠ 0 := by
  have ha := R.target_lower U
  have hβ0 : 0 ≤ β := (norm_nonneg _).trans hβ
  have hpos : 0 < R.a U := by linarith
  have hj := R.jU_eq U hpos
  have hl := P04.directedUse_lower (Qop R.μ R.ν U R.Y) (Qop R.μ R.ν U (R.Yminus U)) β hpos hβ
  rw [← hj] at hl
  have ha' : R.astar U - R.e ≤ ‖Qop R.μ R.ν U R.Y‖ := ha
  have hj1 : R.astar U - R.e - β ≤ R.jU U := by linarith
  refine ⟨⟨hj1, by linarith, hpos⟩, fun h0 => ?_⟩
  have hY : R.Yminus U = R.Y := by
    show R.readTab (R.Zt - projU R.μ U R.Zt) = R.readTab R.Zt
    rw [h0, sub_zero]
  have hself := P04.directedUse_self (Qop R.μ R.ν U R.Y) hpos
  rw [hY, hself] at hj
  linarith

theorem JointReader.Zminus_mem_D (Dm : MessageDomains R) (U : Submodule ℝ (WL2 R.μ ℝ))
    (hU : ∀ f ∈ U, ∑ x, R.μ.mass x * f x = 0) (x : X) (i : ι) : R.Zminus U x i ∈ Dm.D i := by
  have h : R.Zminus U x i = R.zi0 i + R.Rport U i x :=
    congrArg (fun z : PiLp 2 Zi => z i) (R.Zminus_apply U hU x)
  rw [h]
  exact R.zi0_add_Rport_mem Dm U x i

/-- The lower bound for the removed component for any upper bound `β` of the remainder. -/
theorem JointReader.component_of_bound (Dm : MessageDomains R) (U : Submodule ℝ (WL2 R.μ ℝ))
    (hU : ∀ f ∈ U, ∑ x, R.μ.mass x * f x = 0) (β : ℝ)
    (hβ : ‖Qop R.μ R.ν U (R.Yminus U)‖ ≤ β) (L : ℝ) (hL : 0 < L)
    (hLip : ∀ (c : C) (z z' : PiLp 2 Zi), (∀ i, z i ∈ Dm.D i) → (∀ i, z' i ∈ Dm.D i) →
      ‖R.Gc c z - R.Gc c z'‖ ≤ L * ‖z - z'‖) :
    (R.astar U - R.e - β) / L ≤ ‖projU R.μ U R.Zt‖ := by
  have h := R.readTab_lip Dm L hL hLip R.Zt (R.Zt - projU R.μ U R.Zt) (fun x i => R.Z_mem_D Dm x i)
    (fun x i => R.Zminus_mem_D Dm U hU x i)
  rw [sub_sub_cancel] at h
  have h' : ‖R.Y - R.Yminus U‖ ≤ L * ‖projU R.μ U R.Zt‖ := h
  have ha := R.target_lower U
  have h1 : Qop R.μ R.ν U R.Y =
      Qop R.μ R.ν U (R.Y - R.Yminus U) + Qop R.μ R.ν U (R.Yminus U) := by
    rw [map_sub, sub_add_cancel]
  have h2 : R.a U ≤ ‖Qop R.μ R.ν U (R.Y - R.Yminus U)‖ + ‖Qop R.μ R.ν U (R.Yminus U)‖ := by
    unfold JointReader.a
    rw [h1]
    exact norm_add_le _ _
  have h3 := norm_Qop_le R.μ R.ν U (R.Y - R.Yminus U)
  rw [div_le_iff₀ hL, mul_comm]
  linarith

end Forced

/-! ### The integral remainder along a segment -/

/-- The second-order remainder of a path is bounded by the weighted mean square of the second
derivative; the space of values need not be complete. -/
theorem taylor_sq_le {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (g g₁ g₂ : ℝ → V)
    (h₁ : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt g (g₁ t) t)
    (h₂ : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt g₁ (g₂ t) t)
    (hc : ContinuousOn g₂ (Set.Icc 0 1)) :
    ‖g 1 - g 0 - g₁ 0‖ ^ 2 ≤ (1 / 4) * ∫ t in (0 : ℝ)..1, 2 * (1 - t) * ‖g₂ t‖ ^ 2 := by
  obtain ⟨u, hu⟩ : ∃ u, u = g 1 - g 0 - g₁ 0 := ⟨_, rfl⟩
  have h01 : (0 : ℝ) ≤ 1 := zero_le_one
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun t => ⟪u, g t + (1 - t) • g₁ t⟫_ℝ) ((1 - t) * ⟪u, g₂ t⟫_ℝ) t := by
    intro t ht
    rw [Set.uIcc_of_le h01] at ht
    have a1 : HasDerivAt (fun t : ℝ => 1 - t) (-1) t := by
      simpa using (hasDerivAt_id t).const_sub 1
    have a2 := (h₁ t ht).add (a1.smul (h₂ t ht))
    have a3 := ((innerSL ℝ u).hasFDerivAt (x := g t + (1 - t) • g₁ t)).comp_hasDerivAt t a2
    refine a3.congr_deriv ?_
    have e : g₁ t + ((1 - t) • g₂ t + (-1 : ℝ) • g₁ t) = (1 - t) • g₂ t := by
      rw [neg_one_smul]
      abel
    show ⟪u, g₁ t + ((1 - t) • g₂ t + (-1 : ℝ) • g₁ t)⟫_ℝ = _
    rw [e, real_inner_smul_right]
  have hsub : ContinuousOn (fun t : ℝ => 1 - t) (Set.Icc 0 1) :=
    (continuous_const.sub continuous_id').continuousOn
  have hin : ContinuousOn (fun t => ⟪u, g₂ t⟫_ℝ) (Set.Icc 0 1) :=
    (innerSL ℝ u).continuous.comp_continuousOn hc
  have i1 : IntervalIntegrable (fun t => (1 - t) * ⟪u, g₂ t⟫_ℝ) MeasureTheory.volume 0 1 :=
    (hsub.mul hin).intervalIntegrable_of_Icc h01
  have i2 : IntervalIntegrable (fun t : ℝ => (1 - t) * ‖u‖ ^ 2) MeasureTheory.volume 0 1 :=
    (hsub.mul continuousOn_const).intervalIntegrable_of_Icc h01
  have i3 : IntervalIntegrable (fun t => (1 / 8 : ℝ) * (2 * (1 - t) * ‖g₂ t‖ ^ 2))
      MeasureTheory.volume 0 1 :=
    (continuousOn_const.mul ((continuousOn_const.mul hsub).mul (hc.norm.pow 2))).intervalIntegrable_of_Icc
      h01
  have hval : ∫ t in (0 : ℝ)..1, (1 - t) * ⟪u, g₂ t⟫_ℝ = ‖u‖ ^ 2 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv i1]
    have e : (g 1 + (1 - 1 : ℝ) • g₁ 1) - (g 0 + (1 - 0 : ℝ) • g₁ 0) = u := by
      rw [hu, sub_self, zero_smul, sub_zero, one_smul]
      abel
    rw [← inner_sub_right, e, real_inner_self_eq_norm_sq]
  have hhalf : ∫ t in (0 : ℝ)..1, (1 - t) = 1 / 2 := by
    rw [intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _)
      (continuous_id'.intervalIntegrable _ _), intervalIntegral.integral_const, integral_id]
    norm_num
  have hle : ∫ t in (0 : ℝ)..1, (1 - t) * ⟪u, g₂ t⟫_ℝ ≤
      ∫ t in (0 : ℝ)..1, ((1 - t) * ‖u‖ ^ 2 + (1 / 8 : ℝ) * (2 * (1 - t) * ‖g₂ t‖ ^ 2)) := by
    refine intervalIntegral.integral_mono_on h01 i1 (i2.add i3) (fun t ht => ?_)
    have h0 : 0 ≤ 1 - t := by linarith [ht.2]
    have h := real_inner_le_norm u (g₂ t)
    have h' : ⟪u, g₂ t⟫_ℝ ≤ ‖u‖ ^ 2 + ‖g₂ t‖ ^ 2 / 4 := by
      nlinarith [sq_nonneg (‖u‖ - ‖g₂ t‖ / 2)]
    calc (1 - t) * ⟪u, g₂ t⟫_ℝ ≤ (1 - t) * (‖u‖ ^ 2 + ‖g₂ t‖ ^ 2 / 4) :=
          mul_le_mul_of_nonneg_left h' h0
      _ = _ := by ring
  rw [hval, intervalIntegral.integral_add i2 i3, intervalIntegral.integral_mul_const, hhalf,
    intervalIntegral.integral_const_mul] at hle
  rw [← hu]
  linarith

set_option maxHeartbeats 800000 in
/-- The first two derivatives of a twice continuously differentiable map along a line. -/
theorem line_derivs {W V : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup V]
    [NormedSpace ℝ V] (G : W → V) (Ω : Set W) (hΩ : IsOpen Ω) (hC : ContDiffOn ℝ 2 G Ω) (z r : W)
    (t : ℝ) (ht : z + t • r ∈ Ω) :
    HasDerivAt (fun t : ℝ => G (z + t • r)) (fderiv ℝ G (z + t • r) r) t ∧
      HasDerivAt (fun t : ℝ => fderiv ℝ G (z + t • r) r)
        (fderiv ℝ (fderiv ℝ G) (z + t • r) r r) t ∧
      ContinuousAt (fun t : ℝ => fderiv ℝ (fderiv ℝ G) (z + t • r) r r) t := by
  have hγ : HasDerivAt (fun t : ℝ => z + t • r) r t := by
    simpa using ((hasDerivAt_id t).smul_const r).const_add z
  have h2 : ContDiffAt ℝ 2 G (z + t • r) := hC.contDiffAt (hΩ.mem_nhds ht)
  have hf1 : ContDiffAt ℝ 1 (fderiv ℝ G) (z + t • r) := h2.fderiv_right one_add_one_eq_two.le
  have hf2 : ContDiffAt ℝ 0 (fderiv ℝ (fderiv ℝ G)) (z + t • r) := hf1.fderiv_right (zero_add _).le
  refine ⟨(h2.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t hγ, ?_, ?_⟩
  · have hd : HasDerivAt (fun t : ℝ => fderiv ℝ G (z + t • r))
        (fderiv ℝ (fderiv ℝ G) (z + t • r) r) t :=
      (hf1.differentiableAt le_rfl).hasFDerivAt.comp_hasDerivAt t hγ
    exact (ContinuousLinearMap.apply ℝ V r).hasFDerivAt.comp_hasDerivAt t hd
  · have h : ContinuousAt (fun t : ℝ => fderiv ℝ (fderiv ℝ G) (z + t • r)) t :=
      ContinuousAt.comp (f := fun t : ℝ => z + t • r) hf2.continuousAt hγ.continuousAt
    exact ((ContinuousLinearMap.apply ℝ V r).comp
      (ContinuousLinearMap.apply ℝ (W →L[ℝ] V) r)).continuous.continuousAt.comp h

/-- The deviation of a function of the input from its mean. -/
def centX {X V : Type*} [Fintype X] [AddCommGroup V] [Module ℝ V] (μ : FinWeight X) (f : X → V)
    (x : X) : V :=
  f x - ∑ y, μ.mass y • f y

theorem centX_hasDerivAt {X V : Type*} [Fintype X] [NormedAddCommGroup V] [NormedSpace ℝ V]
    (μ : FinWeight X) (f : X → ℝ → V) (f' : X → V) (t : ℝ) (h : ∀ y, HasDerivAt (f y) (f' y) t)
    (x : X) : HasDerivAt (fun t => centX μ (fun y => f y t) x) (centX μ f' x) t := by
  have hs : ∀ y ∈ (Finset.univ : Finset X),
      HasDerivAt (fun t => μ.mass y • f y t) (μ.mass y • f' y) t :=
    fun y _ => (h y).const_smul (μ.mass y)
  exact (h x).sub (HasDerivAt.sum hs)

section Directional
variable {X C ι : Type*} [Fintype X] [Fintype C] [Fintype ι]
  {Zi : ι → Type*} [∀ i, NormedAddCommGroup (Zi i)] [∀ i, InnerProductSpace ℝ (Zi i)]
  {Bs E : Type*} [AddCommGroup Bs] [Module ℝ Bs] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (R : JointReader X C ι Zi Bs E)

theorem portEmb_sum [DecidableEq ι] (r : PiLp 2 Zi) : r = ∑ i, portEmb i (r i) := by
  refine PiLp.ext fun j => ?_
  have h : portProj j (∑ i, portEmb i (r i)) = ∑ i, portProj j (portEmb i (r i)) := map_sum _ _ _
  show r j = portProj j (∑ i, portEmb i (r i))
  rw [h, Finset.sum_eq_single j]
  · show r j = (Pi.single j (r j) : ∀ i, Zi i) j
    rw [Pi.single_eq_same]
  · intro i _ hij
    show (Pi.single i (r i) : ∀ i, Zi i) j = 0
    exact Pi.single_eq_of_ne (Ne.symm hij) _
  · intro hn
    exact absurd (Finset.mem_univ j) hn

/-- The value of the second derivative on the deviation is bounded by the blocks. -/
theorem JointReader.norm_Kt_le [DecidableEq ι] (U : Submodule ℝ (WL2 R.μ ℝ)) (t : ℝ) (x : X)
    (c : C) (M : ι → ι → ℝ)
    (hH : ∀ (i k : ι) (u : Zi i) (v : Zi k),
      ‖fderiv ℝ (fderiv ℝ (R.Gc c)) (R.z0 + t • R.Rvec U x) (portEmb i u) (portEmb k v)‖ ≤
        M i k * (‖u‖ * ‖v‖)) :
    ‖R.Kt U t x c‖ ≤ ∑ i, ∑ k, M i k * (‖R.Rport U i x‖ * ‖R.Rport U k x‖) := by
  obtain ⟨H, hHdef⟩ : ∃ H, H = fderiv ℝ (fderiv ℝ (R.Gc c)) (R.z0 + t • R.Rvec U x) := ⟨_, rfl⟩
  obtain ⟨r, hr0⟩ : ∃ r, r = R.Rvec U x := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e : ι → PiLp 2 Zi, ∀ i, e i = portEmb i (r i) := ⟨_, fun _ => rfl⟩
  have hr : r = ∑ i, e i := by
    simp only [he]
    exact portEmb_sum r
  have hK : R.Kt U t x c = H r r := by
    rw [hHdef, hr0]
    rfl
  have h1 : H (∑ i, e i) = ∑ i, H (e i) := map_sum H e Finset.univ
  have hexp : H r r = ∑ i, ∑ k, H (e i) (e k) := by
    have h2 : H r r = H (∑ i, e i) (∑ k, e k) := by rw [← hr]
    rw [h2, h1, ContinuousLinearMap.sum_apply]
    exact Finset.sum_congr rfl fun i _ => map_sum (H (e i)) e Finset.univ
  rw [hK, hexp]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [he i, he k, hHdef, hr0]
  exact hH i k (R.Rvec U x i) (R.Rvec U x k)

/-- The triangle inequality in `L²(μ)` for the sum of the products of the deviations. -/
theorem JointReader.sum_products_le (U : Submodule ℝ (WL2 R.μ ℝ)) (M : ι → ι → ℝ)
    (hM : ∀ i k, 0 ≤ M i k) :
    ∑ x, R.μ.mass x * (∑ i, ∑ k, M i k * (‖R.Rport U i x‖ * ‖R.Rport U k x‖)) ^ 2 ≤
      (∑ i, ∑ k, M i k * R.Tik U i k) ^ 2 := by
  obtain ⟨w, hw⟩ : ∃ w : ι → ι → WL2 R.μ ℝ, ∀ i k,
      w i k = WL2.mk R.μ fun x => ‖R.Rport U i x‖ * ‖R.Rport U k x‖ := ⟨_, fun _ _ => rfl⟩
  obtain ⟨g, hg⟩ : ∃ g : WL2 R.μ ℝ, g = ∑ i, ∑ k, M i k • w i k := ⟨_, rfl⟩
  have hgx : ∀ x, g x = ∑ i, ∑ k, M i k * (‖R.Rport U i x‖ * ‖R.Rport U k x‖) := by
    intro x
    simp only [hg, hw, WL2.smul_apply, WL2.sum_apply, smul_eq_mul, WL2.mk_apply]
  have hn : ‖g‖ ≤ ∑ i, ∑ k, M i k * R.Tik U i k := by
    rw [hg]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun i _ => ?_))
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun k _ => ?_))
    rw [norm_smul, Real.norm_of_nonneg (hM i k), hw, R.norm_w U i k]
  have hsq : ‖g‖ ^ 2 =
      ∑ x, R.μ.mass x * (∑ i, ∑ k, M i k * (‖R.Rport U i x‖ * ‖R.Rport U k x‖)) ^ 2 := by
    rw [WL2.norm_sq_eq g]
    exact Finset.sum_congr rfl fun x _ => by rw [Real.norm_eq_abs, sq_abs, hgx]
  rw [← hsq]
  exact pow_le_pow_left₀ (norm_nonneg _) hn 2

variable (U : Submodule ℝ (WL2 R.μ ℝ)) (Ω : Set (PiLp 2 Zi)) (hΩ : IsOpen Ω)
  (hC2 : ∀ c, ContDiffOn ℝ 2 (R.Gc c) Ω)
  (hseg : ∀ (x : X) (t : ℝ), t ∈ Set.Icc (0 : ℝ) 1 → R.z0 + t • R.Rvec U x ∈ Ω)

include hΩ hC2 hseg in
theorem JointReader.Kcent_continuousOn (x : X) (c : C) :
    ContinuousOn (fun t => R.Kcent U t x c) (Set.Icc 0 1) := by
  have h : ∀ y, ContinuousOn (fun t => R.Kt U t y c) (Set.Icc 0 1) := fun y t ht =>
    (line_derivs (R.Gc c) Ω hΩ (hC2 c) R.z0 (R.Rvec U y) t (hseg y t ht)).2.2.continuousWithinAt
  exact (h x).sub (continuousOn_finset_sum _ fun y _ => continuousOn_const.smul (h y))

/-- The part of the integral remainder centered in the input. -/
def JointReader.dirTab : WL2 (R.μ.prod R.ν) E :=
  WL2.mk (R.μ.prod R.ν) fun p =>
    centX R.μ (fun y => R.Gc p.2 (R.z0 + (1 : ℝ) • R.Rvec U y)) p.1 -
      centX R.μ (fun y => R.Gc p.2 (R.z0 + (0 : ℝ) • R.Rvec U y)) p.1 -
      centX R.μ (fun y => fderiv ℝ (R.Gc p.2) (R.z0 + (0 : ℝ) • R.Rvec U y) (R.Rvec U y)) p.1

theorem JointReader.Bdir_integral_nonneg (x : X) (c : C) :
    0 ≤ ∫ t in (0 : ℝ)..1, 2 * (1 - t) * ‖R.Kcent U t x c‖ ^ 2 :=
  intervalIntegral.integral_nonneg zero_le_one fun t ht =>
    mul_nonneg (mul_nonneg (by norm_num) (by linarith [ht.2])) (sq_nonneg _)

include hΩ hC2 hseg in
theorem JointReader.dirTab_norm_le : ‖R.dirTab U‖ ≤ R.Bdir U := by
  have hA0 : 0 ≤ ∑ x, ∑ c, R.μ.mass x * R.ν.mass c *
      ∫ t in (0 : ℝ)..1, 2 * (1 - t) * ‖R.Kcent U t x c‖ ^ 2 :=
    Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun c _ =>
      mul_nonneg (mul_nonneg (R.μ.pos x).le (R.ν.pos c).le) (R.Bdir_integral_nonneg U x c)
  have hB0 : 0 ≤ R.Bdir U := mul_nonneg (by norm_num) (Real.sqrt_nonneg _)
  have hB : R.Bdir U ^ 2 = ∑ x, R.μ.mass x * ∑ c, R.ν.mass c *
      ((1 / 4) * ∫ t in (0 : ℝ)..1, 2 * (1 - t) * ‖R.Kcent U t x c‖ ^ 2) := by
    unfold JointReader.Bdir
    rw [mul_pow, Real.sq_sqrt hA0, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    ring
  refine le_of_sq_le_sq_nonneg hB0 ?_
  rw [norm_sq_tab R.μ R.ν (R.dirTab U), hB]
  refine Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (R.μ.pos x).le
  refine Finset.sum_le_sum fun c _ => mul_le_mul_of_nonneg_left ?_ (R.ν.pos c).le
  have hd := fun (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) (y : X) =>
    line_derivs (R.Gc c) Ω hΩ (hC2 c) R.z0 (R.Rvec U y) t (hseg y t ht)
  exact taylor_sq_le
    (fun t => centX R.μ (fun y => R.Gc c (R.z0 + t • R.Rvec U y)) x)
    (fun t => centX R.μ (fun y => fderiv ℝ (R.Gc c) (R.z0 + t • R.Rvec U y) (R.Rvec U y)) x)
    (fun t => R.Kcent U t x c)
    (fun t ht => centX_hasDerivAt R.μ (fun y t => R.Gc c (R.z0 + t • R.Rvec U y))
      (fun y => fderiv ℝ (R.Gc c) (R.z0 + t • R.Rvec U y) (R.Rvec U y)) t (fun y => (hd t ht y).1) x)
    (fun t ht => centX_hasDerivAt R.μ
      (fun y t => fderiv ℝ (R.Gc c) (R.z0 + t • R.Rvec U y) (R.Rvec U y))
      (fun y => R.Kt U t y c) t (fun y => (hd t ht y).2.1) x)
    (R.Kcent_continuousOn U Ω hΩ hC2 hseg x c)

include hΩ hC2 hseg in
/-- The directional estimate bounds the remainder after the removal. -/
theorem JointReader.remainder_le_dir (hU : ∀ f ∈ U, ∑ x, R.μ.mass x * f x = 0) :
    ‖Qop R.μ R.ν U (R.Yminus U)‖ ≤ R.Bdir U := by
  obtain ⟨b, hb⟩ : ∃ b : C → E, ∀ c, b c =
      ∑ y, R.μ.mass y • R.Gc c (R.z0 + R.Rvec U y) +
        (R.Gc c R.z0 - ∑ y, R.μ.mass y • R.Gc c R.z0) -
        ∑ y, R.μ.mass y • fderiv ℝ (R.Gc c) R.z0 (R.Rvec U y) := ⟨_, fun _ => rfl⟩
  refine P04.projected_remainder_bound (Qop R.μ R.ν U) (norm_Qop_le R.μ R.ν U) (R.Yminus U)
    (WL2.mk (R.μ.prod R.ν) fun p => b p.2)
    (WL2.mk (R.μ.prod R.ν) fun p => (fderiv ℝ (R.Gc p.2) R.z0).toLinearMap (R.Rvec U p.1))
    (R.dirTab U) (R.Bdir U)
    (Qop_const_x R.μ R.ν U hU _ b fun _ _ => rfl)
    (Qop_linear_kill R.μ R.ν U (fun c => (fderiv ℝ (R.Gc c) R.z0).toLinearMap) (R.Rvec U)
      (R.coefU_Rvec U)) ?_ (R.dirTab_norm_le U Ω hΩ hC2 hseg)
  refine WL2.ext fun p => ?_
  obtain ⟨x, c⟩ := p
  show R.Yminus U (x, c) = b c + fderiv ℝ (R.Gc c) R.z0 (R.Rvec U x) +
    (centX R.μ (fun y => R.Gc c (R.z0 + (1 : ℝ) • R.Rvec U y)) x -
      centX R.μ (fun y => R.Gc c (R.z0 + (0 : ℝ) • R.Rvec U y)) x -
      centX R.μ (fun y => fderiv ℝ (R.Gc c) (R.z0 + (0 : ℝ) • R.Rvec U y) (R.Rvec U y)) x)
  rw [R.Yminus_apply U hU x c, hb]
  simp only [centX, one_smul, zero_smul, add_zero]
  abel

set_option maxHeartbeats 800000 in
include hΩ hC2 hseg in
/-- The directional estimate is no worse than `B_U`. -/
theorem JointReader.Bdir_le_BU [DecidableEq ι] (Dm : MessageDomains R)
    (hHess : ∀ (c : C) (x : X) (t : ℝ), t ∈ Set.Icc (0 : ℝ) 1 → ∀ (i k : ι) (u : Zi i) (v : Zi k),
      ‖fderiv ℝ (fderiv ℝ (R.Gc c)) (R.z0 + t • R.Rvec U x) (portEmb i u) (portEmb k v)‖ ≤
        Dm.M i k c * (‖u‖ * ‖v‖)) :
    R.Bdir U ≤ R.BU Dm U := by
  have h01 : (0 : ℝ) ≤ 1 := zero_le_one
  unfold JointReader.Bdir JointReader.BU
  refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (by norm_num)
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun c _ => ?_
  obtain ⟨q, hq⟩ : ∃ q, q = ∑ i, ∑ k, Dm.M i k c * R.Tik U i k := ⟨_, rfl⟩
  rw [← hq]
  have hcont : ∀ x, ContinuousOn
      (fun t => R.μ.mass x * (2 * (1 - t) * ‖R.Kcent U t x c‖ ^ 2)) (Set.Icc 0 1) := by
    intro x
    have hs : ContinuousOn (fun t : ℝ => 1 - t) (Set.Icc 0 1) :=
      (continuous_const.sub continuous_id').continuousOn
    exact continuousOn_const.mul ((continuousOn_const.mul hs).mul
      ((R.Kcent_continuousOn U Ω hΩ hC2 hseg x c).norm.pow 2))
  have hint : ∀ x, IntervalIntegrable
      (fun t => R.μ.mass x * (2 * (1 - t) * ‖R.Kcent U t x c‖ ^ 2)) MeasureTheory.volume 0 1 :=
    fun x => (hcont x).intervalIntegrable_of_Icc h01
  have hcs : ContinuousOn
      (fun t => ∑ x, R.μ.mass x * (2 * (1 - t) * ‖R.Kcent U t x c‖ ^ 2)) (Set.Icc 0 1) :=
    continuousOn_finset_sum _ fun x _ => hcont x
  have hsum : ∑ x, R.μ.mass x * R.ν.mass c *
      (∫ t in (0 : ℝ)..1, 2 * (1 - t) * ‖R.Kcent U t x c‖ ^ 2) =
      R.ν.mass c * ∫ t in (0 : ℝ)..1, ∑ x, R.μ.mass x * (2 * (1 - t) * ‖R.Kcent U t x c‖ ^ 2) := by
    rw [intervalIntegral.integral_finset_sum fun x _ => hint x, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [intervalIntegral.integral_const_mul]
    ring
  rw [hsum]
  refine mul_le_mul_of_nonneg_left ?_ (R.ν.pos c).le
  have hcq : Continuous fun t : ℝ => 2 * (1 - t) * q ^ 2 := by fun_prop
  have hle : ∫ t in (0 : ℝ)..1, ∑ x, R.μ.mass x * (2 * (1 - t) * ‖R.Kcent U t x c‖ ^ 2) ≤
      ∫ t in (0 : ℝ)..1, 2 * (1 - t) * q ^ 2 := by
    refine intervalIntegral.integral_mono_on h01
      (hcs.intervalIntegrable_of_Icc h01) (hcq.intervalIntegrable _ _) fun t ht => ?_
    have h0 : 0 ≤ 2 * (1 - t) := by linarith [ht.2]
    have h1 : ∑ x, R.μ.mass x * ‖R.Kcent U t x c‖ ^ 2 ≤ ∑ x, R.μ.mass x * ‖R.Kt U t x c‖ ^ 2 :=
      sum_norm_sub_mean R.μ (fun x => R.Kt U t x c) _ rfl
    have h2 : ∑ x, R.μ.mass x * ‖R.Kt U t x c‖ ^ 2 ≤ q ^ 2 := by
      rw [hq]
      refine le_trans (Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (R.μ.pos x).le)
        (R.sum_products_le U (fun i k => Dm.M i k c) fun i k => Dm.M_nonneg i k c)
      exact pow_le_pow_left₀ (norm_nonneg _)
        (R.norm_Kt_le U t x c (fun i k => Dm.M i k c) (hHess c x t ht)) 2
    calc ∑ x, R.μ.mass x * (2 * (1 - t) * ‖R.Kcent U t x c‖ ^ 2)
        = 2 * (1 - t) * ∑ x, R.μ.mass x * ‖R.Kcent U t x c‖ ^ 2 := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun x _ => by ring
      _ ≤ 2 * (1 - t) * q ^ 2 := mul_le_mul_of_nonneg_left (h1.trans h2) h0
  have hval : ∫ t in (0 : ℝ)..1, 2 * (1 - t) * q ^ 2 = q ^ 2 := by
    rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _)
        (continuous_id'.intervalIntegrable _ _), intervalIntegral.integral_const, integral_id]
    norm_num
  rw [hval] at hle
  exact hle

end Directional

end
end LTIntRelease.LTInt.Ch5
