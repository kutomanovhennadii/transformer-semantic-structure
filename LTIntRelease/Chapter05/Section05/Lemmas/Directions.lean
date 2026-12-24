/- Auxiliary lemmas for Section 5.5 of the paper: the operators of Definition 494 and the parts of Theorem 495. -/
import LTIntRelease.Chapter05.Section05.Lemmas.Directional
import LTIntRelease.Chapter05.Section05.Lemmas.Parseval
import LTIntRelease.Chapter05.Section05.Lemmas.Spectral

namespace LTIntRelease.LTInt.Ch5
open scoped InnerProductSpace
open Finset
noncomputable section

/-! ### The operators `A`, `D`, `M` of Definition 494 and Theorem 495 -/

section Operators
variable {X C ι : Type*} [Fintype X] [Fintype C] [Fintype ι]
  {Zi : ι → Type*} [∀ i, NormedAddCommGroup (Zi i)] [∀ i, InnerProductSpace ℝ (Zi i)]
  {Bs E : Type*} [AddCommGroup Bs] [Module ℝ Bs] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] (R : JointReader X C ι Zi Bs E)

theorem JointReader.opD_coe (f : R.H) : ((R.opD f : zeroMean R.ν E) : WL2 R.ν E) =
    tabOpRaw R.μ R.ν (R.Y - R.Yminus R.H) (f : WL2 R.μ ℝ) := by
  have h : R.opD f = R.opA f - R.opAminus f := rfl
  rw [h, Submodule.coe_sub, tabOpRaw_sub]
  rfl

theorem JointReader.hsNorm_opA : hsNorm R.opA = ‖Qop R.μ R.ν R.H R.Y‖ := by
  have h := Qop_norm_sq R.μ R.ν R.H R.Y
  unfold hsNorm
  rw [← Real.sqrt_sq (norm_nonneg (Qop R.μ R.ν R.H R.Y)), h]
  rfl

theorem JointReader.Qop_inner_AD :
    ⟪Qop R.μ R.ν R.H R.Y, Qop R.μ R.ν R.H (R.Y - R.Yminus R.H)⟫_ℝ =
      ∑ k, ⟪R.opA (stdOrthonormalBasis ℝ R.H k), R.opD (stdOrthonormalBasis ℝ R.H k)⟫_ℝ := by
  rw [Qop_inner]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  have h := R.opD_coe (stdOrthonormalBasis ℝ R.H k)
  exact congrArg (fun v => ⟪tabOpRaw R.μ R.ν R.Y (bU R.μ R.H k), v⟫_ℝ) h.symm

theorem JointReader.trace_opM :
    LinearMap.trace ℝ R.H R.opM =
      ∑ k, ⟪R.opA (stdOrthonormalBasis ℝ R.H k), R.opD (stdOrthonormalBasis ℝ R.H k)⟫_ℝ := by
  rw [trace_eq_sum_inner]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [real_inner_comm]
  exact symEffect_inner R.opA R.opD _

/-- Theorem 495, item 1: the effect of the whole removal. -/
theorem JointReader.jU_H_eq :
    R.jU R.H = LinearMap.trace ℝ R.H R.opM / hsNorm R.opA := by
  unfold JointReader.jU
  rw [R.Qop_Cu R.H, ← map_sub, real_inner_smul_left, R.Qop_inner_AD, R.trace_opM,
    R.hsNorm_opA]
  unfold JointReader.a
  rw [div_eq_inv_mul]

theorem JointReader.opM_symm : R.opM.IsSymmetric := symEffect_isSymmetric _ _

theorem JointReader.form_eq (f : R.H) : ⟪R.opM f, f⟫_ℝ = ⟪R.opA f, R.opD f⟫_ℝ :=
  symEffect_inner R.opA R.opD f

theorem JointReader.jHf_eq (f : R.H) : R.jHf f = ⟪f, R.opM f⟫_ℝ / ‖R.opA f‖ := by
  unfold JointReader.jHf
  rw [real_inner_comm (R.opM f) f, R.form_eq]

theorem JointReader.jHf_pos_iff (f : R.H) (hA : R.opA f ≠ 0) :
    0 < R.jHf f ↔ 0 < ⟪R.opM f, f⟫_ℝ := by
  rw [R.jHf_eq, real_inner_comm, div_pos_iff_of_pos_right (norm_pos_iff.2 hA)]

theorem JointReader.opA_ne_of_form_pos (f : R.H) (h : 0 < ⟪R.opM f, f⟫_ℝ) : R.opA f ≠ 0 := by
  intro h0
  rw [R.form_eq, h0, inner_zero_left] at h
  exact lt_irrefl _ h

theorem JointReader.form_scale (f : R.H) (hf : f ≠ 0) :
    ‖(‖f‖⁻¹ : ℝ) • f‖ = 1 ∧
      ⟪R.opM ((‖f‖⁻¹ : ℝ) • f), (‖f‖⁻¹ : ℝ) • f⟫_ℝ = (‖f‖⁻¹) ^ 2 * ⟪R.opM f, f⟫_ℝ ∧
      (R.opA ((‖f‖⁻¹ : ℝ) • f) ≠ 0 ↔ R.opA f ≠ 0) := by
  have h0 : ‖f‖ ≠ 0 := norm_ne_zero_iff.2 hf
  refine ⟨?_, ?_, ?_⟩
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h0]
  · rw [map_smul, real_inner_smul_left, real_inner_smul_right]
    ring
  · rw [map_smul]
    constructor
    · intro h h2
      apply h
      rw [h2, smul_zero]
    · intro h h2
      exact h ((smul_eq_zero.1 h2).resolve_left (inv_ne_zero h0))

/-- Theorem 495, item 2. -/
theorem JointReader.exists_pos_dir_iff :
    (∃ f : R.H, ‖f‖ = 1 ∧ R.opA f ≠ 0 ∧ 0 < R.jHf f) ↔ 0 < lamMax R.opM := by
  constructor
  · rintro ⟨f, hf1, hA, hj⟩
    have hf0 : f ≠ 0 := by
      intro h
      rw [h, norm_zero] at hf1
      exact zero_ne_one hf1
    haveI : Nontrivial R.H := ⟨⟨f, 0, hf0⟩⟩
    have hq := (R.jHf_pos_iff f hA).1 hj
    have := (lamMax_rayleigh R.opM_symm).1 f
    rw [hf1] at this
    linarith
  · intro hpos
    by_cases hF : Nontrivial R.H
    · haveI := hF
      obtain ⟨v, hv1, hv⟩ := (lamMax_rayleigh R.opM_symm).2
      have hq : 0 < ⟪R.opM v, v⟫_ℝ := by rw [hv]; exact hpos
      have hA := R.opA_ne_of_form_pos v hq
      exact ⟨v, hv1, hA, (R.jHf_pos_iff v hA).2 hq⟩
    · have hsub : Subsingleton R.H := not_nontrivial_iff_subsingleton.1 hF
      rw [lamMax_of_subsingleton] at hpos
      exact absurd hpos (lt_irrefl _)

/-- Theorem 495, item 3. -/
theorem JointReader.all_pos_dir_iff :
    (∀ f : R.H, ‖f‖ = 1 → R.opA f ≠ 0 ∧ 0 < R.jHf f) ↔ ∀ f : R.H, f ≠ 0 → 0 < ⟪f, R.opM f⟫_ℝ := by
  constructor
  · intro h f hf
    obtain ⟨hu, hq, hA⟩ := R.form_scale f hf
    obtain ⟨hA1, hj⟩ := h _ hu
    have hq1 := (R.jHf_pos_iff _ hA1).1 hj
    rw [hq] at hq1
    have h0 : 0 < (‖f‖⁻¹) ^ 2 := pow_pos (inv_pos.2 (norm_pos_iff.2 hf)) 2
    rw [real_inner_comm]
    exact (mul_pos_iff_of_pos_left h0).1 hq1
  · intro h f hf1
    have hf0 : f ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hf1
      exact zero_ne_one hf1
    have hq := h f hf0
    rw [real_inner_comm] at hq
    have hA := R.opA_ne_of_form_pos f hq
    exact ⟨hA, (R.jHf_pos_iff f hA).2 hq⟩

/-- Theorem 495, item 4. -/
theorem JointReader.pos_where_defined_iff :
    (∀ f : R.H, ‖f‖ = 1 → R.opA f ≠ 0 → 0 < R.jHf f) ↔
      ((∀ f : R.H, 0 ≤ ⟪f, R.opM f⟫_ℝ) ∧ LinearMap.ker R.opM = LinearMap.ker R.opA) := by
  have hpsd_iff : (∀ f : R.H, 0 ≤ ⟪R.opM f, f⟫_ℝ) ↔ ∀ f : R.H, 0 ≤ ⟪f, R.opM f⟫_ℝ :=
    forall_congr' (fun f => by rw [real_inner_comm])
  constructor
  · intro h
    have hpos : ∀ f : R.H, R.opA f ≠ 0 → 0 < ⟪R.opM f, f⟫_ℝ := by
      intro f hA
      have hf0 : f ≠ 0 := by
        intro h0
        rw [h0, map_zero] at hA
        exact hA rfl
      obtain ⟨hu, hq, hA'⟩ := R.form_scale f hf0
      have hj := h _ hu (hA'.2 hA)
      have hq1 := (R.jHf_pos_iff _ (hA'.2 hA)).1 hj
      rw [hq] at hq1
      have h0 : 0 < (‖f‖⁻¹) ^ 2 := pow_pos (inv_pos.2 (norm_pos_iff.2 hf0)) 2
      exact (mul_pos_iff_of_pos_left h0).1 hq1
    have hpsd : ∀ f : R.H, 0 ≤ ⟪R.opM f, f⟫_ℝ := by
      intro f
      by_cases hA : R.opA f = 0
      · rw [R.form_eq, hA, inner_zero_left]
      · exact (hpos f hA).le
    refine ⟨hpsd_iff.1 hpsd, ?_⟩
    ext f
    simp only [LinearMap.mem_ker]
    constructor
    · intro hM
      by_contra hA
      have := hpos f hA
      rw [hM, inner_zero_left] at this
      exact lt_irrefl _ this
    · intro hA
      refine psd_apply_eq_zero R.opM_symm hpsd f ?_
      rw [R.form_eq, hA, inner_zero_left]
  · rintro ⟨hpsd', hker⟩ f _ hA
    have hpsd := hpsd_iff.2 hpsd'
    have hM : R.opM f ≠ 0 := by
      intro h0
      apply hA
      have : f ∈ LinearMap.ker R.opM := LinearMap.mem_ker.2 h0
      rw [hker] at this
      exact LinearMap.mem_ker.1 this
    have hform : 0 < ⟪R.opM f, f⟫_ℝ := by
      refine lt_of_le_of_ne (hpsd f) (fun h0 => hM ?_)
      exact psd_apply_eq_zero R.opM_symm hpsd f h0.symm
    exact (R.jHf_pos_iff f hA).2 hform

/-! ### Theorem 495, items 5 and 6: auxiliary facts -/

theorem linOpNorm_le {F G : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] [NormedAddCommGroup G] [InnerProductSpace ℝ G] (T : F →ₗ[ℝ] G) (f : F) :
    ‖T f‖ ≤ linOpNorm T * ‖f‖ :=
  (LinearMap.toContinuousLinearMap T).le_opNorm f

theorem linOpNorm_nonneg {F G : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] [NormedAddCommGroup G] [InnerProductSpace ℝ G] (T : F →ₗ[ℝ] G) :
    0 ≤ linOpNorm T :=
  norm_nonneg _

theorem JointReader.form_diff_le (f : R.H) :
    |⟪R.opM f, f⟫_ℝ - ⟪R.opMstar f, f⟫_ℝ| ≤
      linOpNorm (R.opA - R.opAstar) * linOpNorm R.opD * ‖f‖ ^ 2 := by
  have h1 : ⟪R.opM f, f⟫_ℝ - ⟪R.opMstar f, f⟫_ℝ = ⟪(R.opA - R.opAstar) f, R.opD f⟫_ℝ := by
    rw [R.form_eq]
    have : ⟪R.opMstar f, f⟫_ℝ = ⟪R.opAstar f, R.opD f⟫_ℝ := symEffect_inner R.opAstar R.opD f
    rw [this, LinearMap.sub_apply, inner_sub_left]
  rw [h1]
  calc |⟪(R.opA - R.opAstar) f, R.opD f⟫_ℝ|
      ≤ ‖(R.opA - R.opAstar) f‖ * ‖R.opD f‖ := abs_real_inner_le_norm _ _
    _ ≤ (linOpNorm (R.opA - R.opAstar) * ‖f‖) * (linOpNorm R.opD * ‖f‖) :=
        mul_le_mul (linOpNorm_le _ f) (linOpNorm_le _ f) (norm_nonneg _)
          (mul_nonneg (linOpNorm_nonneg _) (norm_nonneg _))
    _ = linOpNorm (R.opA - R.opAstar) * linOpNorm R.opD * ‖f‖ ^ 2 := by ring

/-- Theorem 495, item 5. -/
theorem JointReader.weyl :
    (|lamMax R.opM - lamMax R.opMstar| ≤ linOpNorm (R.opA - R.opAstar) * linOpNorm R.opD ∧
      |lamMin R.opM - lamMin R.opMstar| ≤ linOpNorm (R.opA - R.opAstar) * linOpNorm R.opD) := by
  set δ := linOpNorm (R.opA - R.opAstar) * linOpNorm R.opD with hδ
  have hδ0 : 0 ≤ δ := mul_nonneg (linOpNorm_nonneg _) (linOpNorm_nonneg _)
  have hform : ∀ f : R.H, |⟪R.opM f, f⟫_ℝ - ⟪R.opMstar f, f⟫_ℝ| ≤ δ * ‖f‖ ^ 2 := R.form_diff_le
  have hS : R.opM.IsSymmetric := symEffect_isSymmetric _ _
  have hS' : R.opMstar.IsSymmetric := symEffect_isSymmetric _ _
  have h1 : lamMax R.opM ≤ lamMax R.opMstar + δ := by
    refine lamMax_le_of_forms hS hS' δ hδ0 (fun f => ?_)
    have := (abs_le.1 (hform f)).2
    linarith
  have h2 : lamMax R.opMstar ≤ lamMax R.opM + δ := by
    refine lamMax_le_of_forms hS' hS δ hδ0 (fun f => ?_)
    have := (abs_le.1 (hform f)).1
    linarith
  have h3 : lamMax (-R.opMstar) ≤ lamMax (-R.opM) + δ := by
    refine lamMax_le_of_forms (neg_isSymmetric hS') (neg_isSymmetric hS) δ hδ0 (fun f => ?_)
    have := (abs_le.1 (hform f)).2
    simp only [LinearMap.neg_apply, inner_neg_left]
    linarith
  have h4 : lamMax (-R.opM) ≤ lamMax (-R.opMstar) + δ := by
    refine lamMax_le_of_forms (neg_isSymmetric hS) (neg_isSymmetric hS') δ hδ0 (fun f => ?_)
    have := (abs_le.1 (hform f)).1
    simp only [LinearMap.neg_apply, inner_neg_left]
    linarith
  refine ⟨abs_le.2 ⟨by linarith, by linarith⟩, ?_⟩
  rw [lamMin_eq R.opM, lamMin_eq R.opMstar]
  exact abs_le.2 ⟨by linarith, by linarith⟩

theorem JointReader.sstar_nonneg : 0 ≤ R.sstar :=
  Real.iInf_nonneg (fun _ => norm_nonneg _)

theorem JointReader.sstar_le (f : R.H) (hf : ‖f‖ = 1) : R.sstar ≤ ‖R.opAstar f‖ :=
  ciInf_le ⟨0, by rintro _ ⟨g, rfl⟩; exact norm_nonneg _⟩ (⟨f, hf⟩ : {f : R.H // ‖f‖ = 1})

theorem JointReader.sqrt_finrank_sstar_le (U : Submodule ℝ (WL2 R.μ ℝ)) (hUH : U ≤ R.H) :
    Real.sqrt (Module.finrank ℝ U) * R.sstar ≤ R.astar U := by
  have hs0 := R.sstar_nonneg
  have hterm : ∀ k : Fin (Module.finrank ℝ U),
      R.sstar ^ 2 ≤ ‖tabOpRaw R.μ R.ν R.Fs (bU R.μ U k)‖ ^ 2 := by
    intro k
    have hn : ‖(⟨bU R.μ U k, hUH (bU_mem R.μ U k)⟩ : R.H)‖ = 1 := by
      have := (stdOrthonormalBasis ℝ U).orthonormal.1 k
      exact this
    have h := R.sstar_le _ hn
    exact pow_le_pow_left₀ hs0 h 2
  have hsum : (Module.finrank ℝ U : ℝ) * R.sstar ^ 2 ≤ R.astar U ^ 2 := by
    unfold JointReader.astar
    rw [Qop_norm_sq]
    calc (Module.finrank ℝ U : ℝ) * R.sstar ^ 2 = ∑ _k : Fin (Module.finrank ℝ U), R.sstar ^ 2 := by
          simp
      _ ≤ _ := Finset.sum_le_sum (fun k _ => hterm k)
  have hnn : 0 ≤ R.astar U := norm_nonneg _
  refine le_of_sq_le_sq_nonneg hnn ?_
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  exact hsum

/-! ### Theorem 495, item 6 -/

theorem JointReader.sstar_mul_le (f : R.H) : R.sstar * ‖f‖ ≤ ‖R.opAstar f‖ := by
  by_cases hf : f = 0
  · rw [hf, map_zero, norm_zero, norm_zero, mul_zero]
  · have h0 : 0 < ‖f‖ := norm_pos_iff.2 hf
    have hu : ‖(‖f‖⁻¹ : ℝ) • f‖ = 1 := by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h0.ne']
    have h := R.sstar_le _ hu
    rw [map_smul, norm_smul, norm_inv, norm_norm, inv_mul_eq_div, le_div_iff₀ h0] at h
    exact h

theorem JointReader.norm_opA_ge (f : R.H) : (R.sstar - R.e) * ‖f‖ ≤ ‖R.opA f‖ := by
  have h1 := R.sstar_mul_le f
  have h2 : ‖R.opA f - R.opAstar f‖ ≤ ‖f‖ * R.e := by
    have h3 : ‖R.opA f - R.opAstar f‖ = ‖tabOpRaw R.μ R.ν (R.Y - R.Fs) (f : WL2 R.μ ℝ)‖ := by
      rw [tabOpRaw_sub]
      rfl
    rw [h3]
    exact (norm_tabOpRaw_le R.μ R.ν R.H (R.Y - R.Fs) f).trans
      (mul_le_mul_of_nonneg_left (norm_Qop_le R.μ R.ν R.H _) (norm_nonneg _))
  have h4 : ‖R.opAstar f‖ ≤ ‖R.opA f‖ + ‖R.opA f - R.opAstar f‖ := by
    have h5 := norm_sub_le (R.opA f) (R.opA f - R.opAstar f)
    rwa [sub_sub_cancel] at h5
  nlinarith

theorem JointReader.norm_opAminus_le (Dm : MessageDomains R) (f : R.H) :
    ‖R.opAminus f‖ ≤ ‖f‖ * R.B0 Dm :=
  (norm_tabOpRaw_le R.μ R.ν R.H (R.Yminus R.H) f).trans (mul_le_mul_of_nonneg_left
    ((R.remainder_le Dm R.H R.H_centered).trans (R.BU_le_B0 Dm R.H)) (norm_nonneg _))

theorem JointReader.opM_pos (Dm : MessageDomains R) (hgap : R.e + R.B0 Dm < R.sstar) (f : R.H)
    (hf : f ≠ 0) : 0 < ⟪f, R.opM f⟫_ℝ := by
  have h0 : 0 < ‖f‖ := norm_pos_iff.2 hf
  have h1 := R.norm_opA_ge f
  have h2 := R.norm_opAminus_le Dm f
  have h3 : ‖R.opAminus f‖ < ‖R.opA f‖ := by nlinarith
  have h4 := P04.directional_form_positive (R.opA f) (R.opAminus f) h3
  rw [real_inner_comm, R.form_eq]
  exact h4

theorem JointReader.one_le_finrank (U : Submodule ℝ (WL2 R.μ ℝ)) (hU0 : U ≠ ⊥) :
    1 ≤ Module.finrank ℝ U :=
  Nat.one_le_iff_ne_zero.2 fun h => hU0 (Submodule.finrank_eq_zero.1 h)

theorem JointReader.gap_of_sstar (Dm : MessageDomains R) (hgap : R.e + R.B0 Dm < R.sstar)
    (U : Submodule ℝ (WL2 R.μ ℝ)) (hUH : U ≤ R.H) (hU0 : U ≠ ⊥) :
    0 < Real.sqrt (Module.finrank ℝ U) * R.sstar - R.e - R.B0 Dm ∧
      Real.sqrt (Module.finrank ℝ U) * R.sstar - R.e - R.B0 Dm ≤
        R.astar U - R.e - R.BU Dm U := by
  have h1 : (1 : ℝ) ≤ Real.sqrt (Module.finrank ℝ U) :=
    Real.one_le_sqrt.2 (by exact_mod_cast R.one_le_finrank U hU0)
  have h2 := R.sqrt_finrank_sstar_le U hUH
  have h3 := R.BU_le_B0 Dm U
  have h4 := mul_le_mul_of_nonneg_right h1 R.sstar_nonneg
  constructor <;> linarith

/-- A contrast that the state does not carry has a zero projection of the state onto its line. -/
theorem JointReader.projU_span_zero (f : R.H) (hf : R.Jop f = 0) :
    projU R.μ (Submodule.span ℝ {(f : WL2 R.μ ℝ)}) R.Zt = 0 := by
  refine WL2.ext fun x => ?_
  rw [projU_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1
    (bU_mem R.μ (Submodule.span ℝ {(f : WL2 R.μ ℝ)}) k)
  have hc : coefU R.μ (Submodule.span ℝ {(f : WL2 R.μ ℝ)}) k R.Zt = a • R.Jop f := by
    unfold coefU
    rw [← ha]
    show _ = a • ∑ x, (R.μ.mass x * (f : WL2 R.μ ℝ) x) • R.Z x
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [smul_smul]
    show (R.μ.mass y * (a * (f : WL2 R.μ ℝ) y)) • R.Z y = _
    congr 1
    ring
  rw [hc, hf, smul_zero, smul_zero]

theorem JointReader.Jop_injective (Dm : MessageDomains R) (hgap : R.e + R.B0 Dm < R.sstar) :
    Function.Injective R.Jop := by
  refine (injective_iff_map_eq_zero R.Jop).2 fun f hf => ?_
  by_contra hne
  have hUH : Submodule.span ℝ {(f : WL2 R.μ ℝ)} ≤ R.H :=
    (Submodule.span_singleton_le_iff_mem _ _).2 f.2
  have hU0 : Submodule.span ℝ {(f : WL2 R.μ ℝ)} ≠ ⊥ := fun h =>
    hne (Subtype.ext (Submodule.span_singleton_eq_bot.1 h))
  obtain ⟨h1, h2⟩ := R.gap_of_sstar Dm hgap _ hUH hU0
  exact (R.forced_of_bound _ _ (R.remainder_le Dm _ fun g hg => R.H_centered g (hUH hg))
    (by linarith)).2 (R.projU_span_zero f hf)

end Operators

end
end LTIntRelease.LTInt.Ch5
