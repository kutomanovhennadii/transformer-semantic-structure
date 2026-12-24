/- Chapter 6, Section 6.2 of the paper: "What Part of the Signal Is Available to an Element". -/
import LTIntRelease.Chapter06.Section02.Lemmas

namespace LTIntRelease.LTInt.Ch6
open scoped InnerProductSpace Topology
open Finset Filter
noncomputable section

section
variable {Ξ Word : Type*} [Fintype Ξ] [Fintype Word] [DecidableEq Ξ] {c : Corpus Ξ Word} {V W : Type*}
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] {U I J : Type*} [Fintype I] [Fintype J] {H : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] (e : Element c V W U I J H)

/-! ### Definitions 570, 572, 574, 577 and 580: `Element`, `Element.M`, `Element.Sees`,
`Element.Trainable` and `Element.Deficit` in `Section02/Definitions.lean`; the element is switched off
when `A = 0`. -/

/-- Lemma 573. The gradients with respect to the output matrix and to the setting of an element, by
prefixes and by attained inputs. -/
theorem gradient_with_respect_to_an_element [CompleteSpace W] {ϑ : V} {A : EuclideanSpace ℝ (I × J)}
    {ω : W} (hω : ω ∈ e.Ω) (hr : e.Regular ϑ A ω) :
    (gradient (fun A => e.risk ϑ A ω) A = ∑ ξ, outer (e.δ ϑ A ω ξ) (e.a ω (e.u ϑ ξ)) ∧
      gradient (fun A => e.risk ϑ A ω) A = ∑ x ∈ e.inputs ϑ, outer (e.G ϑ A ω x) (e.a ω x)) ∧
    (gradient (fun ω => e.risk ϑ A ω) ω =
        ∑ ξ, ContinuousLinearMap.adjoint (fderiv ℝ (fun ω => e.a ω (e.u ϑ ξ)) ω)
          (actT A (e.δ ϑ A ω ξ)) ∧
      gradient (fun ω => e.risk ϑ A ω) ω =
        ∑ x ∈ e.inputs ϑ, ContinuousLinearMap.adjoint (fderiv ℝ (fun ω => e.a ω x) ω)
          (actT A (e.G ϑ A ω x))) := by
  classical
  have h1 := (e.hasGradientAt_matrix hr).gradient
  have h2 := (e.hasGradientAt_setting hω hr).gradient
  have hG : ∀ x, e.G ϑ A ω x = ∑ ξ ∈ univ.filter (fun ξ => e.u ϑ ξ = x), e.δ ϑ A ω ξ := by
    intro x
    rw [Element.G]
  have hmaps : ∀ ξ ∈ (univ : Finset Ξ), e.u ϑ ξ ∈ e.inputs ϑ := fun ξ _ =>
    Finset.mem_image.2 ⟨ξ, Finset.mem_univ ξ, rfl⟩
  refine ⟨⟨h1, h1.trans ?_⟩, h2, h2.trans ?_⟩
  · rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun x _ => ?_
    refine ext_inner_right ℝ fun N => ?_
    rw [outer_inner, hG, sum_inner, sum_inner]
    refine Finset.sum_congr rfl fun ξ hξ => ?_
    rw [outer_inner, (Finset.mem_filter.1 hξ).2]
  · rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun x _ => ?_
    refine ext_inner_right ℝ fun d => ?_
    rw [ContinuousLinearMap.adjoint_inner_left, actT_inner, hG, sum_inner, sum_inner]
    refine Finset.sum_congr rfl fun ξ hξ => ?_
    rw [ContinuousLinearMap.adjoint_inner_left, actT_inner, (Finset.mem_filter.1 hξ).2]

/-- Lemma 575. Along the path with the setting `ω` and the output matrix `-t M / ‖M‖_F` the derivative of
the risk at zero equals `-‖M‖_F`; if the derivative along the path is `Λ`-Lipschitz on `[0, t]`, then
`R(θ_t) ≤ R(θ_0) - t ‖M‖_F + Λ t² / 2`. -/
theorem first_variation_of_a_switched_off_element {ϑ : V}
    (h : ∀ ξ, DifferentiableAt ℝ ((e.rest ϑ).Φ ξ) (e.b ϑ)) {ω : W} (hM : e.M ϑ ω ≠ 0) :
    (∀ ω₀, e.path ϑ ω 0 = e.risk ϑ 0 ω₀) ∧ HasDerivAt (e.path ϑ ω) (-‖e.M ϑ ω‖) 0 ∧
      ∀ (t Λ : ℝ), 0 ≤ t → ∀ r' : ℝ → ℝ, (∀ s ∈ Set.Icc 0 t, HasDerivAt (e.path ϑ ω) (r' s) s) →
        (∀ s ∈ Set.Icc 0 t, ∀ s' ∈ Set.Icc 0 t, |r' s - r' s'| ≤ Λ * |s - s'|) → ∀ ω₀,
        e.path ϑ ω t ≤ e.risk ϑ 0 ω₀ - t * ‖e.M ϑ ω‖ + Λ * t ^ 2 / 2 := by
  have h0 : ∀ ω₀, e.path ϑ ω 0 = e.risk ϑ 0 ω₀ := fun ω₀ => by rw [e.path_zero, e.risk_zero]
  refine ⟨h0, e.path_deriv h hM, fun t Λ ht r' hd hl ω₀ => ?_⟩
  have hz : (0 : ℝ) ∈ Set.Icc 0 t := ⟨le_rfl, ht⟩
  have h1 : r' 0 = -‖e.M ϑ ω‖ := (hd 0 hz).unique (e.path_deriv h hM)
  have h2 := taylor_segment ht hd (C := Λ) fun s hs => by
    have := hl s hs 0 hz
    rwa [sub_zero, abs_of_nonneg hs.1] at this
  have h3 := (abs_le.1 h2).2
  rw [h1, h0 ω₀] at h3
  linarith

/-- Corollary 576. Let the output matrix be a block of the independent parameters `θ` of the profile in
their Euclidean metric, and let the element be switched off at `θ`. One step of gradient descent of the
full risk sends the matrix to `-η M_e(ω_e)`; if on the segment of the step the gradient of the risk is
`L`-Lipschitz and `η L ≤ 1`, the risk decreases by at least `η ‖M_e(ω_e)‖_F² / 2`. -/
theorem switching_on_in_one_step {Θ : Type*} [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ]
    [CompleteSpace Θ] (block : EuclideanSpace ℝ (I × J) →ₗᵢ[ℝ] Θ) (R : Θ → ℝ) {θ : Θ} {ϑ : V} {ω : W}
    (hoff : ContinuousLinearMap.adjoint block.toContinuousLinearMap θ = 0)
    (hR : ∀ N, R (θ + block N) = e.risk ϑ N ω)
    (h : ∀ ξ, DifferentiableAt ℝ ((e.rest ϑ).Φ ξ) (e.b ϑ)) (hd : DifferentiableAt ℝ R θ) {η : ℝ}
    (hη : 0 < η) :
    ContinuousLinearMap.adjoint block.toContinuousLinearMap (θ - η • gradient R θ) = -η • e.M ϑ ω ∧
      ∀ L, η * L ≤ 1 →
        (∀ s ∈ Set.Icc (0 : ℝ) 1, DifferentiableAt ℝ R (θ + s • (-η • gradient R θ)) ∧
          ‖gradient R (θ + s • (-η • gradient R θ)) - gradient R θ‖ ≤ L * ‖s • (-η • gradient R θ)‖) →
        R (θ - η • gradient R θ) ≤ R θ - η * ‖e.M ϑ ω‖ ^ 2 / 2 := by
  have hM : ContinuousLinearMap.adjoint block.toContinuousLinearMap (gradient R θ) = e.M ϑ ω := by
    refine ext_inner_right ℝ fun N => ?_
    rw [ContinuousLinearMap.adjoint_inner_left]
    have h1 : HasFDerivAt (fun N => R (θ + block N))
        ((fderiv ℝ R θ).comp block.toContinuousLinearMap) 0 := by
      have h2 : HasFDerivAt (fun N => θ + block N) block.toContinuousLinearMap 0 :=
        block.toContinuousLinearMap.hasFDerivAt.const_add θ
      have h3 : HasFDerivAt R (fderiv ℝ R θ) (θ + block 0) := by
        rw [map_zero, add_zero]
        exact hd.hasFDerivAt
      exact h3.comp 0 h2
    simp only [hR] at h1
    have h4 := h1.unique (e.hasGradientAt_off h ω).hasFDerivAt
    have h5 := congrArg (fun L => L N) h4
    simp only [ContinuousLinearMap.comp_apply, InnerProductSpace.toDual_apply] at h5
    rw [← h5]
    exact (grad_inner hd _).symm
  refine ⟨by rw [map_sub, map_smul, hoff, hM, zero_sub, neg_smul], fun L hL hs => ?_⟩
  have h1 := (abs_le.1 (taylor_step (fun s h => (hs s h).1) (fun s h => (hs s h).2))).2
  rw [real_inner_smul_right, real_inner_self_eq_norm_sq, neg_smul, ← sub_eq_add_neg, norm_neg, norm_smul,
    mul_pow, Real.norm_eq_abs, sq_abs] at h1
  have h2 : ‖e.M ϑ ω‖ ≤ ‖gradient R θ‖ := by
    rw [← hM]
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    refine mul_le_of_le_one_left (norm_nonneg _) ?_
    rw [LinearIsometryEquiv.norm_map]
    exact block.norm_toContinuousLinearMap_le
  have h3 : ‖e.M ϑ ω‖ ^ 2 ≤ ‖gradient R θ‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h2 2
  have h4 : L * (η ^ 2 * ‖gradient R θ‖ ^ 2) ≤ η * ‖gradient R θ‖ ^ 2 := by
    have := mul_le_mul_of_nonneg_right hL (mul_nonneg hη.le (sq_nonneg ‖gradient R θ‖))
    nlinarith
  have h5 : η * ‖e.M ϑ ω‖ ^ 2 ≤ η * ‖gradient R θ‖ ^ 2 := mul_le_mul_of_nonneg_left h3 hη.le
  linarith

/-- Lemma 579. Visibility criterion. -/
theorem visibility_criterion {ϑ : V} (h : ∀ ξ, DifferentiableAt ℝ ((e.rest ϑ).Φ ξ) (e.b ϑ)) :
    (e.SpanCondition ϑ → ∀ ω₀, (∀ ω ∈ e.Ω, e.M ϑ ω = 0) ↔ ∀ x ∈ e.inputs ϑ, e.G ϑ 0 ω₀ x = 0) ∧
      (e.InputCondition ϑ → ∀ ω₀, (∀ x ∈ e.inputs ϑ, e.G ϑ 0 ω₀ x = 0) ↔ ∀ ξ, e.δ₀ ϑ ξ = 0) ∧
      (e.ReachCondition ϑ →
        ((∀ ξ, e.δ₀ ϑ ξ = 0) ↔ ∀ ξ, (e.rest ϑ).undertraining (e.b ϑ) ξ = 0)) := by
  have hsum := fun ξ => summation_over_continuations (e.rest ϑ) h ξ
  classical
  have hG : ∀ ω x, e.G ϑ 0 ω x = ∑ ξ ∈ univ.filter (fun ξ => e.u ϑ ξ = x), e.δ₀ ϑ ξ := by
    intro ω x
    rw [Element.G]
    exact Finset.sum_congr (by ext ξ; simp only [Finset.mem_filter]) fun ξ _ => e.δ_zero ϑ ω ξ
  refine ⟨fun hs ω₀ => ⟨fun hM x hx => ?_, fun hz ω _ => ?_⟩,
    fun hu ω₀ => ⟨fun hz ξ => ?_, fun hz x _ => ?_⟩, fun hr => ⟨fun hz => ?_, fun hz ξ => ?_⟩⟩
  · ext i
    refine Element.zero_of_span (X := e.inputs ϑ) hs (γ := fun x => e.G ϑ 0 ω₀ x.1 i)
      (fun q => ?_) ⟨x, hx⟩
    have h1 := e.M_apply_inputs ϑ q.1.1 i q.2
    rw [hM q.1.1 q.1.2] at h1
    simp only [hG] at h1 ⊢
    exact h1.symm
  · ext p
    obtain ⟨i, j⟩ := p
    rw [e.M_apply_inputs]
    refine Finset.sum_eq_zero fun x _ => ?_
    have h1 : e.G ϑ 0 ω x.1 = 0 := by rw [hG, ← hG ω₀, hz x.1 x.2]
    rw [h1]
    exact zero_mul _
  · have h1 := hz (e.u ϑ ξ) (Finset.mem_image.2 ⟨ξ, Finset.mem_univ ξ, rfl⟩)
    rw [hG, Finset.sum_eq_single ξ] at h1
    · exact h1
    · intro ξ' hξ' hne
      exact absurd (hu (Finset.mem_filter.1 hξ').2) hne
    · intro hn
      exact (hn (Finset.mem_filter.2 ⟨Finset.mem_univ ξ, rfl⟩)).elim
  · rw [hG]
    exact Finset.sum_eq_zero fun ξ _ => hz ξ
  · refine Classical.byContradiction fun hn => ?_
    obtain ⟨ξ₀, hξ₀⟩ := not_forall.1 hn
    obtain ⟨ξ, hξ, hmax⟩ := Finset.exists_max_image
      (univ.filter fun ξ => (e.rest ϑ).undertraining (e.b ϑ) ξ ≠ 0) (fun ξ => (c.text ξ).length)
      ⟨ξ₀, Finset.mem_filter.2 ⟨Finset.mem_univ _, hξ₀⟩⟩
    have hg := (Finset.mem_filter.1 hξ).2
    have h1 := hsum ξ
    rw [Finset.sum_eq_single ξ] at h1
    · have h4 := hz ξ
      rw [Element.δ₀] at h4
      refine hr ξ hg (Eq.trans ?_ (h1.symm.trans ?_))
      · congr!
      · convert h4
    · intro ξ' hξ' hne
      have hp := (Finset.mem_filter.1 hξ').2
      have h2 : (e.rest ϑ).undertraining (e.b ϑ) ξ' = 0 := by
        refine Classical.byContradiction fun hg' => ?_
        have h3 := hmax ξ' (Finset.mem_filter.2 ⟨Finset.mem_univ _, hg'⟩)
        exact hne (c.text_injective (hp.eq_of_length (le_antisymm hp.length_le h3))).symm
      rw [h2, map_zero]
    · intro hn
      exact absurd (Finset.mem_filter.2 ⟨Finset.mem_univ ξ, List.prefix_rfl⟩) hn
  · have h1 := (e.rest ϑ).sensitivity_all h ξ
    rw [Element.δ₀, h1]
    exact Finset.sum_eq_zero fun ξ' _ => by rw [hz ξ', map_zero]

/-- Step of the proof of Corollary 581: a switched-off trainable element sees the undertraining of the
configuration. It rests on the criterion of visibility above. -/
theorem trainable_sees {ϑ : V} (h : ∀ ξ, DifferentiableAt ℝ ((e.rest ϑ).Φ ξ) (e.b ϑ)) {ω₀ : W}
    (ht : e.Trainable ϑ) (hg : ∃ ξ, e.g ϑ 0 ω₀ ξ ≠ 0) : e.Sees ϑ := by
  obtain ⟨h1, h2, h3⟩ := visibility_criterion e h
  by_contra hn
  have h4 : ∀ ω ∈ e.Ω, e.M ϑ ω = 0 := fun ω hω => by
    by_contra hM
    exact hn ⟨ω, hω, hM⟩
  obtain ⟨ξ, hξ⟩ := hg
  rw [e.g_zero] at hξ
  exact hξ ((h3 ht.2.2).1 ((h2 ht.2.1 ω₀).1 ((h1 ht.1 ω₀).1 h4)) ξ)

/-- Corollary 581, item 1. Under a deficit in the region `R ≤ Rbar` a switched-off trainable element
admits a decrease of the risk by changing only its own parameters. -/
theorem switched_off_trainable_element_improves {Rbar : ℝ} (hdef : e.Deficit Rbar) {ϑ : V} {ω₀ : W}
    (hω₀ : ω₀ ∈ e.Ω) (h : ∀ ξ, DifferentiableAt ℝ ((e.rest ϑ).Φ ξ) (e.b ϑ))
    (hR : e.risk ϑ 0 ω₀ ≤ Rbar) (ht : e.Trainable ϑ) :
    ∃ A, ∃ ω ∈ e.Ω, e.risk ϑ A ω < e.risk ϑ 0 ω₀ := by
  obtain ⟨ω, hω, hM⟩ := trainable_sees e h ht (hdef ϑ 0 ω₀ hω₀ hR)
  obtain ⟨A, hA⟩ := e.improves h hM
  exact ⟨A, ω, hω, by rwa [e.risk_zero]⟩

/-- Corollary 581, item 2. Let `θ` be a global minimum of the risk of the profile, let the deficit hold at
its level, and let the group `Γ` of elements be redundant for the predictions of `θ`: the same predictions
are realized at `θ₀` with the group switched off. Then no element of the group is trainable at `θ₀`.
Every element describes the same profile by its own separation `place` of the parameters. -/
theorem redundant_group_is_not_trainable {Θ Γ : Type*} (q : Θ → Ξ → Word → ℝ)
    {V W U I J H : Γ → Type*} [∀ k, NormedAddCommGroup (W k)] [∀ k, InnerProductSpace ℝ (W k)]
    [∀ k, Fintype (I k)] [∀ k, Fintype (J k)] [∀ k, NormedAddCommGroup (H k)]
    [∀ k, InnerProductSpace ℝ (H k)] [∀ k, CompleteSpace (H k)]
    (el : ∀ k, Element c (V k) (W k) (U k) (I k) (J k) (H k))
    (place : ∀ k, Θ ≃ V k × EuclideanSpace ℝ (I k × J k) × (el k).Ω)
    (hq : ∀ k θ, q θ = (el k).prediction (place k θ).1 (place k θ).2.1 (place k θ).2.2)
    {θ θ₀ : Θ}
    (hmin : ∀ θ', ∑ ξ, c.P ξ * -∑ v, c.p ξ v * Real.log (q θ ξ v) ≤
      ∑ ξ, c.P ξ * -∑ v, c.p ξ v * Real.log (q θ' ξ v))
    (hdef : ∀ k, (el k).Deficit (∑ ξ, c.P ξ * -∑ v, c.p ξ v * Real.log (q θ ξ v)))
    (hsame : q θ₀ = q θ) (hoff : ∀ k, (place k θ₀).2.1 = 0)
    (h : ∀ k ξ, DifferentiableAt ℝ (((el k).rest (place k θ₀).1).Φ ξ) ((el k).b (place k θ₀).1)) (k : Γ) :
    ¬ (el k).Trainable (place k θ₀).1 := by
  intro ht
  have hrisk : ∀ θ', (el k).risk (place k θ').1 (place k θ').2.1 (place k θ').2.2 =
      ∑ ξ, c.P ξ * -∑ v, c.p ξ v * Real.log (q θ' ξ v) := by
    intro θ'
    rw [hq k θ']
    rfl
  have h0 := hrisk θ₀
  rw [hoff k, hsame] at h0
  obtain ⟨A, ω, hω, hlt⟩ := switched_off_trainable_element_improves (el k) (hdef k)
    (place k θ₀).2.2.2 (h k) h0.le ht
  have h1 := hrisk ((place k).symm ((place k θ₀).1, A, ⟨ω, hω⟩))
  rw [Equiv.apply_symm_apply] at h1
  have h2 := hmin ((place k).symm ((place k θ₀).1, A, ⟨ω, hω⟩))
  rw [← h1, ← h0] at h2
  exact absurd hlt (not_lt.2 h2)

/-- Corollary 581, item 3. If `‖M_e(ω)‖_F ≥ c_M > 0` for some setting of the switched-off element and the
derivative along the path of Lemma 575 is `Λ`-Lipschitz up to `c_M / Λ`, then
`R(θ) - R* ≥ c_M² / (2 Λ)`, where `R*` is the smallest risk of the profile. -/
theorem visible_undertraining_gap {ϑ : V} (h : ∀ ξ, DifferentiableAt ℝ ((e.rest ϑ).Φ ξ) (e.b ϑ))
    {ω ω₀ : W} (hω : ω ∈ e.Ω) {cM Λ : ℝ} (hc : 0 < cM) (hΛ : 0 < Λ) (hM : cM ≤ ‖e.M ϑ ω‖)
    {r' : ℝ → ℝ} (hd : ∀ s ∈ Set.Icc 0 (cM / Λ), HasDerivAt (e.path ϑ ω) (r' s) s)
    (hl : ∀ s ∈ Set.Icc 0 (cM / Λ), ∀ s' ∈ Set.Icc 0 (cM / Λ), |r' s - r' s'| ≤ Λ * |s - s'|) :
    cM ^ 2 / (2 * Λ) ≤ e.risk ϑ 0 ω₀ -
      sInf {r | ∃ ϑ' A, ∃ ω' ∈ e.Ω, r = e.risk ϑ' A ω'} := by
  have hM0 : e.M ϑ ω ≠ 0 := norm_pos_iff.1 (hc.trans_le hM)
  have h1 := (first_variation_of_a_switched_off_element e h hM0).2.2 (cM / Λ) Λ (div_pos hc hΛ).le r'
    hd hl ω₀
  have h2 : sInf {r | ∃ ϑ' A, ∃ ω' ∈ e.Ω, r = e.risk ϑ' A ω'} ≤ e.path ϑ ω (cM / Λ) := by
    refine csInf_le ⟨0, ?_⟩ ⟨ϑ, _, ω, hω, rfl⟩
    rintro r ⟨ϑ', A, ω', _, rfl⟩
    exact (e.rest ϑ').risk_nonneg _
  have h3 : cM / Λ * cM ≤ cM / Λ * ‖e.M ϑ ω‖ := mul_le_mul_of_nonneg_left hM (div_pos hc hΛ).le
  have h4 : cM / Λ * cM - Λ * (cM / Λ) ^ 2 / 2 = cM ^ 2 / (2 * Λ) := by
    field_simp
    ring
  linarith

/-- Corollary 582. At a local minimum with a deficit at its level there is no switched-off trainable
element, if the set of the settings is connected and the feature is real analytic in the setting on each
attained input. -/
theorem no_switched_off_trainable_element_at_a_local_minimum [TopologicalSpace V] {ϑ : V}
    {A : EuclideanSpace ℝ (I × J)} {ω₀ : W} (hω₀ : ω₀ ∈ e.Ω)
    (hmin : IsLocalMin (fun θ : V × EuclideanSpace ℝ (I × J) × W => e.risk θ.1 θ.2.1 θ.2.2) (ϑ, A, ω₀))
    {Rbar : ℝ} (hR : e.risk ϑ A ω₀ ≤ Rbar) (hdef : e.Deficit Rbar) (hconn : IsConnected e.Ω)
    (hana : ∀ ξ j, AnalyticOnNhd ℝ (fun ω => e.a ω (e.u ϑ ξ) j) e.Ω)
    (h : ∀ ξ, DifferentiableAt ℝ ((e.rest ϑ).Φ ξ) (e.b ϑ)) : ¬ (A = 0 ∧ e.Trainable ϑ) := by
  rintro ⟨rfl, ht⟩
  obtain ⟨ω₁, hω₁, hM⟩ := trainable_sees e h ht (hdef ϑ 0 ω₀ hω₀ hR)
  refine hM ?_
  have hnear : ∀ᶠ ω in 𝓝 ω₀, e.M ϑ ω = 0 := by
    have h1 : ∀ᶠ p : W × EuclideanSpace ℝ (I × J) in 𝓝 ω₀ ×ˢ 𝓝 0,
        e.risk ϑ 0 ω₀ ≤ e.risk ϑ p.2 p.1 := by
      rw [← nhds_prod_eq]
      have hc : ContinuousAt (fun p : W × EuclideanSpace ℝ (I × J) => (ϑ, p.2, p.1)) (ω₀, 0) :=
        (continuous_const.prodMk (continuous_snd.prodMk continuous_fst)).continuousAt
      exact hc.eventually hmin
    refine h1.curry.mono fun ω hω => ?_
    have h2 : IsLocalMin (fun A => e.risk ϑ A ω) 0 := hω.mono fun A hA => by
      show e.risk ϑ 0 ω ≤ e.risk ϑ A ω
      rw [e.risk_zero ϑ ω, ← e.risk_zero ϑ ω₀]
      exact hA
    have h3 := h2.fderiv_eq_zero
    have h4 := e.hasGradientAt_off h ω
    rw [h4.hasFDerivAt.fderiv] at h3
    exact (InnerProductSpace.toDual ℝ _).injective (h3.trans (map_zero _).symm)
  ext p
  obtain ⟨i, j⟩ := p
  have hanaM : AnalyticOnNhd ℝ (fun ω => e.M ϑ ω (i, j)) e.Ω := by
    have h5 : (fun ω => e.M ϑ ω (i, j)) = fun ω => ∑ ξ, e.δ₀ ϑ ξ i * e.a ω (e.u ϑ ξ) j :=
      funext fun ω => e.M_apply ϑ ω i j
    rw [h5]
    intro ω hω
    exact Finset.analyticAt_sum _ fun ξ _ => analyticAt_const.mul (hana ξ j ω hω)
  have h6 : (fun ω => e.M ϑ ω (i, j)) =ᶠ[𝓝 ω₀] 0 := hnear.mono fun ω hω => by
    show e.M ϑ ω (i, j) = 0
    rw [hω]
    rfl
  exact hanaM.eqOn_zero_of_preconnected_of_eventuallyEq_zero hconn.isPreconnected hω₀ h6 hω₁

end

end
end LTIntRelease.LTInt.Ch6
