/- Chapter 6, Section 6.1 of the paper: "From Text Continuation to the State of the Prefix". -/
import LTIntRelease.Chapter06.Section01.Lemmas

namespace LTIntRelease.LTInt.Ch6
open scoped InnerProductSpace
open Finset
noncomputable section

section Signal
variable {Ξ Word : Type*} [Fintype Ξ] [Fintype Word] {c : Corpus Ξ Word} {Y H : Type*}
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] (B : Boundary c Y H)

/-! ### Definitions 557, 559 and 560: `Corpus`, `Boundary`, `Boundary.sensitivity` and
`Boundary.undertraining` in `Section01/Definitions.lean`. -/

open Classical in
/-- Lemma 561. The sensitivity of an early state is the sum over all the continuations of the prefix. -/
theorem summation_over_continuations {y : Ξ → Y} (hΦ : ∀ ξ, DifferentiableAt ℝ (B.Φ ξ) y) (ξ' : Ξ) :
    B.sensitivity y ξ' = ∑ ξ ∈ univ.filter (fun ξ => c.text ξ' <+: c.text ξ),
      ContinuousLinearMap.adjoint (B.stateDeriv y ξ' ξ) (B.undertraining y ξ) := by
  rw [B.sensitivity_all hΦ, Finset.sum_filter]
  refine Finset.sum_congr rfl fun ξ _ => ?_
  split_ifs with h
  · rfl
  · rw [B.stateDeriv_eq_zero y h, map_zero, ContinuousLinearMap.zero_apply]

open Classical in
/-- Lemma 562. The undertraining vector is the sum of the contributions of the realizations passing
through the prefix, and of the contributions of the values `τ` of the accumulated unit `E`. -/
theorem contribution_of_repetitions {Ω : Type*} [Fintype Ω] (L : Realizations c Ω) {T : Type*}
    (E : Ω → T) (y : Ξ → Y) (ξ : Ξ) :
    B.undertraining y ξ =
        ∑ ω ∈ L.through ξ, L.μ ω • gradient (fun h => -Real.log (B.Out h (L.next ω ξ))) (B.Φ ξ y) ∧
      B.undertraining y ξ =
        ∑ τ ∈ (univ.image E).filter (fun τ => 0 < L.unitMass E ξ τ), L.unitUndertraining E B y ξ τ := by
  have h1 : B.undertraining y ξ =
      ∑ ω ∈ L.through ξ, L.μ ω • gradient (fun h => -Real.log (B.Out h (L.next ω ξ))) (B.Φ ξ y) := by
    rw [Boundary.undertraining, logLoss_gradient B.Out_pos B.Out_smooth, Finset.smul_sum,
      ← weighted_symbols (L.through ξ) L.μ (fun ω => L.next ω ξ)
        (fun v => gradient (fun h => -Real.log (B.Out h v)) (B.Φ ξ y))]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [smul_smul, L.mass_eq]
  refine ⟨h1, ?_⟩
  have h2 : ∀ τ, L.unitMass E ξ τ ≠ 0 → L.unitUndertraining E B y ξ τ =
      ∑ ω ∈ (L.through ξ).filter (fun ω => E ω = τ),
        L.μ ω • gradient (fun h => -Real.log (B.Out h (L.next ω ξ))) (B.Φ ξ y) := by
    intro τ hτ
    rw [Realizations.unitUndertraining, logLoss_gradient B.Out_pos B.Out_smooth, Finset.smul_sum,
      ← weighted_symbols ((L.through ξ).filter (fun ω => E ω = τ)) L.μ (fun ω => L.next ω ξ)
        (fun v => gradient (fun h => -Real.log (B.Out h v)) (B.Φ ξ y))]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [smul_smul, Realizations.unitLaw, mul_div_cancel₀ _ hτ]
  rw [h1, ← Finset.sum_fiberwise_of_maps_to (s := L.through ξ) (t := univ.image E) (g := E)
    (fun ω _ => Finset.mem_image_of_mem E (Finset.mem_univ ω)), Finset.sum_filter]
  refine Finset.sum_congr rfl fun τ _ => ?_
  split_ifs with hτ
  · exact (h2 τ hτ.ne').symm
  · have h0 : L.unitMass E ξ τ = 0 :=
      le_antisymm (not_lt.1 hτ) (Finset.sum_nonneg fun ω _ => L.μ_nonneg ω)
    refine Finset.sum_eq_zero fun ω hω => ?_
    rw [(Finset.sum_eq_zero_iff_of_nonneg fun ω _ => L.μ_nonneg ω).1 h0 ω hω, zero_smul]

/-- Corollary 563. For the readout `softmax(W h + b)` the undertraining vector and the contribution of the
value `τ` are `P(ξ) Wᵀ(q(ξ) - p_ξ)` and `m_ξ(τ) Wᵀ(q(ξ) - p_ξ^τ)`. -/
theorem linear_logits [Nonempty Word] (W : H →L[ℝ] EuclideanSpace ℝ Word) (b : EuclideanSpace ℝ Word)
    (hOut : ∀ h, B.Out h = softmaxE (W h + b)) {Ω : Type*} [Fintype Ω] (L : Realizations c Ω)
    {T : Type*} (E : Ω → T) (y : Ξ → Y) (ξ : Ξ) :
    B.undertraining y ξ = c.P ξ • ContinuousLinearMap.adjoint W
        ((WithLp.equiv 2 (Word → ℝ)).symm fun v => B.Out (B.Φ ξ y) v - c.p ξ v) ∧
      ∀ τ, 0 < L.unitMass E ξ τ → L.unitUndertraining E B y ξ τ =
        L.unitMass E ξ τ • ContinuousLinearMap.adjoint W
          ((WithLp.equiv 2 (Word → ℝ)).symm fun v => B.Out (B.Φ ξ y) v - L.unitLaw E ξ τ v) := by
  classical
  refine ⟨by rw [Boundary.undertraining, softmax_loss_gradient W b hOut (c.p_sum ξ)], fun τ hτ => ?_⟩
  have h1 : ∑ v, L.unitLaw E ξ τ v = 1 := by
    simp only [Realizations.unitLaw]
    have h2 := Finset.sum_fiberwise ((L.through ξ).filter (fun ω => E ω = τ)) (fun ω => L.next ω ξ) L.μ
    rw [← Finset.sum_div, div_eq_one_iff_eq hτ.ne']
    unfold Realizations.unitMass
    convert h2
  rw [Realizations.unitUndertraining, softmax_loss_gradient W b hOut h1]

end Signal

section Resource
variable {Θ F : Type*} [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [CompleteSpace Θ]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-! ### Definition 564: `acquisitionCost` in `Section01/Definitions.lean`.

Proposition 565 (rank of the joint map and the solution of least norm) is the known theory of the
Moore--Penrose inverse and is not proved here. -/

/-- Proposition 567. Enlargement of the admissible space of changes from `E₀` to `E₁ ⊇ E₀`:
the matrix of the available resource does not decrease, the cost of a correction attainable before does
not increase, and the square of the maximal linear decrease grows by `‖(P₁ - P₀) A* z‖²`. -/
theorem enlargement_of_the_resource (A : Θ →L[ℝ] F) (E₀ E₁ : Submodule ℝ Θ)
    [E₀.HasOrthogonalProjection] [E₁.HasOrthogonalProjection] (hE : E₀ ≤ E₁) :
    (A ∘L projOnto E₁ ∘L ContinuousLinearMap.adjoint A - A ∘L projOnto E₀ ∘L ContinuousLinearMap.adjoint A =
        A ∘L (projOnto E₁ - projOnto E₀) ∘L ContinuousLinearMap.adjoint A ∧
      ∀ z, 0 ≤ ⟪(A ∘L (projOnto E₁ - projOnto E₀) ∘L ContinuousLinearMap.adjoint A) z, z⟫_ℝ) ∧
    (∀ v, (∃ d ∈ E₀, A d = v) → acquisitionCost A E₁ v ≤ acquisitionCost A E₀ v) ∧
    ∀ z, linearDecrease A E₁ z ^ 2 = linearDecrease A E₀ z ^ 2 +
      ‖(projOnto E₁ - projOnto E₀) (ContinuousLinearMap.adjoint A z)‖ ^ 2 := by
  have hsplit : ∀ x, ‖projOnto E₁ x‖ ^ 2 = ‖projOnto E₀ x‖ ^ 2 + ‖(projOnto E₁ - projOnto E₀) x‖ ^ 2 := by
    intro x
    have h1 : ⟪projOnto E₀ x, (projOnto E₁ - projOnto E₀) x⟫_ℝ = 0 := by
      rw [ContinuousLinearMap.sub_apply, inner_sub_right,
        ← projOnto_symm E₁, projOnto_of_mem E₁ (hE (projOnto_mem E₀ x)),
        ← projOnto_symm E₀ (projOnto E₀ x), projOnto_of_mem E₀ (projOnto_mem E₀ x), sub_self]
    have h2 : projOnto E₁ x = projOnto E₀ x + (projOnto E₁ - projOnto E₀) x := by
      rw [ContinuousLinearMap.sub_apply, add_sub_cancel]
    conv_lhs => rw [h2]
    rw [norm_add_sq_real, h1]
    ring
  have hself : ∀ (E : Submodule ℝ Θ) [E.HasOrthogonalProjection] (x : Θ),
      ⟪projOnto E x, x⟫_ℝ = ‖projOnto E x‖ ^ 2 := by
    intro E _ x
    rw [real_inner_comm, projOnto_inner_mem E (projOnto_mem E x), real_inner_self_eq_norm_sq]
  refine ⟨⟨?_, fun z => ?_⟩, fun v hv => ?_, fun z => ?_⟩
  · ext z
    simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.comp_apply, map_sub]
  · set x := ContinuousLinearMap.adjoint A z with hx
    have h1 : ⟪(A ∘L (projOnto E₁ - projOnto E₀) ∘L ContinuousLinearMap.adjoint A) z, z⟫_ℝ =
        ⟪(projOnto E₁ - projOnto E₀) x, x⟫_ℝ := by
      rw [hx, ContinuousLinearMap.adjoint_inner_right]
      rfl
    rw [h1, ContinuousLinearMap.sub_apply, inner_sub_left, hself, hself, hsplit x]
    have := sq_nonneg ‖(projOnto E₁ - projOnto E₀) x‖
    linarith
  · obtain ⟨d, hd, hdv⟩ := hv
    refine csInf_le_csInf ⟨0, ?_⟩ ⟨_, d, hd, hdv, rfl⟩ ?_
    · rintro r ⟨e, _, _, rfl⟩
      positivity
    · rintro r ⟨e, he, hev, rfl⟩
      exact ⟨e, hE he, hev, rfl⟩
  · have h1 : ∀ (E : Submodule ℝ Θ) [E.HasOrthogonalProjection],
        linearDecrease A E z = ‖projOnto E (ContinuousLinearMap.adjoint A z)‖ := by
      intro E _
      rw [← sSup_linear]
      simp only [linearDecrease, ContinuousLinearMap.adjoint_inner_left]
    rw [h1, h1, hsplit]

/-- Proposition 569. Competition in natural training: the change of the risk `R_a` of one stratum under
the descent step of the full risk `∑ R_b`, up to `M_a η² ‖g‖² / 2`, and its derivative along the flow. -/
theorem competition_in_natural_training {κ : Type*} [Fintype κ] (R : κ → Θ → ℝ) :
    (∀ (θ : Θ) (η : ℝ), 0 < η → ∀ (a : κ) (M : ℝ), (∀ b, DifferentiableAt ℝ (R b) θ) →
      (∀ s ∈ Set.Icc (0 : ℝ) 1,
        DifferentiableAt ℝ (R a) (θ + s • (-η • gradient (fun x => ∑ b, R b x) θ)) ∧
        ‖gradient (R a) (θ + s • (-η • gradient (fun x => ∑ b, R b x) θ)) - gradient (R a) θ‖ ≤
          M * ‖s • (-η • gradient (fun x => ∑ b, R b x) θ)‖) →
      |R a (θ - η • gradient (fun x => ∑ b, R b x) θ) - R a θ +
          η * ∑ b, ⟪gradient (R a) θ, gradient (R b) θ⟫_ℝ| ≤
        1 / 2 * M * η ^ 2 * ‖gradient (fun x => ∑ b, R b x) θ‖ ^ 2) ∧
    ∀ (γ : ℝ → Θ) (t : ℝ), (∀ b, DifferentiableAt ℝ (R b) (γ t)) →
      HasDerivAt γ (-gradient (fun x => ∑ b, R b x) (γ t)) t → ∀ a,
      HasDerivAt (fun s => R a (γ s)) (-∑ b, ⟪gradient (R a) (γ t), gradient (R b) (γ t)⟫_ℝ) t := by
  have hg : ∀ θ, (∀ b, DifferentiableAt ℝ (R b) θ) →
      gradient (fun x => ∑ b, R b x) θ = ∑ b, gradient (R b) θ := fun θ h =>
    (hasGradientAt_sum univ fun b _ => (h b).hasGradientAt).gradient
  refine ⟨fun θ η _ a M hd hs => ?_, fun γ t hd hγ a => ?_⟩
  · have h := taylor_step (fun s h => (hs s h).1) (fun s h => (hs s h).2)
    have h1 : ⟪gradient (R a) θ, -η • gradient (fun x => ∑ b, R b x) θ⟫_ℝ =
        -(η * ∑ b, ⟪gradient (R a) θ, gradient (R b) θ⟫_ℝ) := by
      rw [real_inner_smul_right, hg θ hd, inner_sum]
      ring
    rw [h1, sub_neg_eq_add, neg_smul, ← sub_eq_add_neg, norm_neg, norm_smul, mul_pow, Real.norm_eq_abs,
      sq_abs] at h
    refine h.trans (le_of_eq ?_)
    ring
  · have h := (hd a).hasFDerivAt.comp_hasDerivAt t hγ
    rw [grad_inner (hd a), inner_neg_right, hg (γ t) hd, inner_sum] at h
    exact h

end Resource

end
end LTIntRelease.LTInt.Ch6
