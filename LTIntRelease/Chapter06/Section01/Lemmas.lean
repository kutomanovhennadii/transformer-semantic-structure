/- Lemmas for Section 6.1 of the paper. -/
import LTIntRelease.Chapter06.Section01.Definitions

namespace LTIntRelease.LTInt.Ch6
open scoped InnerProductSpace
open Finset
noncomputable section

/-! ### Gradients -/

section Gradient
variable {F G : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]

theorem grad_inner {f : F → ℝ} {x : F} (hf : DifferentiableAt ℝ f x) (d : F) :
    fderiv ℝ f x d = ⟪gradient f x, d⟫_ℝ := by
  rw [hf.hasGradientAt.hasFDerivAt.fderiv]
  exact InnerProductSpace.toDual_apply

theorem hasGradientAt_of_inner {f : F → ℝ} {x g : F} {L : F →L[ℝ] ℝ} (hf : HasFDerivAt f L x)
    (h : ∀ d, L d = ⟪g, d⟫_ℝ) : HasGradientAt f g x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  exact hf.congr_fderiv (ContinuousLinearMap.ext fun d => (h d).trans InnerProductSpace.toDual_apply.symm)

/-- The gradient of a composition is the adjoint derivative applied to the outer gradient. -/
theorem hasGradientAt_comp {f : G → ℝ} {φ : F → G} {x : F} {D : F →L[ℝ] G}
    (hf : DifferentiableAt ℝ f (φ x)) (hφ : HasFDerivAt φ D x) :
    HasGradientAt (fun w => f (φ w)) (ContinuousLinearMap.adjoint D (gradient f (φ x))) x := by
  refine hasGradientAt_of_inner (hf.hasFDerivAt.comp x hφ) fun d => ?_
  rw [ContinuousLinearMap.adjoint_inner_left]
  exact grad_inner hf (D d)

theorem hasGradientAt_const_mul {f : F → ℝ} {x g : F} (a : ℝ) (hf : HasGradientAt f g x) :
    HasGradientAt (fun w => a * f w) (a • g) x := by
  refine hasGradientAt_of_inner (hf.hasFDerivAt.const_mul a) fun d => ?_
  rw [real_inner_smul_left, ContinuousLinearMap.smul_apply, InnerProductSpace.toDual_apply,
    smul_eq_mul]

theorem hasGradientAt_sum {κ : Type*} (s : Finset κ) {f : κ → F → ℝ} {x : F} {g : κ → F}
    (hf : ∀ k ∈ s, HasGradientAt (f k) (g k) x) :
    HasGradientAt (fun w => ∑ k ∈ s, f k w) (∑ k ∈ s, g k) x := by
  refine hasGradientAt_of_inner (HasFDerivAt.sum fun k hk => (hf k hk).hasFDerivAt) fun d => ?_
  rw [ContinuousLinearMap.sum_apply, sum_inner]
  exact Finset.sum_congr rfl fun k _ => InnerProductSpace.toDual_apply

end Gradient

/-! ### Taylor's formula on a segment -/

/-- If the derivative of `φ` differs from its value at zero by at most `C s`, then
`|φ(T) - φ(0) - T φ'(0)| ≤ C T² / 2`. -/
theorem taylor_segment {φ φ' : ℝ → ℝ} {T C : ℝ} (hT : 0 ≤ T)
    (hd : ∀ s ∈ Set.Icc 0 T, HasDerivAt φ (φ' s) s)
    (hl : ∀ s ∈ Set.Icc 0 T, |φ' s - φ' 0| ≤ C * s) :
    |φ T - φ 0 - T * φ' 0| ≤ C * T ^ 2 / 2 := by
  have h1 : ∀ s ∈ Set.Icc 0 T, HasDerivAt (fun s => φ s - φ 0 - s * φ' 0) (φ' s - φ' 0) s := by
    intro s hs
    have := ((hd s hs).sub_const (φ 0)).sub ((hasDerivAt_id s).mul_const (φ' 0))
    simpa using this
  have h2 : ∀ s, HasDerivAt (fun s : ℝ => C * s ^ 2 / 2) (C * s) s := by
    intro s
    have := (((hasDerivAt_id s).pow 2).const_mul C).div_const 2
    refine this.congr_deriv ?_
    simp only [id]
    push_cast
    ring
  have h := image_norm_le_of_norm_deriv_right_le_deriv_boundary'
    (f := fun s => φ s - φ 0 - s * φ' 0) (f' := fun s => φ' s - φ' 0) (a := 0) (b := T)
    (B := fun s => C * s ^ 2 / 2) (B' := fun s => C * s)
    (fun s hs => (h1 s hs).continuousAt.continuousWithinAt)
    (fun s hs => (h1 s ⟨hs.1, hs.2.le⟩).hasDerivWithinAt) (by simp)
    (fun s _ => (h2 s).continuousAt.continuousWithinAt) (fun s _ => (h2 s).hasDerivWithinAt)
    (fun s hs => by simpa [Real.norm_eq_abs] using hl s ⟨hs.1, hs.2.le⟩)
    (Set.right_mem_Icc.2 hT)
  simpa [Real.norm_eq_abs] using h

/-- Taylor's formula along a straight step with a Lipschitz gradient on the segment. -/
theorem taylor_step {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    {f : F → ℝ} {x d : F} {M : ℝ}
    (hd : ∀ s ∈ Set.Icc (0 : ℝ) 1, DifferentiableAt ℝ f (x + s • d))
    (hl : ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖gradient f (x + s • d) - gradient f x‖ ≤ M * ‖s • d‖) :
    |f (x + d) - f x - ⟪gradient f x, d⟫_ℝ| ≤ M * ‖d‖ ^ 2 / 2 := by
  have hline : ∀ s : ℝ, HasDerivAt (fun s : ℝ => x + s • d) d s := fun s => by
    simpa using ((hasDerivAt_id s).smul_const d).const_add x
  have h := taylor_segment (φ := fun s => f (x + s • d))
    (φ' := fun s => ⟪gradient f (x + s • d), d⟫_ℝ) (T := 1) (C := M * ‖d‖ ^ 2) zero_le_one
    (fun s hs => by
      have := (hd s hs).hasFDerivAt.comp_hasDerivAt s (hline s)
      rwa [grad_inner (hd s hs)] at this)
    (fun s hs => by
      simp only [zero_smul, add_zero]
      rw [← inner_sub_left]
      refine (abs_real_inner_le_norm _ _).trans ?_
      refine (mul_le_mul_of_nonneg_right (hl s hs) (norm_nonneg d)).trans (le_of_eq ?_)
      rw [norm_smul, Real.norm_of_nonneg hs.1]
      ring)
  simp only [one_smul, zero_smul, add_zero, one_mul, one_pow, mul_one] at h
  exact h

/-! ### The loss -/

section Loss
variable {Word H : Type*} [Fintype Word] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {Out : H → Word → ℝ}

theorem logLoss_differentiable (hpos : ∀ h v, 0 < Out h v)
    (hs : ∀ v, ContDiff ℝ 1 fun h => Out h v) (p : Word → ℝ) : Differentiable ℝ (logLoss Out p) := by
  intro h
  show DifferentiableAt ℝ (fun h => -∑ v, p v * Real.log (Out h v)) h
  refine DifferentiableAt.neg (DifferentiableAt.sum fun v _ => ?_)
  exact ((((hs v).differentiable le_rfl) h).log (hpos h v).ne').const_mul _

/-- The gradient of the loss is the weighted sum of the gradients at the symbols. -/
theorem logLoss_gradient [CompleteSpace H] (hpos : ∀ h v, 0 < Out h v)
    (hs : ∀ v, ContDiff ℝ 1 fun h => Out h v) (p : Word → ℝ) (h : H) :
    gradient (logLoss Out p) h = ∑ v, p v • gradient (fun h => -Real.log (Out h v)) h := by
  have h1 : ∀ v, DifferentiableAt ℝ (fun h => -Real.log (Out h v)) h := fun v =>
    ((((hs v).differentiable le_rfl) h).log (hpos h v).ne').neg
  have h2 := hasGradientAt_sum univ fun v _ => hasGradientAt_const_mul (p v) (h1 v).hasGradientAt
  have h3 : (fun w => ∑ v, p v * -Real.log (Out w v)) = logLoss Out p := by
    funext w
    simp only [logLoss, mul_neg, Finset.sum_neg_distrib]
  rw [h3] at h2
  exact h2.gradient

theorem logLoss_nonneg (hpos : ∀ h v, 0 < Out h v) (hsum : ∀ h, ∑ v, Out h v = 1) {p : Word → ℝ}
    (hp : ∀ v, 0 ≤ p v) (h : H) : 0 ≤ logLoss Out p h := by
  unfold logLoss
  rw [neg_nonneg]
  refine Finset.sum_nonpos fun v _ => mul_nonpos_of_nonneg_of_nonpos (hp v) ?_
  refine Real.log_nonpos (hpos h v).le ?_
  rw [← hsum h]
  exact Finset.single_le_sum (fun w _ => (hpos h w).le) (Finset.mem_univ v)

/-- A weighted family of symbols: the total weight of a symbol replaces the sum over the family. -/
theorem weighted_symbols {Ω G : Type*} [AddCommGroup G] [Module ℝ G] [DecidableEq Word]
    (s : Finset Ω) (μ : Ω → ℝ) (nx : Ω → Word) (γ : Word → G) :
    ∑ v, (∑ ω ∈ s.filter (fun ω => nx ω = v), μ ω) • γ v = ∑ ω ∈ s, μ ω • γ (nx ω) := by
  rw [← Finset.sum_fiberwise s nx (fun ω => μ ω • γ (nx ω))]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Finset.sum_smul]
  refine Finset.sum_congr rfl fun ω hω => ?_
  rw [(Finset.mem_filter.1 hω).2]

end Loss

/-! ### The risk as a function of the table of states -/

namespace Boundary
variable {Ξ Word : Type*} [Fintype Ξ] [Fintype Word] {c : Corpus Ξ Word} {Y H : Type*}
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] (B : Boundary c Y H)

theorem risk_nonneg (y : Ξ → Y) : 0 ≤ B.risk y :=
  Finset.sum_nonneg fun ξ _ => mul_nonneg (c.P_pos ξ).le
    (logLoss_nonneg B.Out_pos B.Out_sum (c.p_nonneg ξ) _)

theorem risk_differentiableAt {y : Ξ → Y} (hΦ : ∀ ξ, DifferentiableAt ℝ (B.Φ ξ) y) :
    DifferentiableAt ℝ B.risk y := by
  show DifferentiableAt ℝ (fun y => ∑ ξ, c.P ξ * logLoss B.Out (c.p ξ) (B.Φ ξ y)) y
  refine DifferentiableAt.sum fun ξ _ => DifferentiableAt.const_mul ?_ _
  exact DifferentiableAt.comp (g := logLoss B.Out (c.p ξ)) y
    (logLoss_differentiable B.Out_pos B.Out_smooth (c.p ξ) (B.Φ ξ y)) (hΦ ξ)

variable [DecidableEq Ξ]

theorem comp_update {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {f : (Ξ → Y) → G}
    {y : Ξ → Y} (hf : DifferentiableAt ℝ f y) (ξ' : Ξ) :
    HasFDerivAt (fun w => f (Function.update y ξ' w))
      ((fderiv ℝ f y).comp (ContinuousLinearMap.pi (Pi.single ξ' (ContinuousLinearMap.id ℝ Y))))
      (y ξ') := by
  have h1 : HasFDerivAt f (fderiv ℝ f y) (Function.update y ξ' (y ξ')) := by
    rw [Function.update_eq_self]
    exact hf.hasFDerivAt
  exact h1.comp (y ξ') (hasFDerivAt_update y (y ξ'))

theorem pi_single_apply (ξ' : Ξ) (v : Y) :
    ContinuousLinearMap.pi (Pi.single ξ' (ContinuousLinearMap.id ℝ Y) : Ξ → Y →L[ℝ] Y) v =
      (Pi.single ξ' v : Ξ → Y) := by
  funext k
  rw [ContinuousLinearMap.pi_apply]
  by_cases hk : k = ξ'
  · subst hk
    simp
  · rw [Pi.single_eq_of_ne hk, Pi.single_eq_of_ne hk]
    rfl

/-- The differential of the risk pairs the sensitivities with the changes of the states. -/
theorem risk_fderiv {y : Ξ → Y} (hΦ : ∀ ξ, DifferentiableAt ℝ (B.Φ ξ) y) (h : Ξ → Y) :
    fderiv ℝ B.risk y h = ∑ ξ, ⟪B.sensitivity y ξ, h ξ⟫_ℝ := by
  have hd := B.risk_differentiableAt hΦ
  have hh : h = ∑ ξ, Pi.single ξ (h ξ) := (Finset.univ_sum_single h).symm
  conv_lhs => rw [hh, map_sum]
  refine Finset.sum_congr rfl fun ξ _ => ?_
  have h1 := comp_update hd ξ
  have h2 : fderiv ℝ (fun w => B.risk (Function.update y ξ w)) (y ξ) (h ξ) =
      ⟪B.sensitivity y ξ, h ξ⟫_ℝ := grad_inner h1.differentiableAt (h ξ)
  rw [← h2, h1.fderiv, ContinuousLinearMap.comp_apply, pi_single_apply]

/-- The continuation of a prefix does not depend on the positions outside it. -/
theorem stateDeriv_eq_zero (y : Ξ → Y) {ξ' ξ : Ξ} (h : ¬ c.text ξ' <+: c.text ξ) :
    B.stateDeriv y ξ' ξ = 0 := by
  have h1 : (fun w => B.Φ ξ (Function.update y ξ' w)) = fun _ => B.Φ ξ y := by
    funext w
    refine B.causal ξ _ _ fun k hk => Function.update_of_ne ?_ _ _
    rintro rfl
    exact h hk
  unfold stateDeriv
  rw [h1]
  exact fderiv_const_apply _

theorem sensitivity_all {y : Ξ → Y} (hΦ : ∀ ξ, DifferentiableAt ℝ (B.Φ ξ) y) (ξ' : Ξ) :
    B.sensitivity y ξ' =
      ∑ ξ, ContinuousLinearMap.adjoint (B.stateDeriv y ξ' ξ) (B.undertraining y ξ) := by
  refine HasGradientAt.gradient ?_
  show HasGradientAt (fun w => ∑ ξ, c.P ξ * logLoss B.Out (c.p ξ) (B.Φ ξ (Function.update y ξ' w)))
    _ (y ξ')
  refine hasGradientAt_sum univ fun ξ _ => ?_
  have h1 : HasFDerivAt (fun w => B.Φ ξ (Function.update y ξ' w)) (B.stateDeriv y ξ' ξ) (y ξ') :=
    (comp_update (hΦ ξ) ξ').differentiableAt.hasFDerivAt
  have h2 := hasGradientAt_const_mul (c.P ξ) (hasGradientAt_comp
    (logLoss_differentiable B.Out_pos B.Out_smooth (c.p ξ) _) h1)
  rw [Function.update_eq_self] at h2
  unfold undertraining
  rw [map_smul]
  exact h2

end Boundary

/-! ### The realizations -/

namespace Realizations
variable {Ξ Word : Type*} [Fintype Ξ] [Fintype Word] {c : Corpus Ξ Word} {Ω : Type*} [Fintype Ω]
  (L : Realizations c Ω)

open Classical in
theorem mass_eq (ξ : Ξ) (v : Word) :
    c.P ξ * c.p ξ v = ∑ ω ∈ (L.through ξ).filter (fun ω => L.next ω ξ = v), L.μ ω := by
  rw [L.mass]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext ω
  simp only [through, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h
    have h1 : c.text ξ <+: L.full ω := (List.prefix_append _ _).trans h
    have h2 : c.text ξ ≠ L.full ω := by
      intro he
      have := h.length_le
      rw [← he, List.length_append, List.length_singleton] at this
      omega
    refine ⟨⟨h1, h2⟩, ?_⟩
    have h3 := L.next_spec ω ξ h1 h2
    have h4 := (List.prefix_of_prefix_length_le h3 h (by simp)).eq_of_length (by simp)
    exact (List.cons.inj (List.append_cancel_left h4)).1
  · rintro ⟨⟨h1, h2⟩, rfl⟩
    exact L.next_spec ω ξ h1 h2

end Realizations

/-! ### Linear logits -/

section Softmax
variable {Word : Type*} [Fintype Word]

theorem softmaxE_sum_pos [Nonempty Word] (z : EuclideanSpace ℝ Word) : 0 < ∑ w, Real.exp (z w) :=
  Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty

/-- The gradient of the logarithmic loss at the logits `W h + b`. -/
theorem softmax_loss_gradient {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [Nonempty Word] (W : H →L[ℝ] EuclideanSpace ℝ Word) (b : EuclideanSpace ℝ Word)
    {Out : H → Word → ℝ} (hOut : ∀ h, Out h = softmaxE (W h + b)) {p : Word → ℝ} (hp : ∑ v, p v = 1)
    (h : H) :
    gradient (logLoss Out p) h =
      ContinuousLinearMap.adjoint W ((WithLp.equiv 2 (Word → ℝ)).symm fun v => Out h v - p v) := by
  have hz : ∀ v, HasFDerivAt (fun h => (W h + b) v)
      ((EuclideanSpace.proj v : EuclideanSpace ℝ Word →L[ℝ] ℝ).comp W) h := by
    intro v
    have h1 : HasFDerivAt (fun h => W h + b) W h := W.hasFDerivAt.add_const b
    exact (EuclideanSpace.proj v : EuclideanSpace ℝ Word →L[ℝ] ℝ).hasFDerivAt.comp h h1
  have hS := HasFDerivAt.sum (u := univ) fun v _ => (hz v).exp
  have hS0 : ∑ w, Real.exp ((W h + b) w) ≠ 0 := (softmaxE_sum_pos _).ne'
  have hlog := hS.log hS0
  have hlin := HasFDerivAt.sum (u := univ) fun v _ => (hz v).const_mul (p v)
  have hfun : logLoss Out p = fun h => Real.log (∑ w, Real.exp ((W h + b) w)) -
      ∑ v, p v * (W h + b) v := by
    funext x
    have hx : 0 < ∑ w, Real.exp ((W x + b) w) := softmaxE_sum_pos _
    have h1 : ∀ v, Real.log (Out x v) = (W x + b) v - Real.log (∑ w, Real.exp ((W x + b) w)) := by
      intro v
      rw [hOut, softmaxE, Real.log_div (Real.exp_pos _).ne' hx.ne', Real.log_exp]
    simp only [logLoss, h1, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hp, one_mul]
    ring
  refine HasGradientAt.gradient ?_
  rw [hfun]
  refine hasGradientAt_of_inner (hlog.sub hlin) fun d => ?_
  rw [ContinuousLinearMap.adjoint_inner_left, PiLp.inner_apply]
  simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.sum_apply, ContinuousLinearMap.comp_apply, smul_eq_mul]
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  have h2 : ⟪((WithLp.equiv 2 (Word → ℝ)).symm fun v => Out h v - p v) v, (W d) v⟫_ℝ =
      (Out h v - p v) * (W d) v := by
    rw [real_inner_eq_mul]
    rfl
  rw [h2, hOut, softmaxE]
  show _ * (Real.exp ((W h + b) v) * (W d) v) - p v * (W d) v = _
  field_simp
  ring
where
  real_inner_eq_mul (a b : ℝ) : ⟪a, b⟫_ℝ = a * b := by
    simp [mul_comm]

end Softmax

/-! ### Projectors onto nested spaces -/

section Nested
variable {Θ : Type*} [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ]

/-- The orthogonal projector onto `E` as an operator of the whole space. -/
def projOnto (E : Submodule ℝ Θ) [E.HasOrthogonalProjection] : Θ →L[ℝ] Θ :=
  E.subtypeL ∘L E.orthogonalProjection

variable (E : Submodule ℝ Θ) [E.HasOrthogonalProjection]

theorem projOnto_mem (x : Θ) : projOnto E x ∈ E := (E.orthogonalProjection x).2

theorem projOnto_of_mem {x : Θ} (hx : x ∈ E) : projOnto E x = x :=
  Submodule.orthogonalProjection_mem_subspace_eq_self (K := E) ⟨x, hx⟩ |> congrArg Subtype.val

theorem projOnto_symm (x y : Θ) : ⟪projOnto E x, y⟫_ℝ = ⟪x, projOnto E y⟫_ℝ :=
  Submodule.inner_orthogonalProjection_left_eq_right E x y

theorem projOnto_inner_mem {d : Θ} (hd : d ∈ E) (x : Θ) : ⟪x, d⟫_ℝ = ⟪projOnto E x, d⟫_ℝ := by
  rw [projOnto_symm, projOnto_of_mem E hd]

/-- The maximum of a linear functional on the unit ball of `E`. -/
theorem sSup_linear (x : Θ) :
    sSup {r | ∃ d ∈ E, ‖d‖ ≤ 1 ∧ r = -⟪x, d⟫_ℝ} = ‖projOnto E x‖ := by
  refine le_antisymm (csSup_le ⟨0, 0, E.zero_mem, by simp, by simp⟩ ?_) ?_
  · rintro r ⟨d, hd, h1, rfl⟩
    rw [projOnto_inner_mem E hd, ← inner_neg_right]
    refine (real_inner_le_norm _ _).trans ?_
    rw [norm_neg]
    exact mul_le_of_le_one_right (norm_nonneg _) h1
  · refine le_csSup ⟨‖projOnto E x‖, ?_⟩ ?_
    · rintro r ⟨d, hd, h1, rfl⟩
      rw [projOnto_inner_mem E hd, ← inner_neg_right]
      refine (real_inner_le_norm _ _).trans ?_
      rw [norm_neg]
      exact mul_le_of_le_one_right (norm_nonneg _) h1
    · by_cases h0 : ‖projOnto E x‖ = 0
      · exact ⟨0, E.zero_mem, by simp, by rw [h0]; simp⟩
      · refine ⟨(-‖projOnto E x‖⁻¹) • projOnto E x, E.smul_mem _ (projOnto_mem E x), ?_, ?_⟩
        · rw [norm_smul, norm_neg, norm_inv, norm_norm, inv_mul_cancel₀ h0]
        · rw [projOnto_inner_mem E (E.smul_mem _ (projOnto_mem E x)), real_inner_smul_right,
            real_inner_self_eq_norm_sq]
          field_simp
          ring

end Nested

end
end LTIntRelease.LTInt.Ch6
