/- Helper lemmas of Lemma 814 (Different visit frequencies): the estimate of the fast coordinate by Grönwall's
inequality, the estimate of the slow coordinate, the exclusion of the first exit from the tube, and the smoothness of
the partial gradients. -/
import LTIntRelease.Chapter05.Section07.Lemmas.Flow
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.Sqrt

namespace LTIntRelease.LTInt.AppF
open Set Filter Metric Ch5
open scoped InnerProductSpace Topology NNReal
noncomputable section

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-! ### The norm of a curve -/

/-- An upper bound for the right derivative of the norm of a curve. -/
theorem norm_slope {γ : ℝ → E} {γ' : E} {t b : ℝ} (h : HasDerivWithinAt γ γ' (Ici t) t) (hz : γ t = 0 → ‖γ'‖ ≤ b)
    (hn : γ t ≠ 0 → inner (𝕜 := ℝ) (γ t) γ' ≤ b * ‖γ t‖) (r : ℝ) (hr : b < r) :
    ∃ᶠ z in 𝓝[>] t, (z - t)⁻¹ * (‖γ z‖ - ‖γ t‖) < r := by
  by_cases h0 : γ t = 0
  · exact h.liminf_right_slope_norm_le ((hz h0).trans_lt hr)
  · have hp : 0 < ‖γ t‖ := norm_pos_iff.2 h0
    have h1 : HasDerivWithinAt (fun s => inner (𝕜 := ℝ) (γ s) (γ s))
        (inner (𝕜 := ℝ) (γ t) γ' + inner (𝕜 := ℝ) γ' (γ t)) (Ici t) t := h.inner ℝ h
    have h2 := h1.sqrt (by rw [real_inner_self_eq_norm_sq]; positivity)
    have h3 : HasDerivWithinAt (fun s => ‖γ s‖) (inner (𝕜 := ℝ) (γ t) γ' / ‖γ t‖) (Ici t) t := by
      refine HasDerivWithinAt.congr (HasDerivWithinAt.congr_deriv h2 ?_)
        (fun s _ => norm_eq_sqrt_real_inner (γ s)) (norm_eq_sqrt_real_inner (γ t))
      rw [← norm_eq_sqrt_real_inner, real_inner_comm γ' (γ t)]
      field_simp
      ring
    have h4 : inner (𝕜 := ℝ) (γ t) γ' / ‖γ t‖ < r := ((div_le_iff₀ hp).2 (hn h0)).trans_lt hr
    refine (h3.liminf_right_slope_le h4).mono fun z hzr => ?_
    rw [slope_def_field, div_eq_inv_mul] at hzr
    exact hzr

/-! ### Strong monotonicity of the gradient -/

section Gradient
variable [CompleteSpace E]

theorem grad_monotone {f : E → ℝ} (hf : ContDiff ℝ 2 f) {xs : E} {ρ h : ℝ}
    (hH : ∀ x ∈ closedBall xs ρ, ∀ v, h * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ f) x v v) (h0 : gradient f xs = 0) {x : E}
    (hx : x ∈ closedBall xs ρ) : h * ‖x - xs‖ ^ 2 ≤ inner (𝕜 := ℝ) (x - xs) (gradient f x) := by
  obtain ⟨w, hw⟩ : ∃ w, w = x - xs := ⟨_, rfl⟩
  have hwρ : ‖w‖ ≤ ρ := by
    rw [hw]
    exact mem_closedBall_iff_norm.1 hx
  have hd : ∀ y, DifferentiableAt ℝ (fderiv ℝ f) y := fun y =>
    (hf.fderiv_right (m := 1) (by norm_num)).differentiable le_rfl y
  have hl : ∀ t : ℝ, HasDerivAt (fun t : ℝ => xs + t • w) w t := fun t => by
    simpa using ((hasDerivAt_id t).smul_const w).const_add xs
  have h1 : ∀ t : ℝ, HasDerivAt (fun t : ℝ => fderiv ℝ f (xs + t • w) w)
      (fderiv ℝ (fderiv ℝ f) (xs + t • w) w w) t := fun t => by
    have h2 : HasDerivAt (fun t : ℝ => fderiv ℝ f (xs + t • w)) (fderiv ℝ (fderiv ℝ f) (xs + t • w) w) t :=
      (hd (xs + t • w)).hasFDerivAt.comp_hasDerivAt t (hl t)
    exact (ContinuousLinearMap.apply ℝ ℝ w).hasFDerivAt.comp_hasDerivAt t h2
  obtain ⟨c, hc, he⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ => fderiv ℝ f (xs + t • w) w)
    (fun t : ℝ => fderiv ℝ (fderiv ℝ f) (xs + t • w) w w) zero_lt_one
    (fun t _ => (h1 t).continuousAt.continuousWithinAt) fun t _ => h1 t
  have hcm : xs + c • w ∈ closedBall xs ρ := by
    rw [mem_closedBall_iff_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hc.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) hc.2.le).trans hwρ
  have h3 := hH _ hcm w
  have e0 : fderiv ℝ f (xs + (0 : ℝ) • w) w = 0 := by
    rw [zero_smul, add_zero, ← inner_gradient, h0, inner_zero_left]
  have e1 : fderiv ℝ f (xs + (1 : ℝ) • w) w = inner (𝕜 := ℝ) w (gradient f x) := by
    rw [one_smul, hw, add_sub_cancel, ← inner_gradient, real_inner_comm]
  have he' : fderiv ℝ (fderiv ℝ f) (xs + c • w) w w = inner (𝕜 := ℝ) w (gradient f x) := by
    refine he.trans ?_
    show (fderiv ℝ f (xs + (1 : ℝ) • w) w - fderiv ℝ f (xs + (0 : ℝ) • w) w) / (1 - 0) = _
    rw [e0, e1, sub_zero, sub_zero, div_one]
  rw [← hw, ← he']
  exact h3

/-! ### The two estimates inside the tube -/

/-- The estimate of the distance to the minimum of the fast function. -/
theorem fast_estimate {f : E → ℝ} (hf : ContDiff ℝ 2 f) {xs : E} {ρ h : ℝ} (hh : 0 < h)
    (hH : ∀ x ∈ closedBall xs ρ, ∀ v, h * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ f) x v v) (h0 : gradient f xs = 0)
    {τ c : ℝ} {x p : ℝ → E} (hxc : ContinuousOn x (Icc 0 τ))
    (hx : ∀ t ∈ Ico 0 τ, HasDerivWithinAt x (-(gradient f (x t) + p t)) (Ici t) t)
    (hball : ∀ t ∈ Ico 0 τ, x t ∈ closedBall xs ρ) (hp : ∀ t ∈ Ico 0 τ, ‖p t‖ ≤ c) :
    ∀ t ∈ Icc 0 τ, ‖x t - xs‖ ≤ ‖x 0 - xs‖ * Real.exp (-h * t) + c / h * (1 - Real.exp (-h * t)) := by
  intro t ht
  have h1 := le_gronwallBound_of_liminf_deriv_right_le (f := fun t => ‖x t - xs‖)
    (f' := fun t => -h * ‖x t - xs‖ + c) (δ := ‖x 0 - xs‖) (K := -h) (ε := c)
    (hxc.sub continuousOn_const).norm (fun s hs r hr => ?_) le_rfl (fun _ _ => le_rfl) t ht
  · refine h1.trans (le_of_eq ?_)
    rw [gronwallBound_of_K_ne_0 (neg_ne_zero.2 hh.ne'), sub_zero, div_neg]
    ring
  · refine norm_slope (γ := fun t => x t - xs) ((hx s hs).sub_const xs) (fun hz => ?_) (fun _ => ?_) r hr
    · have hz' : x s = xs := sub_eq_zero.1 hz
      show ‖-(gradient f (x s) + p s)‖ ≤ -h * ‖x s - xs‖ + c
      rw [hz', h0, zero_add, norm_neg, sub_self, norm_zero, mul_zero, zero_add]
      exact hp s hs
    · show inner (𝕜 := ℝ) (x s - xs) (-(gradient f (x s) + p s)) ≤ (-h * ‖x s - xs‖ + c) * ‖x s - xs‖
      rw [inner_neg_right, inner_add_right]
      have h2 := grad_monotone hf hH h0 (hball s hs)
      have h3 : -(‖x s - xs‖ * ‖p s‖) ≤ inner (𝕜 := ℝ) (x s - xs) (p s) :=
        neg_le_of_abs_le (abs_real_inner_le_norm _ _)
      have h4 := mul_le_mul_of_nonneg_left (hp s hs) (norm_nonneg (x s - xs))
      nlinarith

end Gradient

/-- The constant `K_S` of the estimate of the slow coordinate. -/
def slowConstant (M S D C h : ℝ) : ℝ := Real.exp (M * S) * (M * ((D + C * S) / h) + S + 1)

/-- The estimate of the deviation of the slow coordinate. -/
theorem slow_estimate {ε M S D C h τ : ℝ} (hε : 0 < ε) (hM : 0 ≤ M) (hS : 0 ≤ S) (hD : 0 ≤ D) (hC : 0 ≤ C)
    (hh : 0 < h) (hτ : ε * τ ≤ S) {p : ℝ → F} {p' : ℝ → F} (hpc : ContinuousOn p (Icc 0 τ)) (hp0 : p 0 = 0)
    (hp : ∀ t ∈ Ico 0 τ, HasDerivWithinAt p (p' t) (Ici t) t)
    (hb : ∀ t ∈ Ico 0 τ, ‖p' t‖ ≤ ε * (M * (D * Real.exp (-h * t) + ε * C / h + ‖p t‖))) :
    ∀ t ∈ Icc 0 τ, ‖p t‖ ≤ ε * slowConstant M S D C h := by
  let I : ℝ → ℝ := fun t => D / h * (1 - Real.exp (-h * t)) + ε * C / h * t
  let B : ℝ → ℝ := fun t => ε * (Real.exp (ε * M * t) * (M * I t + ε * t + 1))
  let B' : ℝ → ℝ := fun t => ε * (Real.exp (ε * M * t) * (ε * M) * (M * I t + ε * t + 1) +
    Real.exp (ε * M * t) * (M * (D * Real.exp (-h * t) + ε * C / h) + ε))
  have hexp : ∀ a t : ℝ, HasDerivAt (fun y => Real.exp (a * y)) (Real.exp (a * t) * a) t := fun a t => by
    have h1 := ((hasDerivAt_id' t).const_mul a).exp
    rwa [mul_one] at h1
  have hlin : ∀ a t : ℝ, HasDerivAt (fun y => a * y) a t := fun a t => by
    have h1 := (hasDerivAt_id' t).const_mul a
    rwa [mul_one] at h1
  have hI : ∀ t, HasDerivAt I (D * Real.exp (-h * t) + ε * C / h) t := fun t => by
    have h1 := (((hexp (-h) t).const_sub 1).const_mul (D / h)).add (hlin (ε * C / h) t)
    refine h1.congr_deriv ?_
    field_simp
    ring
  have hBd : ∀ t, HasDerivAt B (B' t) t := fun t =>
    ((hexp (ε * M) t).mul ((((hI t).const_mul M).add (hlin ε t)).add_const 1)).const_mul ε
  have hI0 : ∀ t, 0 ≤ t → 0 ≤ I t := fun t ht => by
    have h1 : Real.exp (-h * t) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
    have h2 : 0 ≤ D / h * (1 - Real.exp (-h * t)) := mul_nonneg (div_nonneg hD hh.le) (by linarith)
    have h3 : 0 ≤ ε * C / h * t := by positivity
    exact add_nonneg h2 h3
  have h1 := image_norm_le_of_norm_deriv_right_lt_deriv_boundary hpc hp (B := B) (B' := B')
    (by
      rw [hp0, norm_zero]
      have h2 := hI0 0 le_rfl
      show 0 ≤ ε * (Real.exp (ε * M * 0) * (M * I 0 + ε * 0 + 1))
      positivity) hBd (fun t ht he => ?_)
  · intro t ht
    refine (h1 ht).trans ?_
    have ht' : ε * t ≤ S := (mul_le_mul_of_nonneg_left ht.2 hε.le).trans hτ
    have h2 : Real.exp (ε * M * t) ≤ Real.exp (M * S) := by
      refine Real.exp_le_exp.2 ?_
      have h3 := mul_le_mul_of_nonneg_left ht' hM
      linarith
    have h3 : I t ≤ (D + C * S) / h := by
      have h4 : D / h * (1 - Real.exp (-h * t)) ≤ D / h * 1 :=
        mul_le_mul_of_nonneg_left (by linarith [Real.exp_pos (-h * t)]) (div_nonneg hD hh.le)
      have h5 : ε * C / h * t ≤ C * S / h := by
        have h6 := mul_le_mul_of_nonneg_left ht' (div_nonneg hC hh.le)
        calc ε * C / h * t = C / h * (ε * t) := by ring
          _ ≤ C / h * S := h6
          _ = C * S / h := by ring
      calc I t ≤ D / h * 1 + C * S / h := add_le_add h4 h5
        _ = (D + C * S) / h := by ring
    have h4 : M * I t + ε * t + 1 ≤ M * ((D + C * S) / h) + S + 1 := by
      have h5 := mul_le_mul_of_nonneg_left h3 hM
      linarith
    have h5 : 0 ≤ M * I t + ε * t + 1 := by
      have h6 := mul_nonneg hM (hI0 t ht.1)
      have h7 := mul_nonneg hε.le ht.1
      linarith
    exact mul_le_mul_of_nonneg_left (mul_le_mul h2 h4 h5 (Real.exp_pos _).le) hε.le
  · refine (hb t ht).trans_lt ?_
    rw [he]
    have h2 : 1 ≤ Real.exp (ε * M * t) := Real.one_le_exp (by
      have := ht.1
      positivity)
    have h3 : 0 ≤ M * (D * Real.exp (-h * t) + ε * C / h) := by positivity
    have h4 := mul_le_mul_of_nonneg_right h2 h3
    have h5 : 0 < Real.exp (ε * M * t) * ε := by positivity
    show ε * (M * (D * Real.exp (-h * t) + ε * C / h + ε * (Real.exp (ε * M * t) * (M * I t + ε * t + 1)))) <
      ε * (Real.exp (ε * M * t) * (ε * M) * (M * I t + ε * t + 1) +
        Real.exp (ε * M * t) * (M * (D * Real.exp (-h * t) + ε * C / h) + ε))
    refine mul_lt_mul_of_pos_left ?_ hε
    linarith

/-! ### Exclusion of the first exit -/

/-- The two estimates for a pair of curves that follow the two equations as long as they stay in the tube. -/
theorem two_speed_core [CompleteSpace E] {f : E → ℝ} (hf : ContDiff ℝ 2 f) {xs : E} {ρ h : ℝ} (hh : 0 < h)
    (hH : ∀ x ∈ closedBall xs ρ, ∀ v, h * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ f) x v v) (h0 : gradient f xs = 0)
    (gx : E → F → E) (gu : E → F → F) {S C M : ℝ} (hS : 0 ≤ S) (hC0 : 0 ≤ C) (hM0 : 0 ≤ M) {v : ℝ → F}
    (hC : ∀ x ∈ closedBall xs ρ, ∀ s ∈ Icc 0 S, ∀ u, ‖u - v s‖ ≤ 1 → ‖gx x u‖ ≤ C)
    (hM : ∀ x ∈ closedBall xs ρ, ∀ s ∈ Icc 0 S, ∀ u, ‖u - v s‖ ≤ 1 →
      ‖gu x u - gu xs (v s)‖ ≤ M * (‖x - xs‖ + ‖u - v s‖))
    (hv : ∀ s ∈ Icc 0 S, HasDerivWithinAt v (-gu xs (v s)) (Icc 0 S) s) {ε : ℝ} (hε : 0 < ε) {x : ℝ → E}
    {u : ℝ → F} (hu0 : u 0 = v 0) (hs1 : ‖x 0 - xs‖ + ε * C / h < ρ)
    (hs2 : ε * slowConstant M S ‖x 0 - xs‖ C h < 1) (hxc : ContinuousOn x (Icc 0 (S / ε)))
    (huc : ContinuousOn u (Icc 0 (S / ε)))
    (hx : ∀ t ∈ Ico 0 (S / ε), x t ∈ closedBall xs ρ → ‖u t - v (ε * t)‖ ≤ 1 →
      HasDerivWithinAt x (-(gradient f (x t) + ε • gx (x t) (u t))) (Ici t) t)
    (hu : ∀ t ∈ Ico 0 (S / ε), x t ∈ closedBall xs ρ → ‖u t - v (ε * t)‖ ≤ 1 →
      HasDerivWithinAt u (-(ε • gu (x t) (u t))) (Ici t) t) :
    ∀ t ∈ Icc 0 (S / ε), ‖x t - xs‖ ≤ ‖x 0 - xs‖ * Real.exp (-h * t) + ε * C / h * (1 - Real.exp (-h * t)) ∧
      ‖u t - v (ε * t)‖ ≤ ε * slowConstant M S ‖x 0 - xs‖ C h := by
  have hT : ∀ t, t ≤ S / ε → ε * t ≤ S := fun t ht => by
    have h1 := mul_le_mul_of_nonneg_left ht hε.le
    rwa [mul_div_cancel₀ S hε.ne'] at h1
  have hT' : ∀ t, t < S / ε → ε * t < S := fun t ht => by
    have h1 := mul_lt_mul_of_pos_left ht hε
    rwa [mul_div_cancel₀ S hε.ne'] at h1
  have hwm : MapsTo (fun t => ε * t) (Icc 0 (S / ε)) (Icc 0 S) := fun t ht =>
    ⟨mul_nonneg hε.le ht.1, hT t ht.2⟩
  have hvc : ContinuousOn v (Icc 0 S) := fun s hs => (hv s hs).continuousWithinAt
  have hwc : ContinuousOn (fun t => v (ε * t)) (Icc 0 (S / ε)) :=
    hvc.comp (continuous_const.mul continuous_id).continuousOn hwm
  have hwd : ∀ t ∈ Ico 0 (S / ε), HasDerivWithinAt (fun t => v (ε * t)) (ε • -gu xs (v (ε * t))) (Ici t) t := by
    intro t ht
    have h1 : HasDerivWithinAt v (-gu xs (v (ε * t))) (Ici (ε * t)) (ε * t) :=
      (hv _ (hwm ⟨ht.1, ht.2.le⟩)).mono_of_mem_nhdsWithin (mem_of_superset (Icc_mem_nhdsGE (hT' t ht.2))
        (Icc_subset_Icc_left (mul_nonneg hε.le ht.1)))
    have h2 : HasDerivWithinAt (fun y => ε * y) ε (Ici t) t := by
      have h3 := ((hasDerivAt_id' t).const_mul ε).hasDerivWithinAt (s := Ici t)
      rwa [mul_one] at h3
    exact HasDerivWithinAt.scomp t h1 h2 fun y hy => mul_le_mul_of_nonneg_left hy hε.le
  have hexp : ∀ t, 0 ≤ t → Real.exp (-h * t) ≤ 1 := fun t ht => Real.exp_le_one_iff.2 (by nlinarith)
  -- the estimates on an interval on which the curves stay in the tube
  have est : ∀ τ ≤ S / ε, (∀ t ∈ Ico 0 τ, x t ∈ closedBall xs ρ ∧ ‖u t - v (ε * t)‖ ≤ 1) → ∀ t ∈ Icc 0 τ,
      ‖x t - xs‖ ≤ ‖x 0 - xs‖ * Real.exp (-h * t) + ε * C / h * (1 - Real.exp (-h * t)) ∧
        ‖u t - v (ε * t)‖ ≤ ε * slowConstant M S ‖x 0 - xs‖ C h := by
    intro τ hτ htube
    have hin : ∀ t ∈ Ico 0 τ, t ∈ Ico 0 (S / ε) := fun t ht => ⟨ht.1, ht.2.trans_le hτ⟩
    have hsub : Icc 0 τ ⊆ Icc 0 (S / ε) := Icc_subset_Icc_right hτ
    have hX := fast_estimate hf hh hH h0 (p := fun t => ε • gx (x t) (u t)) (c := ε * C) (hxc.mono hsub)
      (fun t ht => hx t (hin t ht) (htube t ht).1 (htube t ht).2) (fun t ht => (htube t ht).1) fun t ht => by
        show ‖ε • gx (x t) (u t)‖ ≤ ε * C
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hε]
        exact mul_le_mul_of_nonneg_left (hC _ (htube t ht).1 _ (hwm ⟨ht.1, (hin t ht).2.le⟩) _ (htube t ht).2) hε.le
    have hU := slow_estimate (F := F) (p := fun t => u t - v (ε * t))
      (p' := fun t => -(ε • gu (x t) (u t)) - ε • -gu xs (v (ε * t))) hε hM0 hS (norm_nonneg (x 0 - xs)) hC0 hh
      (hT τ hτ) ((huc.mono hsub).sub (hwc.mono hsub))
      (by
        show u 0 - v (ε * 0) = 0
        rw [mul_zero, hu0, sub_self])
      (fun t ht => (hu t (hin t ht) (htube t ht).1 (htube t ht).2).sub (hwd t (hin t ht))) fun t ht => by
        show ‖-(ε • gu (x t) (u t)) - ε • -gu xs (v (ε * t))‖ ≤ _
        have e : -(ε • gu (x t) (u t)) - ε • -gu xs (v (ε * t)) = -(ε • (gu (x t) (u t) - gu xs (v (ε * t)))) := by
          rw [smul_neg, smul_sub]
          abel
        rw [e, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos hε]
        refine mul_le_mul_of_nonneg_left ?_ hε.le
        refine (hM _ (htube t ht).1 _ (hwm ⟨ht.1, (hin t ht).2.le⟩) _ (htube t ht).2).trans ?_
        refine mul_le_mul_of_nonneg_left (add_le_add_right ?_ _) hM0
        refine (hX t ⟨ht.1, ht.2.le⟩).trans (add_le_add_left ?_ _)
        exact mul_le_of_le_one_right (by positivity) (by linarith [Real.exp_pos (-h * t)])
    exact fun t ht => ⟨hX t ht, hU t ht⟩
  have hDρ : 0 < ρ := lt_of_le_of_lt (add_nonneg (norm_nonneg _) (by positivity)) hs1
  have hstrict : ∀ t, 0 ≤ t →
      ‖x t - xs‖ ≤ ‖x 0 - xs‖ * Real.exp (-h * t) + ε * C / h * (1 - Real.exp (-h * t)) → ‖x t - xs‖ < ρ := by
    intro t ht h1
    have h2 : ‖x 0 - xs‖ * Real.exp (-h * t) ≤ ‖x 0 - xs‖ := mul_le_of_le_one_right (norm_nonneg _) (hexp t ht)
    have h3 : ε * C / h * (1 - Real.exp (-h * t)) ≤ ε * C / h :=
      mul_le_of_le_one_right (by positivity) (by linarith [Real.exp_pos (-h * t)])
    linarith
  -- the set of the points outside the open tube is empty
  have hout : ∀ t ∈ Icc 0 (S / ε), ‖x t - xs‖ < ρ ∧ ‖u t - v (ε * t)‖ < 1 := by
    by_contra hcon
    push_neg at hcon
    obtain ⟨t₁, ht₁, hbad⟩ := hcon
    let m : ℝ → ℝ := fun t => max (‖x t - xs‖ - ρ) (‖u t - v (ε * t)‖ - 1)
    have hmc : ContinuousOn m (Icc 0 (S / ε)) :=
      ((hxc.sub continuousOn_const).norm.sub continuousOn_const).sup
        ((huc.sub hwc).norm.sub continuousOn_const)
    have hcl : IsClosed (Icc 0 (S / ε) ∩ m ⁻¹' Ici 0) := hmc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    have hcp : IsCompact (Icc 0 (S / ε) ∩ m ⁻¹' Ici 0) := isCompact_Icc.of_isClosed_subset hcl inter_subset_left
    have hne : (Icc 0 (S / ε) ∩ m ⁻¹' Ici 0).Nonempty := by
      refine ⟨t₁, ht₁, ?_⟩
      show 0 ≤ max (‖x t₁ - xs‖ - ρ) (‖u t₁ - v (ε * t₁)‖ - 1)
      by_cases h1 : ‖x t₁ - xs‖ < ρ
      · exact le_max_of_le_right (by linarith [hbad h1])
      · exact le_max_of_le_left (by linarith [not_lt.1 h1])
    obtain ⟨τ, ⟨hτ, hmτ⟩, hleast⟩ := hcp.exists_isLeast hne
    have htube : ∀ t ∈ Ico 0 τ, x t ∈ closedBall xs ρ ∧ ‖u t - v (ε * t)‖ ≤ 1 := by
      intro t ht
      have h1 : m t < 0 := by
        by_contra hn
        exact absurd (hleast ⟨⟨ht.1, ht.2.le.trans hτ.2⟩, not_lt.1 hn⟩) (not_le.2 ht.2)
      have h2 := (le_max_left _ _).trans_lt h1
      have h3 := (le_max_right _ _).trans_lt h1
      exact ⟨mem_closedBall_iff_norm.2 (by linarith), by linarith⟩
    obtain ⟨h1, h2⟩ := est τ hτ.2 htube τ ⟨hτ.1, le_rfl⟩
    have h3 := hstrict τ hτ.1 h1
    have h4 : m τ < 0 := max_lt (by linarith) (by linarith)
    exact absurd hmτ (not_le.2 h4)
  exact est (S / ε) le_rfl fun t ht =>
    ⟨mem_closedBall_iff_norm.2 (hout t ⟨ht.1, ht.2.le⟩).1.le, (hout t ⟨ht.1, ht.2.le⟩).2.le⟩

/-! ### Partial gradients and compact sets -/

section Partial
variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

theorem partial_gradient_fst [CompleteSpace E] {g : E × F → ℝ} (hg : ContDiff ℝ 2 g) :
    ContDiff ℝ 1 fun p : E × F => gradient (fun y => g (y, p.2)) p.1 := by
  have h1 : (fun p : E × F => gradient (fun y => g (y, p.2)) p.1) = fun p =>
      ∑ i, (fderiv ℝ g p (stdOrthonormalBasis ℝ E i, 0)) • stdOrthonormalBasis ℝ E i := by
    funext p
    refine ((stdOrthonormalBasis ℝ E).sum_repr' _).symm.trans (Finset.sum_congr rfl fun i _ => ?_)
    rw [real_inner_comm, inner_gradient]
    have h2 : HasFDerivAt (fun y => g (y, p.2)) ((fderiv ℝ g p).comp (ContinuousLinearMap.inl ℝ E F)) p.1 :=
      HasFDerivAt.comp p.1 ((hg.differentiable (by norm_num) p).hasFDerivAt : HasFDerivAt g (fderiv ℝ g p) (p.1, p.2))
        (hasFDerivAt_prodMk_left p.1 p.2)
    rw [h2.fderiv]
    rfl
  have h3 : ContDiff ℝ 1 (fderiv ℝ g) := hg.fderiv_right (by norm_num)
  rw [h1]
  exact ContDiff.sum fun i _ => (h3.clm_apply contDiff_const).smul contDiff_const

theorem partial_gradient_snd [CompleteSpace F] {g : E × F → ℝ} (hg : ContDiff ℝ 2 g) :
    ContDiff ℝ 1 fun p : E × F => gradient (fun y => g (p.1, y)) p.2 := by
  have h1 : (fun p : E × F => gradient (fun y => g (p.1, y)) p.2) = fun p =>
      ∑ i, (fderiv ℝ g p (0, stdOrthonormalBasis ℝ F i)) • stdOrthonormalBasis ℝ F i := by
    funext p
    refine ((stdOrthonormalBasis ℝ F).sum_repr' _).symm.trans (Finset.sum_congr rfl fun i _ => ?_)
    rw [real_inner_comm, inner_gradient]
    have h2 : HasFDerivAt (fun y => g (p.1, y)) ((fderiv ℝ g p).comp (ContinuousLinearMap.inr ℝ E F)) p.2 :=
      HasFDerivAt.comp p.2 ((hg.differentiable (by norm_num) p).hasFDerivAt : HasFDerivAt g (fderiv ℝ g p) (p.1, p.2))
        (hasFDerivAt_prodMk_right p.1 p.2)
    rw [h2.fderiv]
    rfl
  have h3 : ContDiff ℝ 1 (fderiv ℝ g) := hg.fderiv_right (by norm_num)
  rw [h1]
  exact ContDiff.sum fun i _ => (h3.clm_apply contDiff_const).smul contDiff_const

end Partial

/-- A continuously differentiable map is Lipschitz on a convex compact set. -/
theorem lipschitz_on_compact {P Q : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup Q]
    [NormedSpace ℝ Q] {G : P → Q} (hG : ContDiff ℝ 1 G) {K : Set P} (hK : IsCompact K) (hc : Convex ℝ K) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ p ∈ K, ∀ q ∈ K, ‖G p - G q‖ ≤ M * ‖p - q‖ := by
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn (hG.continuous_fderiv le_rfl).continuousOn
  refine ⟨max M 0, le_max_right _ _, fun p hp q hq => ?_⟩
  exact hc.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (fun x _ => hG.differentiable le_rfl x)
    (fun x hx => (hM x hx).trans (le_max_left _ _)) hq hp

end
end LTIntRelease.LTInt.AppF
