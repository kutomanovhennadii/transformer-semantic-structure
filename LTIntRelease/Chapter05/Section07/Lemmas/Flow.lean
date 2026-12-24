/- Helper lemmas of Theorem 523: the gradient flow near a zero minimum under the Łojasiewicz gradient
inequality. The flow exists for all times, stays in a ball, has finite length, converges to a zero of the
function, and the function decreases at a definite rate. -/
import LTIntRelease.Chapter05.Section07.Definitions
import LTIntRelease.Chapter05.Section06.Lemmas.Hessian

namespace LTIntRelease.LTInt.Ch5
open Filter Set Metric
open scoped InnerProductSpace Topology NNReal
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

theorem gradient_zero_of_min {f : E → ℝ} (h0 : ∀ y, 0 ≤ f y) {x : E} (hx : f x = 0) :
    gradient f x = 0 := by
  have h : IsLocalMin f x := Filter.Eventually.of_forall fun y => by
    show f x ≤ f y
    rw [hx]
    exact h0 y
  rw [gradient, h.fderiv_eq_zero, map_zero]

/-- A curve that follows the gradient flow of `f` as long as it is in `U`. -/
def LocalFlow (f : E → ℝ) (U : Set E) (γ : ℝ → E) : Prop :=
  ContinuousOn γ (Ici 0) ∧
    ∀ t, 0 ≤ t → γ t ∈ U → HasDerivWithinAt γ (-gradient f (γ t)) (Ici 0) t

/-- A set on which the nonnegative function `f` satisfies the gradient inequality `c f^η ≤ ‖∇f‖`. -/
structure LojSet (f : E → ℝ) (U : Set E) (c η : ℝ) : Prop where
  diff : ∀ y ∈ U, DifferentiableAt ℝ f y
  nonneg : ∀ y, 0 ≤ f y
  loj : ∀ y ∈ U, c * f y ^ η ≤ ‖gradient f y‖
  cpos : 0 < c
  lo : 1 / 2 ≤ η
  hi : η < 1

theorem antitone_of_right {g g' : ℝ → ℝ} {T : ℝ}
    (hg : ∀ s ∈ Icc 0 T, HasDerivWithinAt g (g' s) (Ici 0) s) (h : ∀ s ∈ Icc 0 T, g' s ≤ 0) :
    AntitoneOn g (Icc 0 T) := by
  have hd : ∀ s ∈ interior (Icc 0 T), s ∈ Icc 0 T ∧ HasDerivAt g (g' s) s := by
    intro s hs
    rw [interior_Icc] at hs
    have hs' : s ∈ Icc 0 T := ⟨hs.1.le, hs.2.le⟩
    exact ⟨hs', (hg s hs').hasDerivAt (Ici_mem_nhds hs.1)⟩
  refine antitoneOn_of_deriv_nonpos (convex_Icc 0 T)
    (fun s hs => (hg s hs).continuousWithinAt.mono Icc_subset_Ici_self)
    (fun s hs => (hd s hs).2.differentiableAt.differentiableWithinAt) fun s hs => ?_
  rw [(hd s hs).2.deriv]
  exact h s (hd s hs).1

theorem lin_deriv (k s : ℝ) : HasDerivWithinAt (fun y : ℝ => k * y) k (Ici 0) s := by
  simpa using ((hasDerivAt_id' s).const_mul k).hasDerivWithinAt

/-- The guaranteed rate of decrease of the logarithm of the risk. -/
def decayRate (c η t : ℝ) : ℝ :=
  if η = 1 / 2 then c ^ 2 * t else Real.log (1 + (2 * η - 1) * c ^ 2 * t) / (2 * η - 1)

theorem decayRate_tendsto {c η : ℝ} (hc : 0 < c) (hη : 1 / 2 ≤ η) :
    Tendsto (fun t => decayRate c η t) atTop atTop := by
  by_cases h : η = 1 / 2
  · simp only [decayRate, if_pos h]
    exact tendsto_id.const_mul_atTop (pow_pos hc 2)
  · have hp : 0 < 2 * η - 1 := by
      have := lt_of_le_of_ne hη (Ne.symm h)
      linarith
    simp only [decayRate, if_neg h]
    exact (Real.tendsto_log_atTop.comp (tendsto_atTop_add_const_left _ _
      (tendsto_id.const_mul_atTop (mul_pos hp (pow_pos hc 2))))).atTop_div_const hp

namespace LojSet
variable {f : E → ℝ} {U : Set E} {c η : ℝ} {γ : ℝ → E}

theorem energy (h : LojSet f U c η) (hγ : LocalFlow f U γ) {t : ℝ} (ht : 0 ≤ t) (hU : γ t ∈ U) :
    HasDerivWithinAt (fun s => f (γ s)) (-‖gradient f (γ t)‖ ^ 2) (Ici 0) t := by
  refine ((h.diff _ hU).hasFDerivAt.comp_hasDerivWithinAt t (hγ.2 t ht hU)).congr_deriv ?_
  rw [← inner_gradient, inner_neg_right, real_inner_self_eq_norm_sq]

theorem anti (h : LojSet f U c η) (hγ : LocalFlow f U γ) {t : ℝ} (hU : ∀ s ∈ Icc 0 t, γ s ∈ U) :
    AntitoneOn (fun s => f (γ s)) (Icc 0 t) :=
  antitone_of_right (g' := fun s => -‖gradient f (γ s)‖ ^ 2)
    (fun s hs => h.energy hγ hs.1 (hU s hs)) fun s _ => neg_nonpos.2 (sq_nonneg _)

/-- The length of the path is bounded by the decrease of `f^(1-η) / (c (1-η))`. -/
theorem length (h : LojSet f U c η) (hγ : LocalFlow f U γ) {a t : ℝ} (ha : 0 ≤ a) (hat : a ≤ t)
    (hU : ∀ s ∈ Icc 0 t, γ s ∈ U) :
    ‖γ t - γ a‖ ≤ (f (γ a) ^ (1 - η) - f (γ t) ^ (1 - η)) / (c * (1 - η)) := by
  have hanti := h.anti hγ hU
  have hη : 0 < 1 - η := by linarith [h.hi]
  have hI : ∀ s ∈ Icc a t, s ∈ Icc 0 t := fun s hs => ⟨ha.trans hs.1, hs.2⟩
  have hcf : ContinuousOn (fun s => f (γ s)) (Icc a t) := fun s hs =>
    (h.energy hγ (hI s hs).1 (hU s (hI s hs))).continuousWithinAt.mono fun r hr => (hI r hr).1
  let B' : ℝ → ℝ := fun s =>
    if f (γ s) = 0 then 0 else f (γ s) ^ (-η) * ‖gradient f (γ s)‖ ^ 2 / c
  refine image_norm_le_of_norm_deriv_right_le_deriv_boundary' (f := fun s => γ s - γ a)
    (f' := fun s => -gradient f (γ s))
    (B := fun s => (f (γ a) ^ (1 - η) - f (γ s) ^ (1 - η)) / (c * (1 - η))) (B' := B')
    ?_ ?_ ?_ ?_ ?_ ?_ (right_mem_Icc.2 hat)
  · exact (hγ.1.mono fun s hs => ha.trans hs.1).sub continuousOn_const
  · intro s hs
    have hs' := hI s (Ico_subset_Icc_self hs)
    exact ((hγ.2 s hs'.1 (hU s hs')).mono (Ici_subset_Ici.2 hs'.1)).sub_const _
  · simp
  · exact (continuousOn_const.sub (hcf.rpow_const fun s _ => Or.inr hη.le)).div_const _
  · intro s hs
    have hs' := hI s (Ico_subset_Icc_self hs)
    by_cases hz : f (γ s) = 0
    · rw [show B' s = 0 from if_pos hz]
      refine (hasDerivWithinAt_const s _ (f (γ a) ^ (1 - η) / (c * (1 - η)))).congr_of_eventuallyEq
        ?_ ?_
      · filter_upwards [Icc_mem_nhdsGE hs.2] with r hr
        have h1 : f (γ r) = 0 := le_antisymm
          ((show f (γ r) ≤ f (γ s) from hanti hs' ⟨hs'.1.trans hr.1, hr.2⟩ hr.1).trans_eq hz)
          (h.nonneg _)
        rw [h1, Real.zero_rpow hη.ne', sub_zero]
      · show (f (γ a) ^ (1 - η) - f (γ s) ^ (1 - η)) / (c * (1 - η)) = _
        rw [hz, Real.zero_rpow hη.ne', sub_zero]
    · rw [show B' s = f (γ s) ^ (-η) * ‖gradient f (γ s)‖ ^ 2 / c from if_neg hz]
      have h1 := ((h.energy hγ hs'.1 (hU s hs')).mono (Ici_subset_Ici.2 hs'.1)).rpow_const
        (p := 1 - η) (Or.inl hz)
      refine ((h1.const_sub (f (γ a) ^ (1 - η))).div_const (c * (1 - η))).congr_deriv ?_
      show -(-‖gradient f (γ s)‖ ^ 2 * (1 - η) * f (γ s) ^ (1 - η - 1)) / (c * (1 - η)) = _
      rw [show (1 : ℝ) - η - 1 = -η by ring,
        div_eq_div_iff (mul_ne_zero h.cpos.ne' hη.ne') h.cpos.ne']
      ring
  · intro s hs
    have hs' := hI s (Ico_subset_Icc_self hs)
    show ‖-gradient f (γ s)‖ ≤ B' s
    rw [norm_neg]
    by_cases hz : f (γ s) = 0
    · rw [show B' s = 0 from if_pos hz, gradient_zero_of_min h.nonneg hz, norm_zero]
    · rw [show B' s = f (γ s) ^ (-η) * ‖gradient f (γ s)‖ ^ 2 / c from if_neg hz]
      have hp : 0 < f (γ s) := lt_of_le_of_ne (h.nonneg _) (Ne.symm hz)
      have hg : 0 < f (γ s) ^ η := Real.rpow_pos_of_pos hp _
      have hL := mul_le_mul_of_nonneg_left (h.loj _ (hU s hs')) (norm_nonneg (gradient f (γ s)))
      rw [Real.rpow_neg hp.le, le_div_iff₀ h.cpos, ← div_eq_inv_mul, le_div_iff₀ hg]
      calc ‖gradient f (γ s)‖ * c * f (γ s) ^ η = ‖gradient f (γ s)‖ * (c * f (γ s) ^ η) := by ring
        _ ≤ ‖gradient f (γ s)‖ * ‖gradient f (γ s)‖ := hL
        _ = ‖gradient f (γ s)‖ ^ 2 := by ring

/-- A trajectory that starts close to the center does not leave the ball. -/
theorem stay {x0 : E} {ρ : ℝ} (h : LojSet f (closedBall x0 ρ) c η)
    (hγ : LocalFlow f (closedBall x0 ρ) γ) (h1 : ‖γ 0 - x0‖ < ρ / 2)
    (h2 : f (γ 0) ^ (1 - η) / (c * (1 - η)) < ρ / 2) : ∀ t, 0 ≤ t → γ t ∈ closedBall x0 ρ := by
  intro t ht
  by_contra hn
  let g : ℝ → ℝ := fun s => ‖γ s - x0‖
  have hg : ContinuousOn g (Icc 0 t) :=
    ((hγ.1.mono Icc_subset_Ici_self).sub continuousOn_const).norm
  have hgt : ρ < g t := by
    rw [mem_closedBall, dist_eq_norm, not_le] at hn
    exact hn
  have hS : IsCompact (Icc 0 t ∩ g ⁻¹' Ici ρ) := isCompact_Icc.of_isClosed_subset
    (hg.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici) inter_subset_left
  obtain ⟨t1, ⟨ht1, hgt1⟩, hmin⟩ := hS.exists_isLeast ⟨t, right_mem_Icc.2 ht, hgt.le⟩
  have hgt1' : ρ ≤ g t1 := hgt1
  have hg0 : g 0 < ρ := by
    have := norm_nonneg (γ 0 - x0)
    show ‖γ 0 - x0‖ < ρ
    linarith
  have hball : ∀ s ∈ Icc 0 t1, g s ≤ ρ := by
    intro s hs
    rcases hs.2.lt_or_eq with hl | he
    · by_contra hc
      exact absurd (hmin ⟨⟨hs.1, hs.2.trans ht1.2⟩, (not_le.1 hc).le⟩) (not_le.2 hl)
    · obtain ⟨r, hr, hrρ⟩ := intermediate_value_Icc ht1.1 (hg.mono (Icc_subset_Icc_right ht1.2))
        (show ρ ∈ Icc (g 0) (g t1) from ⟨hg0.le, hgt1'⟩)
      have h3 : t1 = r := le_antisymm (hmin ⟨⟨hr.1, hr.2.trans ht1.2⟩, hrρ.ge⟩) hr.2
      rw [he, h3]
      exact hrρ.le
  have hlen := h.length hγ le_rfl ht1.1 fun s hs => by
    rw [mem_closedBall, dist_eq_norm]
    exact hball s hs
  have hpos : 0 ≤ f (γ t1) ^ (1 - η) / (c * (1 - η)) :=
    div_nonneg (Real.rpow_nonneg (h.nonneg _) _) (mul_pos h.cpos (by linarith [h.hi])).le
  rw [sub_div] at hlen
  have htri : g t1 ≤ ‖γ t1 - γ 0‖ + ‖γ 0 - x0‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
  linarith

/-- The decrease of the function along the flow. -/
theorem decay (h : LojSet f U c η) (hγ : LocalFlow f U γ) {t : ℝ} (ht : 0 ≤ t)
    (hU : ∀ s ∈ Icc 0 t, γ s ∈ U) (h1 : f (γ 0) ≤ 1) : f (γ t) ≤ Real.exp (-decayRate c η t) := by
  rcases (h.nonneg (γ t)).eq_or_lt with hz | hpos
  · rw [← hz]
    exact (Real.exp_pos _).le
  have hanti := h.anti hγ hU
  have hp : ∀ s ∈ Icc 0 t, 0 < f (γ s) := fun s hs =>
    hpos.trans_le (hanti hs (right_mem_Icc.2 ht) hs.2)
  have hE : ∀ s ∈ Icc 0 t, HasDerivWithinAt (fun s => f (γ s)) (-‖gradient f (γ s)‖ ^ 2) (Ici 0) s :=
    fun s hs => h.energy hγ hs.1 (hU s hs)
  have hsq : ∀ s ∈ Icc 0 t, c ^ 2 * f (γ s) ^ (2 * η) ≤ ‖gradient f (γ s)‖ ^ 2 := by
    intro s hs
    have h2 := pow_le_pow_left₀ (mul_nonneg h.cpos.le (Real.rpow_nonneg (h.nonneg _) _))
      (h.loj _ (hU s hs)) 2
    have e : f (γ s) ^ (2 * η) = (f (γ s) ^ η) ^ 2 := by
      rw [← Real.rpow_natCast (f (γ s) ^ η) 2, ← Real.rpow_mul (h.nonneg _)]
      congr 1
      push_cast
      ring
    rw [e, ← mul_pow]
    exact h2
  have h0m : (0 : ℝ) ∈ Icc 0 t := left_mem_Icc.2 ht
  have htm : t ∈ Icc 0 t := right_mem_Icc.2 ht
  have hlog : Real.log (f (γ t)) ≤ -decayRate c η t := by
    by_cases hη : η = 1 / 2
    · rw [decayRate, if_pos hη]
      have a : AntitoneOn (fun s => Real.log (f (γ s)) + c ^ 2 * s) (Icc 0 t) := by
        refine antitone_of_right (g' := fun s => -‖gradient f (γ s)‖ ^ 2 / f (γ s) + c ^ 2)
          (fun s hs => ((hE s hs).log (hp s hs).ne').add (lin_deriv _ s)) fun s hs => ?_
        have h2 := hsq s hs
        rw [hη, show (2 : ℝ) * (1 / 2) = 1 by norm_num, Real.rpow_one] at h2
        have h3 := (le_div_iff₀ (hp s hs)).2 h2
        show -‖gradient f (γ s)‖ ^ 2 / f (γ s) + c ^ 2 ≤ 0
        rw [neg_div]
        linarith
      have b : Real.log (f (γ t)) + c ^ 2 * t ≤ Real.log (f (γ 0)) + c ^ 2 * 0 := a h0m htm ht
      have h4 := Real.log_nonpos (h.nonneg _) h1
      linarith
    · rw [decayRate, if_neg hη]
      have hq : 0 < 2 * η - 1 := by
        have := lt_of_le_of_ne h.lo (Ne.symm hη)
        linarith
      have a : AntitoneOn (fun s => -(f (γ s) ^ (-(2 * η - 1))) + (2 * η - 1) * c ^ 2 * s)
          (Icc 0 t) := by
        refine antitone_of_right (g' := fun s => -(-‖gradient f (γ s)‖ ^ 2 * (-(2 * η - 1)) *
          f (γ s) ^ (-(2 * η - 1) - 1)) + (2 * η - 1) * c ^ 2)
          (fun s hs => ((hE s hs).rpow_const (Or.inl (hp s hs).ne')).neg.add (lin_deriv _ s))
          fun s hs => ?_
        have e : f (γ s) ^ (-(2 * η - 1) - 1) = (f (γ s) ^ (2 * η))⁻¹ := by
          rw [← Real.rpow_neg (h.nonneg _)]
          congr 1
          ring
        have h3 : c ^ 2 ≤ ‖gradient f (γ s)‖ ^ 2 * (f (γ s) ^ (2 * η))⁻¹ := by
          rw [← div_eq_mul_inv]
          exact (le_div_iff₀ (Real.rpow_pos_of_pos (hp s hs) _)).2 (hsq s hs)
        have h4 := mul_le_mul_of_nonneg_left h3 hq.le
        show -(-‖gradient f (γ s)‖ ^ 2 * (-(2 * η - 1)) * f (γ s) ^ (-(2 * η - 1) - 1)) +
          (2 * η - 1) * c ^ 2 ≤ 0
        rw [e]
        nlinarith [h4]
      have b : -(f (γ t) ^ (-(2 * η - 1))) + (2 * η - 1) * c ^ 2 * t ≤
          -(f (γ 0) ^ (-(2 * η - 1))) + (2 * η - 1) * c ^ 2 * 0 := a h0m htm ht
      have h4 := Real.one_le_rpow_of_pos_of_le_one_of_nonpos (hp 0 h0m) h1
        (by linarith : -(2 * η - 1) ≤ 0)
      have h5 : 1 + (2 * η - 1) * c ^ 2 * t ≤ f (γ t) ^ (-(2 * η - 1)) := by linarith
      have h6 : 0 < 1 + (2 * η - 1) * c ^ 2 * t := by
        have := mul_nonneg (mul_nonneg hq.le (sq_nonneg c)) ht
        linarith
      have h7 := Real.log_le_log h6 h5
      rw [Real.log_rpow hpos] at h7
      rw [← neg_div, le_div_iff₀ hq]
      linarith
  calc f (γ t) = Real.exp (Real.log (f (γ t))) := (Real.exp_log hpos).symm
    _ ≤ _ := Real.exp_le_exp.2 hlog

/-- The trajectory converges to a zero of the function. -/
theorem converge (hUc : IsClosed U) (h : LojSet f U c η) (hγ : LocalFlow f U γ)
    (hU : ∀ t, 0 ≤ t → γ t ∈ U) (h1 : f (γ 0) ≤ 1) :
    ∃ θ ∈ U, f θ = 0 ∧ Tendsto γ atTop (𝓝 θ) := by
  have hη : 0 < 1 - η := by linarith [h.hi]
  have hf0 : Tendsto (fun t => f (γ t)) atTop (𝓝 0) := by
    refine squeeze_zero' (g := fun t => Real.exp (-decayRate c η t))
      (Eventually.of_forall fun t => h.nonneg _) ?_
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp (decayRate_tendsto h.cpos h.lo))
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact h.decay hγ ht (fun s hs => hU s hs.1) h1
  have hφ : Tendsto (fun t => f (γ t) ^ (1 - η) / (c * (1 - η))) atTop (𝓝 0) := by
    have h2 := (hf0.rpow_const (p := 1 - η) (Or.inr hη.le)).div_const (c * (1 - η))
    rwa [Real.zero_rpow hη.ne', zero_div] at h2
  have hC : CauchySeq fun t : ℝ => γ (max t 0) := by
    refine cauchySeq_of_le_tendsto_0' (fun t => f (γ (max t 0)) ^ (1 - η) / (c * (1 - η)))
      (fun n m hnm => ?_) (hφ.congr' ?_)
    · rw [dist_comm, dist_eq_norm]
      refine (h.length hγ (le_max_right _ _) (max_le_max hnm le_rfl) fun s hs => hU s hs.1).trans ?_
      rw [sub_div]
      exact sub_le_self _ (div_nonneg (Real.rpow_nonneg (h.nonneg _) _) (mul_pos h.cpos hη).le)
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      rw [max_eq_left ht]
  obtain ⟨θ, hθ⟩ := cauchySeq_tendsto_of_complete hC
  have hT : Tendsto γ atTop (𝓝 θ) := hθ.congr' (by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    rw [max_eq_left ht])
  have hm : θ ∈ U := hUc.mem_of_tendsto hT (by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact hU t ht)
  exact ⟨θ, hm, tendsto_nhds_unique ((h.diff θ hm).continuousAt.tendsto.comp hT) hf0, hT⟩

end LojSet

/-! ### Existence of the flow for all times -/

omit [CompleteSpace E] in
/-- A field that is Lipschitz on a ball coincides there with a bounded globally Lipschitz field. -/
theorem cutoff_field [FiniteDimensional ℝ E] {v : E → E} {x0 : E} {ρ : ℝ} (hρ : 0 < ρ) {K : ℝ≥0}
    (hv : LipschitzOnWith K v (closedBall x0 ρ)) :
    ∃ (w : E → E) (K' : ℝ≥0) (M : ℝ), LipschitzWith K' w ∧ (∀ x, ‖w x‖ ≤ M) ∧
      EqOn v w (closedBall x0 ρ) := by
  obtain ⟨g, hg, hge⟩ := hv.extend_finite_dimension
  obtain ⟨L, hL⟩ : ∃ L : ℝ≥0, L = lipschitzExtensionConstant E * K := ⟨_, rfl⟩
  rw [← hL] at hg
  have hgd : ∀ x y, ‖g x - g y‖ ≤ L * ‖x - y‖ := fun x y => by
    simpa [dist_eq_norm] using hg.dist_le_mul x y
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = ‖g x0‖ + L * (2 * ρ) := ⟨_, rfl⟩
  have hM0 : 0 ≤ M := by rw [hM]; positivity
  have hgM : ∀ x, ‖x - x0‖ ≤ 2 * ρ → ‖g x‖ ≤ M := by
    intro x hx
    have h1 : ‖g x‖ ≤ ‖g x - g x0‖ + ‖g x0‖ := by
      simpa using norm_add_le (g x - g x0) (g x0)
    have h2 := mul_le_mul_of_nonneg_left hx L.coe_nonneg
    have h3 := hgd x x0
    rw [hM]
    linarith
  let χ : E → ℝ := fun x => max 0 (min 1 (2 - ‖x - x0‖ / ρ))
  have hχ0 : ∀ x, 0 ≤ χ x := fun x => le_max_left _ _
  have hχ1 : ∀ x, χ x ≤ 1 := fun x => max_le zero_le_one (min_le_left _ _)
  have hχz : ∀ x, 2 * ρ < ‖x - x0‖ → χ x = 0 := fun x hx =>
    max_eq_left ((min_le_right _ _).trans (sub_nonpos.2 ((le_div_iff₀ hρ).2 hx.le)))
  have hχd : ∀ x y, |χ x - χ y| ≤ ‖x - y‖ / ρ := by
    intro x y
    have h0 : (0 : ℝ) ≤ ‖x - y‖ / ρ := by positivity
    refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le (by rwa [sub_self, abs_zero]) ?_)
    refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le (by rwa [sub_self, abs_zero]) ?_)
    rw [show 2 - ‖x - x0‖ / ρ - (2 - ‖y - x0‖ / ρ) = (‖y - x0‖ - ‖x - x0‖) / ρ by ring, abs_div,
      abs_of_pos hρ]
    refine div_le_div_of_nonneg_right ?_ hρ.le
    have h1 := abs_norm_sub_norm_le (y - x0) (x - x0)
    rwa [sub_sub_sub_cancel_right, norm_sub_rev y x] at h1
  have key : ∀ x y, ‖x - x0‖ ≤ 2 * ρ → ‖χ x • g x - χ y • g y‖ ≤ (L + M / ρ) * ‖x - y‖ := by
    intro x y hx
    have e : χ x • g x - χ y • g y = (χ x - χ y) • g x + χ y • (g x - g y) := by
      rw [sub_smul, smul_sub]
      abel
    have h1 : ‖(χ x - χ y) • g x‖ ≤ ‖x - y‖ / ρ * M := by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul (hχd x y) (hgM x hx) (norm_nonneg _) (by positivity)
    have h2 : ‖χ y • (g x - g y)‖ ≤ 1 * (L * ‖x - y‖) := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hχ0 y)]
      exact mul_le_mul (hχ1 y) (hgd x y) (norm_nonneg _) zero_le_one
    rw [e]
    refine (norm_add_le _ _).trans ((add_le_add h1 h2).trans (le_of_eq ?_))
    ring
  refine ⟨fun x => χ x • g x, Real.toNNReal (L + M / ρ), M, ?_, ?_, ?_⟩
  · refine LipschitzWith.of_dist_le' fun x y => ?_
    rw [dist_eq_norm, dist_eq_norm]
    by_cases hx : ‖x - x0‖ ≤ 2 * ρ
    · exact key x y hx
    · by_cases hy : ‖y - x0‖ ≤ 2 * ρ
      · rw [norm_sub_rev, norm_sub_rev x y]
        exact key y x hy
      · rw [hχz x (not_le.1 hx), hχz y (not_le.1 hy), zero_smul, zero_smul, sub_self, norm_zero]
        positivity
  · intro x
    show ‖χ x • g x‖ ≤ M
    by_cases hx : ‖x - x0‖ ≤ 2 * ρ
    · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hχ0 x)]
      calc χ x * ‖g x‖ ≤ 1 * M := mul_le_mul (hχ1 x) (hgM x hx) (norm_nonneg _) zero_le_one
        _ = M := one_mul M
    · rw [hχz x (not_le.1 hx), zero_smul, norm_zero]
      exact hM0
  · intro x hx
    have hx' : ‖x - x0‖ ≤ ρ := by rwa [mem_closedBall, dist_eq_norm] at hx
    have h1 : ‖x - x0‖ / ρ ≤ 1 := (div_le_one hρ).2 hx'
    have h2 : χ x = 1 := by
      show max 0 (min 1 (2 - ‖x - x0‖ / ρ)) = 1
      rw [min_eq_left (by linarith), max_eq_right zero_le_one]
    show v x = χ x • g x
    rw [h2, one_smul]
    exact hge hx

/-- A bounded globally Lipschitz field has a solution on `[0, ∞)` from every point. -/
theorem global_solution {w : E → E} {K : ℝ≥0} (hw : LipschitzWith K w) {M : ℝ}
    (hM : ∀ x, ‖w x‖ ≤ M) (x0 : E) :
    ∃ γ : ℝ → E, γ 0 = x0 ∧ ∀ t, 0 ≤ t → HasDerivWithinAt γ (w (γ t)) (Ici 0) t := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM x0)
  have hT : ∀ T : ℝ, ∃ α : ℝ → E, α 0 = x0 ∧
      ∀ t ∈ Icc 0 T, HasDerivWithinAt α (w (α t)) (Icc 0 T) t := by
    intro T
    rcases lt_or_le T 0 with hn | hT
    · exact ⟨fun _ => x0, rfl, fun t ht => absurd (ht.1.trans ht.2) (not_le.2 hn)⟩
    have hpl : IsPicardLindelof (fun _ : ℝ => w) 0 0 T x0 K (M * T) M :=
      { ht₀ := left_mem_Icc.2 hT
        hR := mul_nonneg hM0 hT
        lipschitz := fun _ _ => hw.lipschitzOnWith
        cont := fun _ _ => continuousOn_const
        norm_le := fun _ _ x _ => hM x
        C_mul_le_R := by rw [sub_self, sub_zero, max_eq_left hT] }
    exact IsPicardLindelof.exists_forall_hasDerivWithinAt_Icc_eq x0 hpl
  choose α h0 hα using hT
  have huniq : ∀ S T, S ≤ T → ∀ t ∈ Icc 0 S, α S t = α T t := by
    intro S T hST
    have hc : ∀ R, ContinuousOn (α R) (Icc 0 R) := fun R t ht => (hα R t ht).continuousWithinAt
    have hd : ∀ R, S ≤ R → ∀ t ∈ Ico 0 S, HasDerivWithinAt (α R) (w (α R t)) (Ici t) t :=
      fun R hR t ht => (hα R t ⟨ht.1, ht.2.le.trans hR⟩).mono_of_mem_nhdsWithin
        (mem_of_superset (Icc_mem_nhdsGE (ht.2.trans_le hR)) (Icc_subset_Icc_left ht.1))
    exact fun t ht => ODE_solution_unique (v := fun _ => w) (K := K) (fun _ => hw) (hc S)
      (hd S le_rfl) ((hc T).mono (Icc_subset_Icc_right hST)) (hd T hST) (by rw [h0, h0]) ht
  refine ⟨fun t => α (t + 1) t, h0 _, fun t ht => ?_⟩
  have e : ∀ s ∈ Icc 0 (t + 1), α (s + 1) s = α (t + 2) s := fun s hs =>
    huniq _ _ (by linarith [hs.2]) s ⟨hs.1, by linarith⟩
  have hm : ∀ r, t < r → Icc 0 r ∈ 𝓝[Ici 0] t := by
    intro r hr
    rw [← Ici_inter_Iic]
    exact inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds hr))
  have h1 := (hα (t + 2) t ⟨ht, by linarith⟩).mono_of_mem_nhdsWithin (hm (t + 2) (by linarith))
  have et := e t ⟨ht, by linarith⟩
  show HasDerivWithinAt (fun t => α (t + 1) t) (w (α (t + 1) t)) (Ici 0) t
  rw [et]
  refine h1.congr_of_eventuallyEq ?_ et
  filter_upwards [hm (t + 1) (by linarith)] with s hs
  exact e s hs

theorem gradient_contDiffAt [FiniteDimensional ℝ E] {f : E → ℝ} {x : E} (hf : ContDiffAt ℝ 2 f x) :
    ContDiffAt ℝ 1 (gradient f) x := by
  have h : gradient f = fun x => ∑ i, (fderiv ℝ f x (stdOrthonormalBasis ℝ E i)) •
      stdOrthonormalBasis ℝ E i := by
    funext x
    refine ((stdOrthonormalBasis ℝ E).sum_repr' (gradient f x)).symm.trans ?_
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [real_inner_comm, inner_gradient]
  have h1 : ContDiffAt ℝ 1 (fderiv ℝ f) x := hf.fderiv_right (by norm_num)
  rw [h]
  exact ContDiffAt.sum fun i _ => (h1.clm_apply contDiffAt_const).smul contDiffAt_const

/-- The gradient flow near a zero minimum at which the gradient inequality holds. -/
theorem loj_flow [FiniteDimensional ℝ E] {f : E → ℝ} {x : E} (hf : ContDiffAt ℝ 2 f x)
    (h0 : ∀ y, 0 ≤ f y) (hx : f x = 0) {c η : ℝ} (hc : 0 < c) (hη : η ∈ Ico (1 / 2 : ℝ) 1)
    (hL : ∀ᶠ y in 𝓝 x, c * |f y - f x| ^ η ≤ ‖gradient f y‖) {N : Set E} (hN : N ∈ 𝓝 x) :
    ∃ ρ > 0, closedBall x ρ ⊆ N ∧ ∃ V ∈ 𝓝 x, ∀ θ₀ ∈ V,
      (∃ γ : ℝ → E, γ 0 = θ₀ ∧ IsGradientFlow f γ) ∧
      ∀ γ : ℝ → E, γ 0 = θ₀ → IsGradientFlow f γ →
        (∀ t, 0 ≤ t → γ t ∈ closedBall x ρ ∧ f (γ t) ≤ Real.exp (-decayRate c η t)) ∧
        ∃ θ ∈ closedBall x ρ, f θ = 0 ∧ Tendsto γ atTop (𝓝 θ) := by
  obtain ⟨K, t, ht, hK⟩ := (gradient_contDiffAt hf).exists_lipschitzOnWith
  have hfc : Tendsto f (𝓝 x) (𝓝 0) := by
    have := hf.continuousAt.tendsto
    rwa [hx] at this
  have hη1 : 0 < 1 - η := by linarith [hη.2]
  have hev : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y ∧ c * |f y - f x| ^ η ≤ ‖gradient f y‖ ∧ f y < 1 ∧
      y ∈ N ∧ y ∈ t := by
    filter_upwards [hf.eventually (by simp), hL, Tendsto.eventually_lt_const zero_lt_one hfc, hN, ht]
      with y h1 h2 h3 h4 h5
    exact ⟨h1.differentiableAt (by norm_num), h2, h3, h4, h5⟩
  obtain ⟨ρ, hρ, hball⟩ := nhds_basis_closedBall.eventually_iff.1 hev
  have hS : LojSet f (closedBall x ρ) c η :=
    { diff := fun y hy => (hball hy).1
      nonneg := h0
      loj := fun y hy => by
        have := (hball hy).2.1
        rwa [hx, sub_zero, abs_of_nonneg (h0 y)] at this
      cpos := hc
      lo := hη.1
      hi := hη.2 }
  have hφ : Tendsto (fun y => f y ^ (1 - η) / (c * (1 - η))) (𝓝 x) (𝓝 0) := by
    have h2 := (hfc.rpow_const (p := 1 - η) (Or.inr hη1.le)).div_const (c * (1 - η))
    rwa [Real.zero_rpow hη1.ne', zero_div] at h2
  have hV : {y | ‖y - x‖ < ρ / 2 ∧ f y ^ (1 - η) / (c * (1 - η)) < ρ / 2} ∈ 𝓝 x := by
    have h1 : ∀ᶠ y in 𝓝 x, ‖y - x‖ < ρ / 2 := by
      filter_upwards [ball_mem_nhds x (half_pos hρ)] with y hy
      rwa [mem_ball, dist_eq_norm] at hy
    exact h1.and (Tendsto.eventually_lt_const (half_pos hρ) hφ)
  refine ⟨ρ, hρ, fun y hy => (hball hy).2.2.2.1, _, hV, ?_⟩
  rintro θ₀ ⟨hθ1, hθ2⟩
  have hθ0 : f θ₀ ≤ 1 := (hball (by
    rw [mem_closedBall, dist_eq_norm]
    linarith)).2.2.1.le
  refine ⟨?_, ?_⟩
  · obtain ⟨w, K', M, hw, hM, hwe⟩ := cutoff_field hρ
      (hK.mono fun y hy => (hball hy).2.2.2.2)
    obtain ⟨γ, hγ0, hγ⟩ := global_solution hw.neg (M := M) (fun y => by
      show ‖-w y‖ ≤ M
      rw [norm_neg]
      exact hM y) θ₀
    have hloc : LocalFlow f (closedBall x ρ) γ := by
      refine ⟨fun s hs => (hγ s hs).continuousWithinAt, fun s hs hsU => ?_⟩
      rw [hwe hsU]
      exact hγ s hs
    have hst := hS.stay hloc (by rwa [hγ0]) (by rwa [hγ0])
    exact ⟨γ, hγ0, fun s hs => hloc.2 s hs (hst s hs)⟩
  · intro γ hγ0 hγ
    have hloc : LocalFlow f (closedBall x ρ) γ :=
      ⟨fun s hs => (hγ s hs).continuousWithinAt, fun s hs _ => hγ s hs⟩
    have hst := hS.stay hloc (by rwa [hγ0]) (by rwa [hγ0])
    have h1 : f (γ 0) ≤ 1 := by rwa [hγ0]
    exact ⟨fun s hs => ⟨hst s hs, hS.decay hloc hs (fun r hr => hst r hr.1) h1⟩,
      hS.converge isClosed_closedBall hloc hst h1⟩

/-- The gradient flow near a zero minimum of an analytic function. -/
theorem lojasiewicz_flow [FiniteDimensional ℝ E] (hLoj : LojasiewiczGradient E) {f : E → ℝ} {x : E}
    (hf : AnalyticAt ℝ f x) (h0 : ∀ y, 0 ≤ f y) (hx : f x = 0) {N : Set E} (hN : N ∈ 𝓝 x) :
    ∃ ρ > 0, closedBall x ρ ⊆ N ∧ ∃ c > 0, ∃ η ∈ Ico (1 / 2 : ℝ) 1, ∃ V ∈ 𝓝 x, ∀ θ₀ ∈ V,
      (∃ γ : ℝ → E, γ 0 = θ₀ ∧ IsGradientFlow f γ) ∧
      ∀ γ : ℝ → E, γ 0 = θ₀ → IsGradientFlow f γ →
        (∀ t, 0 ≤ t → γ t ∈ closedBall x ρ ∧ f (γ t) ≤ Real.exp (-decayRate c η t)) ∧
        ∃ θ ∈ closedBall x ρ, f θ = 0 ∧ Tendsto γ atTop (𝓝 θ) := by
  obtain ⟨c, hc, η, hη, hL⟩ := hLoj f x hf
  obtain ⟨ρ, hρ, hN', V, hV, h⟩ := loj_flow hf.contDiffAt h0 hx hc hη hL hN
  exact ⟨ρ, hρ, hN', c, hc, η, hη, V, hV, h⟩

end
end LTIntRelease.LTInt.Ch5
