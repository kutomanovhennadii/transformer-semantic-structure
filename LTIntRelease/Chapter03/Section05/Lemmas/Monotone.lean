/- Helper lemmas of Section 3.5 "Regularity and the limits of classification" (Chapter 3): the residual
step with a monotone analytic increment and its singular example (Proposition 281, Item 2). -/
import Mathlib
import LTIntRelease.Chapter03.Section05.Definitions
import LTIntRelease.Chapter03.Section05.Lemmas.Residual

namespace LTIntRelease.LTInt.Ch3
noncomputable section
open scoped ContDiff
open Topology

section Monotone
variable {D : ℕ}

/-- Proposition 281, Item 2: injectivity of `x ↦ x + p x` for a bounded analytic `p` such that the
symmetric part of `I + Dp(x)` is positive semidefinite. -/
theorem residual_injective_of_monotone (p : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (M : ℝ) (hM : ∀ x, ‖p x‖ ≤ M) (hA : AnalyticOnNhd ℝ p Set.univ)
    (hpsd : ∀ x u, 0 ≤ (inner (u + fderiv ℝ p x u) u : ℝ)) :
    Function.Injective (fun x => x + p x) := by
  intro x y hxy
  by_contra hne
  set u : EuclideanSpace ℝ (Fin D) := y - x with hu
  have hu0 : u ≠ 0 := sub_ne_zero.2 (Ne.symm hne)
  have hupos : 0 < ‖u‖ := norm_pos_iff.2 hu0
  have hline : ∀ t : ℝ, HasDerivAt (fun s : ℝ => x + s • u) u t := by
    intro t
    simpa using ((hasDerivAt_id t).smul_const u).const_add x
  have hpdiff : ∀ z, DifferentiableAt ℝ p z := fun z => (hA z (Set.mem_univ z)).differentiableAt
  have hpd : ∀ t : ℝ, HasDerivAt (fun s : ℝ => p (x + s • u)) (fderiv ℝ p (x + t • u) u) t := by
    intro t
    exact (hpdiff (x + t • u)).hasFDerivAt.comp_hasDerivAt t (hline t)
  let w : ℝ → EuclideanSpace ℝ (Fin D) := fun s => x + s • u + p (x + s • u)
  have hw : ∀ t, HasDerivAt w (u + fderiv ℝ p (x + t • u) u) t := fun t => (hline t).add (hpd t)
  let φ : ℝ → ℝ := fun s => (innerSL ℝ u) (w s)
  have hφ : ∀ t, HasDerivAt φ (inner (u + fderiv ℝ p (x + t • u) u) u : ℝ) t := by
    intro t
    have h := (innerSL ℝ u).hasFDerivAt.comp_hasDerivAt t (hw t)
    have h2 : (innerSL ℝ u) (u + fderiv ℝ p (x + t • u) u) =
        (inner (u + fderiv ℝ p (x + t • u) u) u : ℝ) := by
      rw [innerSL_apply]; exact real_inner_comm _ _
    rw [h2] at h
    exact h
  have hmono : Monotone φ :=
    monotone_of_deriv_nonneg (fun t => (hφ t).differentiableAt) (fun t => by
      rw [(hφ t).deriv]; exact hpsd _ _)
  have hφ01 : φ 1 = φ 0 := by
    have h1 : x + (1 : ℝ) • u = y := by simp [hu]
    have h0 : x + (0 : ℝ) • u = x := by simp
    have hw10 : w 1 = w 0 := by
      simp only [w, h1, h0]
      exact hxy.symm
    exact congrArg (innerSL ℝ u) hw10
  have hconst : ∀ t ∈ Set.Icc (0 : ℝ) 1, φ t = φ 0 := fun t ht =>
    le_antisymm (hφ01 ▸ hmono ht.2) (hmono ht.1)
  have hwan : AnalyticOnNhd ℝ w Set.univ := by
    intro t _
    have hl : AnalyticAt ℝ (fun s : ℝ => x + s • u) t :=
      analyticAt_const.add (analyticAt_id.smul analyticAt_const)
    exact hl.add ((hA _ (Set.mem_univ _)).comp hl)
  have hφan : AnalyticOnNhd ℝ φ Set.univ := fun t _ =>
    ((innerSL ℝ u).analyticAt (w t)).comp (hwan t (Set.mem_univ t))
  have hev : φ =ᶠ[nhds (1 / 2 : ℝ)] fun _ => φ 0 := by
    refine Filter.eventuallyEq_of_mem (Ioo_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)) fun t ht => hconst t ⟨ht.1.le, ht.2.le⟩
  have hall := hφan.eqOn_of_preconnected_of_eventuallyEq (analyticOnNhd_const) isPreconnected_univ
    (Set.mem_univ (1 / 2 : ℝ)) hev
  -- the growth of `φ`
  set a := ‖u‖ ^ 2 with ha
  have hapos : 0 < a := by positivity
  set T : ℝ := (|φ 0| + |(inner u x : ℝ)| + ‖u‖ * M + 1) / a with hT
  have hφT : φ T = inner u x + T * a + inner u (p (x + T • u)) := by
    simp only [φ, w, innerSL_apply, inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq]
    ring
  have hbd : |(inner u (p (x + T • u)) : ℝ)| ≤ ‖u‖ * M :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hM _) (norm_nonneg _))
  have hTa : T * a = |φ 0| + |(inner u x : ℝ)| + ‖u‖ * M + 1 := by
    rw [hT]; field_simp
  have h1 := hall (Set.mem_univ T)
  simp only at h1
  have h2 := abs_le.1 hbd
  have h3 := neg_abs_le (inner u x : ℝ)
  have h4 := le_abs_self (φ 0)
  nlinarith [hφT, hTa, h1, h2, h3, h4]

/-- Proposition 281, Item 2: `P` is a homeomorphism for a bounded analytic increment with a
positive semidefinite symmetric part of `I + Dp`. -/
theorem residual_homeo_of_monotone (hB : BrouwerFixedPointTheorem D)
    (p : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)) (hb : ∃ M, ∀ x, ‖p x‖ ≤ M)
    (hA : AnalyticOnNhd ℝ p Set.univ) (hpsd : ∀ x u, 0 ≤ (inner (u + fderiv ℝ p x u) u : ℝ)) :
    ∃ e : EuclideanSpace ℝ (Fin D) ≃ₜ EuclideanSpace ℝ (Fin D), ∀ x, e x = x + p x := by
  obtain ⟨M, hM⟩ := hb
  have hpc : Continuous p := continuous_iff_continuousAt.2 fun x => (hA x (Set.mem_univ x)).continuousAt
  have hinj := residual_injective_of_monotone p M hM hA hpsd
  have hsurj := residual_surjective hB p hpc M hM
  have hcl := (residual_isProperMap p hpc M hM).isClosedMap
  exact ⟨(Equiv.ofBijective _ ⟨hinj, hsurj⟩).toHomeomorphOfContinuousClosed
    (continuous_id.add hpc) hcl, fun x => rfl⟩

/-- Proposition 281, Item 2, the example: for `D ≥ 1` the increment
`p x = -(x_0 / (1 + x_0 ^ 2)) e_0` is bounded and real-analytic, the symmetric part of `I + Dp` is
positive semidefinite, `x ↦ x + p x` is a homeomorphism (its first coordinate is `t ^ 3 / (1 + t ^ 2)`),
and its inverse is not differentiable at `0`, because the derivative of the map at `0` kills `e_0`. -/
theorem residual_counterexample (hB : BrouwerFixedPointTheorem D) (hD : 0 < D) :
    ∃ p : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D), (∃ M, ∀ x, ‖p x‖ ≤ M) ∧
      AnalyticOnNhd ℝ p Set.univ ∧ (∀ x u, 0 ≤ (inner (u + fderiv ℝ p x u) u : ℝ)) ∧
      ∃ e : EuclideanSpace ℝ (Fin D) ≃ₜ EuclideanSpace ℝ (Fin D), (∀ x, e x = x + p x) ∧
        ¬ DifferentiableAt ℝ e.symm (e 0) := by
  set i : Fin D := ⟨0, hD⟩ with hi
  let g : ℝ → ℝ := fun t => t / (1 + t ^ 2)
  let g' : ℝ → ℝ := fun t => (1 - t ^ 2) / (1 + t ^ 2) ^ 2
  have hden : ∀ t : ℝ, 1 + t ^ 2 ≠ 0 := fun t => by positivity
  have hg : ∀ t, HasDerivAt g (g' t) t := by
    intro t
    have h := (hasDerivAt_id t).div (((hasDerivAt_id t).pow 2).const_add 1) (by simpa using hden t)
    convert h using 1
    simp only [g', id]
    field_simp
    ring
  have hgb : ∀ t, |g t| ≤ 1 := by
    intro t
    simp only [g]
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 1 + t ^ 2), div_le_one (by positivity)]
    nlinarith [sq_nonneg (|t| - 1), sq_abs t]
  have hg'b : ∀ t, g' t ≤ 1 := by
    intro t
    simp only [g']
    rw [div_le_one (by positivity)]
    nlinarith [sq_nonneg t, sq_nonneg (t ^ 2)]
  have hgan : ∀ t, AnalyticAt ℝ g t := fun t =>
    analyticAt_id.div (analyticAt_const.add (analyticAt_id.pow 2)) (hden t)
  let ei : EuclideanSpace ℝ (Fin D) := EuclideanSpace.single i 1
  let pr : EuclideanSpace ℝ (Fin D) →L[ℝ] ℝ := EuclideanSpace.proj i
  have hpr : ∀ y : EuclideanSpace ℝ (Fin D), pr y = y i := fun y => rfl
  let p : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D) := fun x => (-(g (pr x))) • ei
  have hp' : ∀ x, HasFDerivAt p ((-(g' (pr x) • pr)).smulRight ei) x := by
    intro x
    have h1 := (hg (pr x)).comp_hasFDerivAt x pr.hasFDerivAt
    exact h1.neg.smul_const ei
  have hei_i : ei i = 1 := by simp [ei]
  have hnorm : ∀ x, ‖p x‖ ≤ 1 := by
    intro x
    simp only [p, norm_smul, ei, EuclideanSpace.norm_single, norm_one, mul_one, norm_neg,
      Real.norm_eq_abs]
    exact hgb _
  have hpsd : ∀ x u, 0 ≤ (inner (u + fderiv ℝ p x u) u : ℝ) := by
    intro x u
    rw [(hp' x).fderiv]
    have hui : u i ^ 2 ≤ ‖u‖ ^ 2 := by
      have h := PiLp.norm_apply_le u i
      rw [Real.norm_eq_abs] at h
      nlinarith [mul_self_le_mul_self (abs_nonneg (u i)) h, sq_abs (u i)]
    have hin : (inner ei u : ℝ) = u i := by simp [ei]
    rw [ContinuousLinearMap.smulRight_apply, inner_add_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, hin]
    simp only [ContinuousLinearMap.neg_apply, ContinuousLinearMap.smul_apply, hpr, smul_eq_mul]
    nlinarith [mul_le_mul_of_nonneg_right (hg'b (x i)) (sq_nonneg (u i))]
  have han : AnalyticOnNhd ℝ p Set.univ := by
    intro x _
    exact (((hgan (pr x)).comp (pr.analyticAt x)).neg).smul analyticAt_const
  obtain ⟨e, he⟩ := residual_homeo_of_monotone hB p ⟨1, hnorm⟩ han hpsd
  refine ⟨p, ⟨1, hnorm⟩, han, hpsd, e, he, ?_⟩
  intro hdiff
  have hefun : (e : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)) = fun x => x + p x :=
    funext he
  have hA' : HasFDerivAt e (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin D)) +
      (-(g' (pr 0) • pr)).smulRight ei) (0 : EuclideanSpace ℝ (Fin D)) := by
    rw [hefun]; exact (hasFDerivAt_id (0 : EuclideanSpace ℝ (Fin D))).add (hp' 0)
  have hcomp := hdiff.hasFDerivAt.comp (0 : EuclideanSpace ℝ (Fin D)) hA'
  have hid : (e.symm ∘ e : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)) = id :=
    funext fun x => e.symm_apply_apply x
  rw [hid] at hcomp
  have huniq := hcomp.unique (hasFDerivAt_id (0 : EuclideanSpace ℝ (Fin D)))
  have h2 := congrArg (fun L => L ei) huniq
  have hAei : (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin D)) +
      (-(g' (pr 0) • pr)).smulRight ei) ei = 0 := by
    simp [pr, hei_i, g', ei]
  simp only [ContinuousLinearMap.comp_apply] at h2
  rw [hAei, map_zero] at h2
  have : ei = 0 := h2.symm
  have hn : ‖ei‖ = 1 := by simp [ei]
  rw [this] at hn
  simp at hn

end Monotone

end

end LTIntRelease.LTInt.Ch3
