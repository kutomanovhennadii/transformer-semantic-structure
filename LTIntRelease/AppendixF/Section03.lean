/- Section F.3 (Finite realizations and joint training): Lemma 814. Lemma 813 (Minimum-norm solution) is a known fact
and is not repeated here. -/
import LTIntRelease.AppendixF.Section03.Lemmas
import Mathlib.Analysis.InnerProductSpace.ProdL2

namespace LTIntRelease.LTInt.AppF
open Set Filter Metric Ch5
open scoped InnerProductSpace Topology NNReal
noncomputable section

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [CompleteSpace E] [CompleteSpace F]

/-- The joint gradient flow of `f(x) + ε g(x, u)` on the time interval `[0, T]` from the point `(x₀, u₀)`, written by
its two components. -/
def JointFlow (f : E → ℝ) (g : E × F → ℝ) (ε T : ℝ) (x₀ : E) (u₀ : F) (x : ℝ → E) (u : ℝ → F) : Prop :=
  x 0 = x₀ ∧ u 0 = u₀ ∧ ∀ t ∈ Icc 0 T,
    HasDerivWithinAt x (-(gradient f (x t) + ε • gradient (fun y => g (y, u t)) (x t))) (Icc 0 T) t ∧
    HasDerivWithinAt u (-(ε • gradient (fun w => g (x t, w)) (u t))) (Icc 0 T) t

/-! ### Lemma 814. Different visit frequencies -/

/-- Lemma 814 (Different visit frequencies). The time `s = ε t` runs over `[0, S]`, so the flow is considered for
`t ∈ [0, S/ε]`, and `x(s)`, `u(s)` of the paper are the values at `t = s/ε`. The first part of the conclusion says that
the flow exists on this interval; the estimates hold for every such flow. -/
theorem different_visit_frequencies {f : E → ℝ} {g : E × F → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) {xs : E}
    {ρ h : ℝ} (hh : 0 < h) (hmin : IsLocalMin f xs)
    (hH : ∀ x ∈ closedBall xs ρ, ∀ v, h * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ f) x v v) {x₀ : E} (hx₀ : x₀ ∈ ball xs ρ)
    {u₀ : F} {S : ℝ} (hS : 0 ≤ S) {v : ℝ → F} (hv0 : v 0 = u₀)
    (hv : ∀ s ∈ Icc 0 S, HasDerivWithinAt v (-gradient (fun w => g (xs, w)) (v s)) (Icc 0 S) s) :
    ∃ C K ε₀ : ℝ, 0 ≤ C ∧ 0 ≤ K ∧ 0 < ε₀ ∧ ∀ ε, 0 < ε → ε < ε₀ →
      (∃ (x : ℝ → E) (u : ℝ → F), JointFlow f g ε (S / ε) x₀ u₀ x u) ∧
      ∀ (x : ℝ → E) (u : ℝ → F), JointFlow f g ε (S / ε) x₀ u₀ x u → ∀ s ∈ Icc 0 S,
        ‖x (s / ε) - xs‖ ≤ ‖x₀ - xs‖ * Real.exp (-h * s / ε) + C * ε * (1 - Real.exp (-h * s / ε)) / h ∧
        ‖u (s / ε) - v s‖ ≤ K * ε := by
  have h0 : gradient f xs = 0 := by rw [gradient, hmin.fderiv_eq_zero, map_zero]
  have hD : ‖x₀ - xs‖ < ρ := mem_ball_iff_norm.1 hx₀
  have hvc : ContinuousOn v (Icc 0 S) := fun s hs => (hv s hs).continuousWithinAt
  obtain ⟨Rv, hRv⟩ := isCompact_Icc.exists_bound_of_continuousOn hvc
  obtain ⟨Kset, hKs⟩ : ∃ Kset : Set (E × F), Kset = closedBall xs ρ ×ˢ closedBall 0 (Rv + 1) := ⟨_, rfl⟩
  have hKc : IsCompact Kset := by
    rw [hKs]
    exact (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  have hKv : Convex ℝ Kset := by
    rw [hKs]
    exact (convex_closedBall _ _).prod (convex_closedBall _ _)
  have hmem : ∀ x ∈ closedBall xs ρ, ∀ s ∈ Icc 0 S, ∀ u : F, ‖u - v s‖ ≤ 1 → (x, u) ∈ Kset := by
    intro x hx s hs u hu
    rw [hKs]
    refine ⟨hx, mem_closedBall_zero_iff.2 ?_⟩
    have h1 : ‖u‖ ≤ ‖u - v s‖ + ‖v s‖ := by simpa using norm_add_le (u - v s) (v s)
    show ‖u‖ ≤ Rv + 1
    linarith [hRv s hs]
  have hGx := partial_gradient_fst hg
  have hGu := partial_gradient_snd hg
  obtain ⟨C, hC⟩ := hKc.exists_bound_of_continuousOn hGx.continuous.continuousOn
  obtain ⟨M, hM0, hM⟩ := lipschitz_on_compact hGu hKc hKv
  have hxsm : xs ∈ closedBall xs ρ := mem_closedBall_self ((norm_nonneg _).trans hD.le)
  have hC' : ∀ x ∈ closedBall xs ρ, ∀ s ∈ Icc 0 S, ∀ u, ‖u - v s‖ ≤ 1 →
      ‖gradient (fun y => g (y, u)) x‖ ≤ max C 0 := fun x hx s hs u hu =>
    (hC (x, u) (hmem x hx s hs u hu)).trans (le_max_left _ _)
  have hM' : ∀ x ∈ closedBall xs ρ, ∀ s ∈ Icc 0 S, ∀ u, ‖u - v s‖ ≤ 1 →
      ‖gradient (fun w => g (x, w)) u - gradient (fun w => g (xs, w)) (v s)‖ ≤ M * (‖x - xs‖ + ‖u - v s‖) := by
    intro x hx s hs u hu
    refine (hM (x, u) (hmem x hx s hs u hu) (xs, v s) (hmem xs hxsm s hs (v s) (by simp))).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ hM0
    exact norm_prod_le_iff.2 ⟨le_add_of_nonneg_right (norm_nonneg _), le_add_of_nonneg_left (norm_nonneg _)⟩
  obtain ⟨C₁, hC₁⟩ : ∃ C₁, C₁ = max C 0 := ⟨_, rfl⟩
  rw [← hC₁] at hC'
  have hC0 : 0 ≤ C₁ := by rw [hC₁]; exact le_max_right _ _
  obtain ⟨K, hK⟩ : ∃ K, K = slowConstant M S ‖x₀ - xs‖ C₁ h := ⟨_, rfl⟩
  have hKpos : 0 < K := by
    rw [hK]
    unfold slowConstant
    positivity
  refine ⟨C₁, K, min ((ρ - ‖x₀ - xs‖) * h / (C₁ + 1)) (1 / K), hC0, hKpos.le,
    lt_min (div_pos (mul_pos (sub_pos.2 hD) hh) (by linarith)) (by positivity), fun ε hε hε0 => ?_⟩
  have hs1 : ‖x₀ - xs‖ + ε * C₁ / h < ρ := by
    have h1 := (lt_div_iff₀ (by linarith : 0 < C₁ + 1)).1 (hε0.trans_le (min_le_left _ _))
    have h2 : ε * C₁ / h < ρ - ‖x₀ - xs‖ := (div_lt_iff₀ hh).2 (by nlinarith)
    linarith
  have hs2 : ε * K < 1 := (lt_div_iff₀ hKpos).1 (hε0.trans_le (min_le_right _ _))
  -- the estimates for curves that satisfy the equations in the tube
  have core : ∀ (x : ℝ → E) (u : ℝ → F), x 0 = x₀ → u 0 = u₀ → ContinuousOn x (Icc 0 (S / ε)) →
      ContinuousOn u (Icc 0 (S / ε)) →
      (∀ t ∈ Ico 0 (S / ε), x t ∈ closedBall xs ρ → ‖u t - v (ε * t)‖ ≤ 1 →
        HasDerivWithinAt x (-(gradient f (x t) + ε • gradient (fun y => g (y, u t)) (x t))) (Ici t) t) →
      (∀ t ∈ Ico 0 (S / ε), x t ∈ closedBall xs ρ → ‖u t - v (ε * t)‖ ≤ 1 →
        HasDerivWithinAt u (-(ε • gradient (fun w => g (x t, w)) (u t))) (Ici t) t) →
      ∀ t ∈ Icc 0 (S / ε), ‖x t - xs‖ ≤ ‖x₀ - xs‖ * Real.exp (-h * t) + ε * C₁ / h * (1 - Real.exp (-h * t)) ∧
        ‖u t - v (ε * t)‖ ≤ ε * K := by
    intro x u hx0 hu0 hxc huc hx hu
    have h1 := two_speed_core hf hh hH h0 (fun x u => gradient (fun y => g (y, u)) x)
      (fun x u => gradient (fun w => g (x, w)) u) hS hC0 hM0 hC' hM' hv hε (x := x) (u := u) (hu0.trans hv0.symm)
      (by rw [hx0]; exact hs1) (by rw [hx0, ← hK]; exact hs2) hxc huc hx hu
    rw [hx0, ← hK] at h1
    exact h1
  constructor
  · -- existence of the flow
    let L : WithLp 2 (E × F) ≃L[ℝ] E × F := WithLp.prodContinuousLinearEquiv 2 ℝ E F
    haveI : FiniteDimensional ℝ (WithLp 2 (E × F)) := LinearEquiv.finiteDimensional L.symm.toLinearEquiv
    haveI : CompleteSpace (WithLp 2 (E × F)) := FiniteDimensional.complete ℝ _
    let φ : E × F → E × F := fun p =>
      (-(gradient f p.1 + ε • gradient (fun y => g (y, p.2)) p.1), -(ε • gradient (fun w => g (p.1, w)) p.2))
    have hgf : ContDiff ℝ 1 (gradient f) := contDiff_iff_contDiffAt.2 fun x => gradient_contDiffAt hf.contDiffAt
    have hφ : ContDiff ℝ 1 φ :=
      ((hgf.comp contDiff_fst).add (hGx.const_smul ε)).neg.prodMk (hGu.const_smul ε).neg
    let Φ : WithLp 2 (E × F) → WithLp 2 (E × F) := fun z => L.symm (φ (L z))
    have hΦ : ContDiff ℝ 1 Φ := L.symm.contDiff.comp (hφ.comp L.contDiff)
    obtain ⟨R', hR'⟩ := hKc.exists_bound_of_continuousOn (f := fun p => L.symm p) L.symm.continuous.continuousOn
    obtain ⟨N, hN0, hN⟩ := lipschitz_on_compact hΦ
      (isCompact_closedBall (0 : WithLp 2 (E × F)) (max R' 1)) (convex_closedBall _ _)
    have hlip : LipschitzOnWith ⟨N, hN0⟩ Φ (closedBall 0 (max R' 1)) :=
      LipschitzOnWith.of_dist_le_mul fun z hz z' hz' => by
        rw [dist_eq_norm, dist_eq_norm]
        exact hN z hz z' hz'
    obtain ⟨w, K', M', hw, hwM, hwe⟩ := cutoff_field (lt_of_lt_of_le one_pos (le_max_right R' 1)) hlip
    obtain ⟨γ, hγ0, hγ⟩ := global_solution hw hwM (L.symm (x₀, u₀))
    let x : ℝ → E := fun t => (L (γ t)).1
    let u : ℝ → F := fun t => (L (γ t)).2
    have hpair : ∀ t, 0 ≤ t → HasDerivWithinAt (fun t => L (γ t)) (L (w (γ t))) (Ici 0) t := fun t ht =>
      (L : WithLp 2 (E × F) →L[ℝ] E × F).hasFDerivAt.comp_hasDerivWithinAt t (hγ t ht)
    have hxd : ∀ t, 0 ≤ t → HasDerivWithinAt x (L (w (γ t))).1 (Ici 0) t := fun t ht =>
      (ContinuousLinearMap.fst ℝ E F).hasFDerivAt.comp_hasDerivWithinAt t (hpair t ht)
    have hud : ∀ t, 0 ≤ t → HasDerivWithinAt u (L (w (γ t))).2 (Ici 0) t := fun t ht =>
      (ContinuousLinearMap.snd ℝ E F).hasFDerivAt.comp_hasDerivWithinAt t (hpair t ht)
    have hin : ∀ t ∈ Icc 0 (S / ε), x t ∈ closedBall xs ρ → ‖u t - v (ε * t)‖ ≤ 1 → L (w (γ t)) = φ (x t, u t) := by
      intro t ht h1 h2
      have h3 : ε * t ∈ Icc 0 S := by
        have h4 := mul_le_mul_of_nonneg_left ht.2 hε.le
        rw [mul_div_cancel₀ S hε.ne'] at h4
        exact ⟨mul_nonneg hε.le ht.1, h4⟩
      have h5 : γ t ∈ closedBall 0 (max R' 1) := by
        rw [mem_closedBall_zero_iff]
        have h6 := hR' _ (hmem _ h1 _ h3 _ h2)
        have h7 : L.symm (x t, u t) = γ t := L.symm_apply_apply (γ t)
        rw [h7] at h6
        exact h6.trans (le_max_left _ _)
      rw [← hwe h5]
      exact L.apply_symm_apply _
    have hx0 : x 0 = x₀ := by
      show (L (γ 0)).1 = x₀
      rw [hγ0, L.apply_symm_apply]
    have hu0 : u 0 = u₀ := by
      show (L (γ 0)).2 = u₀
      rw [hγ0, L.apply_symm_apply]
    have hb := core x u hx0 hu0 (fun t ht => (hxd t ht.1).continuousWithinAt.mono Icc_subset_Ici_self)
      (fun t ht => (hud t ht.1).continuousWithinAt.mono Icc_subset_Ici_self)
      (fun t ht h1 h2 => by
        have h3 := hxd t ht.1
        rw [hin t ⟨ht.1, ht.2.le⟩ h1 h2] at h3
        exact h3.mono (Ici_subset_Ici.2 ht.1))
      (fun t ht h1 h2 => by
        have h3 := hud t ht.1
        rw [hin t ⟨ht.1, ht.2.le⟩ h1 h2] at h3
        exact h3.mono (Ici_subset_Ici.2 ht.1))
    refine ⟨x, u, hx0, hu0, fun t ht => ?_⟩
    obtain ⟨h1, h2⟩ := hb t ht
    have he1 : Real.exp (-h * t) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [ht.1])
    have h3 : x t ∈ closedBall xs ρ := by
      rw [mem_closedBall_iff_norm]
      have h4 : ‖x₀ - xs‖ * Real.exp (-h * t) ≤ ‖x₀ - xs‖ := mul_le_of_le_one_right (norm_nonneg _) he1
      have h5 : ε * C₁ / h * (1 - Real.exp (-h * t)) ≤ ε * C₁ / h :=
        mul_le_of_le_one_right (by positivity) (by linarith [Real.exp_pos (-h * t)])
      linarith
    have h6 := hin t ht h3 (h2.trans hs2.le)
    have h7 := hxd t ht.1
    have h8 := hud t ht.1
    rw [h6] at h7 h8
    exact ⟨h7.mono Icc_subset_Ici_self, h8.mono Icc_subset_Ici_self⟩
  · rintro x u ⟨hx0, hu0, hflow⟩ s hs
    have hmono : ∀ t ∈ Ico 0 (S / ε), Icc 0 (S / ε) ∈ 𝓝[≥] t := fun t ht =>
      mem_of_superset (Icc_mem_nhdsGE ht.2) (Icc_subset_Icc_left ht.1)
    have hst : s / ε ∈ Icc 0 (S / ε) := ⟨div_nonneg hs.1 hε.le, div_le_div_of_nonneg_right hs.2 hε.le⟩
    obtain ⟨h1, h2⟩ := core x u hx0 hu0 (fun t ht => (hflow t ht).1.continuousWithinAt)
      (fun t ht => (hflow t ht).2.continuousWithinAt)
      (fun t ht _ _ => (hflow t ⟨ht.1, ht.2.le⟩).1.mono_of_mem_nhdsWithin (hmono t ht))
      (fun t ht _ _ => (hflow t ⟨ht.1, ht.2.le⟩).2.mono_of_mem_nhdsWithin (hmono t ht)) (s / ε) hst
    rw [mul_div_cancel₀ s hε.ne', mul_comm] at h2
    rw [← mul_div_assoc] at h1
    refine ⟨h1.trans (le_of_eq ?_), h2⟩
    ring

end
end LTIntRelease.LTInt.AppF
