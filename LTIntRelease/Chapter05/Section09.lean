/- Chapter 5, Section 5.9 of the paper: "Two steps on a finite language".
Definitions 542, 544, 553, Lemma 543, Theorems 545, 547, 548, 550, 552, 554, 555, Corollary 556. -/
import LTIntRelease.Chapter05.Section09.Lemmas

namespace LTIntRelease.LTInt.Ch5
open scoped InnerProductSpace Topology
open Finset Filter P01R P04 LTIntRelease.LTInt.Ch1
open LTIntRelease.LTabs.A11.ParameterProfile
noncomputable section

/-! ### Definition 542. Finite language of two steps -/

/- Definition 542: `TwoStep.text`, `TwoStep.weight`, `TwoStep.IsLanguage` in `Section09/Definitions.lean`. -/

/-! ### Lemma 543. Two predictive contrasts -/

/-- Lemma 543. Two predictive contrasts. -/
theorem two_predictive_contrasts {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (L : PredictionSetting TwoStep.Idx TwoStep.Word E)
    (hL : TwoStep.IsLanguage L) (θ : E) (hθ : θ ∈ L.Θ) :
    (TwoStep.phi (TwoStep.α₁ L θ) ≤ TwoStep.Δ₁ L θ ∧ TwoStep.phi (TwoStep.α₂ L θ) ≤ TwoStep.Δ₂ L θ) ∧
    TwoStep.Δ₁ L θ + TwoStep.Δ₂ L θ / 4 ≤ L.excess θ ∧
    ∀ s : ℝ, 0 < s → s < 1 → (TwoStep.Δ₁ L θ < TwoStep.phi s → s < TwoStep.α₁ L θ) ∧
      (TwoStep.Δ₂ L θ < TwoStep.phi s → s < TwoStep.α₂ L θ) := by
  have h1 : TwoStep.phi (TwoStep.α₁ L θ) ≤ TwoStep.Δ₁ L θ :=
    (TwoStep.phi_mean_le 4 (by norm_num) (by norm_num) _).trans
      (div_le_div_of_nonneg_right (Finset.sum_le_sum fun s _ => TwoStep.kl_x₁ hL hθ s) (by norm_num))
  have h2 : TwoStep.phi (TwoStep.α₂ L θ) ≤ TwoStep.Δ₂ L θ :=
    (TwoStep.phi_mean_le 8 (by norm_num) (by norm_num) _).trans
      (div_le_div_of_nonneg_right (Finset.sum_le_sum fun s _ => TwoStep.kl_x₂ hL hθ s) (by norm_num))
  exact ⟨⟨h1, h2⟩, TwoStep.excess_ge hL hθ, fun s _ hs =>
    ⟨fun h => TwoStep.lt_of_phi_lt hs (h1.trans_lt h), fun h => TwoStep.lt_of_phi_lt hs (h2.trans_lt h)⟩⟩

/-! ### Definition 544. Half-difference of responses and coefficient of the result -/

/- Definition 544: `halfDiff`, `coeffOf`, `removed`, `contrastOf` in `Section09/Definitions.lean`; the
identity `α = E[χ g(W)]` is `TwoStep.α₂_eq`. -/

/-! ### Theorem 545. Variation within classes -/

/-- Theorem 545. Variation within classes. `α = contrastOf m χ g W`, `β` is the same contrast on the removed
state, `q = coeffOf m χ W`, `V` is the mean square of `W - E[W | χ]`. -/
theorem variation_within_classes {X H : Type*} [Fintype X] [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (m : FinWeight X) (χ : X → ℝ) (h : IsSign m χ) (W : X → H) (g : H → ℝ)
    (R Ln La : ℝ) (hR : ∑ x, m.mass x * ‖W x - meanOf m W‖ ^ 2 ≤ R ^ 2) (hLn : 0 < Ln) (_hLa : 0 ≤ La)
    (hn : ∀ x x', |g (W x) - g (W x')| ≤ Ln * ‖W x - W x'‖)
    (ha : ∀ x x', |g (removed m χ W x) - g (removed m χ W x')| ≤
      La * ‖removed m χ W x - removed m χ W x'‖) :
    let V := ∑ x, m.mass x * ‖W x - classMeanOf m χ W x‖ ^ 2
    let α := contrastOf m χ g W
    let β := contrastOf m χ g (removed m χ W)
    (α ^ 2 ≤ Ln ^ 2 * (‖coeffOf m χ W‖ ^ 2 + V / 2) ∧
      Ln ^ 2 * (‖coeffOf m χ W‖ ^ 2 + V / 2) ≤ Ln ^ 2 * (R ^ 2 - V / 2)) ∧
    (β ^ 2 ≤ La ^ 2 * (V / 2) ∧ La ^ 2 * (V / 2) ≤ La ^ 2 * (R ^ 2 - α ^ 2 / Ln ^ 2)) ∧
    (Ln = La → 0 ≤ R → 2 * Ln * R / Real.sqrt 5 < α → β < α / 2) := by
  intro V α β
  have hV : V = varOf m W - ‖coeffOf m χ W‖ ^ 2 := within_eq h W
  have hR' : ‖coeffOf m χ W‖ ^ 2 + V ≤ R ^ 2 := by
    have h1 : varOf m W ≤ R ^ 2 := hR
    linarith
  have key : ∀ (Z : X → H) (l : ℝ), (∀ x x', |g (Z x) - g (Z x')| ≤ l * ‖Z x - Z x'‖) →
      contrastOf m χ g Z ^ 2 ≤ l ^ 2 * (varOf m Z / 2 + ‖coeffOf m χ Z‖ ^ 2 / 2) := by
    intro Z l hl
    have h1 := contrast_sq_le h (fun x => g (Z x)) (fun p => l * ‖Z p.1 - Z p.2‖) fun p => hl p.1 p.2
    have h2 : ∑ p, pairWeight m χ p * (l * ‖Z p.1 - Z p.2‖) ^ 2 =
        l ^ 2 * ∑ p, pairWeight m χ p * ‖Z p.1 - Z p.2‖ ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun p _ => by ring
    rw [h2, pair_dist h] at h1
    refine h1.trans (le_of_eq ?_)
    ring
  have h1 : α ^ 2 ≤ Ln ^ 2 * (‖coeffOf m χ W‖ ^ 2 + V / 2) := by
    refine (key W Ln hn).trans (le_of_eq ?_)
    rw [hV]
    ring
  have h2 : β ^ 2 ≤ La ^ 2 * (V / 2) := by
    refine (key _ La ha).trans (le_of_eq ?_)
    rw [coeffOf_removed h, varOf_removed h, hV, norm_zero]
    ring
  have h3 : V / 2 ≤ R ^ 2 - α ^ 2 / Ln ^ 2 := by
    have h4 : α ^ 2 / Ln ^ 2 ≤ ‖coeffOf m χ W‖ ^ 2 + V / 2 :=
      (div_le_iff₀ (by positivity)).2 (by linarith)
    linarith
  refine ⟨⟨h1, mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)⟩,
    ⟨h2, mul_le_mul_of_nonneg_left h3 (sq_nonneg _)⟩, fun hL hR0 hα => ?_⟩
  have h5 : 0 < Real.sqrt 5 := Real.sqrt_pos.2 (by norm_num)
  have h6 : 0 ≤ 2 * Ln * R := by positivity
  have hα0 : 0 < α := lt_of_le_of_lt (div_nonneg h6 h5.le) hα
  have h7 := (div_lt_iff₀ h5).1 hα
  have h8 := pow_lt_pow_left₀ h7 h6 two_ne_zero
  rw [mul_pow α, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)] at h8
  have h9 := energy_common_bound α β (‖coeffOf m χ W‖ ^ 2) V (R ^ 2) Ln hR' h1 (by rw [hL]; exact h2)
  exact cut_budget_E236 α β (Ln * R) α hα0 le_rfl (by rw [mul_pow]; exact h9) (by nlinarith)

/-! ### Theorem 547. Summation over ports -/

/-- Theorem 547. Summation over ports. -/
theorem summation_over_ports {X ι : Type*} [Fintype X] [Fintype ι] {Hi : ι → Type*}
    [∀ i, NormedAddCommGroup (Hi i)] [∀ i, InnerProductSpace ℝ (Hi i)] (m : FinWeight X) (χ : X → ℝ)
    (h : IsSign m χ) (g : (∀ i, Hi i) → ℝ) (W : X → ∀ i, Hi i) (c R : ι → ℝ)
    (hC : IsCut m χ g W c R) :
    contrastOf m χ g W ^ 2 + contrastOf m χ g (removed m χ W) ^ 2 ≤ (∑ i, c i * R i) ^ 2 :=
  hC.bound h

/-! ### Theorem 548. Use under bounded sensitivity -/

/-- Theorem 548. Use under bounded sensitivity. The complete state `W` depends on the two roles, the second
prediction is read from it by `G`, and `C_cut = ∑ c_i R_i` is the sensitivity of the boundary. -/
theorem use_under_bounded_sensitivity {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Fintype ι] {Hi : ι → Type*} [∀ i, NormedAddCommGroup (Hi i)]
    [∀ i, InnerProductSpace ℝ (Hi i)] (L : PredictionSetting TwoStep.Idx TwoStep.Word E)
    (hL : TwoStep.IsLanguage L) (θ : E) (hθ : θ ∈ L.Θ) (W : Bool × Bool → ∀ i, Hi i)
    (G : Bool → (∀ i, Hi i) → ℝ) (hG : TwoStep.ReadsThrough L θ W G) (c R : ι → ℝ)
    (hC : IsCut (uniformWeight (Bool × Bool)) TwoStep.χ (halfDiff G) W c R) (s : ℝ) (hs : 0 < s)
    (hs1 : s < 1) (h1 : TwoStep.Δ₁ L θ < TwoStep.phi s) (h2 : TwoStep.Δ₂ L θ < TwoStep.phi s)
    (hcut : ∑ i, c i * R i < Real.sqrt 2 * s) :
    let β := contrastOf (uniformWeight (Bool × Bool)) TwoStep.χ (halfDiff G)
      (removed (uniformWeight (Bool × Bool)) TwoStep.χ W)
    (s < TwoStep.α₁ L θ ∧ s < TwoStep.α₂ L θ ∧
      s - Real.sqrt ((∑ i, c i * R i) ^ 2 - s ^ 2) < TwoStep.α₂ L θ - β ∧
      0 < s - Real.sqrt ((∑ i, c i * R i) ^ 2 - s ^ 2)) ∧
    (∑ i, c i * R i < Real.sqrt 5 * s / 2 → β < TwoStep.α₂ L θ / 2) := by
  intro β
  obtain ⟨_, _, h3⟩ := two_predictive_contrasts L hL θ hθ
  have ha1 := (h3 s hs hs1).1 h1
  have ha2 := (h3 s hs hs1).2 h2
  have h4 : TwoStep.α₂ L θ ^ 2 + β ^ 2 ≤ (∑ i, c i * R i) ^ 2 := by
    rw [TwoStep.α₂_eq L θ hG]
    exact hC.bound TwoStep.isSign
  obtain ⟨C, hCdef⟩ : ∃ C, C = ∑ i, c i * R i := ⟨_, rfl⟩
  have hC0 : 0 ≤ C := by
    rw [hCdef]
    exact Finset.sum_nonneg fun i _ => mul_nonneg (hC.c_nonneg i) (hC.R_nonneg i)
  rw [← hCdef] at hcut h4 ⊢
  have h5 := cut_margin_lower _ _ _ h4
  have h6 : C ^ 2 < 2 * s ^ 2 := by
    have h7 := pow_lt_pow_left₀ hcut hC0 two_ne_zero
    rwa [mul_pow, Real.sq_sqrt zero_le_two] at h7
  have h7 : Real.sqrt (C ^ 2 - TwoStep.α₂ L θ ^ 2) ≤ Real.sqrt (C ^ 2 - s ^ 2) :=
    Real.sqrt_le_sqrt (by nlinarith)
  have h8 : Real.sqrt (C ^ 2 - s ^ 2) < s := (Real.sqrt_lt' hs).2 (by linarith)
  refine ⟨⟨ha1, ha2, by linarith, by linarith⟩, fun h => ?_⟩
  refine cut_budget_E236 _ β C s hs ha2.le h4 ?_
  have h9 := pow_lt_pow_left₀ h hC0 two_ne_zero
  rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num)] at h9
  linarith

/-! ### Theorem 550. Finite-time attainment of accuracy and sensitivity -/

/-- Theorem 550, item 1. Finite-time attainment of accuracy and sensitivity. `W θ` is the complete state with
the ports `W_i`, `g_θ = halfDiff (G θ)`; the ports take values in the compact convex domains `K i`; `A i` and
`B i` bound the derivatives of `W_i` in `L²` and of `D_{W_i} g_θ` with respect to the parameters. -/
theorem finite_time_attainment {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Fintype ι] [DecidableEq ι] {Hi : ι → Type*}
    [∀ i, NormedAddCommGroup (Hi i)] [∀ i, InnerProductSpace ℝ (Hi i)]
    (L : PredictionSetting TwoStep.Idx TwoStep.Word E) (hL : TwoStep.IsLanguage L)
    (θ : ℝ → E) (r : ℝ) (hΘ : Metric.closedBall (θ 0) r ⊆ L.Θ)
    -- the complete state and the reading
    (W : E → Bool × Bool → ∀ i, Hi i) (G : E → Bool → (∀ i, Hi i) → ℝ)
    (hG : ∀ z ∈ Metric.closedBall (θ 0) r, TwoStep.ReadsThrough L z (W z) (G z))
    (K : ∀ i, Set (Hi i)) (hKc : ∀ i, IsCompact (K i)) (hKv : ∀ i, Convex ℝ (K i))
    (hWK : ∀ z ∈ Metric.closedBall (θ 0) r, ∀ s i, W z s i ∈ K i)
    (hWK' : ∀ z ∈ Metric.closedBall (θ 0) r, ∀ s i,
      removed (uniformWeight (Bool × Bool)) TwoStep.χ (W z) s i ∈ K i)
    (hgd : ∀ z ∈ Metric.closedBall (θ 0) r, ∀ y ∈ Set.pi Set.univ K,
      DifferentiableAt ℝ (halfDiff (G z)) y)
    (hgc : ∀ i, ContinuousOn (fun y => portDeriv (halfDiff (G (θ 0))) y i) (Set.pi Set.univ K))
    -- the bounds of the derivatives with respect to the parameters
    (A B : ι → ℝ)
    (hA : ∀ i, ∀ z ∈ Metric.closedBall (θ 0) r, DifferentiableAt ℝ
      (fun z => (WL2.mk (uniformWeight (Bool × Bool)) fun s => W z s i : WL2 _ (Hi i))) z ∧
      ‖fderiv ℝ (fun z => (WL2.mk (uniformWeight (Bool × Bool)) fun s => W z s i : WL2 _ (Hi i))) z‖ ≤ A i)
    (hB : ∀ i, ∀ z ∈ Metric.closedBall (θ 0) r, ∀ y ∈ Set.pi Set.univ K,
      DifferentiableAt ℝ (fun z => portDeriv (halfDiff (G z)) y i) z ∧
      ‖fderiv ℝ (fun z => portDeriv (halfDiff (G z)) y i) z‖ ≤ B i)
    -- the loss and the flow
    (Δ : E → ℝ) (ω : ℝ) (hω : 0 < ω)
    (hΔ : ∀ z ∈ Metric.closedBall (θ 0) r, DifferentiableAt ℝ Δ z ∧
      ω * max (TwoStep.Δ₁ L z) (TwoStep.Δ₂ L z) ≤ Δ z)
    (M : ℝ → E →L[ℝ] E) (mp lam δ D s : ℝ) (hsym : ∀ t x y, ⟪M t x, y⟫_ℝ = ⟪x, M t y⟫_ℝ)
    (hM0 : ∀ t x, x ≠ 0 → 0 < ⟪M t x, x⟫_ℝ) (hM1 : ∀ t x, ⟪M t x, x⟫_ℝ ≤ mp * ‖x‖ ^ 2) (hmp : 0 < mp)
    (hlam : 0 < lam) (_hδ0 : 0 ≤ δ) (hδ : δ < D) (hD : D < Δ (θ 0)) (hcont : ContinuousOn θ (Set.Ici 0))
    (hflow : ∀ t, 0 ≤ t → (∀ u ∈ Set.Icc 0 t, ‖θ u - θ 0‖ < r ∧ D < Δ (θ u)) →
      HasDerivWithinAt θ (-M t (gradient Δ (θ t))) (Set.Ici t) t ∧
      2 * lam * (Δ (θ t) - δ) ≤ ⟪M t (gradient Δ (θ t)), gradient Δ (θ t)⟫_ℝ)
    (_hs : 0 < s) (_hs1 : s < 1) :
    let Ri := fun z i => Real.sqrt (varOf (uniformWeight (Bool × Bool)) fun s => W z s i)
    let Li := fun z i => portSup (halfDiff (G z)) K i
    let F := fun d : ℝ => ∑ i, (Li (θ 0) i + B i * d) * (Ri (θ 0) i + A i * d)
    let d := Real.sqrt (2 * mp / lam) * (Real.sqrt (Δ (θ 0) - δ) - Real.sqrt (D - δ))
    d < r → D < ω * TwoStep.phi s → F d < Real.sqrt 2 * s →
      ∃ t, 0 ≤ t ∧ t ≤ Real.log ((Δ (θ 0) - δ) / (D - δ)) / (2 * lam) ∧ ‖θ t - θ 0‖ ≤ d ∧ Δ (θ t) ≤ D ∧
        TwoStep.Δ₁ L (θ t) < TwoStep.phi s ∧ TwoStep.Δ₂ L (θ t) < TwoStep.phi s ∧
        IsCut (uniformWeight (Bool × Bool)) TwoStep.χ (halfDiff (G (θ t))) (W (θ t)) (Li (θ t))
          (Ri (θ t)) ∧
        ∑ i, Li (θ t) i * Ri (θ t) i < Real.sqrt 2 * s := by
  intro Ri Li F d hdr hDs hF
  have _ := hL
  have _ := hΘ
  have _ := hG
  have hM0' : ∀ t x, 0 ≤ ⟪M t x, x⟫_ℝ := by
    intro t x
    by_cases hx : x = 0
    · rw [hx, inner_zero_right]
    · exact (hM0 t x hx).le
  obtain ⟨t, ht0, ht1, htD, htd⟩ := path_to_threshold hsym hM0' hM1 hmp hlam (fun z hz => (hΔ z hz).1)
    hcont hflow hδ hD hdr
  have hd0 : 0 ≤ d := (norm_nonneg _).trans htd
  have hball : θ t ∈ Metric.closedBall (θ 0) r := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact htd.trans hdr.le
  have hr : 0 ≤ r := hd0.trans hdr.le
  have hball0 : θ 0 ∈ Metric.closedBall (θ 0) r := Metric.mem_closedBall_self hr
  have hne : (Set.pi Set.univ K).Nonempty := ⟨W (θ 0) (true, true), fun i _ => hWK _ hball0 _ i⟩
  haveI : Nonempty (Set.pi Set.univ K) := hne.to_subtype
  have hA0 : ∀ i, 0 ≤ A i := fun i => (ContinuousLinearMap.opNorm_nonneg _).trans (hA i _ hball0).2
  have hB0 : ∀ i, 0 ≤ B i := fun i => (ContinuousLinearMap.opNorm_nonneg _).trans (hB i _ hball0 _ hne.some_mem).2
  -- the deviations
  have hRi : ∀ i, Ri (θ t) i ≤ Ri (θ 0) i + A i * d := by
    intro i
    have h1 := (convex_closedBall (θ 0) r).norm_image_sub_le_of_norm_fderiv_le
      (fun z hz => (hA i z hz).1) (fun z hz => (hA i z hz).2) hball0 hball
    exact (sqrt_varOf_le _ _ _).trans
      (add_le_add le_rfl (h1.trans (mul_le_mul_of_nonneg_left htd (hA0 i))))
  -- the sensitivities
  have hK : IsCompact (Set.pi Set.univ K) := isCompact_univ_pi hKc
  have hb0 : ∀ i, BddAbove (Set.range fun y : Set.pi Set.univ K =>
      ‖portDeriv (halfDiff (G (θ 0))) y i‖) := by
    intro i
    obtain ⟨b, hb⟩ := (hK.image_of_continuousOn (hgc i).norm).bddAbove
    exact ⟨b, by rintro _ ⟨y, rfl⟩; exact hb ⟨y, y.2, rfl⟩⟩
  have hL1 : ∀ i, ∀ y ∈ Set.pi Set.univ K, ‖portDeriv (halfDiff (G (θ t))) y i‖ ≤
      Li (θ 0) i + B i * d := by
    intro i y hy
    have h1 := (convex_closedBall (θ 0) r).norm_image_sub_le_of_norm_fderiv_le
      (fun z hz => (hB i z hz y hy).1) (fun z hz => (hB i z hz y hy).2) hball0 hball
    have h2 : ‖portDeriv (halfDiff (G (θ 0))) y i‖ ≤ Li (θ 0) i := le_ciSup (hb0 i) ⟨y, hy⟩
    have h3 := norm_le_norm_add_norm_sub' (portDeriv (halfDiff (G (θ t))) y i)
      (portDeriv (halfDiff (G (θ 0))) y i)
    have h4 : B i * ‖θ t - θ 0‖ ≤ B i * d := mul_le_mul_of_nonneg_left htd (hB0 i)
    linarith
  have hb1 : ∀ i, BddAbove (Set.range fun y : Set.pi Set.univ K =>
      ‖portDeriv (halfDiff (G (θ t))) y i‖) := fun i =>
    ⟨_, by rintro _ ⟨y, rfl⟩; exact hL1 i y y.2⟩
  have hLi : ∀ i, Li (θ t) i ≤ Li (θ 0) i + B i * d := fun i => ciSup_le fun y => hL1 i y y.2
  have hLi0 : ∀ z i, 0 ≤ Li z i := fun z i => Real.iSup_nonneg fun y => norm_nonneg _
  have hle : ∀ i, ∀ y ∈ Set.pi Set.univ K, ‖portDeriv (halfDiff (G (θ t))) y i‖ ≤ Li (θ t) i :=
    fun i y hy => le_ciSup (hb1 i) ⟨y, hy⟩
  have hmax := (hΔ _ hball).2.trans htD
  have hph : max (TwoStep.Δ₁ L (θ t)) (TwoStep.Δ₂ L (θ t)) < TwoStep.phi s :=
    lt_of_mul_lt_mul_left (hmax.trans_lt hDs) hω.le
  refine ⟨t, ht0, ht1, htd, htD, (le_max_left _ _).trans_lt hph, (le_max_right _ _).trans_lt hph, ?_, ?_⟩
  · exact
      { c_nonneg := hLi0 _
        R_nonneg := fun i => Real.sqrt_nonneg _
        deviation := fun i => by rw [Real.sq_sqrt (varOf_nonneg _)]
        natural := fun x x' => port_lipschitz _ hKv (hgd _ hball) _ (fun y hy i => hle i y hy)
          (fun i _ => hWK _ hball x i) (fun i _ => hWK _ hball x' i)
        changed := fun x x' => port_lipschitz _ hKv (hgd _ hball) _ (fun y hy i => hle i y hy)
          (fun i _ => hWK' _ hball x i) (fun i _ => hWK' _ hball x' i) }
  · refine lt_of_le_of_lt (parameter_cut_upper _ _ _ _ A B d hLi hRi (fun i => Real.sqrt_nonneg _)
      fun i => (hLi0 _ i).trans (hLi i)) hF

/-- Theorem 550, items 2 and 3. Finite-time attainment of accuracy and sensitivity. On the language of two steps the
transformer of three blocks is trained by joint gradient steps on its natural loss `L.R` in a fixed positive definite
metric `P`. After a finite number of steps the errors of both predictions are below `0.0010` and the sensitivity of the
boundary is below `1.20`; hence `α₁, α > 0.9`, `j = α - β > 0.10627`, and all twelve signs are correct. The bypass is
available: at the same internal weights another output matrix `U` gives the same natural predictions with
`β = α`. -/
theorem finite_time_attainment_profile {ε : ℝ} (hε : 0 < ε) : ∃ (d : ℕ) (w : Fin 3 → ℕ)
    (θ₀ : ParSpace (Option TwoStep.Word) TwoStep.Word d 3 w)
    (P : ParSpace (Option TwoStep.Word) TwoStep.Word d 3 w →L[ℝ] ParSpace (Option TwoStep.Word) TwoStep.Word d 3 w)
    (n : ℕ), IsStepMetric P ∧
    let L := TwoStep.net hε d w
    let θ := gradSteps L.R P n θ₀
    (TwoStep.Δ₁ L θ < 0.0010 ∧ TwoStep.Δ₂ L θ < 0.0010 ∧
      TwoStep.ReadsThrough L θ (TwoStep.ports θ ε) (TwoStep.reader θ ε) ∧
      ∃ c R : Fin 3 × Fin 4 × Fin (d + 1) → ℝ, IsCut (Hi := fun _ => ℝ) (uniformWeight (Bool × Bool)) TwoStep.χ
        (halfDiff (TwoStep.reader θ ε)) (TwoStep.ports θ ε) c R ∧ ∑ i, c i * R i < 1.20) ∧
    (0.9 < TwoStep.α₁ L θ ∧ 0.9 < TwoStep.α₂ L θ ∧
      0.10627 < TwoStep.α₂ L θ - contrastOf (uniformWeight (Bool × Bool)) TwoStep.χ
        (halfDiff (TwoStep.reader θ ε)) (removed (uniformWeight (Bool × Bool)) TwoStep.χ (TwoStep.ports θ ε)) ∧
      (∀ s, 0 < TwoStep.χ s * TwoStep.Y₁ L θ s) ∧ ∀ s, 0 < TwoStep.τ s * TwoStep.Y₂ L θ s) ∧
    ∃ U : TwoStep.Word → Fin (d + 1) → ℝ,
      (∀ a, L.q (toPar (withOutput (asTheta θ) U)) (TwoStep.probe a) = L.q θ (TwoStep.probe a)) ∧
      TwoStep.betaCut (toPar (withOutput (asTheta θ) U)) ε = TwoStep.α₂ L (toPar (withOutput (asTheta θ) U)) := by
  obtain ⟨d, w, θ₀, θ₁, U, U', a, i, ha, hdir, hc, -, hU, hoff, -, hU', hoff'⟩ := TwoStep.exists_acquired hε
  obtain ⟨P, hP, hstep, -⟩ := step_to ((TwoStep.net_loss hε d w).contDiff hε) hdir
  refine ⟨d, w, toPar (withOutput θ₀ 0), P, 1, hP, ?_⟩
  intro L θ
  have hθ : θ = toPar (withOutput θ₁ U) := hstep
  rw [hθ]
  obtain ⟨c, R, hC, hCR⟩ := TwoStep.cut_value hε (θ := toPar (withOutput θ₁ U)) hU hoff ha hc
  have hv := TwoStep.Δ_value hε (θ := toPar (withOutput θ₁ U)) hU
  have hβ : TwoStep.betaCut (toPar (withOutput θ₁ U)) ε = 0 := by
    unfold TwoStep.betaCut
    have h1 : ∀ s, (transformer ε (asTheta (toPar (withOutput θ₁ U)))).responseOff TwoStep.table TwoStep.χ s = 0 := hoff
    simp only [h1, TwoStep.ratio_zero, mul_zero, Finset.sum_const_zero, zero_div]
  refine ⟨⟨hv.1, hv.2, TwoStep.reads_through _ hε, c, R, hC, by rw [hCR]; norm_num⟩, ⟨?_, ?_, ?_, fun s => ?_,
    fun s => ?_⟩, U', fun a => ?_, ?_⟩
  · rw [TwoStep.α₁_value hε (θ := toPar (withOutput θ₁ U)) hU]
    norm_num
  · rw [TwoStep.α₂_value hε (θ := toPar (withOutput θ₁ U)) hU]
    norm_num
  · rw [← TwoStep.betaCut_eq, hβ, TwoStep.α₂_value hε (θ := toPar (withOutput θ₁ U)) hU]
    norm_num
  · rw [TwoStep.Y₁_value hε (θ := toPar (withOutput θ₁ U)) hU, ← pow_two, TwoStep.χ_sq]
    exact one_pos
  · rw [TwoStep.Y₂_value hε (θ := toPar (withOutput θ₁ U)) hU, ← pow_two, TwoStep.τ_sq]
    exact one_pos
  · exact (TwoStep.q_probe hε (θ := toPar (withOutput θ₁ U')) hU' a).trans
      (TwoStep.q_probe hε (θ := toPar (withOutput θ₁ U)) hU a).symm
  · refine Eq.trans ?_ (TwoStep.α₂_value hε (θ := toPar (withOutput θ₁ U')) hU').symm
    show TwoStep.betaCut (toPar (withOutput θ₁ U')) ε = 1
    unfold TwoStep.betaCut
    have h1 : ∀ s, TwoStep.ratio ((transformer ε (asTheta (toPar (withOutput θ₁ U')))).responseOff
        TwoStep.table TwoStep.χ s) = TwoStep.τ s := fun s => by
      rw [show (transformer ε (asTheta (toPar (withOutput θ₁ U')))).responseOff TwoStep.table TwoStep.χ s =
        TwoStep.logits (TwoStep.tok (TwoStep.probe (Sum.inr s))) from hoff' s]
      unfold TwoStep.ratio
      rw [TwoStep.softmax_probe, TwoStep.τ_eq]
      exact TwoStep.rowLaw_ratio (Sum.inr s)
    simp only [h1, ← pow_two, TwoStep.τ_sq]
    norm_num

/-! ### Theorem 552. Equal scales of the paths -/

/-- Theorem 552. Equal scales of the paths. For open sets `𝒰` of initial parameters and `𝒲` of step matrices, which
contains a positive definite one, a fixed number `n` of joint gradient steps on the natural loss changes every
parameter and gives the inequalities for `α₁`, `α`, `β` and `β_e`, a probability above `1/2` of the preferred word on
all twelve probes, and the growth of the coefficient `E[χ h(x₁)]` of the marked message from below `d_h/4` to above
`3 d_h/4`; the set `𝒰` contains a start with the zero coefficient. -/
theorem equal_scales_of_the_paths {ε : ℝ} (hε : 0 < ε) : ∃ (d : ℕ) (w : Fin 3 → ℕ) (n : ℕ)
    (𝒰 : Set (ParSpace (Option TwoStep.Word) TwoStep.Word d 3 w))
    (𝒲 : Set (ParSpace (Option TwoStep.Word) TwoStep.Word d 3 w →L[ℝ]
      ParSpace (Option TwoStep.Word) TwoStep.Word d 3 w)) (dh : ℝ) (i : Fin (d + 1)),
    IsOpen 𝒰 ∧ IsOpen 𝒲 ∧ (∃ P ∈ 𝒲, IsStepMetric P) ∧ 0 < dh ∧ (∃ θ ∈ 𝒰, TwoStep.markCoef θ ε i = 0) ∧
    ∀ θ₀ ∈ 𝒰, ∀ P ∈ 𝒲,
      let L := TwoStep.net hε d w
      let θ := gradSteps L.R P n θ₀
      (∀ s, θ s ≠ θ₀ s) ∧
      (9 / 10 < TwoStep.α₁ L θ ∧ 9 / 10 < TwoStep.α₂ L θ ∧ |TwoStep.betaCut θ ε| < 1 / 4 ∧
        |TwoStep.betaEarly θ ε - TwoStep.betaCut θ ε| < 1 / 16) ∧
      (∀ a, 1 / 2 < L.q θ (TwoStep.probe a) (TwoStep.preferred a)) ∧
      |TwoStep.markCoef θ₀ ε i| < dh / 4 ∧ 3 * dh / 4 < |TwoStep.markCoef θ ε i| := by
  obtain ⟨d, w, θ₀, θ₁, U, -, a, i, ha, hdir, hc, hc0, hU, hoff, hearly, -, -⟩ := TwoStep.exists_acquired hε
  obtain ⟨x, hx⟩ : ∃ x : ParSpace (Option TwoStep.Word) TwoStep.Word d 3 w, x = toPar (withOutput θ₀ 0) := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y : ParSpace (Option TwoStep.Word) TwoStep.Word d 3 w, y = toPar (withOutput θ₁ U) := ⟨_, rfl⟩
  have hU1 : ∀ p ∈ TwoStep.visited, (transformer ε (asTheta y)).response p = TwoStep.logits p := by
    rw [hy]
    exact hU
  have h0 : TwoStep.markCoef x ε i = 0 := by
    unfold TwoStep.markCoef
    have h1 : ∀ s, (transformer ε (asTheta x)).sent (TwoStep.tok (TwoStep.x₁ s)) 2 3 i = 0 := by
      rw [hx]
      exact hc0
    simp only [h1, mul_zero, Finset.sum_const_zero, zero_div]
  have h1 : TwoStep.markCoef y ε i = a := by
    unfold TwoStep.markCoef
    have h1 : ∀ s, TwoStep.χ s * (transformer ε (asTheta y)).sent (TwoStep.tok (TwoStep.x₁ s)) 2 3 i = a := by
      intro s
      have h2 : (transformer ε (asTheta y)).sent (TwoStep.tok (TwoStep.x₁ s)) 2 3 i = a * TwoStep.χ s := by
        rw [hy]
        exact hc s
      rw [h2, mul_left_comm, ← pow_two, TwoStep.χ_sq, mul_one]
    simp only [h1]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, TwoStep.card_four]
    ring
  have h2 : TwoStep.betaCut y ε = 0 := by
    unfold TwoStep.betaCut
    have h2 : ∀ s, (transformer ε (asTheta y)).responseOff TwoStep.table TwoStep.χ s = 0 := by
      rw [hy]
      exact hoff
    simp only [h2, TwoStep.ratio_zero, mul_zero, Finset.sum_const_zero, zero_div]
  have h3 : TwoStep.betaEarly y ε = 0 := by
    unfold TwoStep.betaEarly
    have h2 : ∀ s, (transformer ε (asTheta y)).responseEarly TwoStep.table TwoStep.χ 1 s = 0 := by
      rw [hy]
      exact hearly
    simp only [h2, TwoStep.ratio_zero, mul_zero, Finset.sum_const_zero, zero_div]
  have hS₀ : IsOpen {θ : ParSpace (Option TwoStep.Word) TwoStep.Word d 3 w | |TwoStep.markCoef θ ε i| < a / 4} :=
    isOpen_lt (TwoStep.markCoef_continuous hε i).abs continuous_const
  have hS : IsOpen {θ : ParSpace (Option TwoStep.Word) TwoStep.Word d 3 w |
      (9 / 10 < TwoStep.α₁ (TwoStep.net hε d w) θ ∧ 9 / 10 < TwoStep.α₂ (TwoStep.net hε d w) θ ∧
        |TwoStep.betaCut θ ε| < 1 / 4 ∧ |TwoStep.betaEarly θ ε - TwoStep.betaCut θ ε| < 1 / 16) ∧
      (∀ a, 1 / 2 < (TwoStep.net hε d w).q θ (TwoStep.probe a) (TwoStep.preferred a)) ∧
      3 * a / 4 < |TwoStep.markCoef θ ε i|} := by
    refine IsOpen.inter ?_ (IsOpen.inter ?_ ?_)
    · exact (isOpen_lt continuous_const (TwoStep.alpha₁_continuous hε)).inter
        ((isOpen_lt continuous_const (TwoStep.alpha₂_continuous hε)).inter
          ((isOpen_lt (TwoStep.betaCut_continuous hε).abs continuous_const).inter
            (isOpen_lt ((TwoStep.betaEarly_continuous hε).sub (TwoStep.betaCut_continuous hε)).abs
              continuous_const)))
    · show IsOpen {θ | ∀ a, 1 / 2 < (TwoStep.net hε d w).q θ (TwoStep.probe a) (TwoStep.preferred a)}
      rw [Set.setOf_forall]
      exact isOpen_iInter_of_finite fun b => isOpen_lt continuous_const
        (softmax_continuous (TwoStep.resp_continuous hε (TwoStep.tok (TwoStep.probe b))) (TwoStep.preferred b))
    · exact isOpen_lt continuous_const (TwoStep.markCoef_continuous hε i).abs
  rw [← hx, ← hy] at hdir
  obtain ⟨P, 𝒰, 𝒲, hP, h𝒰, h𝒲, hx𝒰, hP𝒲, hstep⟩ := step_open ((TwoStep.net_loss hε d w).contDiff hε) hdir hS₀
    (by show |TwoStep.markCoef x ε i| < a / 4
        rw [h0, abs_zero]
        positivity) hS
    ⟨⟨by rw [TwoStep.α₁_value hε hU1]; norm_num, by rw [TwoStep.α₂_value hε hU1]; norm_num, by
        rw [h2, abs_zero]; norm_num, by rw [h2, h3, sub_zero, abs_zero]; norm_num⟩, fun b => by
        rw [TwoStep.q_probe hε hU1]; exact TwoStep.rowLaw_preferred b, by
        rw [h1, abs_of_pos ha]; linarith⟩
  refine ⟨d, w, 1, 𝒰, 𝒲, a, i, h𝒰, h𝒲, ⟨P, hP𝒲, hP⟩, ha, ⟨x, hx𝒰, h0⟩, fun θ hθ P' hP' => ?_⟩
  obtain ⟨k1, ⟨k2, k3, k4⟩, k5⟩ := hstep θ hθ P' hP'
  exact ⟨k5, k2, k3, k1, k4⟩

/-! ### Definition 553. Rectangular table of prefixes -/

/- Definition 553: `RectTable` in `Section09/Lemmas/Reading.lean`. -/

/-! ### Theorem 554. Share of direct reading -/

/-- Theorem 554. Share of direct reading. `T.upperLoss κ w` is the loss of the upper output
`Y_{x,c} = A_c (1, h_x) + κ d_{x,c}` for `h = h^*` with the visit weights `w`, `T.bypass κ` is
`B_* = κ² (H_* H_*^* + κ² I)⁻¹ T`, `T.betaStar κ` is `β_*`. -/
theorem share_of_direct_reading {U V C S R Y : Type*} [Fintype U] [Fintype V] [Fintype C] [Fintype Y]
    [Nonempty Y] [DecidableEq U] [DecidableEq V] (T : RectTable U V C S R Y) (κ : ℝ) (hκ : 0 < κ) :
    (∀ w : (U × V) × C → ℝ, (∀ p, 0 < w p) → ∀ u : ℝ → UpParam (U × V) C Y, u 0 = 0 →
        ContinuousOn u (Set.Ici 0) →
        (∀ t, 0 ≤ t → HasDerivWithinAt u (-gradient (T.upperLoss κ w) (u t)) (Set.Ici t) t) →
        Tendsto u atTop (𝓝 (T.minSolution κ))) ∧
      (∀ x c, upOut T.h κ (T.minSolution κ) (x, c) = T.t x c) ∧
      (∀ v : UpParam (U × V) C Y, (∀ x c, upOut T.h κ v (x, c) = T.t x c) → ‖T.minSolution κ‖ ≤ ‖v‖) ∧
      (∀ x c, κ • T.minSolution κ (Sum.inr x, c) = T.bypass κ x c) ∧
    ∀ lam : ℝ, IsLeast {μ : ℝ | 0 < μ ∧ ∃ v : U × V → ℝ, v ≠ 0 ∧ (gram T.h).mulVec v = μ • v} lam →
      (∃ q : Option Y → C → cenSpace Y, ∀ x c, T.t x c = ∑ i, feat T.h x i • q i c) →
      |T.betaStar κ| ≤ ‖T.ℓ‖ * (κ ^ 2 / (lam + κ ^ 2)) * RectTable.tableNorm T.t := by
  obtain ⟨Tt, hTt⟩ : ∃ Tt : UpTable (U × V) C Y,
    Tt = (WithLp.equiv 2 ((U × V) × C → cenSpace Y)).symm fun p => T.t p.1 p.2 := ⟨_, rfl⟩
  have hTp : ∀ p, Tt p = T.t p.1 p.2 := fun p => by rw [hTt]; rfl
  have hsol : upOut T.h κ (upAdj T.h κ (ridgeSol T.h κ T.t)) = Tt :=
    funext fun p => (upOut_minSol T.h hκ T.t p).trans (hTp p).symm
  refine ⟨fun w hw u h0 hc hd => ?_, fun x c => upOut_minSol T.h hκ T.t (x, c), fun v hv => ?_,
    T.minSolution_bypass κ, fun lam hlam hT => ?_⟩
  · refine flow_min_norm (upOut T.h κ) (upAdj T.h κ) (up_adjoint T.h κ) hsol (lossField w T.t)
      (lossField_monotone w hw T.t Tt hTp) u h0 hc fun t ht => ?_
    have h1 := hd t ht
    unfold RectTable.upperLoss at h1
    rw [upLoss_gradient T.h κ w _ (fun p => T.q_sum _) T.t (fun p => funext fun a =>
      natcanc_softmax_centeredLog _ (T.q_pos _) (T.q_sum _) a) (u t)] at h1
    exact h1
  · exact min_norm_le (upOut T.h κ) (upAdj T.h κ) (up_adjoint T.h κ) hsol
      (funext fun p => (hv p.1 p.2).trans (hTp p).symm)
  · rw [T.betaStar_eq, mul_assoc]
    exact (T.contrast_le _).trans (mul_le_mul_of_nonneg_left (T.bypass_norm hκ hlam hT) (norm_nonneg _))

/-! ### Theorem 555. Finite acquisition of the code -/

set_option maxHeartbeats 1600000 in
/-- Theorem 555. Finite acquisition of the code. `P` is the finite set of visited prefixes, `ω` their positive weights
and `q` their target laws, equal to the lower law at `x₁` and to the upper law at `x₂`; the transformer is trained by
joint gradient steps on the excess risk of `P`. For every tolerance `η` there are open sets of initial parameters and
of step matrices for which a finite number of steps makes the errors on all prefixes smaller than `η`, and the
contrast `α` of the upper responses satisfies the strict strengthened sign both after the removal at the boundary and
after the early removal. -/
theorem finite_acquisition_of_the_code {A U V C Y : Type} {S R : Type*} [Fintype A] [DecidableEq A] [Fintype U]
    [Fintype V] [DecidableEq U] [DecidableEq V] [Nonempty U] [Nonempty V] [Fintype C] [Nonempty C] [Fintype Y]
    [Nonempty Y] (T : RectTable U V C S R Y) (κ : ℝ) (_hκ : 0 < κ) (_hα : 0 < T.alphaStar / 2 - |T.betaStar κ|)
    (𝒬 : RectPrefixes A U V C) (P : Finset (List A)) (hP : ∀ p ∈ P, Admissible 𝒬.bos p)
    (hP₁ : ∀ x, 𝒬.x₁ x ∈ P) (hP₂ : ∀ p, 𝒬.x₂ p ∈ P) (ω : List A → ℝ) (hω : ∀ p ∈ P, 0 < ω p) (q : List A → Y → ℝ)
    (hq : ∀ p ∈ P, ∀ y, 0 < q p y) (hq1 : ∀ p ∈ P, ∑ y, q p y = 1) (hq₁ : ∀ x, q (𝒬.x₁ x) = T.p (T.cls x))
    (hq₂ : ∀ p, q (𝒬.x₂ p) = T.q (T.F (T.cls p.1) p.2)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (d : ℕ) (w : Fin 3 → ℕ), ∀ η : ℝ, 0 < η → ∃ (n : ℕ) (𝒰 : Set (ParSpace A Y d 3 w))
      (𝒲 : Set (ParSpace A Y d 3 w →L[ℝ] ParSpace A Y d 3 w)), IsOpen 𝒰 ∧ 𝒰.Nonempty ∧ IsOpen 𝒲 ∧
      (∃ M ∈ 𝒲, IsStepMetric M) ∧ ∀ θ₀ ∈ 𝒰, ∀ M ∈ 𝒲,
        let N := transformer ε (asTheta (gradSteps (excessRisk ε P ω q) M n θ₀))
        let α := T.contrast fun x c => cenLog (softmax (N.response (𝒬.x₂ (x, c))))
        (∀ p ∈ P, ∀ y, |softmax (N.response p) y - q p y| < η) ∧
        |T.contrast fun x c => cenLog (softmax (N.responseOff 𝒬 T.ξ (x, c)))| < α / 2 ∧
        |T.contrast fun x c => cenLog (softmax (N.responseEarly 𝒬 T.ξ 1 (x, c)))| < α / 2 := by
  classical
  obtain ⟨d, w, θ₀, θ₁, hA⟩ := exists_acquire (O := Y) 𝒬 T.ξ T.ξ_left T.ξ_right T.ξ_unit P hP hP₂ hε
  obtain ⟨S', hS'⟩ : ∃ S' : List A → Y → ℝ, S' = fun p => if p.length ≤ 𝒬.m then fun y => Real.log (q p y) else 0 :=
    ⟨_, rfl⟩
  obtain ⟨Um, hU, hoff, hearly, hU0⟩ := hA.table (fun p y => Real.log (q p y)) S'
  have hS2 : ∀ p, S' (𝒬.x₂ p) = 0 := fun p => by
    rw [hS']
    refine if_neg ?_
    show ¬(𝒬.x₁ p.1 ++ 𝒬.t p.2).length ≤ 𝒬.m
    have := List.length_pos_iff.2 (𝒬.t_ne p.2)
    rw [List.length_append, 𝒬.len]
    omega
  have hS3 : ∀ p, S' p = (fun y => Real.log (q p y)) ∨ S' p = 0 := fun p => by
    rw [hS']
    by_cases h : p.length ≤ 𝒬.m
    · exact Or.inl (if_pos h)
    · exact Or.inr (if_neg h)
  have hsoft : ∀ p ∈ P, softmax (fun y => Real.log (q p y)) = q p := fun p hp => softmax_log (hq p hp) (hq1 p hp)
  -- the natural loss
  have hloss : IsNaturalLoss (d := d) (w := w) ε (excessRisk ε P ω q) (fun i : P × Y => ω i.1 * q i.1 i.2)
      (fun i => i.1.1) fun i => i.2 := by
    refine ⟨fun i => mul_nonneg (hω _ i.1.2).le (hq _ i.1.2 _).le,
      ∑ p : P, ω p * ∑ y, q p y * Real.log (q p y), fun θ => ?_⟩
    unfold excessRisk
    rw [← Finset.sum_coe_sort P, Fintype.sum_prod_type, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [finiteKL_eq_log _ _ (natcanc_softmax_pos _) (by rw [hq1 _ p.2, natcanc_sum_softmax]), Finset.mul_sum,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun y _ => by ring
  -- the loss at the initial internal weights
  have hY : (0 : ℝ) < Fintype.card Y := Nat.cast_pos.2 Fintype.card_pos
  have hzero : ∀ y, -Real.log (softmax (0 : Y → ℝ) y) = Real.log (Fintype.card Y) := fun y => by
    rw [natcanc_log_softmax]
    simp only [Pi.zero_apply, Real.exp_zero, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, zero_sub,
      neg_neg]
  have hent : ∀ p ∈ P, ∑ y, q p y * -Real.log (softmax (fun y => Real.log (q p y)) y) =
      Real.log (Fintype.card Y) - finiteKL (q p) fun _ => (Fintype.card Y : ℝ)⁻¹ := by
    intro p hp
    rw [finiteKL_eq_log _ _ (fun _ => inv_pos.2 hY) (by
      rw [hq1 p hp, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ hY.ne'])]
    simp only [hsoft p hp, Real.log_inv, mul_sub, mul_neg, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
    rw [← Finset.sum_mul, hq1 p hp]
    ring
  have hle : ∀ p ∈ P, ∑ y, q p y * -Real.log (softmax ((transformer ε (withOutput θ₀ Um)).response p) y) ≤
      Real.log (Fintype.card Y) := by
    intro p hp
    have h1 : ∑ y, q p y * -Real.log (softmax (fun y => Real.log (q p y)) y) ≤ Real.log (Fintype.card Y) := by
      rw [hent p hp]
      have h2 : 0 ≤ finiteKL (q p) fun _ : Y => (Fintype.card Y : ℝ)⁻¹ :=
        Finset.sum_nonneg fun y _ => mul_nonneg (inv_pos.2 hY).le
          (InformationTheory.klFun_nonneg (div_nonneg (hq p hp y).le (inv_pos.2 hY).le))
      linarith
    rcases hU0 p hp with h | h
    · rw [h]
      exact h1
    · rcases hS3 p with h' | h'
      · rw [h, h']
        exact h1
      · rw [h, h']
        simp only [hzero]
        rw [← Finset.sum_mul, hq1 p hp, one_mul]
  -- one of the lower laws is not uniform
  obtain ⟨x, hx⟩ : ∃ x, T.p (T.cls x) ≠ fun _ => (Fintype.card Y : ℝ)⁻¹ := by
    by_contra hcon
    push_neg at hcon
    obtain ⟨f, hf⟩ := T.ξ_class
    obtain ⟨u₀⟩ := ‹Nonempty U›
    obtain ⟨v₀⟩ := ‹Nonempty V›
    have h1 : ∀ x, T.ξ x = T.ξ (u₀, v₀) := fun x => by
      rw [hf, hf, T.lower_sep ((hcon x).trans (hcon (u₀, v₀)).symm)]
    have h2 := T.ξ_left u₀
    rw [Finset.sum_congr rfl fun v _ => h1 (u₀, v), Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h2
    have h3 : T.ξ (u₀, v₀) = 0 := (mul_eq_zero.1 h2).resolve_left (Nat.cast_ne_zero.2 Fintype.card_ne_zero)
    have h4 := T.ξ_unit
    rw [Finset.sum_congr rfl fun x _ => by rw [h1 x, h3]] at h4
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Finset.sum_const_zero] at h4
    exact T.card_pos.1.ne h4
  have hlt : ∑ y, q (𝒬.x₁ x) y * -Real.log (softmax ((transformer ε (withOutput θ₀ Um)).response (𝒬.x₁ x)) y) <
      Real.log (Fintype.card Y) := by
    have h1 : (transformer ε (withOutput θ₀ Um)).response (𝒬.x₁ x) = fun y => Real.log (q (𝒬.x₁ x) y) := by
      rcases hU0 _ (hP₁ x) with h | h
      · exact h
      · rw [h, hS']
        exact if_pos (𝒬.len x).le
    rw [h1, hent _ (hP₁ x)]
    have h2 := finite_pinsker (q (𝒬.x₁ x)) (fun _ : Y => (Fintype.card Y : ℝ)⁻¹) (fun y => (hq _ (hP₁ x) y).le)
      (fun _ => inv_pos.2 hY) (hq1 _ (hP₁ x)) (by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ hY.ne'])
    have h3 : 0 < totalVariation (q (𝒬.x₁ x)) fun _ : Y => (Fintype.card Y : ℝ)⁻¹ := by
      obtain ⟨y, hy⟩ := Function.ne_iff.1 hx
      refine div_pos (Finset.sum_pos' (fun _ _ => abs_nonneg _) ⟨y, Finset.mem_univ _, abs_pos.2 ?_⟩) two_pos
      rw [hq₁]
      exact sub_ne_zero.2 hy
    have h4 := pow_pos h3 2
    linarith
  have hdir := descent_direction hε hloss θ₀ θ₁ Um (by
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    have h1 : ∀ p : P, ∑ y, ω p * q p y * Real.log (Fintype.card Y) = ω p * Real.log (Fintype.card Y) := fun p => by
      rw [← Finset.sum_mul, ← Finset.mul_sum, hq1 _ p.2, mul_one]
    have h2 : ∀ p : P, ∑ y, ω p * q p y * -Real.log (softmax ((transformer ε (withOutput θ₀ Um)).response p) y) =
        ω p * ∑ y, q p y * -Real.log (softmax ((transformer ε (withOutput θ₀ Um)).response p) y) := fun p => by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun y _ => mul_assoc _ _ _
    refine lt_of_eq_of_lt (Finset.sum_congr rfl fun p _ => h2 p)
      (lt_of_lt_of_eq ?_ (Finset.sum_congr rfl fun p _ => (h1 p).symm))
    exact Finset.sum_lt_sum (fun p _ => mul_le_mul_of_nonneg_left (hle _ p.2) (hω _ p.2).le)
      ⟨⟨_, hP₁ x⟩, Finset.mem_univ _, mul_lt_mul_of_pos_left hlt (hω _ (hP₁ x))⟩)
  -- the contrasts at the point after the step
  obtain ⟨y, hy⟩ : ∃ y : ParSpace A Y d 3 w, y = toPar (withOutput θ₁ Um) := ⟨_, rfl⟩
  have hU1 : ∀ p ∈ P, softmax ((transformer ε (asTheta y)).response p) = q p := fun p hp => by
    rw [hy, show (transformer ε (asTheta (toPar (withOutput θ₁ Um)))).response p = _ from hU p hp]
    exact hsoft p hp
  have hα1 : (T.contrast fun x c => cenLog (softmax ((transformer ε (asTheta y)).response (𝒬.x₂ (x, c))))) =
      T.alphaStar := by
    unfold RectTable.alphaStar RectTable.t
    congr 1
    funext x c
    rw [hU1 _ (hP₂ _), hq₂]
  have hcz : cenLog (softmax (0 : Y → ℝ)) = 0 := by
    refine Subtype.ext (funext fun b => ?_)
    show centeredLog (softmax (0 : Y → ℝ)) b = 0
    rw [Cyclic.centeredLog_softmax _ (by simp)]
    rfl
  have hoffz : ∀ F : (U × V) × C → Y → ℝ, (∀ p, F p = if T.ξ p.1 = 0 then fun y => Real.log (q (𝒬.x₂ p) y) else
      S' (𝒬.x₂ p)) → (T.contrast fun x c => cenLog (softmax (F (x, c)))) = 0 := by
    intro F hF
    unfold RectTable.contrast
    rw [Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun c _ => ?_, zero_div]
    by_cases h : T.ξ x = 0
    · rw [h, zero_mul, zero_mul]
    · beta_reduce
      rw [hF, if_neg h, hS2, hcz, Submodule.coe_zero, map_zero, mul_zero]
  have hβ1 : (T.contrast fun x c => cenLog (softmax ((transformer ε (asTheta y)).responseOff 𝒬 T.ξ (x, c)))) = 0 :=
    hoffz _ (by rw [hy]; exact hoff)
  have hβ2 : (T.contrast fun x c => cenLog (softmax ((transformer ε (asTheta y)).responseEarly 𝒬 T.ξ 1 (x, c)))) = 0 :=
    hoffz _ (by rw [hy]; exact hearly)
  have hα0 : 0 < T.alphaStar := T.alpha_pos
  -- continuity
  have hcont : ∀ F : ParSpace A Y d 3 w → (U × V) × C → Y → ℝ, (∀ p b, Continuous fun θ => F θ p b) →
      Continuous fun θ => T.contrast fun x c => cenLog (softmax (F θ (x, c))) := by
    intro F hF
    refine Continuous.div_const (continuous_finset_sum _ fun x _ => continuous_finset_sum _ fun c _ =>
      continuous_const.mul (T.ℓ.continuous.comp ?_)) _
    refine ((contDiff_euclidean (𝕜 := ℝ) (n := 0)).2 fun b => contDiff_zero.2 ?_).continuous
    show Continuous fun θ => Real.log (softmax (F θ (x, c)) b) -
      (∑ b', Real.log (softmax (F θ (x, c)) b')) / Fintype.card Y
    exact (logp_continuous (hF (x, c)) b).sub
      ((continuous_finset_sum _ fun b' _ => logp_continuous (hF (x, c)) b').div_const _)
  have hresp : ∀ p b, Continuous fun θ : ParSpace A Y d 3 w => (transformer ε (asTheta θ)).response p b := fun p b =>
    (response_contDiff (n := 0) hε coord_contDiff p b).continuous
  have hc1 := hcont (fun θ p => (transformer ε (asTheta θ)).response (𝒬.x₂ p)) fun p b => hresp _ b
  have hc2 := hcont (fun θ p => (transformer ε (asTheta θ)).responseOff 𝒬 T.ξ p) fun p b =>
    (responseOff_contDiff (n := 0) 𝒬 T.ξ hε coord_contDiff p b).continuous
  have hc3 := hcont (fun θ p => (transformer ε (asTheta θ)).responseEarly 𝒬 T.ξ 1 p) fun p b =>
    (responseEarly_contDiff (n := 0) 𝒬 T.ξ hε coord_contDiff 1 p b).continuous
  refine ⟨d, w, fun η hη => ?_⟩
  have hS : IsOpen {θ : ParSpace A Y d 3 w | (∀ i : P × Y,
      |softmax ((transformer ε (asTheta θ)).response i.1) i.2 - q i.1 i.2| < η) ∧
      |T.contrast fun x c => cenLog (softmax ((transformer ε (asTheta θ)).responseOff 𝒬 T.ξ (x, c)))| <
        (T.contrast fun x c => cenLog (softmax ((transformer ε (asTheta θ)).response (𝒬.x₂ (x, c))))) / 2 ∧
      |T.contrast fun x c => cenLog (softmax ((transformer ε (asTheta θ)).responseEarly 𝒬 T.ξ 1 (x, c)))| <
        (T.contrast fun x c => cenLog (softmax ((transformer ε (asTheta θ)).response (𝒬.x₂ (x, c))))) / 2} := by
    refine IsOpen.inter ?_ ((isOpen_lt hc2.abs (hc1.div_const 2)).inter (isOpen_lt hc3.abs (hc1.div_const 2)))
    show IsOpen {θ : ParSpace A Y d 3 w | ∀ i : P × Y,
      |softmax ((transformer ε (asTheta θ)).response i.1) i.2 - q i.1 i.2| < η}
    rw [Set.setOf_forall]
    exact isOpen_iInter_of_finite fun i =>
      isOpen_lt ((softmax_continuous (hresp i.1) i.2).sub continuous_const).abs continuous_const
  rw [← hy] at hdir
  obtain ⟨M, 𝒰, 𝒲, hM, h𝒰, h𝒲, hx𝒰, hM𝒲, hstep⟩ := step_open (hloss.contDiff hε) hdir isOpen_univ
    (Set.mem_univ _) hS ⟨fun i => by rw [hU1 _ i.1.2, sub_self, abs_zero]; exact hη, by
      rw [hβ1, hα1, abs_zero]; exact half_pos hα0, by rw [hβ2, hα1, abs_zero]; exact half_pos hα0⟩
  refine ⟨1, 𝒰, 𝒲, h𝒰, ⟨_, hx𝒰⟩, h𝒲, ⟨M, hM𝒲, hM⟩, fun θ hθ M' hM' => ?_⟩
  obtain ⟨-, ⟨k1, k2, k3⟩, -⟩ := hstep θ hθ M' hM'
  exact ⟨fun p hp b => k1 (⟨p, hp⟩, b), k2, k3⟩

/-! ### Corollary 556. Any finite number of classes -/

/-- Corollary 556. Any finite number of classes. The upper logits are the target logits of the cyclic task of
Theorem 541; for `κ = d = 1` the condition `α_*/2 - |β_*| > 0` of Theorem 555 holds. -/
theorem any_number_of_classes (k : ℕ) [NeZero k] (hk : 2 ≤ k) (d : ℝ) (hd : 0 < d) :
    ∃ T : RectTable (ZMod k) (ZMod k) (ZMod k) (ZMod k) (ZMod k) (ZMod k),
      (∀ u v, T.cls (u, v) = u + v) ∧ (∀ x c i, cval (T.t x c) i = Cyclic.target k d (x, c) i) ∧
      T.alphaStar = d / k ∧
      (∀ κ : ℝ, 0 < κ → T.betaStar κ / T.alphaStar = κ ^ 2 / (k * d ^ 2 + κ ^ 2)) ∧
      (d = 1 → 0 < T.alphaStar / 2 - |T.betaStar 1|) := by
  have hk0 := Cyclic.k_pos (k := k)
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have ha := Cyclic.rect_alpha hk hd
  have ha0 : 0 < (Cyclic.rectTable hk hd).alphaStar := by rw [ha]; positivity
  refine ⟨Cyclic.rectTable hk hd, fun u v => rfl, fun x c i => congrFun (Cyclic.rect_t hk hd x c) i, ha,
    fun κ hκ => ?_, fun h1 => ?_⟩
  · rw [Cyclic.rect_beta hk hd hκ, mul_div_assoc, div_self ha0.ne', mul_one]
  · have h2 := Cyclic.rect_beta hk hd one_pos
    have h3 : (0 : ℝ) ≤ 1 ^ 2 / (k * d ^ 2 + 1 ^ 2) := by positivity
    rw [h2, abs_of_nonneg (mul_nonneg h3 ha0.le)]
    refine cyclic_class_reserve k d 1 _ hk0 hd ha0 ?_
    rw [h1]
    linarith

end
end LTIntRelease.LTInt.Ch5
