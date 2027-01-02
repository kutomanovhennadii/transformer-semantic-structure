/- Chapter 8, Section 8.13 of the paper: "The Accommodation Homomorphism".
Definition 794, Proposition 798. -/
import LTIntRelease.Chapter08.Section13.Lemmas

namespace LTIntRelease.LTInt.Ch8
open Finset P04 Ch5 Ch6 Filter Topology
noncomputable section
universe u v w x y z s

/-! ### Definition 794. Accommodation homomorphism -/

namespace TracedExecution
variable {Q : Type u} {A : LanguageAlgebra.{u, v, w, x, y} Q} {C : TrialCatalog.{z}}
  {Θ : Type s} {X : CatalogExecution C Θ} {θ : ℕ → Θ} (P : TracedExecution A X θ)

/- Definition 794: `IsAccommodationHomomorphism` in `Section13/Definitions.lean`. -/

end TracedExecution

/-! ### Proposition 798. Functional defect along the training trajectory -/

/-- Proposition 798. Functional defect along the training trajectory. -/
theorem functional_defect_along_training :
    -- 1 and 2. the estimate at each step and the upper limit
    (∀ (G : ℕ → PriceGroup.{u, v}) (c κ α : ℝ), 0 ≤ c → 0 ≤ κ → 0 ≤ α → α < 1 →
      (∀ t, (G t).M.c ≤ c ∧ spectralConstant (G t).T.H (G t).lam ≤ κ ∧ (G t).T.H.α ≤ α) →
      (∀ t, 0 ≤ (G t).T.cost - (G t).T.a ∧
        Real.sqrt (G t).M.group.rawDefect ≤ Real.sqrt (2 * c * (G t).M.group.risk) +
          Real.sqrt κ / (1 - α) * ((G t).T.cost - (G t).T.a)) ∧
      ∀ d ξs : ℝ, 0 ≤ d → Tendsto (fun t => (G t).M.group.risk) atTop (𝓝 d) →
        limsup (fun t => (((G t).T.cost - (G t).T.a : ℝ) : EReal)) atTop ≤ (ξs : EReal) →
        limsup (fun t => ((G t).M.group.rawDefect : EReal)) atTop ≤
          (((Real.sqrt (2 * c * d) + Real.sqrt κ / (1 - α) * ξs) ^ 2 : ℝ) : EReal)) ∧
    -- 3 and 4. the change of the excess of the cost along the trajectory
    ∀ {Ω Tok : Type u} [Fintype Ω] [Fintype Tok] [DecidableEq Tok] {E : Type v}
      [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
      {X C : Type u} [Fintype X] [Fintype C]
      {V : Type v} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
      {W : Type w} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
      (T : JointState X C V W) (Z : E → X → V) (G : E → V → V → C → W)
      (LJ LR MZ MY : ℝ), 0 ≤ LJ → 0 ≤ LR → 0 ≤ MZ → 0 ≤ MY →
      ∀ (θ : ℕ → E) (l : ℕ),
        (∀ n, l ≤ n → ∀ z ∈ segment ℝ (θ n) (θ (n + 1)), ∀ z' ∈ segment ℝ (θ n) (θ (n + 1)),
          rowNorm T.μ (Z z - Z z') ≤ MZ * ‖z - z'‖ ∧
            tableNorm T.μ T.ν ((movedState T (Z z) (G z)).Y - (movedState T (Z z') (G z')).Y) ≤
              MY * ‖z - z'‖) →
        (∀ t, l ≤ t →
          |priceExcess (movedState T (Z (θ t)) (G (θ t))) LJ LR -
              priceExcess (movedState T (Z (θ l)) (G (θ l))) LJ LR| ≤
            ((LJ + LR) * MZ + MY) * ∑ n ∈ Ico l t, ‖θ (n + 1) - θ n‖) ∧
        ∀ (L : PredictionSetting Ω Tok E) (U : SemanticHierarchy Ω) {K₀ : TrialCatalog.{u}} {X₀ : CatalogExecution K₀ E}
          (N : NaturalReading L U X₀) (η cG d J K : ℝ) (D : Set E),
          AcquisitionComparison N η cG d J K D θ l → ∀ t, l ≤ t →
            priceExcess (movedState T (Z (θ t)) (G (θ t))) LJ LR ≤
              priceExcess (movedState T (Z (θ l)) (G (θ l))) LJ LR +
                4 * ((LJ + LR) * MZ + MY) * Real.sqrt K * Real.sqrt (L.excess (θ l) - d) := by
  refine ⟨?_, ?_⟩
  · intro G c κ α hc hκ hα0 hα1 hb
    have hbase : ∀ t, 0 ≤ (G t).T.cost - (G t).T.a ∧
        Real.sqrt (G t).M.group.rawDefect ≤ Real.sqrt (2 * c * (G t).M.group.risk) +
          Real.sqrt κ / (1 - α) * ((G t).T.cost - (G t).T.a) := by
      intro t
      obtain ⟨hc', hκ', hα'⟩ := hb t
      obtain ⟨⟨hαG0, hαG1⟩, -, h3, -⟩ := joint_economic_gap (G t).T
      have hB : 0 ≤ (G t).T.B :=
        mul_nonneg (G t).T.LR_nonneg (Real.sqrt_nonneg _)
      have hcost : 0 ≤ (G t).T.cost - (G t).T.a := by
        nlinarith [mul_nonneg (sub_nonneg.2 hαG1.le) hB]
      refine ⟨hcost, ?_⟩
      have hsum := (summary_bound_by_groups.{u, v}).2.2.1.1 (G t)
      have hrisk : 0 ≤ (G t).M.group.risk :=
        Finset.sum_nonneg fun n _ => mul_nonneg ((G t).M.group.w_nonneg n)
          (observable_correspondence_kl_nonneg ((G t).M.group.law_P n).nonneg
            ((G t).M.group.law_Q n).nonneg)
      have h1 : Real.sqrt (2 * (G t).M.c * (G t).M.group.risk) ≤
          Real.sqrt (2 * c * (G t).M.group.risk) :=
        Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right (by linarith) hrisk)
      have hpos : 0 < 1 - α := by linarith
      have hposG : 0 < 1 - (G t).T.H.α := by linarith
      have hsk : Real.sqrt (spectralConstant (G t).T.H (G t).lam) ≤ Real.sqrt κ :=
        Real.sqrt_le_sqrt hκ'
      have hsk0 := Real.sqrt_nonneg (spectralConstant (G t).T.H (G t).lam)
      have hdiv : Real.sqrt (spectralConstant (G t).T.H (G t).lam) / (1 - (G t).T.H.α) ≤
          Real.sqrt κ / (1 - α) := by
        rw [div_le_iff₀ hposG, div_mul_eq_mul_div, le_div_iff₀ hpos]
        nlinarith [mul_le_mul_of_nonneg_left (show 1 - α ≤ 1 - (G t).T.H.α by linarith) hsk0,
          mul_le_mul_of_nonneg_right hsk hposG.le]
      have h2 : (G t).priceTerm ≤ Real.sqrt κ / (1 - α) * ((G t).T.cost - (G t).T.a) :=
        mul_le_mul_of_nonneg_right hdiv hcost
      linarith
    refine ⟨hbase, ?_⟩
    intro d ξs hd hrisk hlim
    have hk0 : 0 ≤ Real.sqrt κ / (1 - α) := div_nonneg (Real.sqrt_nonneg _) (by linarith)
    have hξs : 0 ≤ ξs := by
      have h0 : (0 : EReal) ≤ limsup (fun t => (((G t).T.cost - (G t).T.a : ℝ) : EReal)) atTop :=
        le_limsup_of_frequently_le'
          (Filter.Eventually.frequently (Filter.Eventually.of_forall fun t =>
            EReal.coe_nonneg.2 (hbase t).1))
      exact EReal.coe_nonneg.1 (h0.trans hlim)
    refine (Filter.limsup_le_iff (by isBoundedDefault) (by isBoundedDefault)).2 ?_
    intro y hy
    by_cases hyt : y = ⊤
    · subst hyt
      exact Filter.Eventually.of_forall fun t => EReal.coe_lt_top _
    have hyb : y ≠ ⊥ := (lt_of_le_of_lt bot_le hy).ne'
    lift y to ℝ using ⟨hyt, hyb⟩
    have hy' : (Real.sqrt (2 * c * d) + Real.sqrt κ / (1 - α) * ξs) ^ 2 < y :=
      EReal.coe_lt_coe_iff.1 hy
    have hcont : Tendsto (fun ε : ℝ =>
        (Real.sqrt (2 * c * d) + Real.sqrt κ / (1 - α) * (ξs + ε) + ε) ^ 2) (𝓝 0)
        (𝓝 ((Real.sqrt (2 * c * d) + Real.sqrt κ / (1 - α) * ξs) ^ 2)) := by
      have hct : Continuous fun ε : ℝ =>
          (Real.sqrt (2 * c * d) + Real.sqrt κ / (1 - α) * (ξs + ε) + ε) ^ 2 := by fun_prop
      simpa only [add_zero] using hct.tendsto 0
    obtain ⟨ε, hε0, hεy⟩ : ∃ ε : ℝ, 0 < ε ∧
        (Real.sqrt (2 * c * d) + Real.sqrt κ / (1 - α) * (ξs + ε) + ε) ^ 2 < y := by
      have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
          (Real.sqrt (2 * c * d) + Real.sqrt κ / (1 - α) * (ξs + ε) + ε) ^ 2 < y :=
        (hcont.mono_left nhdsWithin_le_nhds).eventually (eventually_lt_nhds hy')
      have hmem : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ∈ Set.Ioi (0 : ℝ) := eventually_mem_nhdsWithin
      obtain ⟨ε, h1, h2⟩ := (hev.and hmem).exists
      exact ⟨ε, h2, h1⟩
    have h1 : ∀ᶠ t in atTop, ((G t).T.cost - (G t).T.a) < ξs + ε := by
      have hlt : limsup (fun t => (((G t).T.cost - (G t).T.a : ℝ) : EReal)) atTop <
          ((ξs + ε : ℝ) : EReal) :=
        hlim.trans_lt (EReal.coe_lt_coe_iff.2 (by linarith))
      filter_upwards [eventually_lt_of_limsup_lt hlt] with t ht using EReal.coe_lt_coe_iff.1 ht
    have h2 : ∀ᶠ t in atTop,
        Real.sqrt (2 * c * (G t).M.group.risk) < Real.sqrt (2 * c * d) + ε := by
      have ht : Tendsto (fun t => Real.sqrt (2 * c * (G t).M.group.risk)) atTop
          (𝓝 (Real.sqrt (2 * c * d))) :=
        (Real.continuous_sqrt.tendsto _).comp (hrisk.const_mul (2 * c))
      exact ht.eventually (eventually_lt_nhds
        (show Real.sqrt (2 * c * d) < Real.sqrt (2 * c * d) + ε by linarith))
    filter_upwards [h1, h2] with t ht1 ht2
    have hb' := (hbase t).2
    have hraw : 0 ≤ (G t).M.group.rawDefect :=
      Finset.sum_nonneg fun h _ => mul_nonneg ((G t).M.group.ω_nonneg h) (sq_nonneg _)
    have hA : Real.sqrt (G t).M.group.rawDefect ≤
        Real.sqrt (2 * c * d) + Real.sqrt κ / (1 - α) * (ξs + ε) + ε := by
      refine hb'.trans ?_
      have := mul_le_mul_of_nonneg_left ht1.le hk0
      linarith
    have hle : (G t).M.group.rawDefect ≤
        (Real.sqrt (2 * c * d) + Real.sqrt κ / (1 - α) * (ξs + ε) + ε) ^ 2 :=
      calc (G t).M.group.rawDefect = Real.sqrt (G t).M.group.rawDefect ^ 2 :=
            (Real.sq_sqrt hraw).symm
        _ ≤ _ := pow_le_pow_left₀ (Real.sqrt_nonneg _) hA 2
    exact EReal.coe_lt_coe_iff.2 (hle.trans_lt hεy)
  · intro Ω Tok _ _ _ E _ _ _ X C _ _ V _ _ W _ _ T Z G LJ LR MZ MY hLJ hLR hMZ hMY θ l hlip
    have hKξ : 0 ≤ (LJ + LR) * MZ + MY :=
      add_nonneg (mul_nonneg (add_nonneg hLJ hLR) hMZ) hMY
    have hpart3 : ∀ t, l ≤ t →
        |priceExcess (movedState T (Z (θ t)) (G (θ t))) LJ LR -
            priceExcess (movedState T (Z (θ l)) (G (θ l))) LJ LR| ≤
          ((LJ + LR) * MZ + MY) * ∑ n ∈ Ico l t, ‖θ (n + 1) - θ n‖ := by
      intro t ht
      have hd := dist_le_Ico_sum_dist
        (fun n => priceExcess (movedState T (Z (θ n)) (G (θ n))) LJ LR) ht
      rw [Real.dist_eq, abs_sub_comm] at hd
      refine hd.trans ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun n hn => ?_
      have hln : l ≤ n := (Finset.mem_Ico.1 hn).1
      rw [Real.dist_eq, norm_sub_rev (θ (n + 1)) (θ n)]
      exact functional_defect_excess_abs_le T Z G LJ LR MZ MY hLJ hLR (θ n) (θ (n + 1))
        (hlip n hln (θ n) (left_mem_segment ℝ _ _) (θ (n + 1)) (right_mem_segment ℝ _ _))
        (hlip n hln (θ (n + 1)) (right_mem_segment ℝ _ _) (θ n) (left_mem_segment ℝ _ _))
    refine ⟨hpart3, ?_⟩
    intro L U K₀ X₀ N η cG d J K D hAC t ht
    have h1 := (le_abs_self _).trans (hpart3 t ht)
    have h2 := acquisition_path_length hAC t ht
    have h3 := mul_le_mul_of_nonneg_left h2 hKξ
    have h4 := Real.sqrt_nonneg (L.excess (θ t) - d)
    have h5 := mul_nonneg (mul_nonneg hKξ (Real.sqrt_nonneg K)) h4
    nlinarith [h1, h3, h5]

end
end LTIntRelease.LTInt.Ch8
