/- Chapter 5, Section 5.7 of the paper: "Consistency of representation and reading".
Theorem 519 `constraint_count`, Theorem 521 `information_about_metric`, Theorem 523 `local_acquisition`,
Theorem 524 `natural_contrast_coverage`, Theorem 525 `mixed_contrast_identifiability`,
Proposition 526 `joint_donor_contrast`, Proposition 527 `joint_compensation`, Proposition 528 `donor_remainders`.
Definitions 517 and 518 are in `Section07/Definitions.lean`.
Named hypotheses (theorems of other authors that Mathlib lacks): `RelativeEntropyChain` (Theorems 521, 523),
`LojasiewiczGradient` (Theorem 523); see their doc comments. -/
import LTIntRelease.Chapter05.Section07.Lemmas
import LTIntRelease.Chapter05.Section07.Lemmas.Metrics
import LTIntRelease.Chapter05.Section07.Lemmas.Information
import LTIntRelease.Chapter05.Section07.Lemmas.Flow
import LTIntRelease.Chapter05.Section07.Lemmas.Coverage

namespace LTIntRelease.LTInt.Ch5
open Finset P04 Support MeasureTheory InformationTheory
open scoped InnerProductSpace
noncomputable section
universe u

/-! ### Theorem 519. Number of constraints -/

/-- Theorem 519. Number of constraints. In item 2 the `C^j`-submanifold of codimension `s` is given
near the point by a map `Φ` of class `C^j` into a space of dimension `s` whose derivative at the
point is surjective, whose zero set is the equality set of the metrics and which vanishes at the
exact points. In item 3 the manifolds `N_A, N_B, P_A, P_B, ℳ` enter through their tangent spaces at a
point of the branch (`TNA, TNB, PAt, PBt, Mt`), and `k` is the rank of the derivative of the common
metric along the branch. -/
theorem constraint_count {d r : ℕ} {V κ : Type} [Fintype V] [DecidableEq V] [Fintype κ]
    (P : Matrix κ V ℝ) (T : Matrix κ (Fin r) ℝ) (hT : Function.Injective T.mulVec) :
    -- 1. for an exact prediction `T = W J`: `G_A = G_B > 0`
    (∀ (W : Matrix κ (Fin d) ℝ) (J : Matrix (Fin d) (Fin r) ℝ), Function.Injective W.mulVec →
        T = W * J → metricA J = metricB T W ∧ (metricA J).PosDef) ∧
    -- 2. near an exact point the equality of the metrics is a `C^j`-submanifold of codimension `s`
    (∀ (PA : Type) [NormedAddCommGroup PA] [NormedSpace ℝ PA]
        (J : PA → Matrix (Fin d) (Fin r) ℝ) (j : ℕ), 1 ≤ j → (∀ i k, ContDiff ℝ j fun a => J a i k) →
      ∀ p₀ : PA × ReadBlock d V, Function.Injective (readMatrix P p₀.2).mulVec →
        T = readMatrix P p₀.2 * J p₀.1 →
        ∃ (Φ : PA × ReadBlock d V → Sym2 (Fin r) → ℝ) (N : Set (PA × ReadBlock d V)),
          N ∈ nhds p₀ ∧ ContDiffOn ℝ j Φ N ∧ Function.Surjective (fderiv ℝ Φ p₀) ∧
          (∀ p ∈ N, metricA (J p.1) = metricB T (readMatrix P p.2) ↔ Φ p = 0) ∧
          (∀ p ∈ N, Function.Injective (readMatrix P p.2).mulVec →
            T = readMatrix P p.2 * J p.1 → Φ p = 0) ∧
          Module.finrank ℝ (Sym2 (Fin r) → ℝ) = r * (r + 1) / 2) ∧
    -- 3. the count of the codimensions through the tangent spaces
    (∀ (b₀ : ReadBlock d V) (J₀ : Matrix (Fin d) (Fin r) ℝ),
      Function.Injective (readMatrix P b₀).mulVec → T = readMatrix P b₀ * J₀ →
      ∀ (TNA TNB : Type) [AddCommGroup TNA] [Module ℝ TNA] [FiniteDimensional ℝ TNA]
        [AddCommGroup TNB] [Module ℝ TNB] [FiniteDimensional ℝ TNB]
        (dπB : ReadBlock d V →ₗ[ℝ] TNB) (dGA : TNA →ₗ[ℝ] (Sym2 (Fin r) → ℝ))
        (dGB : TNB →ₗ[ℝ] (Sym2 (Fin r) → ℝ)),
        (∀ v, dGB (dπB v) =
          fderiv ℝ (fun b => symCoords (metricB T (readMatrix P b))) b₀ v) →
        ∀ (PAt : Submodule ℝ TNA) (PBt : Submodule ℝ TNB) (Mt : Submodule ℝ (TNA × TNB)),
          Mt ≤ PAt.prod PBt → (∀ u ∈ PAt, ∃ v, (u, v) ∈ Mt) → (∀ v ∈ PBt, ∃ u, (u, v) ∈ Mt) →
          (∀ uv ∈ Mt, dGA uv.1 = dGB uv.2) →
          ∀ k : ℕ, Module.finrank ℝ (Mt.map (dGA ∘ₗ LinearMap.fst ℝ TNA TNB)) = k →
            k + Module.finrank ℝ Mt ≤ Module.finrank ℝ PAt + Module.finrank ℝ PBt ∧
            r * (r + 1) / 2 + Module.finrank ℝ PBt ≤ k + Module.finrank ℝ TNB) := by
  refine ⟨?_, ?_, ?_⟩
  · intro W J hW hTJ
    subst hTJ
    exact ⟨(metricB_exact hW).symm, gram_posDef J (right_injective hT)⟩
  · intro PA _ _ J j hj hJ p₀ hW₀ hTJ
    let N : Set (PA × ReadBlock d V) := {p | p.2 ∈ gramOpen (d := d) P}
    let GA : PA × ReadBlock d V → Sym2 (Fin r) → ℝ := fun p => symCoords (metricA (J p.1))
    let GB : ReadBlock d V → Sym2 (Fin r) → ℝ := fun b => symCoords (metricB T (readMatrix P b))
    have hmem : p₀.2 ∈ gramOpen (d := d) P := gram_det_ne _ hW₀
    have hN : N ∈ nhds p₀ := (isOpen_gramOpen P).preimage continuous_snd |>.mem_nhds hmem
    have hGA : ContDiff ℝ j GA := by
      rw [contDiff_pi]
      intro σ
      induction σ using Sym2.ind with
      | h i k =>
        have h1 : ∀ i k, ContDiff ℝ j fun p : PA × ReadBlock d V => metricA (J p.1) i k := by
          intro i k
          simp only [metricA, Matrix.mul_apply, Matrix.transpose_apply]
          exact ContDiff.sum fun a _ => ((hJ a i).comp contDiff_fst).mul ((hJ a k).comp contDiff_fst)
        exact ((h1 i k).add (h1 k i)).div_const 2
    have hGB : ContDiffOn ℝ j (fun p : PA × ReadBlock d V => GB p.2) N :=
      (contDiffOn_metricB P T j).comp contDiff_snd.contDiffOn fun p hp => hp
    have hj' : ((1 : ℕ) : WithTop ℕ∞) ≤ (j : WithTop ℕ∞) := by exact_mod_cast hj
    have hdA : DifferentiableAt ℝ GA p₀ := (hGA.differentiable (by exact_mod_cast hj)) p₀
    have hdB : DifferentiableAt ℝ GB p₀.2 :=
      ((contDiffOn_metricB P T j).contDiffAt ((isOpen_gramOpen P).mem_nhds hmem)).differentiableAt
        (by exact_mod_cast hj)
    refine ⟨fun p => GA p - GB p.2, N, hN, hGA.contDiffOn.sub hGB, ?_, ?_, ?_, finrank_sym2 r⟩
    · intro Sv
      obtain ⟨v, hv⟩ := fderiv_metricB_surjective hj P T p₀.2 (J p₀.1) hW₀ hTJ hT (-Sv)
      have h2 : HasFDerivAt (fun p : PA × ReadBlock d V => GA p - GB p.2)
          (fderiv ℝ GA p₀ - (fderiv ℝ GB p₀.2).comp (ContinuousLinearMap.snd ℝ PA (ReadBlock d V))) p₀ :=
        hdA.hasFDerivAt.sub (hdB.hasFDerivAt.comp p₀ hasFDerivAt_snd)
      have h3 : fderiv ℝ GA p₀ ((0 : PA), v) = 0 := by
        have h4 : HasFDerivAt (fun b : ReadBlock d V => GA (p₀.1, b))
            ((fderiv ℝ GA p₀).comp (ContinuousLinearMap.inr ℝ PA (ReadBlock d V))) p₀.2 :=
          HasFDerivAt.comp p₀.2 (show HasFDerivAt GA (fderiv ℝ GA p₀) (p₀.1, p₀.2) from hdA.hasFDerivAt)
            (hasFDerivAt_prodMk_right p₀.1 p₀.2)
        have h5 := h4.unique (hasFDerivAt_const (GA p₀) p₀.2)
        exact congrArg (fun L => L v) h5
      refine ⟨((0 : PA), v), ?_⟩
      rw [h2.fderiv]
      show fderiv ℝ GA p₀ ((0 : PA), v) - fderiv ℝ GB p₀.2 v = Sv
      rw [h3, hv, zero_sub, neg_neg]
    · intro p hp
      refine ⟨fun h => ?_, fun h => ?_⟩
      · show symCoords (metricA (J p.1)) - symCoords (metricB T (readMatrix P p.2)) = 0
        rw [h, sub_self]
      · exact symCoords_inj (metricA_symm _) (metricB_symm (inj_of_det_ne hp)) (sub_eq_zero.1 h)
    · intro p _ hW hp
      show symCoords (metricA (J p.1)) - symCoords (metricB T (readMatrix P p.2)) = 0
      rw [hp, metricB_exact hW, sub_self]
  · intro b₀ J₀ hW₀ hTJ TNA TNB _ _ _ _ _ _ dπB dGA dGB hfac PAt PBt Mt hM hMA hMB hG k hk
    have hs : Function.Surjective dGB := fun y => by
      obtain ⟨v, hv⟩ := fderiv_metricB_surjective le_rfl P T b₀ J₀ hW₀ hTJ hT y
      exact ⟨dπB v, (hfac v).trans hv⟩
    have h := count_linear dGA dGB hs PAt PBt Mt hM hMA hMB hG k hk
    rwa [finrank_sym2] at h

/-! ### Theorem 521. Information about the metric -/

/-- Theorem 521. Information about the metric. `X_t = G_A(θ_t)`, `Y_t = G_B(θ_t)` in the coordinates of
`SymSpace r`, whose dimension is `s = r (r + 1) / 2`; `g` is the density of `ν`. The constants `K₀` and `C`
depend neither on the ensemble nor on time. A bound `ENNReal.ofReal a ≤ C_t` means `a ≤ C_t` also for an
infinite `C_t`. In item 4 the constant `C'` depends on the initial law. -/
theorem information_about_metric {Ξ A Θ : Type*} [Fintype Ξ] [Fintype A] [DecidableEq A] [Nonempty A]
    [TopologicalSpace Θ] [T2Space Θ] [MeasurableSpace Θ] [BorelSpace Θ] {d r : ℕ} (hr : 0 < r)
    (M : MetricModel Ξ A Θ d r) {K : Set Θ} (hKc : IsCompact K)
    (hK : ∀ θ ∈ K, Function.Injective (M.W θ).mulVec) {g : SymSpace r → ℝ} (hg : Continuous g)
    (hg0 : ∀ y, 0 < g y) (hg1 : ∫ y, g y = 1) {M0 : ℝ} (hM0 : ∀ y, g y ≤ M0)
    (chain : RelativeEntropyChain (SymSpace r)) :
    let s : ℕ := r * (r + 1) / 2
    let ν : Measure (SymSpace r) := volume.withDensity fun y => ENNReal.ofReal (g y)
    let X : Θ → SymSpace r := fun θ => symVec (M.GA θ)
    let Y : Θ → SymSpace r := fun θ => symVec (M.GB θ)
    ∃ K0 C : ℝ, 0 < K0 ∧
      -- 1. the metrics are close when the risk is small
      (∀ θ ∈ K, sqSum (M.GA θ - M.GB θ) ≤ K0 * M.R θ) ∧
      (∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (θ : Ω → Θ),
        AEMeasurable θ P → (∀ᵐ ω ∂P, θ ω ∈ K) →
        -- 2. the decomposition of the information about the metric and its lower bound
        metricInfo P (X ∘ θ) (Y ∘ θ) ν =
            mutualInfoOf P (X ∘ θ) (Y ∘ θ) + klDiv (P.map (Y ∘ θ)) ν ∧
          (0 < ∫ ω, M.R (θ ω) ∂P →
            ENNReal.ofReal (s / 2 * Real.log (1 / ∫ ω, M.R (θ ω) ∂P) - C) ≤
              metricInfo P (X ∘ θ) (Y ∘ θ) ν) ∧
          -- 3. zero mean risk
          (∫ ω, M.R (θ ω) ∂P = 0 → metricInfo P (X ∘ θ) (Y ∘ θ) ν = ⊤)) ∧
      -- 4. finite differential entropies
      ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (θ : ℝ → Ω → Θ),
        (∀ t, 0 ≤ t → AEMeasurable (θ t) P) → (∀ t, 0 ≤ t → ∀ᵐ ω ∂P, θ t ω ∈ K) →
        (∀ t, 0 ≤ t → P.map (Y ∘ θ t) ≪ volume ∧
          Integrable (llr (P.map (Y ∘ θ t)) volume) (P.map (Y ∘ θ t))) →
        ∃ C' : ℝ, ∀ t, 0 ≤ t →
          (0 < ∫ ω, M.R (θ t ω) ∂P →
            ENNReal.ofReal (s / 2 * Real.log (1 / ∫ ω, M.R (θ t ω) ∂P) - C' -
                diffEntropy (P.map (Y ∘ θ 0)) + diffEntropy (P.map (Y ∘ θ t))) ≤
              mutualInfoOf P (X ∘ θ t) (Y ∘ θ t)) ∧
          (∫ ω, M.R (θ t ω) ∂P = 0 → mutualInfoOf P (X ∘ θ t) (Y ∘ θ t) = ⊤) := by
  intro s ν X Y
  obtain ⟨K0, hK0, hclose⟩ := M.metrics_close hKc hK
  haveI hνP : IsProbabilityMeasure ν := density_probability hg0 hg1
  have hfin : Module.finrank ℝ (SymSpace r) = s := by
    have h := finrank_sym2 r
    rw [Module.finrank_fintype_fun_eq_card] at h
    rw [finrank_euclideanSpace]
    exact h
  have hs : 0 < s := Nat.div_pos (by nlinarith) two_pos
  have hsR : (0 : ℝ) < s := Nat.cast_pos.2 hs
  haveI : Nontrivial (SymSpace r) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [hfin]; exact hs)
  have hM0p : 0 < M0 := (hg0 0).trans_le (hM0 0)
  have hXc : Continuous X := M.symVec_GA_cont
  have hYc : ContinuousOn Y K := M.symVec_GB_contOn hK
  obtain ⟨BX, hBX⟩ := hKc.exists_bound_of_continuousOn hXc.continuousOn
  obtain ⟨BY, hBY⟩ := hKc.exists_bound_of_continuousOn hYc
  obtain ⟨BR, hBR⟩ := hKc.exists_bound_of_continuousOn M.R_cont.continuousOn
  obtain ⟨Bg, hBg⟩ := (isCompact_closedBall (0 : SymSpace r) BY).exists_bound_of_continuousOn
    (hg.log fun y => (hg0 y).ne').continuousOn
  have hYm : ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) (θ : Ω → Θ), AEMeasurable θ P →
      (∀ᵐ ω ∂P, θ ω ∈ K) → AEMeasurable (Y ∘ θ) P := fun Ω _ P θ hθ hin =>
    aemeasurable_of_contOn hθ hKc.isClosed.measurableSet hin hYc
  obtain ⟨C, hC⟩ : ∃ C : ℝ, C =
      (s : ℝ) / 2 * (Real.log (2 * Real.pi * K0 / s) + 1) + Real.log M0 := ⟨_, rfl⟩
  have main : ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (θ : Ω → Θ),
      AEMeasurable θ P → (∀ᵐ ω ∂P, θ ω ∈ K) →
      metricInfo P (X ∘ θ) (Y ∘ θ) ν =
          mutualInfoOf P (X ∘ θ) (Y ∘ θ) + klDiv (P.map (Y ∘ θ)) ν ∧
        (0 < ∫ ω, M.R (θ ω) ∂P →
          ENNReal.ofReal (s / 2 * Real.log (1 / ∫ ω, M.R (θ ω) ∂P) - C) ≤
            metricInfo P (X ∘ θ) (Y ∘ θ) ν) ∧
        (∫ ω, M.R (θ ω) ∂P = 0 → metricInfo P (X ∘ θ) (Y ∘ θ) ν = ⊤) := by
    intro Ω _ P _ θ hθ hin
    have hXm : AEMeasurable (X ∘ θ) P := hXc.measurable.comp_aemeasurable hθ
    have hYm' : AEMeasurable (Y ∘ θ) P := hYm Ω P θ hθ hin
    have hRI : Integrable (fun ω => M.R (θ ω)) P :=
      (integrable_const BR).mono' (M.R_cont.measurable.comp_aemeasurable hθ).aestronglyMeasurable
        (hin.mono fun ω h => hBR _ h)
    have hpt : ∀ᵐ ω ∂P, ‖(X ∘ θ) ω - (Y ∘ θ) ω‖ ^ 2 ≤ K0 * M.R (θ ω) :=
      hin.mono fun ω h => (norm_symVec_sub_sq_le _ _).trans (hclose _ h)
    refine ⟨?_, ?_, ?_⟩
    · haveI : IsProbabilityMeasure (P.map fun ω => ((X ∘ θ) ω, (Y ∘ θ) ω)) :=
        isProbabilityMeasure_map (hXm.prodMk hYm')
      have h := chain (P.map fun ω => ((X ∘ θ) ω, (Y ∘ θ) ω)) ν
      rw [Measure.fst_map_prodMk₀ hYm', Measure.snd_map_prodMk₀ hXm] at h
      exact h
    · intro hE
      by_cases htop : metricInfo P (X ∘ θ) (Y ∘ θ) ν = ⊤
      · rw [htop]
        exact le_top
      have hk := gaussian_kl_bound P hXm hYm' (B := max BX BY)
        (hin.mono fun ω h => (hBX _ h).trans (le_max_left _ _))
        (hin.mono fun ω h => (hBY _ h).trans (le_max_right _ _)) hg hg0 hg1 hM0
        (v := K0 * (∫ ω, M.R (θ ω) ∂P) / s) (by positivity) htop
      rw [hfin] at hk
      have herr : ∫ ω, ‖(X ∘ θ) ω - (Y ∘ θ) ω‖ ^ 2 ∂P ≤ K0 * ∫ ω, M.R (θ ω) ∂P := by
        rw [← integral_const_mul]
        exact integral_mono_of_nonneg (Filter.Eventually.of_forall fun ω => sq_nonneg _)
          (hRI.const_mul K0) hpt
      have h2 := gaussian_reference_scale (s : ℝ) K0 _ M0 _ _ hsR hK0 hE hM0p herr hk
      rw [ENNReal.ofReal_le_iff_le_toReal htop, hC]
      exact h2
    · intro hE
      have h0 := (integral_eq_zero_iff_of_nonneg (fun ω => M.R_nonneg (θ ω)) hRI).1 hE
      refine metricInfo_top P hXm hYm' ?_ ν (withDensity_absolutelyContinuous _ _)
      filter_upwards [hpt, h0] with ω h1 h2
      have h3 : M.R (θ ω) = 0 := h2
      rw [h3, mul_zero] at h1
      exact sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1
        (le_antisymm h1 (sq_nonneg _))))
  refine ⟨K0, C, hK0, hclose, main, ?_⟩
  intro Ω _ P _ θ hθ hin hent
  refine ⟨C + Bg - diffEntropy (P.map (Y ∘ θ 0)), fun t ht => ?_⟩
  obtain ⟨hdec, hlow, hzero⟩ := main Ω P (θ t) (hθ t ht) (hin t ht)
  have hYt := hYm Ω P (θ t) (hθ t ht) (hin t ht)
  haveI : IsProbabilityMeasure (P.map (Y ∘ θ t)) := isProbabilityMeasure_map hYt
  have hgb : ∀ᵐ y ∂(P.map (Y ∘ θ t)), |Real.log (g y)| ≤ Bg := by
    rw [ae_map_iff hYt (measurableSet_le (hg.log fun y => (hg0 y).ne').abs.measurable measurable_const)]
    exact (hin t ht).mono fun ω h => hBg _ (mem_closedBall_zero_iff.2 (hBY _ h))
  obtain ⟨hne, hle⟩ := kl_density_le hg hg0 hg1 hgb (hent t ht).1 (hent t ht).2
  refine ⟨fun hE => ?_, fun hE => ?_⟩
  · have h1 := hlow hE
    rw [hdec, ← ENNReal.ofReal_toReal hne, ← tsub_le_iff_right,
      ← ENNReal.ofReal_sub _ ENNReal.toReal_nonneg] at h1
    refine (ENNReal.ofReal_le_ofReal ?_).trans h1
    linarith
  · have h1 := hzero hE
    rw [hdec, ENNReal.add_eq_top] at h1
    exact h1.resolve_right hne

/-! ### Theorem 523. Local acquisition of information -/

/-- Theorem 523. Local acquisition of information. An exact solution is a point of zero risk; it is interior
because the injectivity of `W` is an open condition. The hypothesis `C₀ < ∞` of the paper is not needed for
the bound; the constant `C` is common for all ensembles supported in the neighborhood `V`. -/
theorem local_acquisition {Ξ A Θ : Type*} [Fintype Ξ] [Fintype A] [DecidableEq A] [Nonempty A]
    [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [FiniteDimensional ℝ Θ] [CompleteSpace Θ]
    [MeasurableSpace Θ] [BorelSpace Θ] {d r : ℕ} (hr : 0 < r) (M : MetricModel Ξ A Θ d r) {θs : Θ}
    (hR : AnalyticAt ℝ M.R θs) (hex : M.R θs = 0) (hW : Function.Injective (M.W θs).mulVec)
    (hLoj : LojasiewiczGradient Θ) {g : SymSpace r → ℝ} (hg : Continuous g) (hg0 : ∀ y, 0 < g y)
    (hg1 : ∫ y, g y = 1) {M0 : ℝ} (hM0 : ∀ y, g y ≤ M0) (chain : RelativeEntropyChain (SymSpace r)) :
    ∃ V ∈ nhds θs,
      -- 1. the trajectories from a common neighborhood exist for all times and converge to exact solutions
      (∀ θ₀ ∈ V, (∃ γ : ℝ → Θ, γ 0 = θ₀ ∧ IsGradientFlow M.R γ) ∧
        ∀ γ : ℝ → Θ, γ 0 = θ₀ → IsGradientFlow M.R γ →
          ∃ θ, M.R θ = 0 ∧ Function.Injective (M.W θ).mulVec ∧
            Filter.Tendsto γ Filter.atTop (nhds θ)) ∧
      -- 2. the growth of the information about the metric
      ∃ c > 0, ∃ η ∈ Set.Ico (1 / 2 : ℝ) 1, ∃ C : ℝ,
        ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (θ : ℝ → Ω → Θ),
          (∀ t, 0 ≤ t → AEMeasurable (θ t) P) →
          (∀ᵐ ω ∂P, θ 0 ω ∈ V ∧ IsGradientFlow M.R fun t => θ t ω) →
          ∀ t, 0 ≤ t →
            ENNReal.ofReal (if η = 1 / 2 then ((r * (r + 1) / 2 : ℕ) : ℝ) * c ^ 2 * t / 2 - C
                else ((r * (r + 1) / 2 : ℕ) : ℝ) * Real.log (1 + t) / (2 * (2 * η - 1)) - C) ≤
              metricInfo P (fun ω => symVec (M.GA (θ t ω))) (fun ω => symVec (M.GB (θ t ω)))
                (volume.withDensity fun y => ENNReal.ofReal (g y)) := by
  have hN : {θ | M.b θ ∈ gramOpen (d := d) (centerMat A)} ∈ nhds θs :=
    ((isOpen_gramOpen (centerMat A)).preimage M.b_cont).mem_nhds (gram_det_ne _ hW)
  obtain ⟨ρ, _, hsub, c, hc, η, hη, V, hV, hflow⟩ :=
    lojasiewicz_flow hLoj hR M.R_nonneg hex hN
  have hK : ∀ θ ∈ Metric.closedBall θs ρ, Function.Injective (M.W θ).mulVec := fun θ hθ =>
    inj_of_det_ne (hsub hθ)
  refine ⟨V, hV, fun θ₀ hθ₀ => ⟨(hflow θ₀ hθ₀).1, fun γ h0 hγ => ?_⟩, c, hc, η, hη, ?_⟩
  · obtain ⟨θ, hθ, hz, hlim⟩ := ((hflow θ₀ hθ₀).2 γ h0 hγ).2
    exact ⟨θ, hz, hK θ hθ, hlim⟩
  obtain ⟨K0, C, _, _, main, _⟩ := information_about_metric hr M (isCompact_closedBall θs ρ) hK hg hg0
    hg1 hM0 chain
  obtain ⟨s, hs⟩ : ∃ s : ℕ, s = r * (r + 1) / 2 := ⟨_, rfl⟩
  rw [← hs] at main ⊢
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = min 1 ((2 * η - 1) * c ^ 2) := ⟨_, rfl⟩
  refine ⟨C + |s * Real.log m / (2 * (2 * η - 1))|, ?_⟩
  intro Ω _ P _ θ hθ hens t ht
  have hin : ∀ᵐ ω ∂P, θ t ω ∈ Metric.closedBall θs ρ ∧ M.R (θ t ω) ≤ Real.exp (-decayRate c η t) :=
    hens.mono fun ω h => ((hflow _ h.1).2 (fun t => θ t ω) rfl h.2).1 t ht
  obtain ⟨_, hlow, hzero⟩ := main Ω P (θ t) (hθ t ht) (hin.mono fun ω h => h.1)
  have hE0 : 0 ≤ ∫ ω, M.R (θ t ω) ∂P := integral_nonneg fun ω => M.R_nonneg _
  rcases hE0.eq_or_lt with hE | hE
  · exact le_top.trans_eq (hzero hE.symm).symm
  refine (ENNReal.ofReal_le_ofReal ?_).trans (hlow hE)
  have hE1 : ∫ ω, M.R (θ t ω) ∂P ≤ Real.exp (-decayRate c η t) := by
    have h1 := integral_mono_of_nonneg (μ := P) (f := fun ω => M.R (θ t ω))
      (g := fun _ => Real.exp (-decayRate c η t))
      (Filter.Eventually.of_forall fun ω => M.R_nonneg _) (integrable_const _)
      (hin.mono fun ω h => h.2)
    simpa using h1
  have hlog : decayRate c η t ≤ Real.log (1 / ∫ ω, M.R (θ t ω) ∂P) := by
    have h1 := Real.log_le_log hE hE1
    rw [Real.log_exp] at h1
    rw [one_div, Real.log_inv]
    linarith
  have hs0 : (0 : ℝ) ≤ s / 2 := by positivity
  have h2 := mul_le_mul_of_nonneg_left hlog hs0
  have habs := le_abs_self (-(s * Real.log m / (2 * (2 * η - 1))))
  rw [abs_neg] at habs
  by_cases h12 : η = 1 / 2
  · rw [if_pos h12]
    rw [decayRate, if_pos h12] at h2
    have h3 := abs_nonneg (s * Real.log m / (2 * (2 * η - 1)))
    linarith
  · rw [if_neg h12]
    rw [decayRate, if_neg h12] at h2
    have hq : 0 < 2 * η - 1 := by
      have := lt_of_le_of_ne hη.1 (Ne.symm h12)
      linarith
    have hqc : 0 < (2 * η - 1) * c ^ 2 := mul_pos hq (pow_pos hc 2)
    have hm0 : 0 < m := by rw [hm]; exact lt_min one_pos hqc
    have h1t : 0 < 1 + t := by linarith
    have h3 : m * (1 + t) ≤ 1 + (2 * η - 1) * c ^ 2 * t := by
      have h4 : m ≤ 1 := by rw [hm]; exact min_le_left _ _
      have h5 : m ≤ (2 * η - 1) * c ^ 2 := by rw [hm]; exact min_le_right _ _
      have h6 := mul_le_mul_of_nonneg_right h5 ht
      linarith
    have h4 := Real.log_le_log (mul_pos hm0 h1t) h3
    rw [Real.log_mul hm0.ne' h1t.ne'] at h4
    have h5 := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h4 hq.le) hs0
    have e : (s : ℝ) / 2 * ((Real.log m + Real.log (1 + t)) / (2 * η - 1)) =
        s * Real.log m / (2 * (2 * η - 1)) + s * Real.log (1 + t) / (2 * (2 * η - 1)) := by
      field_simp
      ring
    rw [e] at h5
    linarith

/-! ### Theorem 524. Natural contrast coverage -/

/-- Theorem 524. Natural contrast coverage. `C = X⁺ D`, `U_D = (I - X X⁺) D`,
`V_ℓ = ‖W X‖_F²`. -/
theorem natural_contrast_coverage (T : AffineTables.{u}) :
    let C : Matrix T.Row T.Hist ℝ := pinv T.X * T.D
    let UD : Matrix T.Feature T.Hist ℝ := (1 - T.X * pinv T.X) * T.D
    let Vl := frobNorm (T.W * T.X) ^ 2
    -- 1. the bound of the differences of the responses
    Real.sqrt T.Bact ≤ opNorm C * Real.sqrt Vl + frobNorm (T.W * UD) ∧
    -- 2. coverage makes the remainder zero
    (LinearMap.range T.D.mulVecLin ≤ LinearMap.range T.X.mulVecLin → UD = 0) ∧
    -- 3. the bound by the natural excess risk
    (LinearMap.range T.D.mulVecLin ≤ LinearMap.range T.X.mulVecLin →
      ∀ μ : ℝ, 0 < μ → (∀ x, HessianBound μ (T.logits (T.mean x)) (T.logits (T.a x))) →
        T.Bact ≤ opNorm C ^ 2 * Vl ∧
          opNorm C ^ 2 * Vl ≤ 2 * opNorm C ^ 2 / μ * T.LN) ∧
    -- 4. the criterion for all linear readings
    (1 < Fintype.card T.A →
      ((∀ W : Matrix T.A T.Feature ℝ, (∀ f, ∑ α, W α f = 0) → W * T.X = 0 → W * T.D = 0) ↔
        LinearMap.range T.D.mulVecLin ≤ LinearMap.range T.X.mulVecLin)) ∧
    ∀ W : Matrix T.A T.Feature ℝ, (W * UD : Matrix T.A T.Hist ℝ) = 0 → W * T.X = 0 →
      W * T.D = 0 := by
  dsimp only
  refine ⟨contcov_item1 T, fun h => (pinv_covers_iff T.X T.D).2 h, ?_, ?_, ?_⟩
  · intro hcov μ hμ hH
    have hU0 : (1 - T.X * pinv T.X) * T.D = 0 := (pinv_covers_iff T.X T.D).2 hcov
    have h1 := contcov_item1 T
    rw [hU0, Matrix.mul_zero, natcanc_frobNorm_zero, add_zero] at h1
    have hV : 0 ≤ frobNorm (T.W * T.X) ^ 2 := sq_nonneg _
    have hB : T.Bact ≤ opNorm (pinv T.X * T.D) ^ 2 * frobNorm (T.W * T.X) ^ 2 := by
      have := (Real.sqrt_le_iff.1 h1).2
      rwa [mul_pow, Real.sq_sqrt hV] at this
    refine ⟨hB, ?_⟩
    have hL := contcov_Vl_le T μ hH
    have hop : 0 ≤ opNorm (pinv T.X * T.D) ^ 2 := sq_nonneg _
    calc opNorm (pinv T.X * T.D) ^ 2 * frobNorm (T.W * T.X) ^ 2
        = (2 * opNorm (pinv T.X * T.D) ^ 2 / μ) * (μ / 2 * frobNorm (T.W * T.X) ^ 2) := by
          field_simp
          ring
      _ ≤ (2 * opNorm (pinv T.X * T.D) ^ 2 / μ) * T.LN :=
          mul_le_mul_of_nonneg_left hL (by positivity)
  · intro hA
    constructor
    · intro h
      exact (pinv_covers_iff T.X T.D).1 (contcov_criterion hA T.X T.D h)
    · intro hcov W _ hWX
      have h0 : (1 - T.X * pinv T.X) * T.D = 0 := (pinv_covers_iff T.X T.D).2 hcov
      have hD : T.D = T.X * (pinv T.X * T.D) := by
        have := contcov_split T.X T.D
        rw [h0, add_zero] at this
        exact this.symm
      rw [hD, ← Matrix.mul_assoc, hWX, Matrix.zero_mul]
  · intro W hWU hWX
    have e := contcov_split T.X T.D
    calc W * T.D = W * (T.X * (pinv T.X * T.D) + (1 - T.X * pinv T.X) * T.D) := by rw [e]
      _ = (W * T.X) * (pinv T.X * T.D) + W * ((1 - T.X * pinv T.X) * T.D) := by
          rw [Matrix.mul_add, ← Matrix.mul_assoc W T.X (pinv T.X * T.D)]
      _ = 0 := by rw [hWX, hWU, Matrix.zero_mul, add_zero]

/-! ### Theorem 525. Identifiability of the mixed contrast -/

/-- Theorem 525. Identifiability of the mixed contrast. The data include the unit coordinate
`one` for the bias, so that `ℓ = W a`. `C* = H⁺ D`, `U* = (I - H H⁺) D`, `T* = L* C*`. -/
theorem mixed_contrast_identifiability (T : AffineTables.{u}) (hb : T.b = 0)
    (one : T.Feature) (hone : (∀ x, T.a x one = 1) ∧ ∀ h, T.aH h one = 1)
    (hp : ∀ x α, 0 < T.p x α) :
    let Cs : Matrix T.Row T.Hist ℝ := pinv T.H * T.D
    let Us : Matrix T.Feature T.Hist ℝ := (1 - T.H * pinv T.H) * T.D
    let Ts : Matrix T.A T.Hist ℝ := T.Lstar * Cs
    -- 1. the decomposition of the response
    T.W * T.D = (T.W * T.H - T.Lstar) * Cs + Ts + T.W * Us ∧
    -- 2. the bound by the natural excess risk
    (∀ μ : ℝ, 0 < μ → (∀ x, HessianBound μ (centeredLog (T.p x)) (T.logits (T.a x))) →
      Real.sqrt T.Bact ≤ Real.sqrt (2 * T.LN / μ) * opNorm Cs + frobNorm (Ts + T.W * Us)) ∧
    -- 3. the criterion for all free centered readings
    ((∃ W : Matrix T.A T.Feature ℝ, (∀ f, ∑ α, W α f = 0) ∧ W * T.H = T.Lstar) →
      1 < Fintype.card T.A →
      ((∀ W : Matrix T.A T.Feature ℝ, (∀ f, ∑ α, W α f = 0) → W * T.H = T.Lstar →
        W * T.D = 0) ↔ Us = 0 ∧ Ts = 0)) := by
  dsimp only
  have hWD1 : T.W * T.D = (T.W * T.H - T.Lstar) * (pinv T.H * T.D) +
      T.Lstar * (pinv T.H * T.D) + T.W * ((1 - T.H * pinv T.H) * T.D) := by
    have hs := Matrix.sub_mul (T.W * T.H) T.Lstar (pinv T.H * T.D)
    calc T.W * T.D = T.W * (T.H * (pinv T.H * T.D) + (1 - T.H * pinv T.H) * T.D) := by
          rw [contcov_split T.H T.D]
      _ = _ := by
          rw [Matrix.mul_add, ← Matrix.mul_assoc T.W T.H (pinv T.H * T.D), hs]
          abel
  refine ⟨hWD1, ?_, ?_⟩
  · intro μ hμ hH
    have hop : 0 ≤ opNorm (pinv T.H * T.D) := norm_nonneg _
    have h1 : Real.sqrt T.Bact ≤ frobNorm (T.W * T.D) := by
      calc Real.sqrt T.Bact ≤ Real.sqrt (frobNorm (T.W * T.D) ^ 2) :=
            Real.sqrt_le_sqrt (contcov_Bact_le T)
        _ = frobNorm (T.W * T.D) := Real.sqrt_sq (frobNorm_nonneg _)
    rw [hWD1, add_assoc] at h1
    have h2 := frobNorm_add_le ((T.W * T.H - T.Lstar) * (pinv T.H * T.D))
      (T.Lstar * (pinv T.H * T.D) + T.W * ((1 - T.H * pinv T.H) * T.D))
    have h3 := frobNorm_mul_le (T.W * T.H - T.Lstar) (pinv T.H * T.D)
    have h4 := mul_le_mul_of_nonneg_right (mixid_frob_WH_sub_Lstar T hb hp μ hμ hH) hop
    linarith
  · rintro ⟨W₀, hW₀c, hW₀H⟩ hA
    constructor
    · intro h
      have hW0D : W₀ * T.D = 0 := h W₀ hW₀c hW₀H
      have hUs : (1 - T.H * pinv T.H) * T.D = 0 := by
        refine contcov_criterion hA T.H T.D (fun N hNc hNH => ?_)
        have hN := h (W₀ + N) (fun f => by
            simp only [Matrix.add_apply, Finset.sum_add_distrib, hW₀c f, hNc f, add_zero])
          (by rw [Matrix.add_mul, hW₀H, hNH, add_zero])
        rw [Matrix.add_mul, hW0D, zero_add] at hN
        exact hN
      refine ⟨hUs, ?_⟩
      have hD : T.D = T.H * (pinv T.H * T.D) := by
        have := contcov_split T.H T.D
        rw [hUs, add_zero] at this
        exact this.symm
      calc T.Lstar * (pinv T.H * T.D) = (W₀ * T.H) * (pinv T.H * T.D) := by rw [hW₀H]
        _ = W₀ * (T.H * (pinv T.H * T.D)) := Matrix.mul_assoc _ _ _
        _ = W₀ * T.D := by rw [← hD]
        _ = 0 := hW0D
    · rintro ⟨hUs, hTs⟩ W _ hWH
      calc W * T.D = W * (T.H * (pinv T.H * T.D) + (1 - T.H * pinv T.H) * T.D) := by
            rw [contcov_split T.H T.D]
        _ = (W * T.H) * (pinv T.H * T.D) + W * ((1 - T.H * pinv T.H) * T.D) := by
            rw [Matrix.mul_add, ← Matrix.mul_assoc W T.H (pinv T.H * T.D)]
        _ = 0 := by rw [hWH, hTs, hUs, Matrix.mul_zero, add_zero]

/-! ### Proposition 526. Affine criterion of the joint donor contrast -/

/-- Proposition 526. Affine criterion of the joint donor contrast. `DA` is the weighted table of
the actual changes of `A` with the other data fixed and `Ts` is the table of the independent
required centered logit contrasts. `C = J⁺ D_A`, `U_A = (I - J J⁺) D_A`, `T₀ = L* P_B C`. -/
theorem joint_donor_contrast (T : TwoGroupTables.{u}) {Hist : Type u} [Fintype Hist]
    [DecidableEq Hist] (DA : Matrix T.FA Hist ℝ) (Ts : Matrix T.A Hist ℝ) :
    let C : Matrix T.Row Hist ℝ := pinv T.J * DA
    let UA : Matrix T.FA Hist ℝ := (1 - T.J * pinv T.J) * DA
    let T₀ : Matrix T.A Hist ℝ := T.Lstar * T.PB * C
    -- 1. the decomposition of the deviation from the required contrast
    T.WA * DA - Ts = (T.Ltab - T.Lstar) * T.PB * C + (T₀ - Ts) + T.WA * UA ∧
    -- 2. the bound by the natural excess risk and the uncovered part
    (∀ μ : ℝ, 0 < μ → (∀ x, HessianBound μ (centeredLog (T.p x)) (T.logits x)) →
      frobNorm (T.WA * DA - Ts) ≤
        Real.sqrt (2 * T.LN / μ) * opNorm C + frobNorm ((T₀ - Ts) + T.WA * UA)) ∧
    -- 3. the criterion for all exact free affine readings
    ((∃ (V : Matrix T.A T.FA ℝ) (V' : Matrix T.A T.FB ℝ), (∀ f, ∑ α, V α f = 0) ∧
        (∀ f, ∑ α, V' α f = 0) ∧ V * T.HA + V' * T.HB = T.Lstar) →
      1 < Fintype.card T.A →
      ((∀ (V : Matrix T.A T.FA ℝ) (V' : Matrix T.A T.FB ℝ), (∀ f, ∑ α, V α f = 0) →
          (∀ f, ∑ α, V' α f = 0) → V * T.HA + V' * T.HB = T.Lstar → V * DA = Ts) ↔
        LinearMap.range DA.mulVecLin ≤ LinearMap.range T.J.mulVecLin ∧ T₀ = Ts)) := by
  dsimp only
  have hWDA : T.WA * DA = T.Ltab * T.PB * (pinv T.J * DA) +
      T.WA * ((1 - T.J * pinv T.J) * DA) := by
    calc T.WA * DA = T.WA * (T.J * (pinv T.J * DA) + (1 - T.J * pinv T.J) * DA) := by
          rw [contcov_split T.J DA]
      _ = _ := by
          rw [Matrix.mul_add, ← Matrix.mul_assoc T.WA T.J (pinv T.J * DA), natcanc_WA_J]
  have hWD1 : T.WA * DA - Ts = (T.Ltab - T.Lstar) * T.PB * (pinv T.J * DA) +
      (T.Lstar * T.PB * (pinv T.J * DA) - Ts) + T.WA * ((1 - T.J * pinv T.J) * DA) := by
    have hs1 := Matrix.sub_mul T.Ltab T.Lstar T.PB
    have hs2 := Matrix.sub_mul (T.Ltab * T.PB) (T.Lstar * T.PB) (pinv T.J * DA)
    rw [hWDA, hs1, hs2]
    abel
  refine ⟨hWD1, ?_, ?_⟩
  · intro μ hμ hH
    have hnc := natural_cancellation T μ hμ hH
    have hop : 0 ≤ opNorm (pinv T.J * DA) := norm_nonneg _
    have hN : (T.Ltab - T.Lstar) * T.PB = T.WA * T.J - T.Lstar * T.PB := by
      rw [Matrix.sub_mul, natcanc_WA_J]
    rw [hWD1, add_assoc]
    have h2 := frobNorm_add_le ((T.Ltab - T.Lstar) * T.PB * (pinv T.J * DA))
      ((T.Lstar * T.PB * (pinv T.J * DA) - Ts) + T.WA * ((1 - T.J * pinv T.J) * DA))
    have h3 := frobNorm_mul_le ((T.Ltab - T.Lstar) * T.PB) (pinv T.J * DA)
    have h4 := mul_le_mul_of_nonneg_right hnc.2.1 hop
    rw [← hN] at h4
    linarith
  · rintro ⟨V₀, V₀', hV₀c, hV₀'c, hV₀⟩ hA
    constructor
    · intro h
      have h0 : V₀ * DA = Ts := h V₀ V₀' hV₀c hV₀'c hV₀
      have hUA : (1 - T.J * pinv T.J) * DA = 0 := by
        refine contcov_criterion hA T.J DA (fun N hNc hNJ => ?_)
        have hc : ∀ g, ∑ α, (-(N * T.HA * pinv T.HB)) α g = 0 := by
          intro g
          simp only [Matrix.neg_apply, Finset.sum_neg_distrib]
          rw [donorc_centered_mul _ (donorc_centered_mul N hNc T.HA) _ g, neg_zero]
        have hv := h (V₀ + N) (V₀' + -(N * T.HA * pinv T.HB))
          (fun f => by
            simp only [Matrix.add_apply, Finset.sum_add_distrib, hV₀c f, hNc f, add_zero])
          (fun g => by simp only [Matrix.add_apply, Finset.sum_add_distrib, hV₀'c g, hc g, add_zero])
          (donorc_valid_shift T V₀ N V₀' hV₀ hNJ)
        rw [Matrix.add_mul, h0] at hv
        calc N * DA = (Ts + N * DA) - Ts := by abel
          _ = 0 := by rw [hv, sub_self]
      refine ⟨(pinv_covers_iff T.J DA).1 hUA, ?_⟩
      have hDA : DA = T.J * (pinv T.J * DA) := by
        have := contcov_split T.J DA
        rw [hUA, add_zero] at this
        exact this.symm
      calc T.Lstar * T.PB * (pinv T.J * DA) = (V₀ * T.J) * (pinv T.J * DA) := by
            rw [donorc_valid_J T V₀ V₀' hV₀]
        _ = V₀ * (T.J * (pinv T.J * DA)) := Matrix.mul_assoc _ _ _
        _ = V₀ * DA := by rw [← hDA]
        _ = Ts := h0
    · rintro ⟨hcov, hT⟩ V V' _ _ hV
      have hUA : (1 - T.J * pinv T.J) * DA = 0 := (pinv_covers_iff T.J DA).2 hcov
      have hDA : DA = T.J * (pinv T.J * DA) := by
        have := contcov_split T.J DA
        rw [hUA, add_zero] at this
        exact this.symm
      calc V * DA = V * (T.J * (pinv T.J * DA)) := by rw [← hDA]
        _ = (V * T.J) * (pinv T.J * DA) := (Matrix.mul_assoc _ _ _).symm
        _ = T.Lstar * T.PB * (pinv T.J * DA) := by rw [donorc_valid_J T V V' hV]
        _ = Ts := hT

/-! ### Proposition 527. Joint compensation under affine reading -/

/-- Proposition 527. Joint compensation under affine reading. -/
theorem joint_compensation {κ : Type} [Fintype κ] (b₀ ℓ : EuclideanSpace ℝ κ)
    {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X Z : Ω → EuclideanSpace ℝ κ) (hX : MemLp X 2 μ) (hZ : MemLp Z 2 μ) :
    -- 1. the natural error
    responseError μ X Z b₀ ℓ =
      ‖contribMean μ X + contribMean μ Z + b₀ - ℓ‖ ^ 2 + contribVar μ X + contribVar μ Z +
        2 * contribCov μ X Z ∧
    -- 2. the error of a mixed protocol
    ∀ {Ωt Ω' : Type} [MeasurableSpace Ωt] [MeasurableSpace Ω'] (μt : Measure Ωt)
      [IsProbabilityMeasure μt] (μ' : Measure Ω') [IsProbabilityMeasure μ']
      (Zt : Ωt → EuclideanSpace ℝ κ) (X' Z' : Ω' → EuclideanSpace ℝ κ),
      MemLp Zt 2 μt → MemLp X' 2 μ' → MemLp Z' 2 μ' →
      μ'.map X' = μ.map X → μ'.map Z' = μt.map Zt →
      responseError μ' X' Z' b₀ ℓ - responseError μ X Z b₀ ℓ =
        2 * ⟪contribMean μ X + contribMean μ Z + b₀ - ℓ, contribMean μt Zt - contribMean μ Z⟫_ℝ +
          ‖contribMean μt Zt - contribMean μ Z‖ ^ 2 + contribVar μt Zt - contribVar μ Z +
          2 * (contribCov μ' X' Z' - contribCov μ X Z) := by
  refine ⟨responseError_eq X Z hX hZ b₀ ℓ, ?_⟩
  intro Ωt Ω' _ _ μt _ μ' _ Zt X' Z' hZt hX' hZ' hXm hZm
  rw [responseError_eq X' Z' hX' hZ' b₀ ℓ, responseError_eq X Z hX hZ b₀ ℓ,
    contribMean_eq_of_map hX.1.aemeasurable hX'.1.aemeasurable hXm,
    contribMean_eq_of_map hZt.1.aemeasurable hZ'.1.aemeasurable hZm,
    contribVar_eq_of_map hX.1.aemeasurable hX'.1.aemeasurable hXm,
    contribVar_eq_of_map hZt.1.aemeasurable hZ'.1.aemeasurable hZm]
  set m := contribMean μ X + contribMean μ Z + b₀ - ℓ
  have h : contribMean μ X + contribMean μt Zt + b₀ - ℓ = m + (contribMean μt Zt - contribMean μ Z) := by
    simp only [m]; abel
  rw [h, norm_add_sq_real]
  ring

/-! ### Proposition 528. Functional equivalence of donor remainders -/

/-- Proposition 528. Functional equivalence of donor remainders. -/
theorem donor_remainders :
    -- 1. the change of the response is the read difference of the remainders
    (∀ {A Fa Fb : Type} [Fintype A] [Fintype Fa] [Fintype Fb] (WA : Matrix A Fa ℝ)
        (WB : Matrix A Fb ℝ) (b₀ : A → ℝ) (a : Fa → ℝ) (b_r b_d : Fb → ℝ),
      affineReader WA WB b₀ a b_r - affineReader WA WB b₀ a b_d = WB.mulVec (b_r - b_d)) ∧
    -- 2. the minimal mean-square cost over all free couplings is the quadratic transport distance
    (∀ {A Fb D : Type} [Fintype A] [Fintype Fb] [Fintype D] (WB : Matrix A Fb ℝ)
        (bs : D → Fb → ℝ) (νs νt : D → ℝ),
      (∀ d, 0 ≤ νs d) → (∀ d, 0 ≤ νt d) → ∑ d, νs d = 1 → ∑ d, νt d = 1 →
      P05.finiteW2Sq νs νt (fun d => readVec WB (bs d)) =
        pushforwardW2Sq νs νt (fun d => readVec WB (bs d))) ∧
    -- 3. the bound of the probabilities on the mixed input
    (∀ (S : DonorSetting) (c_d : ℝ) (lam : S.Row → S.Rem → ℝ), 0 ≤ c_d → (∀ x r, 0 ≤ lam x r) →
      (∀ x, ∑ r, lam x r ≤ c_d * S.w x) →
      Real.sqrt (S.mixDev lam) ≤ Real.sqrt (2 * c_d * S.LN) + Real.sqrt (S.readDev lam)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro A Fa Fb _ _ _ WA WB b₀ a b_r b_d
    simp only [affineReader, Matrix.mulVec_sub]
    abel
  · intro A Fb D _ _ _ WB bs νs νt h1 h2 hs ht
    classical
    letI : Fintype (Set.range fun d => readVec WB (bs d)) := Fintype.ofFinite _
    let φ : D → Set.range fun d => readVec WB (bs d) := fun d => ⟨readVec WB (bs d), d, rfl⟩
    have key := finiteW2Sq_comp (φ := φ) (ι := Subtype.val) h1 h2 hs ht
    refine key.trans (congrArg₂ (fun q r => P05.finiteW2Sq q r Subtype.val) (funext fun v => ?_)
      (funext fun v => ?_))
    · exact Finset.sum_congr rfl fun d _ => by
        by_cases h : readVec WB (bs d) = v <;> simp [φ, Subtype.ext_iff, h]
    · exact Finset.sum_congr rfl fun d _ => by
        by_cases h : readVec WB (bs d) = v <;> simp [φ, Subtype.ext_iff, h]
  · intro S c_d lam hc hl hdom
    classical
    obtain ⟨L, hL⟩ : ∃ L : S.Row → S.Rem → S.A → ℝ, ∀ x r,
        L x r = affineReader S.WA S.WB S.b₀ (S.aRow x) (S.bRem r) := ⟨_, fun _ _ => rfl⟩
    obtain ⟨L0, hL0⟩ : ∃ L0 : S.Row → S.A → ℝ, ∀ x,
        L0 x = affineReader S.WA S.WB S.b₀ (S.aRow x) (S.bRow x) := ⟨_, fun _ => rfl⟩
    have hdiff : ∀ x r α, L x r α - L0 x α = S.WB.mulVec (S.bRem r - S.bRow x) α := by
      intro x r α
      rw [hL, hL0]
      simp only [affineReader, Matrix.mulVec_sub, Pi.sub_apply, Pi.add_apply]
      ring
    have hmix : S.mixDev lam = ∑ x, ∑ r, lam x r * ∑ α, (softmax (L x r) α - S.p x α) ^ 2 := by
      simp only [DonorSetting.mixDev, hL]
    have hrd : S.readDev lam = ∑ x, ∑ r, lam x r * ∑ α, (L x r α - L0 x α) ^ 2 := by
      simp only [DonorSetting.readDev, hdiff]
    have hLN : S.LN = ∑ x, S.w x * finiteKL (S.p x) (softmax (L0 x)) := by
      simp only [DonorSetting.LN, hL0]
    have hexp : S.mixDev lam = ∑ i : S.Row × S.Rem × S.A, lam i.1 i.2.1 *
        ((softmax (L i.1 i.2.1) i.2.2 - softmax (L0 i.1) i.2.2) +
          (softmax (L0 i.1) i.2.2 - S.p i.1 i.2.2)) ^ 2 := by
      rw [hmix]
      simp only [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun α _ => by ring
    have hA : ∑ i : S.Row × S.Rem × S.A, lam i.1 i.2.1 *
        (softmax (L i.1 i.2.1) i.2.2 - softmax (L0 i.1) i.2.2) ^ 2 ≤ S.readDev lam := by
      rw [hrd]
      simp only [Fintype.sum_prod_type]
      refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun r _ => ?_
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (contcov_softmax_lipschitz _ _) (hl x r)
    have hB : ∑ i : S.Row × S.Rem × S.A, lam i.1 i.2.1 *
        (softmax (L0 i.1) i.2.2 - S.p i.1 i.2.2) ^ 2 ≤ 2 * c_d * S.LN := by
      rw [hLN, Finset.mul_sum]
      simp only [Fintype.sum_prod_type]
      calc ∑ x, ∑ r, ∑ α, lam x r * (softmax (L0 x) α - S.p x α) ^ 2
          = ∑ x, (∑ r, lam x r) * ∑ α, (softmax (L0 x) α - S.p x α) ^ 2 := by
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun r _ => by rw [Finset.mul_sum]
        _ ≤ ∑ x, 2 * c_d * (S.w x * finiteKL (S.p x) (softmax (L0 x))) := by
            refine Finset.sum_le_sum fun x _ => ?_
            have hk := sq_sum_le_two_kl (S.p x) (softmax (L0 x)) (S.p_nonneg x)
              (natcanc_softmax_pos _) (S.p_sum x) (natcanc_sum_softmax _)
            calc (∑ r, lam x r) * ∑ α, (softmax (L0 x) α - S.p x α) ^ 2
                ≤ (c_d * S.w x) * (2 * finiteKL (S.p x) (softmax (L0 x))) :=
                  mul_le_mul (hdom x) hk (Finset.sum_nonneg fun α _ => sq_nonneg _)
                    (mul_nonneg hc (S.w_nonneg x))
              _ = _ := by ring
    rw [hexp]
    refine (sqrt_sum_sq_add_le _ _ _ fun i => hl _ _).trans ?_
    have h1 := Real.sqrt_le_sqrt hA
    have h2 := Real.sqrt_le_sqrt hB
    linarith

end
end LTIntRelease.LTInt.Ch5
