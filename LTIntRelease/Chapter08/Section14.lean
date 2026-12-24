/- Chapter 8, Section 8.14 of the paper: "Main Theorem".
Definitions 799, 800, Theorem 801, Lemmas 802, 803, 804. -/
import LTIntRelease.Chapter08.Section14.Lemmas

namespace LTIntRelease.LTInt.Ch8
open Finset P04 Ch5 Filter Topology
noncomputable section
universe u v w x y z s r

/-! ### Definition 799. Data of the theorem on accommodation

The language is `A : LanguageAlgebra Q`, the expected risk is `L.R` for `L : PredictionSetting`,
the catalog fixed before training is `C : TrialCatalog`, the trajectory is `θ`, `W t h` are the
admissible ways of executing the history `h` at the step `t`, so that `(W t h).saving` is
`G_t(h)`; the defect is `X.defect (θ t)`, and `S_t` is `savingError X W θ t`. The acts of a
history and its actually reached states are given by `P : TracedExecution A X θ`, and the declared
domain by `K : P.DeclaredCovering`. -/

/- Definition 799: `RouteChange` in `Section14/Definitions.lean`. -/

section Data
variable {Q : Type u} {A : LanguageAlgebra.{u, v, w, x, y} Q}
  {Ω : Type z} [Fintype Ω] {Tok : Type z} [Fintype Tok] [DecidableEq Tok]
  {E : Type s} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {C : TrialCatalog.{z}} {X : CatalogExecution C E} {θ : ℕ → E}

/-! ### Definition 800. Conditions of accommodation -/

/- Definition 800: `AccommodationConditions` in `Section14/Definitions.lean`. -/

/-! ### Theorem 801. Accommodative homomorphism -/

/-- Theorem 801. Accommodative homomorphism. -/
theorem accommodative_homomorphism (L : PredictionSetting Ω Tok E) (P : TracedExecution A X θ)
    (K : P.DeclaredCovering) (W : ℕ → C.History → ExecutionWays.{r}) (η χ M : ℝ) (t₀ : ℕ)
    (ε j : ℕ → ℝ) (H : AccommodationConditions L P K W η χ M t₀ ε j)
    (hG : Tendsto (fun n => ∑ t ∈ range n, ⨅ h, (W t h).saving) atTop atTop) :
    -- 1. the first passage: from the parses to the semantic classes
    (∀ {q : Q} (f : A.sem.Op q) (p : ∀ k, A.Parse (A.sem.arg f k)) (e : A.Parse q),
      A.syn f p = some e →
        A.quotientOp f (fun k => A.firstMap _ (p k)) = some (A.firstMap q e)) ∧
    -- 2. the second passage: from the classes to the local invariant representations
    (P.IsAccommodationHomomorphism K ∧
      -- each declared row is executed on the reference representations of its operands, and the
      -- output approaches the reference representation of the result
      ∀ row ∈ K.rows, ∃ h ∉ K.ambiguous, ∃ i < (P.history h).length,
        row.reference = P.rowOf h i ∧
          (∀ δ : ℝ, 0 < δ → ∀ᶠ t in atTop, ∀ c', (P.rowOf h i).result = some c' →
            P.Close δ t h (i + 1) ((P.history h).result i) c') ∧
          ((P.rowOf h i).result = none →
            ∀ᶠ t in atTop, P.actual t h (i + 1) ((P.history h).result i) = some none)) ∧
    -- 3. the estimate of the defect
    let ρ := accommodationRemainder L θ H.route η M ε j
    Summable ρ ∧
      (∀ t, t₀ ≤ t → defectBound X θ ρ (t + 1) ≤
        defectBound X θ ρ t - η * χ * ∑ h, C.μ h * (W t h).saving * X.e (θ t) h) ∧
      (∀ t, t₀ ≤ t → X.defect (θ t) ≤ defectBound X θ ρ t ∧
        defectBound X θ ρ (t + 1) ≤ defectBound X θ ρ t) ∧
      Tendsto (defectBound X θ ρ) atTop (𝓝 0) ∧
      Tendsto (fun t => X.defect (θ t)) atTop (𝓝 0) := by
  have hη : 0 < η := H.training.step_pos
  have ha : 0 < η * χ := mul_pos hη H.χ_pos
  have hρ0 := accommodative_homomorphism_remainder_nonneg L P K W η χ M t₀ ε j H
  have hρs := accommodative_homomorphism_remainder_summable L P K W η χ M t₀ ε j H
  haveI := accommodative_homomorphism_nonempty C
  have hBlim : Tendsto (defectBound X θ (accommodationRemainder L θ H.route η M ε j)) atTop
      (𝓝 0) :=
    accommodative_homomorphism_limit (fun t => X.defect (θ t)) (fun t => savingError X W θ t)
      (fun t => ⨅ h, (W t h).saving) (accommodationRemainder L θ H.route η M ε j) (η * χ) t₀ ha
      (fun t => accommodative_homomorphism_defect_nonneg (X := X) (θ t)) hρ0
      (fun t => Real.iInf_nonneg fun h => accommodative_homomorphism_saving_nonneg _)
      (fun t => accommodative_homomorphism_savingError_ge W t _ fun h =>
        ciInf_le (Set.finite_range _).bddBelow h)
      (fun t ht => accommodative_homomorphism_bound_step L P K W η χ M t₀ ε j H t ht) hG
  have hDlim : Tendsto (fun t => X.defect (θ t)) atTop (𝓝 0) :=
    squeeze_zero (fun t => accommodative_homomorphism_defect_nonneg (X := X) (θ t))
      (fun t => (accommodative_homomorphism_bound_nonneg _ hρ0 t).1) hBlim
  have hclose := fun ε' (hε' : 0 < ε') =>
    accommodative_homomorphism_defined_close H.ψ_zero H.ψ_tendsto hDlim K.ambiguous
      H.defined_checked hε'
  have hundef := accommodative_homomorphism_undefined hDlim K.ambiguous H.undefined_checked
  have hres_sem : ∀ h, ∀ i < (P.history h).length,
      P.semantic h (i + 1) ((P.history h).result i) = (P.rowOf h i).result :=
    fun h i hi => accommodative_homomorphism_semantic_rowOf h i (H.result_live h i hi)
  have hhom : ∀ ε' : ℝ, 0 < ε' → ∀ᶠ t in atTop, ∀ h ∉ K.ambiguous,
      ∀ i < (P.history h).length, ∀ c', (P.rowOf h i).result = some c' →
        P.Close ε' t h (i + 1) ((P.history h).result i) c' := by
    intro ε' hε'
    filter_upwards [hclose ε' hε'] with t ht h hh i hi c' hc'
    exact ht h hh (i + 1) hi _ (H.result_live h i hi) c' ((hres_sem h i hi).trans hc')
  have hundrow : ∀ᶠ t in atTop, ∀ h ∉ K.ambiguous, ∀ i < (P.history h).length,
      (P.rowOf h i).result = none →
        P.actual t h (i + 1) ((P.history h).result i) = some none := by
    filter_upwards [hundef] with t hu h hh i hi hn
    exact hu h hh (i + 1) hi _ (H.result_live h i hi) ((hres_sem h i hi).trans hn)
  refine ⟨(first_map A).1, ⟨⟨?_, ?_, ?_, ?_, hhom, hundrow, H.rows_covered, ?_, ?_⟩, ?_⟩, ?_⟩
  · -- links
    filter_upwards [accommodative_homomorphism_small hDlim one_pos, hclose 1 one_pos, hundef]
      with t ht hcl hu
    refine ⟨fun i => ?_, fun h => ?_, fun h hh i hi r hr => ?_, fun h hh i hi r hr => ?_⟩
    · rw [accommodative_homomorphism_accounted (ht i).1]
      exact (ht i).2.1
    · rcases hr : P.reached t h (P.history h).length with _ | p
      · exfalso
        obtain ⟨j⟩ := accommodative_homomorphism_trial_nonempty h
        exact (ht ⟨h, j⟩).1 (H.link_absent t h hr)
      · rfl
    · have hact : (P.actual t h i r).isSome := by
        rcases hs : P.semantic h i r with _ | c0
        · rw [hu h hh i hi r hr hs]
          rfl
        · obtain ⟨v, w, hv, _⟩ := hcl h hh i hi r hr c0 hs
          rw [hv]
          rfl
      refine ⟨hact, accommodative_homomorphism_traced hact, fun c hc => ?_⟩
      obtain ⟨v, w, hv, hw, _⟩ := hcl h hh i hi r hr c hc
      rw [hw]
      rfl
    · rcases H.joint_recorded h hh t i hi with ⟨htr, -⟩ | hf
      · exact htr r hr
      · exact absurd hf (ht _).2.1
  · -- distinguishability
    intro q i c hc c' hc' hne
    obtain ⟨U⟩ := H.separating q i c hc c' hc' hne
    exact accommodative_homomorphism_separate hDlim U
  · -- definiteness
    filter_upwards [hclose 1 one_pos, hundef] with t hcl hu h hh i hi r hr
    constructor
    · intro hact
      by_contra hne
      obtain ⟨c0, hc0⟩ := Option.ne_none_iff_exists'.1 hne
      obtain ⟨v, w, hv, _, _⟩ := hcl h hh i hi r hr c0 hc0
      rw [hv] at hact
      exact nomatch Option.some.inj hact
    · exact hu h hh i hi r hr
  · -- transfer
    exact fun ε' hε' => hclose ε' hε'
  · -- the joint laws
    intro δ hδ
    filter_upwards [accommodative_homomorphism_small hDlim hδ] with t ht h hh i hi
    rcases H.joint_recorded h hh t i hi with ⟨-, q, hq, hp, hr, hres⟩ | hf
    · exact ⟨q, hr, (ht ⟨h, (K.joint h hh).trial i⟩).2.2.1 _ _ _ _ hres⟩
    · exact absurd hf (ht _).2.1
  · -- laws
    intro ε' hε'
    filter_upwards [accommodative_homomorphism_small hDlim hε'] with t ht i q p hq hp hr
    exact (ht i).2.2.1 q p hq hp hr
  · -- the declared rows
    intro row hrow
    obtain ⟨h, hh, i, hi, he⟩ := H.rows_covered _ (K.reference_mem row hrow)
    exact ⟨h, hh, i, hi, he,
      fun δ hδ => (hhom δ hδ).mono fun t ht c' hc' => ht h hh i hi c' hc',
      fun hn => hundrow.mono fun t ht => ht h hh i hi hn⟩
  · -- the estimate of the defect
    intro ρ
    refine ⟨hρs, fun t ht => accommodative_homomorphism_bound_step L P K W η χ M t₀ ε j H t ht,
      fun t ht => ⟨(accommodative_homomorphism_bound_nonneg _ hρ0 t).1, ?_⟩, hBlim, hDlim⟩
    have h1 := accommodative_homomorphism_bound_step L P K W η χ M t₀ ε j H t ht
    have h2 := mul_nonneg ha.le (accommodative_homomorphism_savingError_nonneg (X := X) (θ := θ) W t)
    linarith

/-! ### Lemma 802. Stably positive saving -/

/-- Lemma 802. Stably positive saving. -/
theorem stably_positive_saving (L : PredictionSetting Ω Tok E) (P : TracedExecution A X θ) (K : P.DeclaredCovering)
    (W : ℕ → C.History → ExecutionWays.{r}) (η χ M : ℝ) (t₀ : ℕ) (ε j : ℕ → ℝ)
    (hpos : ∀ h, 0 < liminf (fun t => ((W t h).saving : EReal)) atTop) :
    ∃ t₁ ≥ t₀, ∃ g₀ : ℝ, 0 < g₀ ∧
      -- 1. a common lower bound; the condition of Theorem 801 holds
      (∀ t, t₁ ≤ t → ∀ h, g₀ ≤ (W t h).saving) ∧
      Tendsto (fun n => ∑ t ∈ range n, ⨅ h, (W t h).saving) atTop atTop ∧
      -- 2. the defect is summable
      ∀ H : AccommodationConditions L P K W η χ M t₀ ε j,
        Summable (fun t => X.defect (θ (t₁ + t))) ∧
          η * χ * g₀ * ∑' t, X.defect (θ (t₁ + t)) ≤
            defectBound X θ (accommodationRemainder L θ H.route η M ε j) t₁ := by
  haveI hne := accommodative_homomorphism_nonempty C
  have key : ∀ h, ∃ g : ℝ, 0 < g ∧ ∀ᶠ t in atTop, g ≤ (W t h).saving := by
    intro h
    obtain ⟨g, hg0, hg1⟩ := EReal.lt_iff_exists_real_btwn.1 (hpos h)
    refine ⟨g, by exact_mod_cast hg0, ?_⟩
    exact (Filter.eventually_lt_of_lt_liminf hg1).mono fun t ht => by exact_mod_cast ht.le
  choose g hgpos hgev using key
  obtain ⟨g₀, hg₀pos, hg₀le⟩ : ∃ g₀ : ℝ, 0 < g₀ ∧ ∀ h, g₀ ≤ g h := by
    obtain ⟨h0⟩ := hne
    refine ⟨Finset.univ.inf' ⟨h0, Finset.mem_univ _⟩ g, ?_,
      fun h => Finset.inf'_le _ (Finset.mem_univ h)⟩
    exact (Finset.lt_inf'_iff _).2 fun h _ => hgpos h
  have hev : ∀ᶠ t in atTop, ∀ h, g₀ ≤ (W t h).saving := by
    rw [Filter.eventually_all]
    exact fun h => (hgev h).mono fun t ht => (hg₀le h).trans ht
  obtain ⟨N, hN⟩ := eventually_atTop.1 hev
  have hN' : ∀ t, max N t₀ ≤ t → ∀ h, g₀ ≤ (W t h).saving := fun t ht =>
    hN t ((le_max_left _ _).trans ht)
  refine ⟨max N t₀, le_max_right _ _, g₀, hg₀pos, hN', ?_, ?_⟩
  · have hbig : ∀ t, max N t₀ ≤ t → g₀ ≤ ⨅ h, (W t h).saving := fun t ht =>
      le_ciInf fun h => hN' t ht h
    have hge : ∀ n, ((n - max N t₀ : ℕ) : ℝ) * g₀ ≤ ∑ t ∈ range n, ⨅ h, (W t h).saving := by
      intro n
      calc ((n - max N t₀ : ℕ) : ℝ) * g₀ = ∑ _t ∈ Ico (max N t₀) n, g₀ := by
            rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
        _ ≤ ∑ t ∈ Ico (max N t₀) n, ⨅ h, (W t h).saving :=
            Finset.sum_le_sum fun t ht => hbig t (Finset.mem_Ico.1 ht).1
        _ ≤ ∑ t ∈ range n, ⨅ h, (W t h).saving :=
            Finset.sum_le_sum_of_subset_of_nonneg
              (fun t ht => Finset.mem_range.2 (Finset.mem_Ico.1 ht).2)
              fun t _ _ => Real.iInf_nonneg fun h => accommodative_homomorphism_saving_nonneg _
    refine tendsto_atTop_mono hge ?_
    exact (tendsto_natCast_atTop_atTop.comp (tendsto_sub_atTop_nat (max N t₀))).atTop_mul_const
      hg₀pos
  · intro H
    have hη : 0 < η := H.training.step_pos
    have ha : 0 < η * χ := mul_pos hη H.χ_pos
    exact accommodative_homomorphism_sum (fun t => X.defect (θ t))
      (fun t => savingError X W θ t) (accommodationRemainder L θ H.route η M ε j) (η * χ) g₀
      (max N t₀) ha hg₀pos (fun t => accommodative_homomorphism_defect_nonneg (X := X) (θ t))
      (accommodative_homomorphism_remainder_nonneg L P K W η χ M t₀ ε j H)
      (fun t ht => accommodative_homomorphism_savingError_ge W t g₀ (hN' t ht))
      (fun t ht => accommodative_homomorphism_bound_step L P K W η χ M t₀ ε j H t
        ((le_max_right _ _).trans ht))

end Data

/-! ### Lemma 803. Sufficient criteria of consistency -/

section Criteria
variable {Ω : Type z} [Fintype Ω] {Tok : Type z} [Fintype Tok] [DecidableEq Tok]
  {E : Type s} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {L : PredictionSetting Ω Tok E} {C : TrialCatalog.{z}} {X : CatalogExecution C E}
  [∀ i, CompleteSpace (X.Port i)] {θ : ℕ → E} {I : Set ℕ}
open ContinuousLinearMap (adjoint)

/-- Lemma 803. Sufficient criteria of consistency. The steps `t ∈ I` of Theorem 788 are, from `t₀`
on, the steps without a change of route. In both cases the coefficient `a = η χ` and the remainder
`r_t` of Theorem 801 coincide with those of Theorem 788 and of Proposition 790. -/
theorem sufficient_criteria (g : TrialGeometry L X θ I) (hθ : ∀ t, θ t ∈ L.Θ)
    (W : ℕ → C.History → ExecutionWays.{r}) (b : ℕ → ℝ) (η : ℝ) {Route : Type z}
    (route : E → Route) (t₀ : ℕ) (hI : ∀ t, t₀ ≤ t → (t ∈ I ↔ ¬ RouteChange route θ t))
    (j : ℕ → ℝ) :
    -- 1. under the conditions of Theorem 788
    (∀ ρ m : ℝ, 0 ≤ ρ → ρ < 1 → 0 < m →
      (∀ t ∈ I, ‖adjoint ((adjoint g.T).comp (g.Az t) - g.U t) (X.Y (θ t))‖ ≤
        ρ * ‖adjoint (g.U t) (X.Y (θ t))‖) →
      (∀ t ∈ I, m * weightedBlocks (fun h => (W t h).saving) (X.Y (θ t)) ≤
        ‖adjoint (g.U t) (X.Y (θ t))‖ ^ 2) →
      (∀ t ∈ I, ‖adjoint (g.Az t) (naturalError L (θ t) - g.T (X.Y (θ t)))‖ ≤ b t) →
      Summable (fun t => b t ^ 2) →
      (∀ t ∈ I, (1 - ρ) * m * savingError X W θ t - b t ^ 2 / (1 - ρ) ≤
        inner (gradient (fun z => ‖X.Y z‖ ^ 2) (θ t)) (gradient L.R (θ t))) ∧
      -- 3. for the first case
      Summable (fun t => b t ^ 2 / (1 - ρ)) ∧
      η * ((1 - ρ) * m) = η * (1 - ρ) * m ∧
      ∀ t, t₀ ≤ t → accommodationRemainder L θ route η g.M (fun t => b t ^ 2 / (1 - ρ)) j t =
        routedRemainder I (fun t => η * b t ^ 2 / (1 - ρ) +
          g.M * η ^ 2 / 2 * ‖gradient L.R (θ t)‖ ^ 2) j t) ∧
    -- 2. under the conditions of Proposition 790
    ∀ c m : ℝ, DirectedContract g W c m b →
      (∀ t ∈ I, c * m * savingError X W θ t - b t ^ 2 / c ≤
        inner (gradient (fun z => ‖X.Y z‖ ^ 2) (θ t)) (gradient L.R (θ t))) ∧
      -- 3. for the second case
      Summable (fun t => b t ^ 2 / c) ∧
      η * (c * m) = η * c * m ∧
      ∀ t, t₀ ≤ t → accommodationRemainder L θ route η g.M (fun t => b t ^ 2 / c) j t =
        routedRemainder I (fun t => η * b t ^ 2 / c +
          g.M * η ^ 2 / 2 * ‖gradient L.R (θ t)‖ ^ 2) j t := by
  refine ⟨?_, ?_⟩
  · intro ρ m hρ hρ1 hm hB hU hw hb
    have hq : 0 < 1 - ρ := by linarith
    refine ⟨fun t ht => ?_, hb.div_const _, by ring, fun t ht =>
      sufficient_criteria_remainder route t₀ hI b j η g.M (1 - ρ) t ht⟩
    have hS : m * savingError X W θ t ≤ ‖adjoint (g.U t) (X.Y (θ t))‖ ^ 2 := by
      have := hU t ht
      rwa [sufficient_criteria_saving] at this
    have hp := sufficient_criteria_inner_lower (adjoint (g.U t) (X.Y (θ t)))
      (g.contractMap t (X.Y (θ t))) ρ (by
        have := hB t ht
        rwa [sufficient_criteria_adjoint_sub] at this)
    have he : |@inner ℝ E _ (adjoint (g.U t) (X.Y (θ t))) (g.remainder t)| ≤
        b t * ‖adjoint (g.U t) (X.Y (θ t))‖ :=
      (abs_real_inner_le_norm _ _).trans (by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right (hw t ht : ‖g.remainder t‖ ≤ b t) (norm_nonneg _))
    have := sufficient_criteria_core _ _ _ (1 - ρ) (b t) m (savingError X W θ t) hq hp he hS
    rw [sufficient_criteria_gradient_D g t ht, sufficient_criteria_gradient_R g t ht (hθ t)]
    exact this
  · intro c m hc
    refine ⟨fun t ht => ?_, hc.summable.div_const _, by ring, fun t ht =>
      sufficient_criteria_remainder route t₀ hI b j η g.M c t ht⟩
    have hS : m * savingError X W θ t ≤ ‖adjoint (g.U t) (X.Y (θ t))‖ ^ 2 := by
      have := hc.changeable t ht
      rwa [sufficient_criteria_saving] at this
    have := sufficient_criteria_core _ _ _ c (b t) m (savingError X W θ t) hc.c_pos
      (hc.consistent t ht) (hc.scalar t ht) hS
    rw [sufficient_criteria_gradient_D g t ht, sufficient_criteria_gradient_R g t ht (hθ t)]
    exact this

end Criteria

/-! ### Lemma 804. Target concentrated on the stop symbol -/

open Classical in
/-- Lemma 804. Target concentrated on the stop symbol. The trial `i` has the weight `ω`, its
actual law is the masked softmax of the logits `l t`, and its target is concentrated on `eos`. -/
theorem target_on_stop_symbol {C : TrialCatalog.{u}} {Θ : Type v} (X : CatalogExecution C Θ)
    (θ : ℕ → Θ) (i : C.Index) (eos : X.Outcome i) (S : Finset (X.Outcome i)) (heos : eos ∈ S)
    (hS : ∃ a ∈ S, a ≠ eos) (l : ℕ → X.Outcome i → ℝ) (lInf : X.Outcome i → ℝ)
    (hl : ∀ a ∈ S, Tendsto (fun t => l t a) atTop (𝓝 (lInf a)))
    (hres : ∀ t, ∃ hq hp, X.result (θ t) i =
      .law (maskedSoftmax S (l t)) (fun a => if a = eos then 1 else 0) hq hp) :
    maskedSoftmax S lInf eos < 1 ∧
      0 < C.weight i / 2 * (1 - maskedSoftmax S lInf eos) ^ 2 ∧
      ((C.weight i / 2 * (1 - maskedSoftmax S lInf eos) ^ 2 : ℝ) : EReal) ≤
        liminf (fun t => (X.defect (θ t) : EReal)) atTop := by
  have hlt := target_on_stop_symbol_lt_one S eos heos hS lInf
  have hw : 0 < C.weight i := mul_pos (C.μ_pos _) (C.lam_pos _ _)
  refine ⟨hlt, mul_pos (div_pos hw two_pos) (pow_pos (sub_pos.2 hlt) 2), ?_⟩
  have hpt := target_on_stop_symbol_tendsto S eos heos l lInf hl
  have hreal : Tendsto (fun t => C.weight i / 2 * (1 - maskedSoftmax S (l t) eos) ^ 2) atTop
      (𝓝 (C.weight i / 2 * (1 - maskedSoftmax S lInf eos) ^ 2)) :=
    ((tendsto_const_nhds.sub hpt).pow 2).const_mul _
  have hE : Tendsto (fun t => ((C.weight i / 2 * (1 - maskedSoftmax S (l t) eos) ^ 2 : ℝ) :
      EReal)) atTop
      (𝓝 ((C.weight i / 2 * (1 - maskedSoftmax S lInf eos) ^ 2 : ℝ) : EReal)) :=
    EReal.tendsto_coe.2 hreal
  rw [← hE.liminf_eq]
  refine liminf_le_liminf (Filter.Eventually.of_forall fun t => ?_)
  obtain ⟨hq, hp, hr⟩ := hres t
  have hy := target_on_stop_symbol_y_sq X (θ t) i eos _ _ hq hp (by simp) hr
  have hd := target_on_stop_symbol_defect_ge X (θ t) i
  have h1 := mul_le_mul_of_nonneg_left hy hw.le
  exact EReal.coe_le_coe_iff.2 (by linarith)

end
end LTIntRelease.LTInt.Ch8
