/- Chapter 8, Section 8.14 of the paper: "Main Theorem".
Definitions 799, 800, Theorem 801, Lemmas 802, 803, 804. -/
import LTIntRelease.Chapter08.Section14.Lemmas

namespace LTIntRelease.LTInt.Ch8
open Finset P04 Ch5 Filter Topology
noncomputable section
universe u v w x y z s r

/-! ### Definition 799. Data of the theorem on accommodation

The language is `A : LanguageAlgebra Q`, the model is `L : PredictionSetting`, the catalog fixed
before training is `C : TrialCatalog`, the trajectory `θ` is that of an arbitrary training method, which
enters only through its steps `θ t - θ (t + 1)` (Definition 450), `W t h` are the admissible ways of executing the
history `h` at the step `t`, so that `(W t h).saving` is `G_t(h)`; the defect is `X.defect (θ t)`,
and `S_t` is `savingError X W θ t`. The acts of a
history and its actually reached states are given by `P : TracedExecution A X θ`, and the declared
domain by `K : P.DeclaredCovering`. -/

/- Definition 799: `RouteChange` in `Section14/Definitions.lean`. -/

section Data
variable {Q : Type u} {A : LanguageAlgebra.{u, v, w, x, y} Q}
  {Ω : Type z} [Fintype Ω] {Tok : Type z} [Fintype Tok] [DecidableEq Tok]
  {E : Type s} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {C : TrialCatalog.{z}} {X : CatalogExecution C E} {θ : ℕ → E}

/-! ### Definition 800. Conditions of accommodation -/

/- Definition 800: `CatalogConditions` (items 1-3), `ConsistentTraining` (item 4) and
`AccommodationConditions` in `Section14/Definitions.lean`. -/

/-! ### Theorem 801. Accommodative homomorphism -/

/-- The statement of Theorem 801 under the conditions on the actual steps: the formula of the step is
not used. -/
theorem accommodative_homomorphism_of_steps (L : PredictionSetting Ω Tok E) (P : TracedExecution A X θ)
    (K : P.DeclaredCovering) (W : ℕ → C.History → ExecutionWays.{r}) (a : ℕ → ℝ) (M : ℝ) (t₀ : ℕ)
    (e ν j : ℕ → ℝ) (H : StepAccommodation L P K W a M t₀ e ν j)
    (hG : Tendsto (fun n => ∑ t ∈ range n, a t * ⨅ h, (W t h).saving) atTop atTop) :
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
    let ρ := accommodationRemainder θ H.route M e j
    let B := defectBound X θ ρ ν H.noiseSum
    Summable ρ ∧
      (∀ t, t₀ ≤ t → B (t + 1) ≤
        B t - a t * ∑ h, C.μ h * (W t h).saving * X.e (θ t) h) ∧
      (∀ t, t₀ ≤ t → B (t + 1) ≤ B t) ∧
      -- the defect is at most `B` without the tail of the series of the noise
      (∀ t, X.defect (θ t) ≤ B t - (H.noiseSum - ∑ k ∈ range t, ν k)) ∧
      Tendsto B atTop (𝓝 0) ∧
      Tendsto (fun t => X.defect (θ t)) atTop (𝓝 0) := by
  have hρ0 := accommodative_homomorphism_remainder_nonneg L P K W a M t₀ e ν j H
  have hρs := accommodative_homomorphism_remainder_summable L P K W a M t₀ e ν j H
  haveI := accommodative_homomorphism_nonempty C
  obtain ⟨hBlim, hDlim⟩ := accommodative_homomorphism_limit (fun t => X.defect (θ t))
    (fun t => savingError X W θ t) (fun t => ⨅ h, (W t h).saving)
    (accommodationRemainder θ H.route M e j) ν a H.noiseSum t₀ H.rate_nonneg
    (fun t => accommodative_homomorphism_defect_nonneg (X := X) (θ t))
    (fun t => Real.iInf_nonneg fun h => accommodative_homomorphism_saving_nonneg _)
    (fun t => accommodative_homomorphism_savingError_ge W t _ fun h =>
      ciInf_le (Set.finite_range _).bddBelow h)
    H.noise_tendsto (defectBound X θ (accommodationRemainder θ H.route M e j) ν H.noiseSum)
    (fun t => rfl)
    (fun t ht => accommodative_homomorphism_bound_step L P K W a M t₀ e ν j H t ht) hG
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
    intro ρ B
    have hB := fun t ht => accommodative_homomorphism_bound_step L P K W a M t₀ e ν j H t ht
    refine ⟨hρs, hB, fun t ht => ?_, fun t => ?_, hBlim, hDlim⟩
    · have h1 := hB t ht
      have h2 := mul_nonneg (H.rate_nonneg t)
        (accommodative_homomorphism_savingError_nonneg (X := X) (θ := θ) W t)
      exact h1.trans (by linarith)
    · exact accommodative_homomorphism_bound_ge ρ _ _ hρ0 t

/-- Theorem 801. Accommodative homomorphism. The training is directed (Definition 450), and the
conditions of accommodation (Definition 800) hold. -/
theorem accommodative_homomorphism (L : PredictionSetting Ω Tok E) (P : TracedExecution A X θ)
    (K : P.DeclaredCovering) (W : ℕ → C.History → ExecutionWays.{r}) (Pm : ℕ → E →L[ℝ] E)
    (lam : ℕ → ℝ) (ξ n : ℕ → E) (a : ℕ → ℝ) (M : ℝ) (t₀ : ℕ) (e ν j : ℕ → ℝ)
    (H : AccommodationConditions L P K W Pm lam ξ n a M t₀ e ν j)
    (hG : Tendsto (fun n => ∑ t ∈ range n, a t * ⨅ h, (W t h).saving) atTop atTop) :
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
    let ρ := accommodationRemainder θ H.route M (stepViolation X θ n e) j
    let B := defectBound X θ ρ ν H.noiseSum
    Summable ρ ∧
      (∀ t, t₀ ≤ t → B (t + 1) ≤
        B t - a t * ∑ h, C.μ h * (W t h).saving * X.e (θ t) h) ∧
      (∀ t, t₀ ≤ t → B (t + 1) ≤ B t) ∧
      -- the defect is at most `B` without the tail of the series of the noise
      (∀ t, X.defect (θ t) ≤ B t - (H.noiseSum - ∑ k ∈ range t, ν k)) ∧
      Tendsto B atTop (𝓝 0) ∧
      Tendsto (fun t => X.defect (θ t)) atTop (𝓝 0) :=
  accommodative_homomorphism_of_steps L P K W a M t₀ (stepViolation X θ n e) ν j H.toSteps hG

/-- The estimate of Theorem 801 for a finite training: it uses neither the divergence of the sum of the
savings nor the behaviour of the method after the last step. -/
theorem accommodation_finite_training (L : PredictionSetting Ω Tok E) (P : TracedExecution A X θ)
    (K : P.DeclaredCovering) (W : ℕ → C.History → ExecutionWays.{r}) (a : ℕ → ℝ) (M : ℝ) (t₀ : ℕ)
    (e ν j : ℕ → ℝ) (H : StepAccommodation L P K W a M t₀ e ν j) (n : ℕ) :
    ∑ k ∈ range n, a (t₀ + k) * savingError X W θ (t₀ + k) ≤
      X.defect (θ t₀) - X.defect (θ (t₀ + n)) +
        ∑ k ∈ range n, (accommodationRemainder θ H.route M e j (t₀ + k) + ν (t₀ + k)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 := accommodative_homomorphism_step L P K W a M t₀ e ν j H (t₀ + n) (by omega)
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ← add_assoc t₀ n 1]
    linarith

/-- The deviations of a directed training are summable with the weights `‖∇D(θ_t)‖` when the gradient
of the defect is bounded on the trajectory. -/
theorem deviations_of_bounded_gradient {n : ℕ → E} (B : ℝ)
    (hB : ∀ t, ‖gradient (fun z => ‖X.Y z‖ ^ 2) (θ t)‖ ≤ B) (hn : Summable (fun t => ‖n t‖)) :
    Summable (fun t => ‖gradient (fun z => ‖X.Y z‖ ^ 2) (θ t)‖ * ‖n t‖) :=
  Summable.of_nonneg_of_le (fun t => mul_nonneg (norm_nonneg _) (norm_nonneg _))
    (fun t => mul_le_mul_of_nonneg_right (hB t) (norm_nonneg _)) (hn.mul_left B)

/-! ### Lemma 802. Stably positive saving -/

/-- Lemma 802. Stably positive saving. The sum of the rates of the training is infinite. Item 2 is
stated under the conditions on the actual steps, which follow from the conditions of accommodation
(`AccommodationConditions.toSteps`). -/
theorem stably_positive_saving (L : PredictionSetting Ω Tok E) (P : TracedExecution A X θ)
    (K : P.DeclaredCovering) (W : ℕ → C.History → ExecutionWays.{r}) (a : ℕ → ℝ) (M : ℝ) (t₀ : ℕ)
    (e ν j : ℕ → ℝ) (ha : ∀ t, 0 ≤ a t)
    (has : Tendsto (fun n => ∑ t ∈ range n, a t) atTop atTop)
    (hpos : ∀ h, 0 < liminf (fun t => ((W t h).saving : EReal)) atTop) :
    ∃ t₁ ≥ t₀, ∃ g₀ : ℝ, 0 < g₀ ∧
      -- 1. a common lower bound; the condition of Theorem 801 holds
      (∀ t, t₁ ≤ t → ∀ h, g₀ ≤ (W t h).saving) ∧
      Tendsto (fun n => ∑ t ∈ range n, a t * ⨅ h, (W t h).saving) atTop atTop ∧
      -- 2. the defect weighted by the rates is summable
      ∀ H : StepAccommodation L P K W a M t₀ e ν j,
        Summable (fun t => a (t₁ + t) * X.defect (θ (t₁ + t))) ∧
          g₀ * ∑' t, a (t₁ + t) * X.defect (θ (t₁ + t)) ≤
            defectBound X θ (accommodationRemainder θ H.route M e j) ν H.noiseSum t₁ := by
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
  · obtain ⟨T, hT⟩ : ∃ T, T = max N t₀ := ⟨_, rfl⟩
    rw [← hT] at hN'
    have hbig : ∀ t, T ≤ t → g₀ ≤ ⨅ h, (W t h).saving := fun t ht => le_ciInf fun h => hN' t ht h
    have hge : ∀ n, g₀ * ∑ t ∈ range n, a t - g₀ * ∑ t ∈ range T, a t ≤
        ∑ t ∈ range n, a t * ⨅ h, (W t h).saving := by
      intro n
      have h0 : ∀ t, 0 ≤ a t * ⨅ h, (W t h).saving := fun t =>
        mul_nonneg (ha t) (Real.iInf_nonneg fun h => accommodative_homomorphism_saving_nonneg _)
      have h1 : ∀ t ∈ range n, g₀ * a t - (if t ∈ range T then g₀ * a t else 0) ≤
          a t * ⨅ h, (W t h).saving := by
        intro t _
        by_cases ht : t ∈ range T
        · rw [if_pos ht, sub_self]
          exact h0 t
        · rw [if_neg ht, sub_zero, mul_comm]
          exact mul_le_mul_of_nonneg_left
            (hbig t (not_lt.1 fun h => ht (Finset.mem_range.2 h))) (ha t)
      have h2 := Finset.sum_le_sum h1
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_filter, ← Finset.mul_sum] at h2
      have h3 : ∑ t ∈ (range n).filter (· ∈ range T), a t ≤ ∑ t ∈ range T, a t :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (fun t ht => (Finset.mem_filter.1 ht).2) fun t _ _ => ha t
      linarith [mul_le_mul_of_nonneg_left h3 hg₀pos.le]
    refine tendsto_atTop_mono hge ?_
    exact tendsto_atTop_add_const_right _ _ (has.const_mul_atTop hg₀pos)
  · intro H
    exact accommodative_homomorphism_sum (fun t => X.defect (θ t))
      (fun t => savingError X W θ t) (accommodationRemainder θ H.route M e j) ν a H.noiseSum g₀
      (max N t₀) hg₀pos ha
      (fun t => accommodative_homomorphism_defect_nonneg (X := X) (θ t))
      (fun t => accommodative_homomorphism_savingError_nonneg W t) H.noise_tendsto _ (fun t => rfl)
      (fun t ht => accommodative_homomorphism_savingError_ge W t g₀ (hN' t ht))
      (fun t ht => accommodative_homomorphism_bound_step L P K W a M t₀ e ν j H t
        ((le_max_right _ _).trans ht))

end Data

/-! ### Lemma 803. Sufficient criteria of consistency -/

section Criteria
variable {Ω : Type z} [Fintype Ω] {Tok : Type z} [Fintype Tok] [DecidableEq Tok]
  {E : Type s} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {L : PredictionSetting Ω Tok E} {C : TrialCatalog.{z}} {X : CatalogExecution C E}
  [∀ i, CompleteSpace (X.Port i)] {θ : ℕ → E} {I : Set ℕ}
open ContinuousLinearMap (adjoint)

/-- Lemma 803. Sufficient criteria of consistency. The direction of the training at the steps `t ∈ I` is
`P_t ∇R(θ_t) + n_t`, where `P_t = Q_t* Q_t` and `n_t = λ_t θ_t` is the weight decay. The conditions of
Theorem 788 and of Proposition 790 are taken in the metric of the step, and `m_t` may depend on the
step. -/
theorem sufficient_criteria (g : TrialGeometry L X θ I) (Q : ℕ → E →L[ℝ] E) (n : ℕ → E)
    (hθ : L.Training θ) (W : ℕ → C.History → ExecutionWays.{r}) (b m : ℕ → ℝ)
    (hrest : ∀ t ∈ I, |(inner (Q t (adjoint (g.U t) (X.Y (θ t)))) (Q t (g.remainder t)) : ℝ) +
      inner (adjoint (g.U t) (X.Y (θ t))) (n t)| ≤ b t * ‖Q t (adjoint (g.U t) (X.Y (θ t)))‖)
    (hb : Summable (fun t => b t ^ 2))
    (hU : ∀ t ∈ I, m t * weightedBlocks (fun h => (W t h).saving) (X.Y (θ t)) ≤
      ‖Q t (adjoint (g.U t) (X.Y (θ t)))‖ ^ 2) :
    -- 1. under the conditions of Theorem 788
    (∀ ρ : ℝ, 0 ≤ ρ → ρ < 1 →
      (∀ t ∈ I, ‖Q t (adjoint ((adjoint g.T).comp (g.Az t) - g.U t) (X.Y (θ t)))‖ ≤
        ρ * ‖Q t (adjoint (g.U t) (X.Y (θ t)))‖) →
      (∀ t ∈ I, (1 - ρ) * m t * savingError X W θ t - b t ^ 2 / (1 - ρ) ≤
        inner (gradient (fun z => ‖X.Y z‖ ^ 2) (θ t))
          (adjoint (Q t) (Q t (gradient L.R (θ t))) + n t)) ∧
      Summable (fun t => b t ^ 2 / (1 - ρ))) ∧
    -- 2. under the conditions of Proposition 790
    ∀ c : ℝ, 0 < c →
      (∀ t ∈ I, c * ‖Q t (adjoint (g.U t) (X.Y (θ t)))‖ ^ 2 ≤
        inner (Q t (adjoint (g.U t) (X.Y (θ t)))) (Q t (g.contractMap t (X.Y (θ t))))) →
      (∀ t ∈ I, c * m t * savingError X W θ t - b t ^ 2 / c ≤
        inner (gradient (fun z => ‖X.Y z‖ ^ 2) (θ t))
          (adjoint (Q t) (Q t (gradient L.R (θ t))) + n t)) ∧
      Summable (fun t => b t ^ 2 / c) := by
  have main : ∀ κ : ℝ, 0 < κ →
      (∀ t ∈ I, κ * ‖Q t (adjoint (g.U t) (X.Y (θ t)))‖ ^ 2 ≤
        inner (Q t (adjoint (g.U t) (X.Y (θ t)))) (Q t (g.contractMap t (X.Y (θ t))))) →
      ∀ t ∈ I, κ * m t * savingError X W θ t - b t ^ 2 / κ ≤
        inner (gradient (fun z => ‖X.Y z‖ ^ 2) (θ t))
          (adjoint (Q t) (Q t (gradient L.R (θ t))) + n t) := fun κ hκ hc t ht =>
    by
      haveI : CompleteSpace E := FiniteDimensional.complete ℝ E
      have hS := hU t ht
      rw [diffcond_wb_Y] at hS
      rw [metric_gradient_D g t ht, metric_gradient_R g t ht (hθ.mem t)]
      exact metric_core (Q t) _ _ _ _ κ (b t) (m t) _ hκ (hc t ht) (hrest t ht) hS
  refine ⟨fun ρ _ hρ1 hB => ⟨?_, hb.div_const _⟩, fun c hc hC => ⟨main c hc hC, hb.div_const _⟩⟩
  refine main (1 - ρ) (by linarith) (fun t ht => ?_)
  refine metric_inner_lower _ _ ρ ?_
  have := hB t ht
  rwa [metric_adjoint_sub, map_sub] at this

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
