/- Chapter 1, Section 1.6 "Output Interfaces and Probabilistic Laws".
Results: Lemma 83, Corollary 86, Theorem 89, Theorem 90, Proposition 92, Proposition 93,
Theorem 96, Theorem 97.
Definitions 79, 80, 81, 82, 84, 87, 88, 91, 94, 95 are in `Section06/Definitions.lean`;
the helper lemmas are in `Section06/Lemmas/`. Example 85 is not formalized. -/
import LTIntRelease.Chapter01.Section06.Definitions
import LTIntRelease.Chapter01.Section06.Lemmas.Records
import LTIntRelease.Chapter01.Section06.Lemmas.Posterior
import LTIntRelease.Chapter01.Section06.Lemmas.Comparison
import LTIntRelease.Chapter01.Section06.Lemmas.Bridge
import LTIntRelease.Chapter01.Section06.Lemmas.LengthStacks
import LTIntRelease.Chapter01.Section06.Lemmas.Interpolation
import LTIntRelease.Chapter01.Section06.Lemmas.ModernProfileSteps
import LTIntRelease.Support.LTabs.A07.Geometry
import LTIntRelease.Support.LTabs.A10.ComparisonBridges
import LTIntRelease.Support.LTabs.A11.Interpolation

namespace LTIntRelease.LTInt.Ch1
noncomputable section

/- Definition 79: `DecodingInterface` in `Section06/Definitions.lean`. -/

/- Definition 80: `A07.Greedy`, `A07.strictRegion`, `A07.pointKernel` (used in `Definitions.lean`
as the maximum selection and its uniqueness). -/

/- Definition 81: `MeasurableKernel` in `Section06/Definitions.lean`. -/

/- Definition 82: `A07.margin`, `A07.competitors`, `A07.minMargin`. -/

section Lemma83
open MeasureTheory LTIntRelease.LTabs.A07
open scoped BigOperators ENNReal

/-- Lemma 83. Perturbation of the pairwise margins. If `w = z + δ`, then the margins change by
the difference of the perturbations, the unique maximum is preserved exactly when all new
pairwise margins are positive, the pairwise bound `|δ_a - δ_b| < m_{ab}(z)` is sufficient, and
the minimum margin loses at most `2 ε` when `‖δ‖ ≤ ε`. -/
theorem margin_change {A : Type*} [Fintype A] [DecidableEq A] (z w δ : A → ℝ)
    (hδ : ∀ b, δ b = w b - z b) :
    -- 1. pairwise margins change by the difference of the perturbations
    (∀ a b, margin w a b = margin z a b + δ a - δ b) ∧
    -- 2. a unique maximum is preserved iff all new pairwise margins are positive
    (∀ a, z ∈ strictRegion id a →
      (w ∈ strictRegion id a ↔ ∀ b, b ≠ a → 0 < margin w a b)) ∧
    -- 3. the pairwise bound is sufficient for the preservation
    (∀ a, z ∈ strictRegion id a → (∀ b, b ≠ a → |δ a - δ b| < margin z a b) →
      w ∈ strictRegion id a) ∧
    -- 4. the minimum margin loses at most 2 ε
    (∀ a (hn : (competitors a).Nonempty) (ε : ℝ), ‖δ‖ ≤ ε →
      minMargin z a hn - 2 * ε ≤ minMargin w a hn) := by
  have h1 : ∀ a b, margin w a b = margin z a b + δ a - δ b := by
    intro a b
    rw [margin_delta z w a b, hδ a, hδ b]
  refine ⟨h1, ?_, ?_, ?_⟩
  · intro a _
    constructor
    · intro hw b hb
      have := hw b hb
      unfold margin
      simp only [id] at this
      linarith
    · intro h b hb
      have := h b hb
      unfold margin at this
      simp only [id]
      linarith
  · intro a _ hb b hne
    exact strict_after_pair_bound z w a (fun b hne => by
      have := hb b hne
      rw [h1 a b]
      have e : margin z a b + δ a - δ b - margin z a b = δ a - δ b := by ring
      rw [e]
      exact this) b hne
  · intro a hn ε hε
    apply minMargin_after_uniform_bound z w a hn ε
    intro b
    rw [← hδ b, ← Real.norm_eq_abs]
    exact (norm_le_pi_norm δ b).trans hε

end Lemma83

/- Definition 84: `A07.softmaxT` in `Support/LTabs/A07/Decoders.lean`. -/

/- Example 85 is not formalized. -/

section Corollary86
open MeasureTheory LTIntRelease.LTabs.A07
open scoped BigOperators ENNReal

/-- Corollary 86. Stability of a unique maximum. If `a` is the unique maximizer of `z` and
`ε = m_a(z)/2`, every perturbation `δ` with `2‖δ‖ < m_a(z)` keeps `a` the unique maximizer, and
the bound is sharp: a perturbation of norm exactly `m_a(z)/2` creates a tie. -/
theorem unique_max_stable {A : Type*} [Fintype A] [DecidableEq A] (z : A → ℝ) (a : A)
    (hz : z ∈ strictRegion id a) (hn : (competitors a).Nonempty) :
    -- 1. stability under small perturbations
    (∀ δ : A → ℝ, 2 * ‖δ‖ < minMargin z a hn → z + δ ∈ strictRegion id a) ∧
    -- 2. sharpness: a perturbation of norm `m_a(z) / 2` creates a tie
    (∃ b, b ≠ a ∧ ∃ δ : A → ℝ, ‖δ‖ = minMargin z a hn / 2 ∧ margin (z + δ) a b = 0 ∧
      (∀ c, (z + δ) c ≤ (z + δ) a) ∧ z + δ ∉ strictRegion id a) := by
  have hpos : 0 < minMargin z a hn := by
    rw [minMargin_pos_iff]
    intro b hb
    exact hz b hb
  constructor
  · intro δ hδ
    have hle : minMargin z a hn - 2 * ‖δ‖ ≤ minMargin (z + δ) a hn :=
      minMargin_after_uniform_bound z (z + δ) a hn ‖δ‖ (fun b => by
        have : (z + δ) b - z b = δ b := by simp
        rw [this, ← Real.norm_eq_abs]
        exact norm_le_pi_norm δ b)
    have hp : 0 < minMargin (z + δ) a hn := by linarith
    rw [minMargin_pos_iff] at hp
    exact hp
  · obtain ⟨b, hb, he⟩ := minMargin_attained z a hn
    set m := minMargin z a hn with hm
    have hba : b ≠ a := hb
    have hab : a ≠ b := hba.symm
    unfold margin at he
    let δ : A → ℝ := fun c => if c = a then -m / 2 else if c = b then m / 2 else 0
    have hδa : δ a = -m / 2 := by simp [δ]
    have hδb : δ b = m / 2 := by simp [δ, hba]
    have hδc : ∀ c, c ≠ a → c ≠ b → δ c = 0 := by
      intro c h1 h2
      simp [δ, h1, h2]
    have habs1 : |(-m / 2)| = m / 2 := by
      rw [abs_of_neg (by linarith)]; ring
    have habs2 : |m / 2| = m / 2 := abs_of_pos (by linarith)
    have hnorm : ‖δ‖ = m / 2 := by
      apply le_antisymm
      · rw [pi_norm_le_iff_of_nonneg (by linarith)]
        intro c
        by_cases hca : c = a
        · rw [hca, hδa, Real.norm_eq_abs, habs1]
        · by_cases hcb : c = b
          · rw [hcb, hδb, Real.norm_eq_abs, habs2]
          · rw [hδc c hca hcb]
            simp
            linarith
      · have := norm_le_pi_norm δ b
        rw [hδb, Real.norm_eq_abs, habs2] at this
        exact this
    refine ⟨b, hb, δ, hnorm, ?_, ?_, ?_⟩
    · show (z + δ) a - (z + δ) b = 0
      simp only [Pi.add_apply, hδa, hδb]
      linarith
    · intro c
      by_cases hca : c = a
      · rw [hca]
      · by_cases hcb : c = b
        · rw [hcb]
          simp only [Pi.add_apply, hδa, hδb]
          linarith
        · have hle := minMargin_le z a c hn hca
          unfold margin at hle
          simp only [Pi.add_apply, hδa, hδc c hca hcb]
          linarith
    · intro hmem
      have h := hmem b hb
      simp only [id, Pi.add_apply, hδa, hδb] at h
      linarith

end Corollary86

/- Definition 87: `JointRecord`, `JointRecord.W`, `JointRecord.law` and, for variable lengths or a
finite family of profiles, `SigmaRecord` (a measurable record with values in the disjoint union
`Sigma W`) and `FamilyRecord` (such a record together with the transitions, the domains and the
almost sure computation in the slice of the record) in `Section06/Definitions.lean`;
`JointRecord.toFamily` in `Section06/Lemmas/Records.lean` connects the record of one computation with them. -/

/- Definition 88: `FiniteProtocol` in `Section06/Definitions.lean` (the rules 1-3 are required on the
histories of length less than `T` and of positive conditional mass). -/

section Theorem89
open MeasureTheory LTIntRelease.LTabs.A10
open scoped BigOperators ENNReal

/-- Theorem 89. The joint law of a finite protocol. The kernel `κ` of the record is a measurable
probability kernel, the joint law `J` is a probability measure with first marginal `μ` and second
marginal `P(E) = ∫ κ(z, E) dμ(z)`, the law of every prefix is the joint law of the shorter
protocol, `J` is concentrated on admissible records, and the law of the length and of the manner
of termination is an image of `J`. -/
theorem joint_measure {Z B : Type*} [MeasurableSpace Z] [Fintype B] (P : FiniteProtocol Z B) :
    -- 1. `κ` is a measurable probability kernel
    (∃ K : ProbabilityTheory.Kernel Z (Fin P.T → Option B), ProbabilityTheory.IsMarkovKernel K ∧
      ∀ z E, K z E = ENNReal.ofReal (P.kappa z E)) ∧
    -- 2. `J` is a joint probability measure with the first marginal `μ` and the second marginal
    -- `P(E) = ∫ κ(z, E) dμ(z)`
    (IsProbabilityMeasure P.J ∧
      (∀ S : Set (Z × (Fin P.T → Option B)), MeasurableSet S →
        P.J S = ∫⁻ z, ∑ y, S.indicator (fun w => ENNReal.ofReal (P.q w.1 w.2)) (z, y) ∂P.μ) ∧
      P.J.map Prod.fst = P.μ ∧
      ∀ E, P.J.map Prod.snd E = ∫⁻ z, ENNReal.ofReal (P.kappa z E) ∂P.μ) ∧
    -- 3. `J(U × E) = ∫_U κ(z, E) dμ(z)`
    (∀ U, MeasurableSet U → ∀ E, P.J (U ×ˢ E) = ∫⁻ z in U, ENNReal.ofReal (P.kappa z E) ∂P.μ) ∧
    -- 4. the prefix law of length `s ≤ T`
    (∀ s (hs : s ≤ P.T),
      P.J.map (fun w => (w.1, restrictRecord hs w.2)) = recordJoint P.μ P.k s) ∧
    -- 5. the measure is concentrated on admissible records
    P.J {w | ¬ P.AdmissibleRecord w.1 w.2} = 0 ∧
    -- 6. the law of the length and of the manner of termination is an image of `J`
    (Measurable (fun w : Z × (Fin P.T → Option B) => (recordLength w.2, endedByEos P.eos w.2)) ∧
      ∀ E : Set (ℕ × Bool),
        P.J.map (fun w => (recordLength w.2, endedByEos P.eos w.2)) E =
          ∫⁻ z, ∑ y, ((fun y => (recordLength y, endedByEos P.eos y)) ⁻¹' E).indicator
            (fun y => ENNReal.ofReal (P.q z y)) y ∂P.μ) := by
  classical
  haveI := P.prob
  have hk : ∀ z h, (∀ a, 0 ≤ P.k z h a) ∧ ∑ a, P.k z h a = 1 :=
    fun z h => ⟨P.nonneg z h, P.sum_one z h⟩
  have hm := P.measurable_k
  have hJ : P.J = recordJoint P.μ P.k P.T := rfl
  have hmeas : Measurable (fun w : Z × (Fin P.T → Option B) =>
      (recordLength w.2, endedByEos P.eos w.2)) :=
    measurable_from_prod_countable (fun y =>
      (measurable_const : Measurable fun _ : Z => (recordLength y, endedByEos P.eos y)))
  refine ⟨?_, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, hmeas, ?_⟩
  · refine ⟨finiteKernel (fun z y => recordMass (P.k z) y)
      (fun z => record_normalized P.k hk P.T z) (fun y => measurable_recordMass P.k hm y),
      inferInstance, ?_⟩
    intro z E
    change (finitePMF (fun y => recordMass (P.k z) y) (record_normalized P.k hk P.T z)).toMeasure E
      = _
    rw [finitePMF_set]
    exact ofReal_sum_indicator E _ (fun y => recordMass_nonneg _ (hk z) y)
  · rw [hJ]
    exact recordJoint_isProb P.μ P.k hk hm P.T
  · intro S hS
    rw [hJ]
    exact recordJoint_apply P.μ P.k hk hm P.T S hS
  · rw [hJ]
    exact recordJoint_fst P.μ P.k hk hm P.T
  · intro E
    rw [hJ]
    exact recordJoint_snd P.μ P.k hk hm P.T E
  · intro U hU E
    rw [hJ]
    exact recordJoint_rect P.μ P.k hk hm P.T U hU E
  · intro s hs
    rw [hJ]
    exact recordJoint_restrict P.μ P.k hk hm hs
  · exact P.J_inadmissible_zero
  · intro E
    rw [hJ, recordJoint_eq_joint P.μ P.k hk hm P.T]
    exact termination_record_law P.μ _ _ _ _ hmeas E ((Set.to_countable E).measurableSet)

end Theorem89

section Theorem90
open MeasureTheory LTIntRelease.LTabs.A10
open scoped BigOperators ENNReal
open LTIntRelease.Literature.ModernCausal.Stochastic (Normalized NormalKernel)

/-- Theorem 90. The conditional law after a prefix. For a history `h` of positive mass, the
posterior law of `Z` is a probability measure with the stated density, the prefix event splits
as mass times posterior law, the next-symbol transition is a probability vector that gives the
mass of the extended prefix, and the posterior after observing `h a` is obtained from the posterior
after `h` by the density `k(z, h, a) / k̄(h, a)`, where `k̄(h, a)` is the next marginal transition
`Posterior.transition`. An arbitrary normalized extension on histories of zero mass does not change
the law of the record. -/
theorem conditional_after_prefix {Z B : Type*} [MeasurableSpace Z] [Fintype B]
    (P : FiniteProtocol Z B) (h : List (Option B)) (hs : h.length ≤ P.T) :
    -- 1. the conditional law of `Z` and the next marginal transition
    (0 < Posterior.mass P.μ P.k h →
      IsProbabilityMeasure (Posterior.law P.μ P.k h) ∧
      (∀ U, MeasurableSet U → Posterior.law P.μ P.k h U =
        ENNReal.ofReal ((∫ z in U, Posterior.weight P.k h z ∂P.μ) / Posterior.mass P.μ P.k h)) ∧
      (∀ U, MeasurableSet U →
        P.J (U ×ˢ {y | (List.ofFn y).take h.length = h}) =
          ENNReal.ofReal (Posterior.mass P.μ P.k h) * Posterior.law P.μ P.k h U) ∧
      (h.length < P.T →
        (∀ a, 0 ≤ Posterior.transition P.μ P.k h a) ∧
        ∑ a, Posterior.transition P.μ P.k h a = 1 ∧
        ∀ a, P.J.map Prod.snd {y | (List.ofFn y).take (h.length + 1) = h ++ [a]} =
          ENNReal.ofReal (Posterior.mass P.μ P.k h) *
            ENNReal.ofReal (Posterior.transition P.μ P.k h a))) ∧
    -- 2. the law after observing `h a`
    (0 < Posterior.mass P.μ P.k h → h.length < P.T → ∀ a, 0 < Posterior.transition P.μ P.k h a →
      Posterior.law P.μ P.k (h ++ [a]) =
        (Posterior.law P.μ P.k h).withDensity
          (fun z => ENNReal.ofReal (P.k z h a / Posterior.transition P.μ P.k h a))) ∧
    -- 3. an arbitrary normalized extension on histories of zero mass does not change the
    -- marginal law of the record
    (∀ f : List (Option B) → Option B → ℝ, (∀ g, (∀ a, 0 ≤ f g a) ∧ ∑ a, f g a = 1) →
      ∀ y : Fin P.T → Option B, P.J.map Prod.snd {y} =
        ENNReal.ofReal (recordMass (Posterior.extendedTransition P.μ P.k f) y)) := by
  classical
  haveI := P.prob
  have hk : ∀ z h, (∀ a, 0 ≤ P.k z h a) ∧ ∑ a, P.k z h a = 1 :=
    fun z h => ⟨P.nonneg z h, P.sum_one z h⟩
  have hm := P.measurable_k
  have hJ : P.J = recordJoint P.μ P.k P.T := rfl
  have hlint : ∀ (g : List (Option B)) (U : Set Z),
      ∫⁻ z in U, ENNReal.ofReal (Posterior.weight P.k g z) ∂P.μ =
        ENNReal.ofReal (∫ z in U, Posterior.weight P.k g z ∂P.μ) := by
    intro g U
    rw [weight_eq]
    exact (ofReal_integral_eq_lintegral_ofReal
      ((prefix_integrable P.μ P.k hk hm g).restrict)
      (ae_of_all _ (fun z => histMass_nonneg (P.k z) (hk z) [] g))).symm
  refine ⟨?_, ?_, ?_⟩
  · intro hpos
    have hpos' : 0 < prefixProb P.μ P.k h := by rwa [mass_eq] at hpos
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [law_eq]
      exact posterior_probability P.μ P.k hk hm h hpos'
    · intro U hU
      exact law_apply P.μ P.k hk hm h hpos' U hU
    · intro U hU
      rw [J_fiber P h h.length rfl hs U hU, hlint, law_apply P.μ P.k hk hm h hpos' U hU,
        ← ENNReal.ofReal_mul hpos.le]
      congr 1
      field_simp
    · intro hlt
      have htr : ∀ a, Posterior.transition P.μ P.k h a =
          prefixProb P.μ P.k (h ++ [a]) / prefixProb P.μ P.k h :=
        fun a => transition_eq P.μ P.k hk hm h a hpos'
      refine ⟨?_, ?_, ?_⟩
      · intro a
        rw [htr a]
        exact div_nonneg (prefix_nonneg P.μ P.k hk _) hpos'.le
      · simp only [htr]
        rw [← Finset.sum_div, prefix_children P.μ P.k hk hm h, div_self hpos'.ne']
      · intro a
        have hlen : (h ++ [a]).length = h.length + 1 := by simp
        have hs' : h.length + 1 ≤ P.T := hlt
        have hmeasS : MeasurableSet
            {y : Fin P.T → Option B | (List.ofFn y).take (h.length + 1) = h ++ [a]} :=
          (Set.toFinite _).measurableSet
        rw [Measure.map_apply measurable_snd hmeasS]
        have hset : (Prod.snd : Z × (Fin P.T → Option B) → Fin P.T → Option B) ⁻¹'
            {y | (List.ofFn y).take (h.length + 1) = h ++ [a]} =
            Set.univ ×ˢ {y | (List.ofFn y).take (h.length + 1) = h ++ [a]} := by
          ext w; simp
        have e1 : (∫ z, Posterior.weight P.k (h ++ [a]) z ∂P.μ) =
            prefixProb P.μ P.k (h ++ [a]) := by
          rw [← mass_eq]; rfl
        have hne := hpos'.ne'
        rw [hset, J_fiber P (h ++ [a]) (h.length + 1) hlen hs' Set.univ MeasurableSet.univ,
          hlint, Measure.restrict_univ, e1, ← ENNReal.ofReal_mul hpos.le, htr a, mass_eq]
        congr 1
        field_simp
  · intro hpos hlt a hta
    have hpos' : 0 < prefixProb P.μ P.k h := by rwa [mass_eq] at hpos
    exact law_update P.μ P.k hk hm h a hpos' hta
  · intro f hf y
    rw [hJ, recordJoint_snd P.μ P.k hk hm P.T {y}]
    simp_rw [sum_indicator_singleton]
    have hw : ∀ z, recordMass (P.k z) y = prefixWeight P.k (List.ofFn y) z := by
      intro z
      rw [recordMass_eq_histMass]
      rfl
    simp_rw [hw]
    rw [← ofReal_integral_eq_lintegral_ofReal (prefix_integrable P.μ P.k hk hm _)
      (ae_of_all _ (fun z => histMass_nonneg (P.k z) (hk z) [] _))]
    change ENNReal.ofReal (prefixProb P.μ P.k (List.ofFn y)) = _
    rw [recordMass_eq_histMass, extendedTransition_eq P.μ P.k hk hm f,
      marginal_histMass P.μ P.k hk hm f]

end Theorem90

/- Definition 91: `tvDist` and `relEntropy` in `Section06/Definitions.lean`. -/

section Propositions92and93
open LTIntRelease.Literature.ModernCausal
open LTIntRelease.Literature.ModernCausal.Stochastic hiding Path
open LTIntRelease.Literature.ModernCausal.S61
open scoped BigOperators

universe u

/-- Proposition 92. Total variation through stepwise differences. If the next-symbol laws of two
kernels differ in total variation by at most `τ_t` at every history of length `t < T`, then the
laws of the records of length `T` differ by at most `1 - ∏ (1 - τ_t)`, and this bound is at
most `min (1, ∑ τ_t)`. -/
theorem tv_stepwise {A : Type u} [Fintype A] (T : ℕ) (k l : List A → A → ℝ)
    (hk : ∀ h, (∀ a, 0 ≤ k h a) ∧ ∑ a, k h a = 1)
    (hl : ∀ h, (∀ a, 0 ≤ l h a) ∧ ∑ a, l h a = 1)
    (τ : ℕ → ℝ) (hτ : ∀ t < T, 0 ≤ τ t ∧ τ t ≤ 1)
    (hstep : ∀ h : List A, h.length < T → tvDist (k h) (l h) ≤ τ h.length) :
    tvDist (fun y : Fin T → A => recordMass k y) (fun y : Fin T → A => recordMass l y) ≤
        1 - ∏ t ∈ Finset.range T, (1 - τ t) ∧
      1 - ∏ t ∈ Finset.range T, (1 - τ t) ≤ min 1 (∑ t ∈ Finset.range T, τ t) := by
  classical
  letI : Fintype (Stochastic.Path.{u, u} A T) := pathFintype A T
  set τ' : ℕ → ℝ := fun t => if t < T then τ t else 0 with hτ'
  have hτ'1 : ∀ t, 0 ≤ τ' t ∧ τ' t ≤ 1 := by
    intro t
    by_cases ht : t < T
    · simpa [hτ', ht] using hτ t ht
    · simp [hτ', ht]
  have hprod : ∏ t ∈ Finset.range T, (1 - τ' t) = ∏ t ∈ Finset.range T, (1 - τ t) := by
    apply Finset.prod_congr rfl
    intro t ht
    simp [hτ', Finset.mem_range.1 ht]
  have hsum : ∑ t ∈ Finset.range T, τ' t = ∑ t ∈ Finset.range T, τ t := by
    apply Finset.sum_congr rfl
    intro t ht
    simp [hτ', Finset.mem_range.1 ht]
  have hk' : NormalKernel (spliceKernel T k l) := fun h => splice_normalized T k l hk hl h
  have hl' : NormalKernel l := fun h => hl h
  have hcong : ∀ y : Fin T → A, recordMass (spliceKernel T k l) y = recordMass k y := by
    intro y
    exact (recordMass_congr k (spliceKernel T k l) T
      (fun g hg => by simp [spliceKernel, hg]) y).symm
  have hstep' : ∀ g : List A,
      LTIntRelease.LTabs.A10.tv (spliceKernel T k l g) (l g) ≤ τ' g.length := by
    intro g
    by_cases hg : g.length < T
    · simp only [spliceKernel, hg, if_true, hτ']
      rw [← tvDist_eq_tv]
      exact hstep g hg
    · simp only [spliceKernel, hg, if_false, hτ']
      rw [tv_self]
  have hmain := LTIntRelease.LTabs.A10.path_tv_product.{u, u} (spliceKernel T k l) l hk' hl' τ'
    (fun t => (hτ'1 t).2) hstep' T []
  have heq := tvDist_record_eq.{u, u} (spliceKernel T k l) l T
  simp only [hcong] at heq
  simp only [List.length_nil, zero_add] at hmain
  have hnon : 0 ≤ ∏ t ∈ Finset.range T, (1 - τ' t) :=
    LTIntRelease.LTabs.A10.product_nonneg τ' hτ'1 T
  have hts := LTIntRelease.LTabs.A10.product_to_sum τ' hτ'1 T
  rw [hprod] at hmain hnon hts
  rw [hsum] at hts
  refine ⟨?_, ?_⟩
  · rw [heq]
    exact hmain
  · exact le_min (by linarith) hts

/-- Proposition 93. Relative entropy through stepwise differences. If the supports of the
next-symbol laws agree and their relative entropies are at most `d_t` at every history of length
`t < T`, then the relative entropy of the laws of the records is at most `∑ d_t`, and their total
variation is at most `min (1, √((1/2) ∑ d_t))`. -/
theorem relEntropy_stepwise {A : Type u} [Fintype A] (T : ℕ) (k l : List A → A → ℝ)
    (hk : ∀ h, (∀ a, 0 ≤ k h a) ∧ ∑ a, k h a = 1)
    (hl : ∀ h, (∀ a, 0 ≤ l h a) ∧ ∑ a, l h a = 1)
    (hsupp : ∀ h : List A, h.length < T → ∀ a, k h a = 0 ↔ l h a = 0)
    (d : ℕ → ℝ) (hd : ∀ h : List A, h.length < T → relEntropy (k h) (l h) ≤ (d h.length : EReal)) :
    -- 1. the relative entropy of the laws
    relEntropy (fun y : Fin T → A => recordMass k y) (fun y : Fin T → A => recordMass l y) ≤
        ((∑ t ∈ Finset.range T, d t : ℝ) : EReal) ∧
    -- 2. the total variation of the laws
    tvDist (fun y : Fin T → A => recordMass k y) (fun y : Fin T → A => recordMass l y) ≤
      min 1 (Real.sqrt ((1 / 2) * ∑ t ∈ Finset.range T, d t)) := by
  classical
  letI : Fintype (Stochastic.Path.{u, u} A T) := pathFintype A T
  set d' : ℕ → ℝ := fun t => if t < T then d t else 0 with hd'
  have hk' : NormalKernel (spliceKernel T k l) := fun h => splice_normalized T k l hk hl h
  have hl' : NormalKernel l := fun h => hl h
  have hs' : KLTree.KernelSupport (spliceKernel T k l) l := by
    intro h a
    by_cases hh : h.length < T
    · simp only [spliceKernel, hh, if_true]
      exact hsupp h hh a
    · simp [spliceKernel, hh]
  have hcong : ∀ y : Fin T → A, recordMass (spliceKernel T k l) y = recordMass k y := by
    intro y
    exact (recordMass_congr k (spliceKernel T k l) T
      (fun g hg => by simp [spliceKernel, hg]) y).symm
  have hKL : ∀ h : List A, h.length < T →
      KL.divergence (k h) (l h) ≤ d h.length := by
    intro h hh
    have e1 := relEntropy_eq_divergence (k h) (l h) (hk h).1 (hsupp h hh)
    have e2 := hd h hh
    rw [e1] at e2
    exact EReal.coe_le_coe_iff.mp e2
  have hdnn : ∀ t < T, 0 ≤ d t := by
    intro t ht
    rcases isEmpty_or_nonempty A with hA | ⟨⟨a0⟩⟩
    · have := (hk []).2
      simp at this
    · have hlen : (List.replicate t a0).length < T := by simpa using ht
      have h1 := hKL _ hlen
      have h2 := KL.nonnegative (k (List.replicate t a0)) (l (List.replicate t a0))
        (hk _) (hl _) (hsupp _ hlen)
      simp only [List.length_replicate] at h1
      linarith
  have he : ∀ t, 0 ≤ d' t := by
    intro t
    by_cases ht : t < T
    · simp [hd', ht, hdnn t ht]
    · simp [hd', ht]
  have hb : ∀ h : List A, KL.divergence (spliceKernel T k l h) (l h) ≤ d' h.length := by
    intro h
    by_cases hh : h.length < T
    · simp only [spliceKernel, hh, if_true, hd']
      exact hKL h hh
    · simp only [spliceKernel, hh, if_false, hd']
      rw [KL.self]
  have hsum : ∑ t ∈ Finset.range T, d' t = ∑ t ∈ Finset.range T, d t := by
    apply Finset.sum_congr rfl
    intro t ht
    simp [hd', Finset.mem_range.1 ht]
  have hKLmain := KLTree.path_kl_bound (spliceKernel T k l) l hk' hl' hs' d' he hb T []
  simp only [List.length_nil, zero_add] at hKLmain
  rw [hsum] at hKLmain
  have hTV := LTIntRelease.LTabs.A10.path_tv_kl.{u, u} (spliceKernel T k l) l hk' hl' hs' d' he hb T []
  simp only [List.length_nil, zero_add] at hTV
  rw [hsum] at hTV
  have heq := tvDist_record_eq.{u, u} (spliceKernel T k l) l T
  simp only [hcong] at heq
  have hdiv := divergence_record_eq.{u, u} (spliceKernel T k l) l T
  have hsame := sameSupport_record (spliceKernel T k l) l hs' T
  refine ⟨?_, ?_⟩
  · have hre := relEntropy_eq_divergence
      (fun y : Fin T → A => recordMass (spliceKernel T k l) y) (fun y : Fin T → A => recordMass l y)
      (fun y => recordMass_nonneg _ (fun h => splice_normalized T k l hk hl h) y) hsame
    have hcong' : (fun y : Fin T → A => recordMass k y) =
        (fun y : Fin T → A => recordMass (spliceKernel T k l) y) := by
      funext y; exact (hcong y).symm
    rw [hcong', hre, hdiv]
    exact EReal.coe_le_coe_iff.mpr hKLmain
  · rw [heq]
    convert hTV using 3
    ring

end Propositions92and93

/- Definition 94: `WorkingState`, `WorkingSequence`, `workingNorm`, `ReferenceOperation`,
`ReferenceProgram` (`ReferenceProgram.run`), `Representation` and the instances `LengthStack` (blocks
that depend on the length of the text; `LengthStack.run`, `LengthStack.scores`) in
`Section06/Definitions.lean`. The common cube of the working states is the bound of the working norm. The stacks of the library carry a
representation (`stackRepresentation`, `Section06/Lemmas/Bridge.lean`) and are instances
(`LengthStack.ofStack`); an instance of Definition 1 with a division of its profile gives an
instance whose blocks are the steps of the division (`LengthStack.ofDivision`,
`LengthStack.ofDivision_runFrom`, `LengthStack.ofDivision_run`) and whose scores are the output of the
instance when its readout reads the readout of the division (`LengthStack.ofDivision_scores`), all in
`Section06/Lemmas/LengthStacks.lean`. For the profile `modernProfile` this instance is
`LengthStack.ofStack` of the stack of the library (`modern_ofStack_eq_ofDivision`, with the
identification `modernLiveEquiv` of the live spaces with the working states) and its scores are the
output of the profile (`modern_scores_eq_output`), all in `Section06/Lemmas/ModernProfileSteps.lean`. -/

/- Definition 95: `IsInitialization`, `StartOnlyAtZero`, `causalAggregation`, `localUpdate`,
`LengthLocalContract`, `LengthScoreContract`, `LengthNumericReadoutContract`,
`WeakComponentConditions`, `StrongComponentConditions` in `Section06/Definitions.lean`. The class of
instances need not be prefix consistent; the contracts of the library pass over to it
(`LengthStack.ofStack_localContract`, `strongComponentConditions_ofStack`,
`weakComponentConditions_ofStack` in `Section06/Lemmas/LengthStacks.lean`; the context length `cap` is a
parameter of `WeakComponentConditions` and `StrongComponentConditions`). The operations
C1 and C2 are the primitives of the library `A11.step`, computed on finite sequences
(`step_realized`), and
the reference program of a library program (`programReference`) consists of such operations
(`programReference_isElementary`) and has the same run (`programReference_run`), all in
`Section06/Lemmas/Bridge.lean`. -/

section Theorem96
open scoped BigOperators
open LTIntRelease.LTabs.A11
open LTIntRelease.Literature.ModernCausal
open LTIntRelease.Literature.ModernCausal.FiniteReference
open LTIntRelease.Literature.ModernCausal.AnchorSimulation

/-- Theorem 96. Finite interpolation. Let `D` be a finite set of words over the alphabet `A`, `v` a
table, and `k` any number not smaller than the lengths of the words of `D` (the context length of
the working coordinates `dim A O k`). Item 1: one finite reference program `F`, whose width is
`max 1 |D|`, consists of the operations C1 and C2 and writes `v p` exactly into the output working
coordinates at the last position of every word `p ∈ D` with the start symbol; the program is the
reference program (`ReferenceProgram.run`, Definition 94) of the operations of Definition 95 that
the library program performs (`programReference`, with the bridge lemmas of
`Section06/Lemmas/Bridge.lean`), run on the working states `bosWordSequence` of the finite word
(the indicators of the tokens, `embedding_isInitialization`). Item 2: for the profile of the same
program `F`, under the class conditions C0--C3 with the strong C4 (Definition 95; the class
conditions are about the instances `LengthStack` over the program, the same program that is run
in item 1, whose blocks may depend on the length of the text and which need not be prefix
consistent), one instance approximates the table `v` of the output scores `wordScores` on all of `D`
to any accuracy `η > 0`. Item 3: under the weak C4, for every law `f : D → O` there is a program, and
one instance of it, such that `f` is uniformly strictly realized by the output scores. The scores
`M.wordScores p` of the word `p` are the scores of the last position of the text of length `|p| + 1`
that consists of the start symbol followed by `p` (`bosText`, `LengthStack.scores`). The class
conditions of items 2 and 3 are taken at a context length `cap` that is not smaller than the lengths
`|p| + 1` of these texts, so that a context of length at least `1 + max |p|` suffices (the length is a
parameter of the conditions, Definition 95; it holds in particular for `cap = k + 1`); the program of
item 1 and 2 does not depend on `η`, on `cap` and on the class, and for the library stacks the scores
are the logits `wordLogits`. The
paper's words are nonempty and the output alphabet is nonempty; here empty words and an empty
alphabet `O` are allowed (the statement is more general, the paper's case is an instance). -/
theorem finite_interpolation {A O : Type} [Fintype A] [Fintype O] [DecidableEq A]
    [DecidableEq O] [Nonempty A] (D : Finset (List A)) (v : List A → O → ℝ)
    (k : ℕ) (hk : ∀ p ∈ D, p.length ≤ k) :
    (∃ F : FFSpec (dim A O k), F.width = max 1 D.card ∧
      -- 1. the program of the operations C1 and C2 writes `v` exactly into the output coordinates
      ((programReference (Interpolation.interpolationProgram F)).IsElementary ∧
        ∀ p ∈ D, ∀ b,
          ((programReference (Interpolation.interpolationProgram F)).run
            (bosWordSequence (embedding (O := O) k) p)) (Fin.last p.length)
              (Reference.outIndex (A := A) k b) = v p b) ∧
      -- 2. under C0--C3 and the strong C4 at a context length `cap` not smaller than the lengths
      -- `|p| + 1` of the texts, one instance of the profile of this program approximates the table
      -- to any accuracy
      (∀ cap : ℕ, (∀ p ∈ D, p.length + 1 ≤ cap) →
        ∀ belongs : ∀ {d : ℕ} {P : Program d}, LengthStack P (Option A) O → Prop,
        StrongComponentConditions (Option A) O cap belongs → ∀ η : ℝ, 0 < η →
          ∃ M : LengthStack (Interpolation.interpolationProgram F) (Option A) O, belongs M ∧
            ∀ p ∈ D, ∀ b, |M.wordScores p b - v p b| ≤ η)) ∧
    -- 3. under the weak C4 at such a context length, every law is uniformly strictly realizable by
    -- one instance
    (∀ f : List A → O, ∃ F : FFSpec (dim A O k), F.width = max 1 D.card ∧
      ∀ cap : ℕ, (∀ p ∈ D, p.length + 1 ≤ cap) →
      ∀ belongs : ∀ {d : ℕ} {P : Program d}, LengthStack P (Option A) O → Prop,
        WeakComponentConditions (Option A) O cap belongs →
          ∃ M : LengthStack (Interpolation.interpolationProgram F) (Option A) O, belongs M ∧
            UniformlyStrictlyRealized D f (fun p b => M.wordScores p b)) := by
  obtain ⟨F, hF, hexact⟩ := Interpolation.finite_exact D k hk v
  refine ⟨⟨F, hF, ⟨programReference_isElementary _, fun p hp b => ?_⟩, ?_⟩, ?_⟩
  · rw [programReference_run_word]
    exact hexact p hp b
  · intro cap hcap belongs hc η hη
    exact finite_numeric_len D k v F hexact cap hcap belongs hc η hη
  · intro f
    exact finite_labels_len D k hk f

end Theorem96

section Theorem97
open scoped BigOperators
open LTIntRelease.LTabs
open LTIntRelease.LTabs.A11
open LTIntRelease.LTabs.A11.ParameterProfile
open LTIntRelease.Literature.ModernCausal
open DenseHeads LocalMaps

/-- Theorem 97. The realization bridge for the concrete modern profile. The profile is
`modernProfile` (`Section06/Lemmas/ModernProfile.lean`): an architecture profile of Definition 1 whose
graph is a chain of `P.depth` layers (RMSNorm before attention and before the fully connected part, one
head with the full causal mask `j ≤ i` and RoPE in the queries and the keys only, residual sums, a
SwiGLU fully connected part, and an independent output readout with the final RMSNorm); it does not
depend on the accuracy. The hypotheses are a finite program `P` of the operations C1 and C2, an
initialization `emb` (exactness of the embedding is the condition C0 of `LocalContract`), selected
output coordinates `r`, a fixed `ε > 0` and a fixed bounded cube `R` of working states. Item 1: for
every accuracy `δ` of the operations and every accuracy `e` of the readout there are one scale `m` and
one point `θ` of the parameter space such that the compatible representation `modernStack` satisfies the
conditions C0--C3 with the accuracy `δ` and the strong C4 with the accuracy `e`, and is blockwise
equal to the model with the parameters `θ`: the embedding, every block and the readout are those of
`modelOf ε he θ`, the operations carry the whole image of the representation into itself (not only the
cube), and at every maximal length, every length and every text the values of all residual streams
and the output of the profile at the parameters `θ` are the states and the logits of this model; at
every context length the instance `LengthStack.ofStack M` is the instance `LengthStack.ofDivision` of
the steps of the division of `modernProfile` at the parameters `θ`, with the states of the boundaries
identified with the working states of one position (`modernLiveEquiv`,
`modern_ofStack_eq_ofDivision`), and the readout of the division on every state of the last boundary
is the readout of `M` (`modern_readoutOf_eq_readout`), so that the conditions C3 and the strong C4 of
`M` are the conditions of the steps and of the readout of the profile itself on all states of the cube;
the class of the instances `LengthStack.ofStack M` of such stacks `M` (`Modern.modernMember`; the
passage `LengthStack.ofStack` turns a stack of the library into an instance of Definition 94, and for
it the local contract and the readout contracts pass over) satisfies Definition 95 with the strong C4,
at every context length `cap`. Item 2: the sizes of the profile
(the number of vertices of the graph, the dimensions of the interfaces, the number of parameters) are
finite and do not depend on the length. Item 3: at each context length the computation of the
division of the profile into steps (Definition 3) is jointly `C^1` in the states and the parameters:
each step (a map on the whole space), the composition of the steps, the output readout and the input
map. Item 4: the profile
is positionally homogeneous, its steps are prefix consistent (Definition 8, the compatible extension to
larger lengths), and every text of length between `1` and the maximal length is admissible for every
point of the parameter space. -/
theorem realization_bridge {d : ℕ} {A O : Type} [Fintype A] [Fintype O] [DecidableEq A]
    (P : A11.Program d) (emb : A → Work d) (r : O → Fin d) (ε : ℝ) (he : 0 < ε)
    (R : ℝ) (hR : 0 ≤ R) :
    -- 1. one profile for every accuracy, and for every accuracy one set of parameters and one
    -- compatible representation: conditions C0--C3 and the strong C4, blockwise equal to the model
    ((∀ δ e : ℝ, 0 < δ → 0 < e →
        ∃ (m : ℕ) (θ : Theta A O d P.depth (widths P)),
          let M := Modern.modernStack P emb r ε he m
          LocalContract M emb R δ ∧ NumericReadoutContract M r R e ∧
          (∀ (l : Fin P.depth) (u : Stream d),
            ∃ v : Stream d, M.block l (mapStream M.encode u) = mapStream M.encode v) ∧
          (∀ a, M.embed a = embeddingOf θ a) ∧
          (∀ l, M.block l = DenseDecoder.blockEval ((modelOf ε he θ).blocks l)) ∧
          (∀ (x : Work (d + 1)) (b : O), M.readout x b = evalMap (readoutOf ε he θ) x b) ∧
          (∀ (s : ℕ → A) (i : ℕ), A11.logits M s i = DenseDecoder.logits (modelOf ε he θ) s i) ∧
          (∀ (cap n : ℕ) (a : Fin n → A) (s : ℕ → A), (∀ j : Fin n, s j.val = a j) →
            (∀ (k : Fin (P.depth + 1)) (i : Fin n),
              (modernProfile A O d P.depth (widths P) ε cap).value a
                  (modernParam A O d P.depth (widths P) θ, ()) (ModernVertex.stream k) i =
                DenseDecoder.states (modelOf ε he θ) s k.val i.val) ∧
            (∀ (i : Fin n) (b : O),
              (modernProfile A O d P.depth (widths P) ε cap).output a
                  (modernParam A O d P.depth (widths P) θ, ()) i b =
                DenseDecoder.logits (modelOf ε he θ) s i.val b)) ∧
          -- the instance `LengthStack.ofStack M` is the stack of the steps of the division of the
          -- profile at the parameters `θ`: its blocks are the steps of the profile on the states
          -- of the boundaries (identified with the working states of one position), so the
          -- contracts C3 and the strong C4 for it are those of the steps of the profile
          (∀ cap : ℕ, LengthStack.ofStack M =
            LengthStack.ofDivision (modernDivision A O d P.depth (widths P) ε cap)
              ⟨modernParam A O d P.depth (widths P) θ, Set.mem_univ _⟩ () P rfl (d + 1)
              (stackRepresentation M) (modernLiveEquiv A O d P.depth (widths P) ε cap)
              M.embed M.readout) ∧
          -- the readout of the division on every state of the last boundary is the readout of `M`
          (∀ (cap n : ℕ) (x : (modernDivision A O d P.depth (widths P) ε cap).StateSpace P.depth n)
            (i : Fin n) (b : O),
            (modernDivision A O d P.depth (widths P) ε cap).readoutOf x
                (modernParam A O d P.depth (widths P) θ, ()) i b =
              M.readout (modernLiveEquiv A O d P.depth (widths P) ε cap P.depth le_rfl (x i)) b)) ∧
      ∀ cap : ℕ, StrongComponentConditions A O cap
        (fun {d : ℕ} {P : Program d} (N : LengthStack P A O) =>
          ∃ M : Stack P A O, Modern.modernMember ε he M ∧ N = LengthStack.ofStack M)) ∧
    -- 2. the sizes of the profile are finite and do not depend on the length
    (∀ cap : ℕ,
      FiniteDimensional ℝ (modernProfile A O d P.depth (widths P) ε cap).ParamSpace ∧
      Fintype.card (modernProfile A O d P.depth (widths P) ε cap).graph.Vertex =
        6 * P.depth + 1 ∧
      (∀ v, (modernProfile A O d P.depth (widths P) ε cap).graph.outDim v = d + 1) ∧
      (modernProfile A O d P.depth (widths P) ε cap).paramCount =
        (d + 1) * Fintype.card A + (d + 1) * Fintype.card O + (d + 1) +
          ∑ l : Fin P.depth, (d + 1) * (6 + 2 * d + 3 * widths P l)) ∧
    -- 3. at each context length the computation is jointly C^1 in the states and the parameters
    (∀ cap n : ℕ,
      (∀ ℓ < P.depth,
        ContDiff ℝ 1 ((modernDivision A O d P.depth (widths P) ε cap).step n ℓ)) ∧
      ContDiffOn ℝ 1
        (A01.runOn ((modernDivision A O d P.depth (widths P) ε cap).step n)
          (modernDivision A O d P.depth (widths P) ε cap).numSteps)
        (A01.runDomain ((modernDivision A O d P.depth (widths P) ε cap).step n)
          ((modernDivision A O d P.depth (widths P) ε cap).stepDomain n)
          (modernDivision A O d P.depth (widths P) ε cap).numSteps) ∧
      ContDiff ℝ 1 (fun p : (modernDivision A O d P.depth (widths P) ε cap).StateSpace
          (modernDivision A O d P.depth (widths P) ε cap).numSteps n ×
          ((modernProfile A O d P.depth (widths P) ε cap).ParamSpace ×
            (modernProfile A O d P.depth (widths P) ε cap).Ext) =>
        (modernDivision A O d P.depth (widths P) ε cap).readoutOf p.1 p.2) ∧
      ∀ a : Fin n → A,
        ContDiff ℝ 1 (fun θ : (modernProfile A O d P.depth (widths P) ε cap).ParamSpace =>
          (modernDivision A O d P.depth (widths P) ε cap).inputState a (θ, ()))) ∧
    -- 4. positional homogeneity and the compatible extension to larger lengths
    (∀ cap : ℕ,
      (modernProfile A O d P.depth (widths P) ε cap).PositionallyHomogeneous ∧
      PrefixConsistentSteps
        (E := fun ℓ _ => (modernDivision A O d P.depth (widths P) ε cap).LiveSpace ℓ) cap
        (modernDivision A O d P.depth (widths P) ε cap).numSteps
        (fun ℓ n => (modernDivision A O d P.depth (widths P) ε cap).stepDomain n ℓ)
        (fun ℓ n => (modernDivision A O d P.depth (widths P) ε cap).step n ℓ) ∧
      ∀ (n : ℕ) (a : Fin n → A), 1 ≤ n → n ≤ cap →
        ∀ θ : (modernProfile A O d P.depth (widths P) ε cap).ParamSpace,
          (modernProfile A O d P.depth (widths P) ε cap).Admissible a (θ, ())) := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · intro δ e hδ he'
    obtain ⟨m, hLocal, hRead⟩ := Modern.choose_joint_scale P ε R δ e hR hδ he'
    refine ⟨m, witnessTheta P emb r ε (BOSCode.q m) (Hardy.N m), ?_⟩
    intro M
    refine ⟨Modern.local_contract P emb r ε R δ he hR m hLocal, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro u hu b
      exact (Modern.numeric_readout_error P emb r ε R he hR m u hu b).trans hRead
    · intro l u
      exact ⟨ReferenceBlocks.actualStep (Transport.toOp (P.op l)) ε (BOSCode.q m) (Hardy.N m) u,
        ReferenceBlocks.compileOp_exact (Transport.toOp (P.op l)) ε (BOSCode.q m) (Hardy.N m) he
          (BOSCode.q_pos m) (Hardy.N_pos m) u⟩
    · intro a
      rfl
    · intro l
      exact congrArg DenseDecoder.blockEval
        (witness_blocks P emb r ε (BOSCode.q m) (Hardy.N m) he l).symm
    · intro x b
      exact (witness_readout P emb r ε (BOSCode.q m) (Hardy.N m) he x b).symm
    · intro s i
      exact (Modern.logits_model P emb r ε he m s i).trans
        (witness_logits P emb r ε he m s i).symm
    · intro cap n a s hs
      exact ⟨fun k i => value_stream_at ε cap he _ a s hs k i,
        fun i b => output_at ε cap he _ a s hs i b⟩
    · intro cap
      exact modern_ofStack_eq_ofDivision P emb r ε he m cap
    · intro cap n x i b
      exact modern_readoutOf_eq_readout P emb r ε he m cap n x i b
  · intro cap
    exact strongComponentConditions_ofStack cap (Modern.modernMember ε he)
      (Modern.modern_numeric_class_contract A O ε he)
  · intro cap
    exact ⟨inferInstance, modernVertex_card P.depth, fun _ => rfl,
      slot_card A O d P.depth (widths P)⟩
  · intro cap n
    exact ⟨fun ℓ hℓ => step_contDiff A O d P.depth (widths P) ε cap he hℓ n,
      run_contDiffOn A O d P.depth (widths P) ε cap he n,
      readout_contDiff A O d P.depth (widths P) ε cap he n,
      fun a => input_contDiff A O d P.depth (widths P) ε cap a⟩
  · intro cap
    exact ⟨modernProfile_homogeneous A O d P.depth (widths P) ε cap,
      step_prefixConsistent A O d P.depth (widths P) ε cap he,
      fun n a hn hc θ => modernProfile_admissible ε cap θ a hn hc⟩

end Theorem97

end
end LTIntRelease.LTInt.Ch1
