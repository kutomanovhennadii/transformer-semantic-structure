/- Shared formal support for the paper results.
In the paper: Section 1.6.
Related paper statements: Theorem 89, Theorem 90. -/
import LTIntRelease.Support.LTabs.A10.PathJoint
import LTIntRelease.Support.LTabs.A06.Operations
import LTIntRelease.Support.LTabs.A09.Transport

namespace LTIntRelease.LTabs.A10
open MeasureTheory Set Filter
open scoped BigOperators ENNReal
open Classical
open LTIntRelease.Literature.ModernCausal.Stochastic
noncomputable section

-- The sigma type retains the state type at each admissible length/profile.
theorem sigma_measurableSet_iff {I : Type*} {X : I → Type*}
    [∀ i, MeasurableSpace (X i)] (S : Set (Sigma X)) :
    MeasurableSet S ↔ ∀ i, MeasurableSet (Sigma.mk i ⁻¹' S) := by
  change @MeasurableSet (Sigma X) (⨅ i, (inferInstance : MeasurableSpace (X i)).map (Sigma.mk i)) S ↔ _
  exact MeasurableSpace.measurableSet_iInf

theorem sigma_run_measurable {Ω I : Type*} [MeasurableSpace Ω] [Fintype I]
    [MeasurableSpace I] [MeasurableSingletonClass I] {X : I → Type*}
    [∀ i, MeasurableSpace (X i)] (j : Ω → I) (hj : Measurable j)
    (x : ∀ i, Ω → X i) (hx : ∀ i, Measurable (x i)) :
    Measurable (fun w => (⟨j w, x (j w) w⟩ : Sigma X)) := by
  intro S hS
  have he : (fun w => (⟨j w, x (j w) w⟩ : Sigma X)) ⁻¹' S =
      ⋃ i, (j ⁻¹' {i}) ∩ (x i ⁻¹' (Sigma.mk i ⁻¹' S)) := by
    ext w
    simp only [mem_preimage, mem_iUnion, mem_inter_iff, mem_singleton_iff]
    constructor
    · intro h
      exact ⟨j w, rfl, h⟩
    · rintro ⟨i, hi, h⟩
      subst i
      exact h
  rw [he]
  exact MeasurableSet.iUnion (fun i => (hj (measurableSet_singleton i)).inter
    (hx i ((sigma_measurableSet_iff S).mp hS i)))

theorem finite_ae_domains {Ω I : Type*} [MeasurableSpace Ω] [Fintype I]
    (μ : Measure Ω) (U : I → Set Ω) (hu : ∀ i, ∀ᵐ w ∂μ, w ∈ U i) :
    ∀ᵐ w ∂μ, ∀ i, w ∈ U i := by
  exact (ae_all_iff).2 hu

theorem extension_agrees_ae {Ω X Y : Type*} [MeasurableSpace Ω]
    [MeasurableSpace X] [MeasurableSpace Y] (μ : Measure Ω)
    (x : Ω → X) (U : Set X) (f : U → Y) (g : Ω → Y) (y : Y)
    (hu : ∀ᵐ w ∂μ, x w ∈ U)
    (hg : ∀ w (hw : x w ∈ U), g w = f ⟨x w, hw⟩) :
    g =ᵐ[μ] (fun w => if hw : x w ∈ U then f ⟨x w, hw⟩ else y) := by
  classical
  filter_upwards [hu] with w hw
  simpa [hw] using hg w hw

theorem intervention_run_bridge {Ω : Type*} [MeasurableSpace Ω]
    {X : ℕ → Type*} [∀ l, MeasurableSpace (X l)]
    (I : ∀ l, A06.Intervention (Ω × X l) (X (l+1)))
    (init : Ω → X 0) (hi : Measurable init) (hm : ∀ l, Measurable (I l).act)
    (μ : Measure Ω) (n : ℕ)
    (ha : ∀ l < n, ∀ᵐ w ∂μ, (w, randomRun (fun l => (I l).act) init l w) ∈ (I l).dom) :
    Measurable (fun w => fun l : Fin (n+1) => randomRun (fun l => (I l).act) init l.val w)
      ∧ (∀ᵐ w ∂μ, ∀ l : Fin n,
        (w, randomRun (fun l => (I l).act) init l.val w) ∈ (I l.val).dom) :=
  ⟨trace_measurable _ _ hi hm n, finite_ae_domains μ _ (fun l => ha l.val l.isLt)⟩

theorem markov_history_contract {H S A : Type*}
    (state : H → S) (next : H → A → ℝ) (k : S → A → ℝ)
    (h : ∀ x a, next x a = k (state x) a) (x y : H)
    (he : state x = state y) : next x = next y := by
  funext a
  rw [h, h, he]

section JointObservation
variable {Z A : Type*} [MeasurableSpace Z] [Fintype A]
variable [MeasurableSpace A] [MeasurableSingletonClass A]
variable (μ : Measure Z) [IsProbabilityMeasure μ]
variable (p : Z → A → ℝ) (hp : ∀ z, Normalized (p z))
variable (hm : ∀ a, Measurable (fun z => p z a))

/- Paper: Theorem 89 "Joint measure of a finite autoregression" (Section 1.6). -/
theorem joint_event (B : Set (Z × A)) (hB : MeasurableSet B) :
    joint μ p hp hm B =
      ∫⁻ z, ∑ a, (Prod.mk z ⁻¹' B).indicator (fun a => ENNReal.ofReal (p z a)) a ∂μ := by
  unfold joint
  rw [Measure.compProd_apply hB]
  apply lintegral_congr
  intro z
  exact finitePMF_set (p z) (hp z) (Prod.mk z ⁻¹' B)

theorem joint_event_rectangle (U : Set Z) (hU : MeasurableSet U) (E : Set A)
    (hE : MeasurableSet E) :
    joint μ p hp hm (U ×ˢ E) =
      ∫⁻ z in U, ∑ a, E.indicator (fun a => ENNReal.ofReal (p z a)) a ∂μ := by
  unfold joint
  rw [Measure.compProd_apply_prod hU hE]
  exact lintegral_congr (fun z => finitePMF_set (p z) (hp z) E)

theorem finite_measure_ext_singletons (ν ν' : Measure A)
    (h : ∀ a, ν {a} = ν' {a}) : ν = ν' := by
  classical
  ext E hE
  have he : E = ⋃ a ∈ Finset.univ.filter (fun a => a ∈ E), ({a} : Set A) := by
    ext a
    simp
  have hd : Set.PairwiseDisjoint (↑(Finset.univ.filter (fun a => a ∈ E)))
      (fun a : A => ({a} : Set A)) := by
    intro a ha b hb hab
    show Disjoint ({a} : Set A) ({b} : Set A)
    rw [Set.disjoint_left]
    intro x hx hy
    exact hab ((show x = a from hx).symm.trans (show x = b from hy))
  rw [he, measure_biUnion_finset hd (fun a _ => measurableSet_singleton a),
    measure_biUnion_finset hd (fun a _ => measurableSet_singleton a)]
  exact Finset.sum_congr rfl (fun a _ => h a)

/- Paper: Theorem 89 "Joint measure of a finite autoregression" (Section 1.6). -/
theorem joint_snd_mixture :
    (joint μ p hp hm).map Prod.snd =
      (finitePMF (mixture μ p) (mixture_normalized μ p hp hm)).toMeasure := by
  apply finite_measure_ext_singletons
  intro a
  rw [Measure.map_apply measurable_snd (measurableSet_singleton a)]
  have he : (Prod.snd : Z × A → A) ⁻¹' ({a} : Set A) = (Set.univ : Set Z) ×ˢ ({a} : Set A) := by
    ext x; simp
  rw [he, joint_marginal_mass μ p hp hm a]
  change ENNReal.ofReal (mixture μ p a) = _
  symm
  rw [PMF.toMeasure_apply_singleton _ a (measurableSet_singleton a)] <;> rfl

theorem joint_integral (f : Z × A → ℝ)
    (hf : Integrable f (joint μ p hp hm)) :
    (∫ x, f x ∂joint μ p hp hm) =
      ∫ z, ∑ a, p z a * f (z,a) ∂μ := by
  unfold joint at hf ⊢
  rw [Measure.integral_compProd hf]
  apply integral_congr_ae
  exact ae_of_all μ (fun z => by
    change (∫ a, f (z,a) ∂(finitePMF (p z) (hp z)).toMeasure) = _
    rw [PMF.integral_eq_sum]
    apply Finset.sum_congr rfl
    intro a ha
    simp [finitePMF_apply, ENNReal.toReal_ofReal ((hp z).1 a), smul_eq_mul])

theorem joint_predicate (Q : Z → A → Prop)
    (hQ : MeasurableSet {x : Z × A | Q x.1 x.2}) :
    joint μ p hp hm {x | Q x.1 x.2} =
      ∫⁻ z, ∑ a, if Q z a then ENNReal.ofReal (p z a) else 0 ∂μ := by
  classical
  rw [joint_event μ p hp hm _ hQ]
  apply lintegral_congr
  intro z
  apply Finset.sum_congr rfl
  intro a ha
  by_cases h : Q z a <;> simp [Set.indicator, h]

theorem internal_kernel_composition {H : Type*} [MeasurableSpace H]
    (K : ProbabilityTheory.Kernel Z H) [ProbabilityTheory.IsMarkovKernel K]
    (d : H → A → ℝ) (hd : ∀ h, Normalized (d h))
    (hdm : ∀ a, Measurable (fun h => d h a)) (z : Z) (a : A) :
    (ProbabilityTheory.Kernel.comp (finiteKernel d hd hdm) K) z {a} =
      ∫⁻ h, ENNReal.ofReal (d h a) ∂K z := by
  rw [ProbabilityTheory.Kernel.comp_apply' _ _ _ (measurableSet_singleton a)]
  simp only [finiteKernel_singleton]

end JointObservation

section Posterior
variable {Z A : Type*} [MeasurableSpace Z] [Fintype A]
variable (μ : Measure Z) [IsProbabilityMeasure μ]
variable (k : Z → Kernel A) (hk : ∀ z, NormalKernel (k z))
variable (hm : ∀ h a, Measurable (fun z => k z h a))

theorem posterior_empty : posterior μ k [] = μ := by
  unfold posterior
  simp [prefix_empty μ k, prefixWeight, histMass, withDensity_one]

include hk hm in
/- Paper: Theorem 90 "Conditional law after a prefix is observed" (Section 1.6). -/
theorem posterior_update (h : List A) (a : A) (f : Kernel A)
    (hh : 0 < prefixProb μ k h) (ha : 0 < prefixProb μ k (h ++ [a])) :
    posterior μ k (h ++ [a]) =
      (ENNReal.ofReal (marginalKernel μ k f h a))⁻¹ •
        (posterior μ k h).withDensity (fun z => ENNReal.ofReal (k z h a)) := by
  have hmul : prefixProb μ k h * marginalKernel μ k f h a =
      prefixProb μ k (h ++ [a]) := marginal_snoc μ k hk hm f h a
  have hp : 0 < marginalKernel μ k f h a := by
    by_contra hn
    have hle := mul_nonpos_of_nonneg_of_nonpos hh.le (le_of_not_gt hn)
    linarith
  unfold posterior
  rw [withDensity_smul_measure, smul_smul,
    ← withDensity_mul μ
      (show Measurable (fun z => ENNReal.ofReal (prefixWeight k h z)) from
        (histMass_measurable k hm [] h).ennreal_ofReal) ((hm h a).ennreal_ofReal)]
  have he : (fun z => ENNReal.ofReal (prefixWeight k (h ++ [a]) z)) =
      (fun z => ENNReal.ofReal (prefixWeight k h z)) *
        (fun z => ENNReal.ofReal (k z h a)) := by
    funext z
    simp only [Pi.mul_apply, prefixWeight, histMass_snoc, List.nil_append]
    rw [ENNReal.ofReal_mul (histMass_nonneg (k z) (hk z) [] h)]
  rw [he, ← hmul, ENNReal.ofReal_mul hh.le, ENNReal.mul_inv,
    mul_comm (ENNReal.ofReal (prefixProb μ k h))⁻¹]
  · exact Or.inl (ENNReal.ofReal_pos.mpr hh).ne'
  · exact Or.inl ENNReal.ofReal_ne_top

include hk hm in
/- Paper: Theorem 90 "Conditional law after a prefix is observed" (Section 1.6). -/
theorem marginal_fallback_invariant (f g : Kernel A) (h : List A) :
    histMass (marginalKernel μ k f) [] h =
      histMass (marginalKernel μ k g) [] h := by
  rw [marginal_histMass μ k hk hm f h, marginal_histMass μ k hk hm g h]

end Posterior

-- An externally supplied law on histories is not replaced by independent marginals.
theorem external_history_mean {Z H A : Type*} [MeasurableSpace Z]
    [MeasurableSpace H] [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    (law : Measure (Z × H)) [IsProbabilityMeasure law]
    (k : Z × H → A → ℝ) (hk : ∀ x, Normalized (k x))
    (hm : ∀ a, Measurable (fun x => k x a)) (g : (Z × H) × A → ℝ)
    (hg : Integrable g (joint law k hk hm)) :
    (∫ x, g x ∂joint law k hk hm) =
      ∫ x, ∑ a, k x a * g (x,a) ∂law :=
  joint_integral law k hk hm g hg

-- Padding is a recording symbol, not a model token.
def legalHistory {Z A : Type*} (active : Z → List (Option A) → Prop) (z : Z) :
    List (Option A) → List (Option A) → Prop
  | _, [] => True
  | h, a::tail => ((active z h ∧ a ≠ none) ∨ (¬ active z h ∧ a = none)) ∧
      legalHistory active z (h ++ [a]) tail

theorem legalHistory_measurable {Z A : Type*} [MeasurableSpace Z]
    (active : Z → List (Option A) → Prop)
    (ha : ∀ h, MeasurableSet {z | active z h}) (h u : List (Option A)) :
    MeasurableSet {z | legalHistory active z h u} := by
  classical
  induction u generalizing h with
  | nil => simp [legalHistory]
  | cons a u ih =>
    by_cases he : a = none
    · subst a
      have he : {z | legalHistory active z h (none :: u)} =
          {z | active z h}ᶜ ∩ {z | legalHistory active z (h ++ [none]) u} := by
        ext z
        simp [legalHistory]
      rw [he]
      exact (ha h).compl.inter (ih _)
    · have hset : {z | legalHistory active z h (a :: u)} =
          {z | active z h} ∩ {z | legalHistory active z (h ++ [a]) u} := by
        ext z
        simp [legalHistory,he]
      rw [hset]
      exact (ha h).inter (ih _)

theorem illegal_history_zero {Z A : Type*} (active : Z → List (Option A) → Prop)
    (k : Z → Kernel (Option A))
    (hn : ∀ z h, active z h → k z h none = 0) (z : Z) (h u : List (Option A))
    (hu : ¬ legalHistory active z h u) :
    histMass (padKernel active k z) h u = 0 := by
  classical
  induction u generalizing h with
  | nil => exact False.elim (hu trivial)
  | cons a u ih =>
    change ¬ (((active z h ∧ a ≠ none) ∨ (¬ active z h ∧ a = none)) ∧
      legalHistory active z (h ++ [a]) u) at hu
    by_cases ht : legalHistory active z (h ++ [a]) u
    · have hb : ¬ ((active z h ∧ a ≠ none) ∨ (¬ active z h ∧ a = none)) :=
        fun he => hu ⟨he, ht⟩
      have hz : padKernel active k z h a = 0 := by
        by_cases ha : active z h
        · have he : a = none := by
            by_contra hne
            exact hb (Or.inl ⟨ha,hne⟩)
          simp [padKernel, ha, he, hn z h ha]
        · have he : a ≠ none := fun h => hb (Or.inr ⟨ha,h⟩)
          simp [padKernel, ha, he]
      simp [histMass, hz]
    · simp [histMass, ih _ ht]

theorem legal_path_support {Z A : Type*}
    (active : Z → List (Option A) → Prop) (k : Z → Kernel (Option A))
    (hn : ∀ z h, active z h → k z h none = 0) (z : Z) (n : ℕ)
    (y : Path (Option A) n) (hy : ¬ legalHistory active z [] (pathList n y)) :
    pathMass (padKernel active k z) n [] y = 0 := by
  rw [pathMass_histMass]
  exact illegal_history_zero active k hn z [] _ hy

def observedTokens {A : Type*} (h : List (Option A)) : List A := h.filterMap id

def endedByEOS {A : Type*} (eos : A → Bool) (h : List (Option A)) : Bool :=
  (observedTokens h).any eos

def terminationRecord {A : Type*} (eos : A → Bool) (h : List (Option A)) :
    List A × Bool := (observedTokens h, endedByEOS eos h)

theorem termination_record_measurable {A : Type*} [Fintype A] (n : ℕ)
    [MeasurableSpace (Path (Option A) n)] [MeasurableSingletonClass (Path (Option A) n)]
    [MeasurableSpace (List A × Bool)] (eos : A → Bool) :
    Measurable (fun y : Path (Option A) n => terminationRecord eos (pathList n y)) := by
  letI : Fintype (Path (Option A) n) := pathFintype _ n
  exact measurable_of_countable _

/- Paper: Theorem 89 "Joint measure of a finite autoregression" (Section 1.6). -/
theorem termination_record_law {Z A : Type*} [MeasurableSpace Z] [Fintype A]
    (μ : Measure Z) [IsProbabilityMeasure μ] (p : Z → A → ℝ) (hp : ∀ z, Normalized (p z))
    (hm : ∀ a, Measurable (fun z => p z a))
    [MeasurableSpace A] [MeasurableSingletonClass A] {V : Type*} [MeasurableSpace V]
    (f : Z × A → V) (hf : Measurable f) (E : Set V) (hE : MeasurableSet E) :
    ((joint μ p hp hm).map f) E =
      ∫⁻ z, ∑ a, (Prod.mk z ⁻¹' (f ⁻¹' E)).indicator
        (fun a => ENNReal.ofReal (p z a)) a ∂μ := by
  rw [Measure.map_apply hf hE]
  exact joint_event μ p hp hm _ (hf hE)

end
end LTIntRelease.LTabs.A10
