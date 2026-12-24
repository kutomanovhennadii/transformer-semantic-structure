/- Lemmas for Section 1.6: the conditional law of the common data after a prefix, the marginal
transition and the fibres of the prefix map. Helpers for Theorem 90. -/
import LTIntRelease.Chapter01.Section06.Lemmas.Records

namespace LTIntRelease.LTInt.Ch1
open MeasureTheory LTIntRelease.LTabs.A10
open scoped BigOperators ENNReal
open LTIntRelease.Literature.ModernCausal.Stochastic (Normalized NormalKernel)
noncomputable section

section Relations
variable {Z A : Type*} [MeasurableSpace Z] [Fintype A]

theorem weight_eq (k : Z → List A → A → ℝ) (h : List A) :
    Posterior.weight k h = prefixWeight k h := by
  funext z
  unfold Posterior.weight prefixWeight
  rw [recordMass_eq_histMass, List.ofFn_get]

theorem mass_eq (μ : Measure Z) (k : Z → List A → A → ℝ) (h : List A) :
    Posterior.mass μ k h = prefixProb μ k h := by
  unfold Posterior.mass prefixProb
  rw [weight_eq]

theorem law_eq (μ : Measure Z) (k : Z → List A → A → ℝ) (h : List A) :
    Posterior.law μ k h = posterior μ k h := by
  unfold Posterior.law posterior
  rw [mass_eq, weight_eq]

variable (μ : Measure Z) [IsProbabilityMeasure μ] (k : Z → List A → A → ℝ)
  (hk : ∀ z h, (∀ a, 0 ≤ k z h a) ∧ ∑ a, k z h a = 1)
  (hm : ∀ h a, Measurable (fun z => k z h a))

include hk hm in
theorem transition_eq (h : List A) (a : A) (hh : 0 < prefixProb μ k h) :
    Posterior.transition μ k h a = prefixProb μ k (h ++ [a]) / prefixProb μ k h := by
  have h1 := posterior_transition μ k hk hm h a hh (fun _ _ => 0)
  unfold Posterior.transition
  rw [law_eq]
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (fun z => (hk z h).1 a))
    ((hm h a).aestronglyMeasurable)]
  rw [h1]
  have : marginalKernel μ k (fun _ _ => 0) h a =
      prefixProb μ k (h ++ [a]) / prefixProb μ k h := by
    simp [marginalKernel, hh.ne']
  rw [this, ENNReal.toReal_ofReal (div_nonneg (prefix_nonneg μ k hk _) hh.le)]

include hk hm in
theorem extendedTransition_eq (f : List A → A → ℝ) :
    Posterior.extendedTransition μ k f = marginalKernel μ k f := by
  funext h a
  unfold Posterior.extendedTransition marginalKernel
  rw [mass_eq]
  by_cases hz : prefixProb μ k h = 0
  · simp [hz]
  · have hp : 0 < prefixProb μ k h := lt_of_le_of_ne (prefix_nonneg μ k hk h) (Ne.symm hz)
    simp only [if_neg hz]
    exact transition_eq μ k hk hm h a hp

include hk hm in
theorem law_apply (h : List A) (hh : 0 < prefixProb μ k h) (U : Set Z) (hU : MeasurableSet U) :
    Posterior.law μ k h U =
      ENNReal.ofReal ((∫ z in U, Posterior.weight k h z ∂μ) / Posterior.mass μ k h) := by
  rw [law_eq, posterior_apply μ k h U hU, mass_eq, weight_eq]
  have hint : Integrable (prefixWeight k h) (μ.restrict U) :=
    (prefix_integrable μ k hk hm h).restrict
  rw [ENNReal.ofReal_div_of_pos hh,
    ofReal_integral_eq_lintegral_ofReal hint
      (ae_of_all _ (fun z => histMass_nonneg (k z) (hk z) [] h)), div_eq_mul_inv, mul_comm]

include hk hm in
theorem law_update (h : List A) (a : A) (hh : 0 < prefixProb μ k h)
    (ha : 0 < Posterior.transition μ k h a) :
    Posterior.law μ k (h ++ [a]) =
      (Posterior.law μ k h).withDensity
        (fun z => ENNReal.ofReal (k z h a / Posterior.transition μ k h a)) := by
  have htr := transition_eq μ k hk hm h a hh
  have hp : 0 < prefixProb μ k (h ++ [a]) := by
    have ha' : 0 < prefixProb μ k (h ++ [a]) / prefixProb μ k h := by rw [← htr]; exact ha
    exact (div_pos_iff_of_pos_right hh).1 ha'
  rw [law_eq, law_eq, posterior_update μ k hk hm h a (fun _ _ => 0) hh hp]
  have hmar : marginalKernel μ k (fun _ _ => 0) h a = Posterior.transition μ k h a := by
    rw [htr]
    simp [marginalKernel, hh.ne']
  rw [hmar]
  rw [← withDensity_smul _ ((hm h a).ennreal_ofReal)]
  congr 1
  funext z
  rw [Pi.smul_apply, smul_eq_mul, ENNReal.ofReal_div_of_pos ha, div_eq_mul_inv, mul_comm]

end Relations

section Fibres
variable {Z B : Type*} [MeasurableSpace Z] [Fintype B] (P : FiniteProtocol Z B)

theorem sum_indicator_singleton {α : Type*} [Fintype α] [DecidableEq α] (f : α → ℝ) (u : α) :
    ∑ y, ({u} : Set α).indicator f y = f u := by
  rw [Finset.sum_eq_single u]
  · exact Set.indicator_of_mem (Set.mem_singleton u) _
  · intro b _ hb
    simp [Set.indicator, hb]
  · simp

theorem J_fiber (h : List (Option B)) (s : ℕ) (hlen : h.length = s) (hs : s ≤ P.T)
    (U : Set Z) (hU : MeasurableSet U) :
    P.J (U ×ˢ {y : Fin P.T → Option B | (List.ofFn y).take s = h}) =
      ∫⁻ z in U, ENNReal.ofReal (Posterior.weight P.k h z) ∂P.μ := by
  classical
  subst hlen
  haveI := P.prob
  have hk : ∀ z h, (∀ a, 0 ≤ P.k z h a) ∧ ∑ a, P.k z h a = 1 :=
    fun z h => ⟨P.nonneg z h, P.sum_one z h⟩
  have hm := P.measurable_k
  have hmeas : Measurable (fun w : Z × (Fin P.T → Option B) => (w.1, restrictRecord hs w.2)) :=
    measurable_fst.prodMk ((measurable_of_finite
      (fun y : Fin P.T → Option B => restrictRecord hs y)).comp measurable_snd)
  have hset : U ×ˢ {y : Fin P.T → Option B | (List.ofFn y).take h.length = h} =
      (fun w : Z × (Fin P.T → Option B) => (w.1, restrictRecord hs w.2)) ⁻¹'
        (U ×ˢ ({h.get} : Set (Fin h.length → Option B))) := by
    ext ⟨z, y⟩
    have := Set.ext_iff.1 (fiber_prefix h hs) y
    simp only [Set.mem_setOf_eq, Set.mem_preimage, Set.mem_singleton_iff] at this
    simp only [Set.mem_prod, Set.mem_setOf_eq, Set.mem_preimage, Set.mem_singleton_iff]
    exact and_congr_right (fun _ => this)
  have e : P.J.map (fun w : Z × (Fin P.T → Option B) => (w.1, restrictRecord hs w.2)) =
      recordJoint P.μ P.k h.length := recordJoint_restrict P.μ P.k hk hm hs
  rw [hset, ← Measure.map_apply hmeas (hU.prod (measurableSet_singleton _)), e,
    recordJoint_rect P.μ P.k hk hm _ U hU]
  apply lintegral_congr
  intro z
  rw [sum_indicator_singleton]
  rfl

end Fibres

end
end LTIntRelease.LTInt.Ch1
