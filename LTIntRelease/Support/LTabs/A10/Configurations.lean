/- Shared formal support for the paper results. -/
import LTIntRelease.Support.LTabs.A10.Joint
import LTIntRelease.Support.LTabs.A09.Interactions
import LTIntRelease.Support.LTabs.A09.Orbits

namespace LTIntRelease.LTabs.A10
open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal
open Classical
noncomputable section

section Conditional
variable {Ω S V : Type*} [MeasurableSpace Ω] [Fintype S]
variable [MeasurableSpace S] [MeasurableSingletonClass S]
variable (μ : Measure Ω) [IsProbabilityMeasure μ]

def configFiber (s : Ω → S) (a : S) : Set Ω := s ⁻¹' {a}

def configWeight (s : Ω → S) (a : S) : ℝ :=
  (μ (configFiber s a)).toReal

def configEventMass (s : Ω → S) (Q : Set Ω) (a : S) : ℝ :=
  (μ (configFiber s a ∩ Q)).toReal

theorem configFiber_measurable (s : Ω → S) (hs : Measurable s) (a : S) :
    MeasurableSet (configFiber s a) := hs (measurableSet_singleton a)

theorem configFiber_disjoint (s : Ω → S) {a b : S} (hab : a ≠ b) :
    Disjoint (configFiber s a) (configFiber s b) := by
  rw [Set.disjoint_left]
  intro w ha hb
  exact hab ((show s w = a from ha).symm.trans (show s w = b from hb))

theorem configEvent_partition (s : Ω → S) (Q : Set Ω) :
    (⋃ a : S, configFiber s a ∩ Q) = Q := by
  ext w
  constructor
  · intro h
    obtain ⟨a,ha⟩ := Set.mem_iUnion.mp h
    exact ha.2
  · intro h
    exact Set.mem_iUnion.mpr ⟨s w, rfl, h⟩

theorem configEvent_sum (s : Ω → S) (hs : Measurable s)
    (Q : Set Ω) (hQ : MeasurableSet Q) :
    (∑ a, configEventMass μ s Q a) = (μ Q).toReal := by
  classical
  have h : μ (⋃ a : S, configFiber s a ∩ Q) =
      ∑ a, μ (configFiber s a ∩ Q) := by
    rw [measure_iUnion (fun a b hab =>
        (configFiber_disjoint s hab).mono inter_subset_left inter_subset_left)
      (fun a => (configFiber_measurable s hs a).inter hQ), tsum_fintype]
  rw [configEvent_partition] at h
  unfold configEventMass
  rw [← ENNReal.toReal_sum (fun a _ => measure_ne_top μ _), ← h]

theorem configWeight_sum (s : Ω → S) (hs : Measurable s) :
    (∑ a, configWeight μ s a) = 1 := by
  simpa [configWeight, configEventMass] using configEvent_sum μ s hs Set.univ MeasurableSet.univ

theorem configEvent_le_weight (s : Ω → S) (Q : Set Ω) (a : S) :
    configEventMass μ s Q a ≤ configWeight μ s a :=
  ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono inter_subset_left)

def conditionalEvent (s : Ω → S) (Q : Set Ω) (fallback : S → ℝ) (a : S) : ℝ :=
  if configWeight μ s a = 0 then fallback a
  else configEventMass μ s Q a / configWeight μ s a

theorem conditionalEvent_bounds (s : Ω → S) (Q : Set Ω)
    (f : S → ℝ) (hf : ∀ a, 0 ≤ f a ∧ f a ≤ 1) (a : S) :
    0 ≤ conditionalEvent μ s Q f a ∧ conditionalEvent μ s Q f a ≤ 1 := by
  by_cases h : configWeight μ s a = 0
  · simpa [conditionalEvent, h] using hf a
  · have hp : 0 < configWeight μ s a := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm h)
    simp only [conditionalEvent, if_neg h]
    exact ⟨div_nonneg ENNReal.toReal_nonneg hp.le,
      (div_le_iff₀ hp).mpr (by simpa using configEvent_le_weight μ s Q a)⟩

theorem weighted_conditionalEvent (s : Ω → S) (Q : Set Ω)
    (f : S → ℝ) (a : S) :
    configWeight μ s a * conditionalEvent μ s Q f a =
      configEventMass μ s Q a := by
  by_cases h : configWeight μ s a = 0
  · have hq : configEventMass μ s Q a = 0 :=
      le_antisymm (h ▸ configEvent_le_weight μ s Q a) ENNReal.toReal_nonneg
    simp [conditionalEvent, h, hq]
  · simp only [conditionalEvent, if_neg h]
    field_simp [h]

theorem total_probability (s : Ω → S) (hs : Measurable s)
    (Q : Set Ω) (hQ : MeasurableSet Q) (f : S → ℝ) :
    (∑ a, configWeight μ s a * conditionalEvent μ s Q f a) =
      (μ Q).toReal := by
  simp_rw [weighted_conditionalEvent]
  exact configEvent_sum μ s hs Q hQ

theorem conditional_version_independent (s : Ω → S) (Q : Set Ω)
    (f g : S → ℝ) :
    (∑ a, configWeight μ s a * conditionalEvent μ s Q f a) =
      ∑ a, configWeight μ s a * conditionalEvent μ s Q g a := by
  simp_rw [weighted_conditionalEvent]

variable [MeasurableSpace V]

def conditionalLaw (s : Ω → S) (v : Ω → V) (fallback : S → Measure V) (a : S) :
    Measure V :=
  if μ (configFiber s a) = 0 then fallback a else
    (μ (configFiber s a))⁻¹ • (μ.restrict (configFiber s a)).map v

theorem conditionalLaw_positive (s : Ω → S) (hs : Measurable s)
    (v : Ω → V) (hv : Measurable v) (f : S → Measure V) (a : S)
    (ha : μ (configFiber s a) ≠ 0) :
    IsProbabilityMeasure (conditionalLaw μ s v f a) := by
  constructor
  rw [conditionalLaw, if_neg ha, Measure.smul_apply,
    Measure.map_apply hv MeasurableSet.univ]
  simp only [Set.preimage_univ, Measure.restrict_apply MeasurableSet.univ,
    Set.univ_inter, smul_eq_mul]
  exact ENNReal.inv_mul_cancel ha (measure_ne_top μ _)

theorem conditionalLaw_event (s : Ω → S) (hs : Measurable s)
    (v : Ω → V) (hv : Measurable v) (f : S → Measure V) (a : S)
    (B : Set V) (hB : MeasurableSet B) :
    μ (configFiber s a) * conditionalLaw μ s v f a B =
      μ (configFiber s a ∩ v ⁻¹' B) := by
  by_cases ha : μ (configFiber s a) = 0
  · have hz : μ (configFiber s a ∩ v ⁻¹' B) = 0 :=
      measure_mono_null inter_subset_left ha
    simp [ha, hz]
  · rw [conditionalLaw, if_neg ha, Measure.smul_apply,
      Measure.map_apply hv hB, Measure.restrict_apply (hv hB), smul_eq_mul,
      ← mul_assoc, ENNReal.mul_inv_cancel ha (measure_ne_top μ _), one_mul,
      Set.inter_comm]

theorem configLaw_total (s : Ω → S) (hs : Measurable s)
    (v : Ω → V) (hv : Measurable v) (f : S → Measure V) :
    μ.map v = ∑ a, μ (configFiber s a) • conditionalLaw μ s v f a := by
  ext B hB
  rw [Measure.map_apply hv hB, Measure.finset_sum_apply]
  simp only [Measure.smul_apply, smul_eq_mul, conditionalLaw_event μ s hs v hv f _ B hB]
  have he : μ (⋃ a : S, configFiber s a ∩ v ⁻¹' B) =
      ∑ a, μ (configFiber s a ∩ v ⁻¹' B) := by
    rw [measure_iUnion (fun a b hab =>
        (configFiber_disjoint s hab).mono inter_subset_left inter_subset_left)
      (fun a => (configFiber_measurable s hs a).inter (hv hB)), tsum_fintype]
  rwa [configEvent_partition] at he

end Conditional

theorem conditional_orbit_mean {S Q : Type*} [Fintype S] [Fintype Q]
    [DecidableEq Q] (q : S → Q) (p v : S → ℝ) (g : Q → ℝ)
    (h : ∀ s, p s ≠ 0 → v s = g (q s)) :
    (∑ s, p s * v s) =
      ∑ a, (∑ s ∈ Finset.univ.filter (fun s => q s = a), p s) * g a := by
  rw [← A09.aggregate_mass q p g]
  apply Finset.sum_congr rfl
  intro s hs
  by_cases hz : p s = 0
  · simp [hz]
  · rw [h s hz]

theorem conditional_cube_mean {E : Type*} [DecidableEq E]
    (J : Finset E) (p v : Finset E → ℝ) :
    (∑ S ∈ J.powerset, p S * v S) =
      ∑ T ∈ J.powerset, A06.interaction v T * A09.inclusionMass J p T :=
  A09.expectation_interactions J p v

end
end LTIntRelease.LTabs.A10
