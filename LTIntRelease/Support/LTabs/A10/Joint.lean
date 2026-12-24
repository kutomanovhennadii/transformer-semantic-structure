/- Shared formal support for the paper results.
In the paper: Section 1.6.
Related paper statements: Definition 87, Definition 88, Theorem 89. -/
import Mathlib
import LTIntRelease.Support.Literature.Measures
import LTIntRelease.Support.Literature.ModernStochasticTree

namespace LTIntRelease.LTabs.A10
open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal
open LTIntRelease.Literature.ModernCausal.Stochastic
noncomputable section

theorem law_comp {Ω X Y : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    [MeasurableSpace Y] (μ : Measure Ω) (Xr : Ω → X) (f : X → Y)
    (hX : Measurable Xr) (hf : Measurable f) :
    (μ.map Xr).map f = μ.map (f ∘ Xr) :=
  Measure.map_map hf hX

/- Paper: Definition 87 "Joint record of the computation" (Section 1.6). -/
theorem joint_law {Ω : Type*} [MeasurableSpace Ω] {ι : Type*}
    {X : ι → Type*} [∀ i, MeasurableSpace (X i)]
    (μ : Measure Ω) (w : Ω → ∀ i, X i)
    (hw : ∀ i, Measurable (fun z => w z i)) (i : ι) :
    (μ.map w).map (fun v => v i) = μ.map (fun z => w z i) := by
  exact Measure.map_map (measurable_pi_apply i) (measurable_pi_lambda w hw)

theorem paired_law {Ω X Y : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    [MeasurableSpace Y] (μ : Measure Ω) (x : Ω → X) (f : X → Y)
    (hx : Measurable x) (hf : Measurable f) :
    μ.map (fun w => (x w, f (x w))) =
      (μ.map x).map (fun v => (v, f v)) := by
  symm
  exact Measure.map_map (measurable_id.prodMk hf) hx

theorem law_event {Ω H : Type*} [MeasurableSpace Ω] [MeasurableSpace H]
    (μ : Measure Ω) (X : Ω → H) (hx : Measurable X) (E : Set H)
    (he : MeasurableSet E) : (μ.map X) E = μ (X ⁻¹' E) :=
  Measure.map_apply hx he

theorem normalized_le_one {A : Type*} [Fintype A] (p : A → ℝ)
    (hp : Normalized p) (a : A) : p a ≤ 1 := by
  classical
  calc
    p a ≤ ∑ b, p b :=
      Finset.single_le_sum (fun b _ => hp.1 b) (Finset.mem_univ a)
    _ = 1 := hp.2

theorem bounded_integrable {Z : Type*} [MeasurableSpace Z]
    (μ : Measure Z) [IsFiniteMeasure μ] (f : Z → ℝ)
    (hf : Measurable f) (M : ℝ) (hb : ∀ z, ‖f z‖ ≤ M) :
    Integrable f μ :=
  (integrable_const M).mono' hf.aestronglyMeasurable (ae_of_all μ hb)

section FiniteKernel
variable {Z A : Type*} [MeasurableSpace Z] [Fintype A]
variable [MeasurableSpace A] [MeasurableSingletonClass A]

def finitePMF (p : A → ℝ) (hp : Normalized p) : PMF A :=
  PMF.ofFintype (fun a => ENNReal.ofReal (p a)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ => hp.1 a), hp.2]
    simp)

theorem finitePMF_apply (p : A → ℝ) (hp : Normalized p) (a : A) :
    finitePMF p hp a = ENNReal.ofReal (p a) := rfl

theorem finitePMF_set (p : A → ℝ) (hp : Normalized p) (E : Set A) :
    (finitePMF p hp).toMeasure E =
      ∑ a, E.indicator (fun b => ENNReal.ofReal (p b)) a := by
  rw [PMF.toMeasure_apply_fintype] <;> rfl

/- Paper: Definition 88 "Finite generation protocol" (Section 1.6). -/
def finiteKernel (p : Z → A → ℝ) (hp : ∀ z, Normalized (p z))
    (hm : ∀ a, Measurable (fun z => p z a)) : ProbabilityTheory.Kernel Z A where
  toFun z := (finitePMF (p z) (hp z)).toMeasure
  measurable' := by
    classical
    apply Measure.measurable_of_measurable_coe
    intro E hE
    simp only [finitePMF_set]
    apply Finset.measurable_sum
    intro a ha
    by_cases h : a ∈ E
    · simpa [Set.indicator_of_mem h] using (hm a).ennreal_ofReal
    · simp [Set.indicator_apply, h]

instance finiteKernel_markov (p : Z → A → ℝ) (hp : ∀ z, Normalized (p z))
    (hm : ∀ a, Measurable (fun z => p z a)) :
    IsMarkovKernel (finiteKernel p hp hm) := by
  constructor
  intro z
  change IsProbabilityMeasure ((finitePMF (p z) (hp z)).toMeasure)
  infer_instance

theorem finiteKernel_singleton (p : Z → A → ℝ) (hp : ∀ z, Normalized (p z))
    (hm : ∀ a, Measurable (fun z => p z a)) (z : Z) (a : A) :
    finiteKernel p hp hm z {a} = ENNReal.ofReal (p z a) := by
  change (finitePMF (p z) (hp z)).toMeasure {a} = _
  rw [PMF.toMeasure_apply_singleton _ a (measurableSet_singleton a)] <;> rfl

/- Paper: Definition 87 "Joint record of the computation" (Section 1.6);
   Theorem 89 "Joint measure of a finite autoregression" (Section 1.6). -/
def joint (μ : Measure Z) (p : Z → A → ℝ) (hp : ∀ z, Normalized (p z))
    (hm : ∀ a, Measurable (fun z => p z a)) : Measure (Z × A) :=
  μ ⊗ₘ finiteKernel p hp hm

instance joint_probability (μ : Measure Z) [IsProbabilityMeasure μ]
    (p : Z → A → ℝ) (hp : ∀ z, Normalized (p z))
    (hm : ∀ a, Measurable (fun z => p z a)) :
    IsProbabilityMeasure (joint μ p hp hm) := by
  unfold joint
  infer_instance

/- Paper: Definition 87 "Joint record of the computation" (Section 1.6). -/
theorem joint_fst (μ : Measure Z) [IsProbabilityMeasure μ]
    (p : Z → A → ℝ) (hp : ∀ z, Normalized (p z))
    (hm : ∀ a, Measurable (fun z => p z a)) :
    (joint μ p hp hm).fst = μ :=
  Measure.fst_compProd μ (finiteKernel p hp hm)

theorem joint_rectangle (μ : Measure Z) [IsProbabilityMeasure μ]
    (p : Z → A → ℝ) (hp : ∀ z, Normalized (p z))
    (hm : ∀ a, Measurable (fun z => p z a)) (U : Set Z)
    (hU : MeasurableSet U) (a : A) :
    joint μ p hp hm (U ×ˢ ({a} : Set A)) =
      ∫⁻ z in U, ENNReal.ofReal (p z a) ∂μ := by
  unfold joint
  rw [Measure.compProd_apply_prod hU (measurableSet_singleton a)]
  simp only [finiteKernel_singleton]

def mixture (μ : Measure Z) (p : Z → A → ℝ) (a : A) : ℝ :=
  ∫ z, p z a ∂μ

omit [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem mass_integrable (μ : Measure Z) [IsProbabilityMeasure μ]
    (p : Z → A → ℝ) (hp : ∀ z, Normalized (p z))
    (hm : ∀ a, Measurable (fun z => p z a)) (a : A) :
    Integrable (fun z => p z a) μ := by
  apply bounded_integrable μ _ (hm a) 1
  intro z
  rw [Real.norm_eq_abs, abs_of_nonneg ((hp z).1 a)]
  exact normalized_le_one _ (hp z) a

omit [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem mixture_normalized (μ : Measure Z) [IsProbabilityMeasure μ]
    (p : Z → A → ℝ) (hp : ∀ z, Normalized (p z))
    (hm : ∀ a, Measurable (fun z => p z a)) :
    Normalized (mixture μ p) := by
  classical
  constructor
  · intro a
    exact integral_nonneg (fun z => (hp z).1 a)
  · unfold mixture
    rw [← integral_finset_sum Finset.univ (fun a _ => mass_integrable μ p hp hm a)]
    simp_rw [(show ∀ z, ∑ a, p z a = 1 from fun z => (hp z).2)]
    simp

theorem joint_marginal_mass (μ : Measure Z) [IsProbabilityMeasure μ]
    (p : Z → A → ℝ) (hp : ∀ z, Normalized (p z))
    (hm : ∀ a, Measurable (fun z => p z a)) (a : A) :
    joint μ p hp hm (Set.univ ×ˢ ({a} : Set A)) =
      ENNReal.ofReal (mixture μ p a) := by
  rw [joint_rectangle μ p hp hm Set.univ MeasurableSet.univ a, Measure.restrict_univ]
  exact (ofReal_integral_eq_lintegral_ofReal
    (mass_integrable μ p hp hm a) (ae_of_all μ (fun z => (hp z).1 a))).symm

end FiniteKernel
end
end LTIntRelease.LTabs.A10
