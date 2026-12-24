/- Formation and reuse of semantic structures.
In the paper: Section 8.4; Appendix G.5.
Related paper statements: Theorem 758, Proposition 845. -/
import LTIntRelease.Chapter06.Core.LegacyTreeDeterministicConsistency

import Mathlib.Probability.StrongLaw

namespace LTIntRelease.LTInt.P05

open Finset Filter Topology MeasureTheory ProbabilityTheory Function

open scoped BigOperators

noncomputable section

section Frequencies

variable {X Ω : Type*} [Fintype X] [MeasurableSpace X]
  [MeasurableSingletonClass X] [MeasurableSpace Ω]

open scoped Classical in

def treeTextIndicator (x y : X) : ℝ := if y=x then 1 else 0

theorem tree_text_indicator_measurable (x : X) : Measurable (treeTextIndicator x) := by
  classical
  have h : treeTextIndicator x=Set.indicator {x} (fun _ : X=>(1:ℝ)) := by
    funext y
    simp [treeTextIndicator,Set.indicator,Set.mem_singleton_iff]
  rw [h]
  exact measurable_const.indicator (measurableSet_singleton x)

def treeEmpiricalFrequency (sample : ℕ→Ω→X) (w : Ω) (n : ℕ) (x : X) : ℝ :=
  (∑ i∈range n,treeTextIndicator x (sample i w))/(n:ℝ)

theorem tree_frequency_indicator_expectation (mu : Measure Ω)
    (sample : ℕ→Ω→X) (hm : Measurable (sample 0)) (x : X) :
    (∫ w,treeTextIndicator x (sample 0 w) ∂mu)=mu.real {w|sample 0 w=x} := by
  have hS : MeasurableSet {w|sample 0 w=x} := hm (measurableSet_singleton x)
  have H : (fun w=>treeTextIndicator x (sample 0 w))=
      Set.indicator {w|sample 0 w=x} (fun _ : Ω=>(1:ℝ)) := by
    funext w
    simp [treeTextIndicator,Set.indicator]
  rw [H]
  exact integral_indicator_one hS

-- Each indicator is an observable function of the sampled text.
-- Pairwise independence and identical distribution of the texts
-- imply the same properties for each indicator, without latent labels.

/- Paper: Theorem 758 "Existence and learning of the operations of the full signature" (Section 8.4);
   Proposition 845 "Training in a finite class of trees" (Appendix G.5). -/
theorem tree_empirical_frequencies_ae (mu : Measure Ω) [IsProbabilityMeasure mu]
    (sample : ℕ→Ω→X) (hmeas : ∀ i,Measurable (sample i))
    (hind : Pairwise ((IndepFun · · mu) on sample))
    (hid : ∀ i,IdentDistrib (sample i) (sample 0) mu mu)
    (P : X→ℝ) (hP : ∀ x,mu.real {w|sample 0 w=x}=P x) :
    ∀ᵐ w ∂mu,∀ x,Tendsto (fun n=>treeEmpiricalFrequency sample w n x)
      atTop (𝓝 (P x)) := by
  rw [ae_all_iff]
  intro x
  let Y : ℕ→Ω→ℝ := fun i=>treeTextIndicator x ∘ sample i
  have hm : MeasurableSet {w|sample 0 w=x} := hmeas 0 (measurableSet_singleton x)
  have hY : Integrable (Y 0) mu := by
    have h : Y 0=Set.indicator {w|sample 0 w=x} (fun _ : Ω=>(1:ℝ)) := by
      funext w
      simp [Y,treeTextIndicator,Set.indicator]
    rw [h]
    exact (integrable_const (1:ℝ)).indicator hm
  have hi : Pairwise ((IndepFun · · mu) on Y) := by
    intro i j hij
    exact (hind hij).comp (tree_text_indicator_measurable x) (tree_text_indicator_measurable x)
  have hd : ∀ i,IdentDistrib (Y i) (Y 0) mu mu := by
    intro i
    exact (hid i).comp (tree_text_indicator_measurable x)
  have H := strong_law_ae_real Y hY hi hd
  have hE : (∫ w,Y 0 w ∂mu)=P x :=
    (tree_frequency_indicator_expectation mu sample (hmeas 0) x).trans (hP x)
  rw [← hE]
  simpa [treeEmpiricalFrequency,Y,Function.comp_def] using H

end Frequencies

section ActualSelection

variable {C Ω : Type*} [Fintype C] [Nonempty C] [MeasurableSpace Ω]

variable (N : ℕ) (trees : C→LearnedTree)

variable (counts : ∀ c,learnedLeafCount (trees c)=N) (m : ℕ)

variable (hm : 0< m) (R : ℝ) (hR : 0≤R∧R<1)

variable [MeasurableSpace (TreeCommonText N m)] [MeasurableSingletonClass (TreeCommonText N m)]

-- The returned program family is constructed independently of the
-- population parameter, and empirical minimization uses actual NLL.

/- Paper: Proposition 845 "Training in a finite class of trees" (Appendix G.5). -/
theorem tree_token_only_ae_selection
    (fs : TreeGridPrograms trees R hR)
    (happrox : ∀ n k x,|treeActualGridLoss N trees counts m hm R hR fs n k x-
      treeIdealGridLoss N trees counts m R n k x|≤1/((n+1:ℕ):ℝ))
    (c0 : C) (rho0 : ℝ) (h0 : rho0∈Set.Icc 0 R) (hr0 : 0<rho0)
    (i0 j0 : Fin N) (D : C→Fin N→Fin N→ℕ)
    (hD : ∀ t i j,D t i j=learnedPathDistance
      (learnedLeafAddress (trees t) (Fin.cast (counts t).symm i))
      (learnedLeafAddress (trees t) (Fin.cast (counts t).symm j)))
    (hsib : ∀ t,D t i0 j0=2)
    (hinj : ∀ t t',(∀ i j,D t i j=D t' i j)→t=t')
    (mu : Measure Ω) [IsProbabilityMeasure mu]
    (sample : ℕ→Ω→TreeCommonText N m) (hmeas : ∀ i,Measurable (sample i))
    (hind : Pairwise ((IndepFun · · mu) on sample))
    (hid : ∀ i,IdentDistrib (sample i) (sample 0) mu mu)
    (hP : ∀ x,mu.real {w|sample 0 w=x}=treeFamilyMass N trees counts m c0 rho0 x) :
    ∀ᵐ w ∂mu,
      (∀ᶠ n in atTop,treeSelectedTopology N trees counts m hm R hR fs
        (treeEmpiricalFrequency sample w) n=c0) ∧
      Tendsto (treeSelectedParameter N trees counts m hm R hR fs
        (treeEmpiricalFrequency sample w)) atTop (𝓝 rho0) ∧
      Tendsto (fun n=>treeFamilyKL N trees counts m c0 rho0
        (treeSelectedTopology N trees counts m hm R hR fs (treeEmpiricalFrequency sample w) n)
        (treeSelectedParameter N trees counts m hm R hR fs (treeEmpiricalFrequency sample w) n))
        atTop (𝓝 0) := by
  filter_upwards [tree_empirical_frequencies_ae mu sample hmeas hind hid
    (treeFamilyMass N trees counts m c0 rho0) hP] with w hw
  have h := tree_grid_deterministic_selection_consistency N trees counts m hm R hR
    fs happrox c0 rho0 h0 hr0 i0 j0 D hD hsib hinj (treeEmpiricalFrequency sample w) hw
  exact ⟨h.1,h.2,tree_grid_population_kl_limit N trees counts m hm R hR
    fs happrox c0 rho0 h0 hr0 (treeEmpiricalFrequency sample w) hw⟩

end ActualSelection

end

end LTIntRelease.LTInt.P05

