/- Shared formal support for the paper results. -/
import LTIntRelease.Support.LTabs.A10.Joint
import LTIntRelease.Support.LTabs.A07.Geometry
import LTIntRelease.Support.LTabs.A07.Interfaces

namespace LTIntRelease.LTabs.A10
open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal
open Classical
noncomputable section

theorem decision_mass {Ω H A : Type*} [MeasurableSpace Ω] [MeasurableSpace H]
    [MeasurableSpace A] [MeasurableSingletonClass A]
    (μ : Measure Ω) (X : Ω → H) (D : H → A)
    (hx : Measurable X) (hd : Measurable D) (a : A) :
    μ {w | D (X w) = a} = (μ.map X) (A07.choiceRegion D a) := by
  have hc : MeasurableSet (A07.choiceRegion D a) := hd (measurableSet_singleton a)
  rw [Measure.map_apply hx hc] <;> rfl

theorem decision_boundary_mass {H A : Type*} [TopologicalSpace H]
    [MeasurableSpace H] [OpensMeasurableSpace H]
    (μ : Measure H) (D : H → A) (a : A)
    (hc : MeasurableSet (A07.choiceRegion D a)) :
    μ (A07.choiceRegion D a) =
      μ (A07.stableRegion D a) +
        μ (A07.choiceRegion D a ∩ frontier (A07.choiceRegion D a)) := by
  let C := A07.choiceRegion D a
  have he : interior C ∪ (C ∩ frontier C) = C := by
    ext x
    simp only [mem_union, mem_inter_iff, frontier, mem_diff]
    constructor
    · rintro (h | ⟨h, _⟩)
      · exact interior_subset h
      · exact h
    · intro h
      by_cases hi : x ∈ interior C
      · exact Or.inl hi
      · exact Or.inr ⟨h, subset_closure h, hi⟩
  have hd : Disjoint (interior C) (C ∩ frontier C) := by
    rw [Set.disjoint_left]
    intro x hx hy
    exact (show x ∉ interior C from hy.2.2) hx
  have hm : MeasurableSet (C ∩ frontier C) := hc.inter isClosed_frontier.measurableSet
  change μ C = μ (interior C) + μ (C ∩ frontier C)
  rw [← measure_union hd hm, he]

theorem random_decision_mass {H A : Type*} [MeasurableSpace H]
    [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    (μ : Measure H) [IsProbabilityMeasure μ] (K : H → A → ℝ)
    (hk : A07.Kernel K) (hm : ∀ a, Measurable (fun h => K h a)) (a : A) :
    joint μ K hk hm (Set.univ ×ˢ ({a} : Set A)) =
      ENNReal.ofReal (∫ h, K h a ∂μ) :=
  joint_marginal_mass μ K hk hm a

theorem rho_measurable {H : Type*} [MetricSpace H] [MeasurableSpace H]
    [OpensMeasurableSpace H] (E : Set H) :
    Measurable (A07.rho E) := by
  by_cases he : ∃ k, k ∉ E
  · have hfin (h : H) : A07.rho E h ≠ ∞ := A07.rho_finite E h he
    have hl : LipschitzWith 1 (fun h => (A07.rho E h).toReal) := by
      apply LipschitzWith.of_dist_le_mul
      intro x y
      simpa [Real.dist_eq] using A07.rho_lipschitz_real E he x y
    have hEq : A07.rho E = fun h => ENNReal.ofReal ((A07.rho E h).toReal) := by
      funext h
      exact (ENNReal.ofReal_toReal (hfin h)).symm
    rw [hEq]
    exact hl.continuous.measurable.ennreal_ofReal
  · have hu : E = Set.univ := by
      ext h
      simp only [mem_univ, iff_true]
      by_contra hn
      exact he ⟨h, hn⟩
    rw [hu]
    have hEq : A07.rho (Set.univ : Set H) = fun _ => (∞ : ℝ≥0∞) := by
      funext h
      exact A07.rho_univ h
    rw [hEq]
    exact measurable_const

def selectedRadius {H A : Type*} [MetricSpace H] (D : H → A) (h : H) :
    ℝ≥0∞ := A07.rho (A07.choiceRegion D (D h)) h

theorem selectedRadius_measurable {H A : Type*} [MetricSpace H]
    [MeasurableSpace H] [OpensMeasurableSpace H] [Fintype A]
    [MeasurableSpace A] [MeasurableSingletonClass A] (D : H → A)
    (hd : Measurable D) : Measurable (selectedRadius D) := by
  classical
  have he : selectedRadius D = fun h => ∑ a,
      if D h = a then A07.rho (A07.choiceRegion D a) h else 0 := by
    funext h
    symm
    rw [Finset.sum_eq_single (D h)]
    · simp [selectedRadius]
    · intro a ha hn
      simp [Ne.symm hn]
    · simp
  rw [he]
  apply Finset.measurable_sum
  intro a ha
  exact Measurable.ite (hd (measurableSet_singleton a))
    (rho_measurable (A07.choiceRegion D a)) measurable_const

theorem stable_choice {H A : Type*} [MetricSpace H] (D : H → A)
    (h h' : H) (hs : ENNReal.ofReal (dist h h') < selectedRadius D h) :
    D h' = D h := by
  by_contra hn
  have hb := A07.rho_le_of_outside (A07.choiceRegion D (D h)) h h' hn
  exact (not_lt_of_ge hb) hs

theorem decision_difference_bound {Ω H A : Type*} [MeasurableSpace Ω]
    [MetricSpace H] (μ : Measure Ω) (D : H → A) (X Y : Ω → H) :
    μ {w | D (X w) ≠ D (Y w)} ≤
      μ {w | selectedRadius D (X w) ≤ ENNReal.ofReal (dist (X w) (Y w))} := by
  apply measure_mono
  intro w hw
  by_contra hn
  have hlt : ENNReal.ofReal (dist (X w) (Y w)) < selectedRadius D (X w) :=
    lt_of_not_ge hn
  exact hw (stable_choice D (X w) (Y w) hlt).symm

theorem decision_threshold_bound {Ω H A : Type*} [MeasurableSpace Ω]
    [MetricSpace H] (μ : Measure Ω) (D : H → A) (X Y : Ω → H)
    (r : ℝ≥0∞) :
    μ {w | D (X w) ≠ D (Y w)} ≤
      μ {w | selectedRadius D (X w) < r} +
      μ {w | r ≤ ENNReal.ofReal (dist (X w) (Y w))} := by
  refine (decision_difference_bound μ D X Y).trans ?_
  refine (measure_mono (show
    {w | selectedRadius D (X w) ≤ ENNReal.ofReal (dist (X w) (Y w))} ⊆
    {w | selectedRadius D (X w) < r} ∪
    {w | r ≤ ENNReal.ofReal (dist (X w) (Y w))} from ?_)).trans
    (measure_union_le _ _)
  intro w hw
  by_cases hr : selectedRadius D (X w) < r
  · exact Or.inl hr
  · exact Or.inr ((le_of_not_gt hr).trans hw)

end
end LTIntRelease.LTabs.A10
