/- Shared formal support for the paper results.
In the paper: Section 1.6.
Related paper statements: Definition 88, Theorem 89. -/
import LTIntRelease.Support.LTabs.A10.JointBridges
import LTIntRelease.Support.LTabs.A10.MomentBounds

namespace LTIntRelease.LTabs.A10
open MeasureTheory Set Filter
open scoped BigOperators ENNReal
open Classical
open LTIntRelease.Literature.ModernCausal.Stochastic
noncomputable section

theorem finite_product_measure_ext {Z A : Type*} [MeasurableSpace Z]
    [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    (μ ν : Measure (Z × A))
    (h : ∀ U : Set Z, MeasurableSet U → ∀ a : A,
      μ (U ×ˢ {a}) = ν (U ×ˢ {a})) :
    μ = ν := by
  classical
  ext B hB
  let F : A → Set (Z × A) := fun a => ((fun z : Z => (z,a)) ⁻¹' B) ×ˢ {a}
  have hF (a : A) : MeasurableSet (F a) :=
    ((measurable_prodMk_right (y := a)) hB).prod (measurableSet_singleton a)
  have hd : Set.PairwiseDisjoint (↑(Finset.univ : Finset A)) F := by
    intro a ha b hb hab
    show Disjoint (F a) (F b)
    rw [Set.disjoint_left]
    intro w hw hw'
    exact hab ((show w.2 = a from hw.2).symm.trans (show w.2 = b from hw'.2))
  have he : B = ⋃ a ∈ (Finset.univ : Finset A), F a := by
    ext w
    constructor
    · intro hw
      exact mem_iUnion.mpr ⟨w.2,mem_iUnion.mpr ⟨Finset.mem_univ _, hw,rfl⟩⟩
    · intro hw
      obtain ⟨a,ha⟩ := mem_iUnion.mp hw
      obtain ⟨_,hw⟩ := mem_iUnion.mp ha
      have heq : w.2 = a := hw.2
      simpa [F, ← heq] using hw.1
  rw [he, measure_biUnion_finset hd (fun a _ => hF a),
    measure_biUnion_finset hd (fun a _ => hF a)]
  exact Finset.sum_congr rfl (fun a _ => h _ ((measurable_prodMk_right (y := a)) hB) a)

section Prefix
variable {Z A : Type*} [MeasurableSpace Z] [Fintype A]
variable (μ : Measure Z) [IsProbabilityMeasure μ]
variable (k : Z → Kernel A) (hk : ∀ z, NormalKernel (k z))
variable (hm : ∀ h a, Measurable (fun z => k z h a))
local instance closurePathFintype {B : Type*} [Fintype B] (n : ℕ) : Fintype (Path B n) :=
  pathFintype B n

/- Paper: Theorem 89 "Joint measure of a finite autoregression" (Section 1.6). -/
theorem pathJoint_prefix (n m : ℕ)
    [MeasurableSpace (Path A (n+m))] [MeasurableSingletonClass (Path A (n+m))]
    [MeasurableSpace (Path A n)] [MeasurableSingletonClass (Path A n)] :
    (pathJoint μ k hk hm (n+m)).map (fun w => (w.1,(pathEquiv n m w.2).1)) =
      pathJoint μ k hk hm n := by
  classical
  have hproj : Measurable (fun y : Path A (n+m) => (pathEquiv n m y).1) :=
    measurable_of_finite _
  have hm' : Measurable (fun w : Z × Path A (n+m) => (w.1, (pathEquiv n m w.2).1)) :=
    measurable_fst.prodMk (hproj.comp measurable_snd)
  apply finite_product_measure_ext
  intro U hU u
  rw [Measure.map_apply hm' (hU.prod (measurableSet_singleton u))]
  have hb : (fun w : Z × Path A (n+m) => (w.1,(pathEquiv n m w.2).1)) ⁻¹'
      (U ×ˢ {u}) =
      ⋃ v ∈ (Finset.univ : Finset (Path A m)), U ×ˢ {((pathEquiv n m).symm (u,v))} := by
    ext w
    constructor
    · rintro ⟨h1,h2⟩
      refine Set.mem_iUnion₂.mpr ⟨(pathEquiv n m w.2).2, Finset.mem_univ _, h1, ?_⟩
      show w.2 = (pathEquiv n m).symm (u, (pathEquiv n m w.2).2)
      rw [← (show (pathEquiv n m w.2).1 = u from h2)]
      simp
    · intro hw
      obtain ⟨v, -, h1, h2⟩ := Set.mem_iUnion₂.mp hw
      refine ⟨h1, ?_⟩
      show (pathEquiv n m w.2).1 = u
      rw [show w.2 = (pathEquiv n m).symm (u, v) from h2, Equiv.apply_symm_apply]
  rw [hb, measure_biUnion_finset]
  · simp_rw [pathJoint_rectangle μ k hk hm _ U hU]
    rw [← lintegral_finset_sum Finset.univ (fun v _ =>
      (show Measurable (fun z => ENNReal.ofReal
          (prefixWeight k (pathList (n+m) ((pathEquiv n m).symm (u,v))) z)) from
        (histMass_measurable k hm [] (pathList (n+m) ((pathEquiv n m).symm (u,v)))).ennreal_ofReal))]
    apply lintegral_congr
    intro z
    simp only [prefixWeight]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun v _ =>
      histMass_nonneg (k z) (hk z) [] _)]
    simp only [← pathMass_histMass]
    rw [conditional_path_prefix k hk z n m u]
  · intro v hv v' hv' hn
    show Disjoint (U ×ˢ {(pathEquiv n m).symm (u,v)}) (U ×ˢ {(pathEquiv n m).symm (u,v')})
    rw [Set.disjoint_left]
    intro w hw hw'
    have he : ((pathEquiv n m).symm (u,v)) = ((pathEquiv n m).symm (u,v')) :=
      (show w.2 = _ from hw.2).symm.trans (show w.2 = _ from hw'.2)
    exact hn (congrArg Prod.snd ((pathEquiv n m).symm.injective he))
  · intro v hv
    exact hU.prod (measurableSet_singleton _)

theorem legal_path_event_measurable {Z' B : Type*} [MeasurableSpace Z'] [Fintype B]
    (active : Z' → List (Option B) → Prop)
    (ha : ∀ h, MeasurableSet {z | active z h})
    (n : ℕ) [MeasurableSpace (Path (Option B) n)] [MeasurableSingletonClass (Path (Option B) n)] :
    MeasurableSet {w : Z' × Path (Option B) n |
      ¬ legalHistory active w.1 [] (pathList n w.2)} := by
  have he : {w : Z' × Path (Option B) n | ¬ legalHistory active w.1 [] (pathList n w.2)} =
      ⋃ y : Path (Option B) n, {z | legalHistory active z [] (pathList n y)}ᶜ ×ˢ {y} := by
    ext w
    simp only [mem_setOf_eq,mem_iUnion,mem_prod,mem_compl_iff,mem_singleton_iff]
    constructor
    · intro h
      exact ⟨w.2,h,rfl⟩
    · rintro ⟨y,h,he⟩
      rwa [he]
  rw [he]
  exact MeasurableSet.iUnion (fun y =>
    (legalHistory_measurable active ha [] (pathList n y)).compl.prod (measurableSet_singleton y))

theorem pathJoint_legal {Z' B : Type*} [MeasurableSpace Z'] [Fintype B]
    (ν : Measure Z') [IsProbabilityMeasure ν] (active : Z' → List (Option B) → Prop)
    (l : Z' → Kernel (Option B)) (hl : ∀ z, NormalKernel (l z))
    (ha : ∀ h, MeasurableSet {z | active z h})
    (hm' : ∀ h a, Measurable (fun z => l z h a))
    (hn : ∀ z h, active z h → l z h none = 0)
    (n : ℕ) [MeasurableSpace (Path (Option B) n)] [MeasurableSingletonClass (Path (Option B) n)] :
    pathJoint ν (padKernel active l) (pad_normalized active l hl)
        (pad_measurable active ha l hm') n
        {w | ¬ legalHistory active w.1 [] (pathList n w.2)} = 0 := by
  unfold pathJoint
  rw [joint_predicate _ _ _ _ (fun z y => ¬ legalHistory active z [] (pathList n y))
    (legal_path_event_measurable active ha n)]
  refine (lintegral_congr (fun z => ?_)).trans lintegral_zero
  apply Finset.sum_eq_zero
  intro y _
  split_ifs with h
  · rfl
  · simp [legal_path_support active l hn z n y h]

-- The active protocol is measurable for a variable context budget.
theorem protocolActive_measurable {Z' B : Type*} [MeasurableSpace Z']
    (cap : Z' → ℕ) (hc : Measurable cap) (eos : B → Prop)
    (h : List (Option B)) :
    MeasurableSet {z | protocolActive cap eos z h} := by
  classical
  by_cases hh : ∀ a ∈ h, ∃ b : B, a = some b ∧ ¬ eos b
  · have he : {z | protocolActive cap eos z h} = {z | h.length < cap z} := by
      ext z
      show protocolActive cap eos z h ↔ h.length < cap z
      exact ⟨fun hz => And.left hz, fun hz => And.intro hz hh⟩
    rw [he]
    exact measurableSet_lt (measurable_const (a := h.length)) hc
  · simp [protocolActive, hh]

-- The context bound is imposed on the actual prefix, not on a padding symbol.
/- Paper: Definition 88 "Finite generation protocol" (Section 1.6). -/
theorem protocol_context_step {Z' B : Type*} (cap prefixLen : Z' → ℕ)
    (C : ℕ) (eos : B → Prop) (z : Z') (h : List (Option B))
    (hcap : prefixLen z + cap z ≤ C)
    (ha : protocolActive cap eos z h) :
    prefixLen z + h.length < C ∧ prefixLen z + (h.length+1) ≤ C := by
  have hh := ha.1
  omega

/- Paper: Definition 88 "Finite generation protocol" (Section 1.6);
   Theorem 89 "Joint measure of a finite autoregression" (Section 1.6). -/
theorem protocol_pathJoint_legal {Z' B : Type*} [MeasurableSpace Z'] [Fintype B]
    (ν : Measure Z') [IsProbabilityMeasure ν] (cap : Z' → ℕ)
    (hc : Measurable cap) (eos : B → Prop)
    (l : Z' → Kernel (Option B)) (hl : ∀ z, NormalKernel (l z))
    (hm' : ∀ h a, Measurable (fun z => l z h a))
    (hn : ∀ z h, protocolActive cap eos z h → l z h none = 0)
    (n : ℕ) [MeasurableSpace (Path (Option B) n)]
    [MeasurableSingletonClass (Path (Option B) n)] :
    pathJoint ν (padKernel (protocolActive cap eos) l)
      (pad_normalized (protocolActive cap eos) l hl)
      (pad_measurable (protocolActive cap eos)
        (protocolActive_measurable cap hc eos) l hm') n
      {w | ¬ legalHistory (protocolActive cap eos) w.1 [] (pathList n w.2)} = 0 :=
  pathJoint_legal ν (protocolActive cap eos) l hl
    (protocolActive_measurable cap hc eos) hm' hn n

end Prefix

section Differential
variable {Ω E F : Type*} [MeasurableSpace Ω]
variable [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [CompleteSpace F]
variable (μ : Measure Ω) [IsProbabilityMeasure μ]

theorem exact_increment_ae (f : E → F) (U : Set E) (ho : IsOpen U)
    (hf : ContDiffOn ℝ 1 f U) (x X : Ω → E)
    (hs : ∀ᵐ w ∂μ, MapsTo (A01.segment (x w) (X w)) (Icc (0:ℝ) 1) U) :
    ∀ᵐ w ∂μ, f (x w+X w) - f (x w) = A01.averageDerivative f (x w) (X w) (X w) := by
  filter_upwards [hs] with w hw
  exact A01.exact_increment f U ho hf (x w) (X w) hw

theorem differential_residual_L2 (f : E → F) (U : Set E) (ho : IsOpen U)
    (hf : ContDiffOn ℝ 1 f U) (x : E) (X : Ω → E)
    (hX : MemLp X 4 μ) (hR : AEStronglyMeasurable (fun w => A01.remainder f x (X w)) μ)
    (M : ℝ)
    (hs : ∀ᵐ w ∂μ, MapsTo (A01.segment x (X w)) (Icc (0:ℝ) 1) U)
    (hM : ∀ᵐ w ∂μ, ∀ t ∈ Icc (0:ℝ) 1,
      ‖fderiv ℝ f (A01.segment x (X w) t) - fderiv ℝ f x‖ ≤ M*t*‖X w‖) :
    MemLp (fun w => A01.remainder f x (X w)) 2 μ := by
  apply residual_memLp_quadratic μ _ X hR hX (M/2)
  filter_upwards [hs,hM] with w hw hm
  exact A01.remainder_lipschitz_half f U ho hf x (X w) hw M hm

end Differential
end
end LTIntRelease.LTabs.A10
