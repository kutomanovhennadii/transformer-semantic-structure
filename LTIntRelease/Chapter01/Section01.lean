/- Chapter 1, Section 1.1 of the paper: "The Abstract Causal Evaluator".
Definition 1, Definition 3, Lemma 5, Definition 6, Definition 8, Definition 9, Proposition 10. -/
import LTIntRelease.Chapter01.Section01.Lemmas

namespace LTIntRelease.LTInt.Ch1
open LTIntRelease.LTabs.A01
noncomputable section

/-! ### Definition 1. Architecture profile and instance -/

/- Definition 1: `ComputationGraph`, `OperatorType`, `ArchitectureProfile`, `ArchitectureProfile.value`,
`ArchitectureProfile.output` and `ArchitectureInstance` in `Section01/Definitions.lean`. -/

/-! ### Definition 3. Computation steps and the complete live boundary -/

/- Definition 3: `Division`, `Division.Live`, `Division.StateSpace`, `Division.IsCompleteState`,
`Division.inputState`, `Division.step`, `Division.stepDomain` and `Division.readoutOf` in
`Section01/Definitions.lean`. That the state at every boundary contains all live arguments and that the
steps compute the output of the profile is `complete_live_boundaries` in `Section01/Lemmas.lean`. -/

/-! ### Lemma 5. Domain of the composition -/

/-- Lemma 5. The composition of the steps `F_{L-1} ∘ ⋯ ∘ F_0` (`runOn F L`) is defined exactly on
the initial pairs `(x₀, θ)` for which all the steps are admissible (`runDomain`). If the domains of
the steps `ℓ < L` are open and the steps are continuous, the domain of the composition is open; if
in addition the steps are jointly `C¹` in the state and the parameters, the composition is `C¹`. The
spaces `X ℓ` are the spaces of the complete states `X_{ℓ,n}` and `Θ` is the space of the parameters;
only the steps with `ℓ < L` are required to be good. -/
theorem domain_of_composition {X : ℕ → Type*} [∀ ℓ, NormedAddCommGroup (X ℓ)]
    [∀ ℓ, NormedSpace ℝ (X ℓ)] {Θ : Type*} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    (F : ParamStep X Θ) (U : (ℓ : ℕ) → Set (X ℓ × Θ)) (L : ℕ) :
    -- the domain of the composition: all the steps are admissible
    (∀ z : X 0 × Θ, z ∈ runDomain F U L ↔ ∀ ℓ < L, runOn F ℓ z ∈ U ℓ) ∧
    -- 1. open domains and continuous steps give an open domain of the composition
    ((∀ ℓ < L, IsOpen (U ℓ)) → (∀ ℓ < L, ContinuousOn (F ℓ) (U ℓ)) →
      IsOpen (runDomain F U L)) ∧
    -- 2. if in addition the steps are jointly `C¹`, the composition is `C¹`
    ((∀ ℓ < L, IsOpen (U ℓ)) → (∀ ℓ < L, ContinuousOn (F ℓ) (U ℓ)) →
      (∀ ℓ < L, ContDiffOn ℝ 1 (F ℓ) (U ℓ)) →
      ContDiffOn ℝ 1 (runOn F L) (runDomain F U L)) := by
  refine ⟨fun z => admissibleComp F U z L, ?_, ?_⟩
  · intro ho hc
    exact isOpen_runDomain_finite F U L ho hc
  · intro _ _ h1
    exact contDiffOn_run_finite F U L h1

/-! ### Definition 6. Dependence and causality -/

/- Definition 6: `IsDependence` in `Section01/Definitions.lean`;
`DependsOnOn` (causality with respect to a dependence), `PrefixCausalOn` (full prefix
causality) in `Support/LTabs/A01/Spaces.lean`; `projectTo` (the projection `x|_J`) and `attainedValues`
in `Section01/Definitions.lean`. -/

/-! ### Definition 8. Prefix consistency -/

/- Definition 8: `PrefixConsistentSteps` in `Section01/Definitions.lean`, on top of
`PrefixConsistentOn` in `Support/LTabs/A01/Spaces.lean`. -/

/-! ### Definition 9. Connections of steps -/

/- Definition 9: `compositeDependence`, `unionDependence`, `composeStep`, `composeDomain`, `stepSum`,
`parallelUnion`, `dependenceEdge`, `PermittedPath` and `Influences` in `Section01/Definitions.lean`. -/

/-! ### Proposition 10. Causal composition -/

/-- Proposition 10. Causal composition: items 1-7. Items 1, 3, 4, 5 concern steps `State E × Θ → State F` at
one length (`DependsOnOn` is causality with respect to a dependence, which is a relation `J i j` for
`j ∈ 𝒥(i)`; the paper's condition `𝒥(i) ⊆ {1, …, i}` is not needed in the proof, so the statement is
slightly more general), items 2 and 6 concern families of steps over the lengths with types independent
of the length (`FamilyState`), and item 7 concerns a chain of steps. In item 2 the converse is shown
false by an example; in item 7 the second sentence is an example of a permitted path without
influence. -/
theorem causal_composition
    {n : ℕ} {E F G : Fin n → Type*} {Θ : Type*} [∀ i, Add (F i)]
    {E₂ : ℕ → ℕ → Type*} {Θ₂ : Type*}
    {E₆ F₆ G₆ : ℕ → Type*} {Θ₆ : Type*} [∀ i, Add (F₆ i)]
    {E₇ : ℕ → Fin n → Type*} {Θ₇ : Type*} :
    -- 1. causality is the factorization through the attained values of the projection
    (∀ (J : Fin n → Fin n → Prop) (U : Set (State E × Θ)) (f : State E × Θ → State F),
      DependsOnOn J U f ↔
        ∀ (θ : Θ) (i : Fin n), ∃ φ : attainedValues J U θ i → F i,
          ∀ (x : State E) (hx : (x, θ) ∈ U), φ ⟨projectTo J i x, x, hx, rfl⟩ = f (x, θ) i) ∧
    -- 2. a prefix consistent family is causal with respect to the full prefix dependence, and the
    -- converse is false
    ((∀ (C L : ℕ) (U : (ℓ n : ℕ) → Set (FamilyState (E₂ ℓ) n × Θ₂))
        (F : (ℓ n : ℕ) → FamilyState (E₂ ℓ) n × Θ₂ → FamilyState (E₂ (ℓ + 1)) n),
        PrefixConsistentSteps C L U F → ∀ ℓ < L, ∀ n ≤ C, PrefixCausalOn (U ℓ n) (F ℓ n)) ∧
      ∃ (C L : ℕ) (U : (ℓ n : ℕ) → Set (FamilyState (fun _ : ℕ => ℝ) n × Unit))
        (F : (ℓ n : ℕ) → FamilyState (fun _ : ℕ => ℝ) n × Unit → FamilyState (fun _ : ℕ => ℝ) n),
        (∀ ℓ < L, ∀ n ≤ C, PrefixCausalOn (U ℓ n) (F ℓ n)) ∧
          ¬ PrefixConsistentSteps (E := fun _ _ => ℝ) C L U F) ∧
    -- 3. the composition is causal with respect to the composite dependence
    (∀ (J K : Fin n → Fin n → Prop) (U : Set (State E × Θ)) (V : Set (State F × Θ))
      (f : State E × Θ → State F) (g : State F × Θ → State G),
      DependsOnOn J U f → DependsOnOn K V g →
        DependsOnOn (compositeDependence K J) (composeDomain U V f) (composeStep f g)) ∧
    -- 4. the sum and the parallel union are causal with respect to the union of the dependences
    (∀ (J K : Fin n → Fin n → Prop) (U : Set (State E × Θ)) (f g : State E × Θ → State F),
      DependsOnOn J U f → DependsOnOn K U g →
        DependsOnOn (unionDependence J K) U (stepSum f g)) ∧
    (∀ (J K : Fin n → Fin n → Prop) (U : Set (State E × Θ)) (f : State E × Θ → State F)
      (g : State E × Θ → State G),
      DependsOnOn J U f → DependsOnOn K U g →
        DependsOnOn (unionDependence J K) U (parallelUnion f g)) ∧
    -- 5. in particular, full prefix causality is preserved by the composition, the sum and the
    -- parallel union
    ((∀ (U : Set (State E × Θ)) (V : Set (State F × Θ)) (f : State E × Θ → State F)
        (g : State F × Θ → State G),
        PrefixCausalOn U f → PrefixCausalOn V g →
          PrefixCausalOn (composeDomain U V f) (composeStep f g)) ∧
      (∀ (U : Set (State E × Θ)) (f g : State E × Θ → State F),
        PrefixCausalOn U f → PrefixCausalOn U g → PrefixCausalOn U (stepSum f g)) ∧
      (∀ (U : Set (State E × Θ)) (f : State E × Θ → State F) (g : State E × Θ → State G),
        PrefixCausalOn U f → PrefixCausalOn U g → PrefixCausalOn U (parallelUnion f g))) ∧
    -- 6. prefix consistency is preserved by the composition, the sum and the parallel union
    ((∀ (C : ℕ) (U : (n : ℕ) → Set (FamilyState E₆ n × Θ₆))
        (V : (n : ℕ) → Set (FamilyState F₆ n × Θ₆))
        (f : (n : ℕ) → FamilyState E₆ n × Θ₆ → FamilyState F₆ n)
        (g : (n : ℕ) → FamilyState F₆ n × Θ₆ → FamilyState G₆ n),
        PrefixConsistentOn C U f → PrefixConsistentOn C V g →
          PrefixConsistentOn C (fun n => composeDomain (U n) (V n) (f n))
            (fun n => composeStep (f n) (g n))) ∧
      (∀ (C : ℕ) (U : (n : ℕ) → Set (FamilyState E₆ n × Θ₆))
        (f g : (n : ℕ) → FamilyState E₆ n × Θ₆ → FamilyState F₆ n),
        PrefixConsistentOn C U f → PrefixConsistentOn C U g →
          PrefixConsistentOn C U (fun n => stepSum (f n) (g n))) ∧
      (∀ (C : ℕ) (U : (n : ℕ) → Set (FamilyState E₆ n × Θ₆))
        (f : (n : ℕ) → FamilyState E₆ n × Θ₆ → FamilyState F₆ n)
        (g : (n : ℕ) → FamilyState E₆ n × Θ₆ → FamilyState G₆ n),
        PrefixConsistentOn C U f → PrefixConsistentOn C U g →
          PrefixConsistentOn (F := fun i => F₆ i × G₆ i) C U
            (fun n => parallelUnion (f n) (g n)))) ∧
    -- 7. without a permitted path there is no influence; a permitted path alone does not prove
    -- influence
    ((∀ (J : ℕ → Fin n → Fin n → Prop) (f : ParamStep (fun ℓ => State (E₇ ℓ)) Θ₇)
        (U : (ℓ : ℕ) → Set (State (E₇ ℓ) × Θ₇)) (L : ℕ),
        (∀ ℓ < L, DependsOnOn (J ℓ) (U ℓ) (f ℓ)) → ∀ j i : Fin n, ¬ PermittedPath J L j i →
          ¬ Influences (runDomain f U L) (fun z => (runOn f L z).1) j i) ∧
      ∃ (n' L : ℕ) (J : ℕ → Fin n' → Fin n' → Prop)
        (f : ParamStep (fun _ : ℕ => State (fun _ : Fin n' => ℝ)) Unit)
        (U : (ℓ : ℕ) → Set (State (fun _ : Fin n' => ℝ) × Unit)) (j i : Fin n'),
        (∀ ℓ, IsDependence (J ℓ)) ∧ (∀ ℓ, U ℓ = Set.univ) ∧
        (∀ ℓ < L, DependsOnOn (J ℓ) (U ℓ) (f ℓ)) ∧ PermittedPath J L j i ∧
          ¬ Influences (runDomain f U L) (fun z => (runOn f L z).1) j i) := by
  refine ⟨?_, ⟨?_, ?_⟩, ?_, ?_, ?_, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩⟩
  · -- 1
    exact fun J U f => dependsOnOn_iff_attained J U f
  · -- 2, prefix consistency implies causality
    intro C L U F h ℓ hℓ n hn
    exact consistent_implies_causal C (U ℓ) (F ℓ) (h ℓ hℓ) n hn
  · -- 2, the converse is false
    refine ⟨2, 1, fun _ _ => Set.univ, fun _ n => lengthScale n,
      fun ℓ _ n _ => lengthScale_causal n, fun h => causal_not_consistent (h 0 (by norm_num))⟩
  · -- 3
    intro J K U V f g hf hg
    exact depends_comp J K U V f g hf hg
  · -- 4, the sum
    intro J K U f g hf hg
    have h := depends_sum J K U U f g hf hg
    rw [Set.inter_self] at h
    exact h
  · -- 4, the parallel union
    intro J K U f g hf hg
    have h := depends_parallel J K U U f g hf hg
    rw [Set.inter_self] at h
    exact h
  · -- 5, the composition
    intro U V f g hf hg
    exact causal_comp U V f g hf hg
  · -- 5, the sum
    intro U f g hf hg
    have h := causal_add U U f g hf hg
    rw [Set.inter_self] at h
    exact h
  · -- 5, the parallel union
    intro U f g hf hg
    have h := causal_parallel U U f g hf hg
    rw [Set.inter_self] at h
    exact h
  · -- 6, the composition
    intro C U V f g hf hg
    exact consistent_comp C U V f g hf hg
  · -- 6, the sum
    intro C U f g hf hg
    have h := consistent_add C U U f g hf hg
    simp only [Set.inter_self] at h
    exact h
  · -- 6, the parallel union
    intro C U f g hf hg
    have h := consistent_parallel C U U f g hf hg
    simp only [Set.inter_self] at h
    exact h
  · -- 7, no permitted path, no influence
    rintro J f U L hf j i hn ⟨θ, x, y, hx, hy, hxy, hne⟩
    have hn' : ¬ reach J L i j := fun h => hn ((permittedPath_iff_reach J L j i).mpr h)
    exact hne (no_path_no_dependence (reach J L) (runDomain f U L) (fun z => (runOn f L z).1)
      (depends_run_finite J f U L hf) (x, θ) (y, θ) hx hy rfl i j hn' hxy)
  · -- 7, a permitted path without influence
    exact path_without_influence

end
end LTIntRelease.LTInt.Ch1
