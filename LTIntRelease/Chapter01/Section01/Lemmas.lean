/- Auxiliary lemmas for the proofs of Section 1.1 of the paper. They are not statements of the paper;
the statements are in `Section01.lean`. -/
import LTIntRelease.Chapter01.Section01.Definitions

namespace LTIntRelease.LTInt.Ch1
open LTIntRelease.LTabs.A01
noncomputable section

/-! ### Definitions 1 and 3: the profile and the parameters determine the computation -/

section Computation
variable {σ : ArchitectureProfile} {n : ℕ}

theorem ArchitectureProfile.value_input (a : Fin n → σ.Token) (z : σ.ParamSpace × σ.Ext)
    (v : σ.graph.Vertex) (h : σ.graph.IsInput v) : σ.value a z v = σ.embed v h a z := by
  unfold ArchitectureProfile.value
  rw [WellFounded.fix_eq, dif_pos h]

theorem ArchitectureProfile.value_operate (a : Fin n → σ.Token) (z : σ.ParamSpace × σ.Ext)
    (v : σ.graph.Vertex) (h : ¬ σ.graph.IsInput v) :
    σ.value a z v = σ.operate v h (fun j u => σ.value a z u.1 j) z := by
  unfold ArchitectureProfile.value
  rw [WellFounded.fix_eq, dif_neg h]

variable (D : Division σ)

theorem Division.not_input_of_lt {ℓ : ℕ} {v : σ.graph.Vertex} (hs : ℓ < D.stage v) :
    ¬ σ.graph.IsInput v := fun hi => by have := D.stage_input v hi; omega

theorem Division.valuesFrom_live (ℓ : ℕ) (x : D.StateSpace ℓ n) (z : σ.ParamSpace × σ.Ext)
    (v : σ.graph.Vertex) (h : D.Live ℓ v) : D.valuesFrom ℓ x z v = fun i => x i ⟨v, h⟩ := by
  unfold Division.valuesFrom
  rw [WellFounded.fix_eq, dif_pos h]

theorem Division.valuesFrom_later (ℓ : ℕ) (x : D.StateSpace ℓ n) (z : σ.ParamSpace × σ.Ext)
    (v : σ.graph.Vertex) (hs : ℓ < D.stage v) :
    D.valuesFrom ℓ x z v =
      σ.operate v (D.not_input_of_lt hs) (fun j u => D.valuesFrom ℓ x z u.1 j) z := by
  have h : ¬ D.Live ℓ v := fun h => absurd h.1 (by omega)
  unfold Division.valuesFrom
  rw [WellFounded.fix_eq, dif_neg h, dif_pos hs]

/-- From a complete state a step obtains the true values of the live and of the later vertices. -/
theorem Division.valuesFrom_complete (ℓ : ℕ) (a : Fin n → σ.Token) (z : σ.ParamSpace × σ.Ext)
    (x : D.StateSpace ℓ n) (hx : D.IsCompleteState ℓ a z x) :
    ∀ v, (D.Live ℓ v ∨ ℓ < D.stage v) → D.valuesFrom ℓ x z v = σ.value a z v := by
  intro v
  induction v using σ.graph.wf.induction with
  | _ v ih =>
    rintro (h | hs)
    · rw [D.valuesFrom_live ℓ x z v h]
      funext i
      exact hx i ⟨v, h⟩
    · rw [D.valuesFrom_later ℓ x z v hs,
        ArchitectureProfile.value_operate a z v (D.not_input_of_lt hs)]
      have hargs : (fun (j : Fin n) (u : {u : σ.graph.Vertex // σ.graph.edge u v}) =>
          D.valuesFrom ℓ x z u.1 j) =
            fun (j : Fin n) (u : {u : σ.graph.Vertex // σ.graph.edge u v}) =>
              σ.value a z u.1 j := by
        funext j u
        have hu : D.Live ℓ u.1 ∨ ℓ < D.stage u.1 := by
          by_cases hu : D.stage u.1 ≤ ℓ
          · exact Or.inl ⟨hu, Or.inl ⟨v, u.2, hs⟩⟩
          · exact Or.inr (by omega)
        rw [ih u.1 u.2 hu]
      rw [hargs]

/-- A step carries a complete state to a complete state. -/
theorem Division.step_complete (ℓ : ℕ) (a : Fin n → σ.Token) (z : σ.ParamSpace × σ.Ext)
    (x : D.StateSpace ℓ n) (hx : D.IsCompleteState ℓ a z x) :
    D.IsCompleteState (ℓ + 1) a z (D.step n ℓ (x, z)) := by
  intro i u
  have hu : D.Live ℓ u.1 ∨ ℓ < D.stage u.1 := by
    by_cases h : D.stage u.1 ≤ ℓ
    · refine Or.inl ⟨h, ?_⟩
      rcases u.2.2 with ⟨v, hv, hs⟩ | hr
      · exact Or.inl ⟨v, hv, by omega⟩
      · exact Or.inr hr
    · exact Or.inr (by omega)
  exact congrFun (D.valuesFrom_complete ℓ a z x hx u.1 hu) i

/-- Definition 3: all the boundaries are complete live boundaries, and the steps compute the graph. For
an admissible text the initial state is in the domain of the composition of the steps, the state at
each boundary `ℓ ≤ L` contains the values of all the arguments live at it, and the readout of the
state at boundary `L` is the output of the computation. -/
theorem complete_live_boundaries (a : Fin n → σ.Token) (z : σ.ParamSpace × σ.Ext)
    (ha : σ.Admissible a z) :
    (D.inputState a z, z) ∈ runDomain (D.step n) (D.stepDomain n) D.numSteps ∧
      (∀ ℓ ≤ D.numSteps,
        D.IsCompleteState ℓ a z (runOn (D.step n) ℓ (D.inputState a z, z)).1) ∧
      D.readoutOf (runOn (D.step n) D.numSteps (D.inputState a z, z)).1 z = σ.output a z := by
  have hc : ∀ ℓ, D.IsCompleteState ℓ a z (runOn (D.step n) ℓ (D.inputState a z, z)).1 := by
    intro ℓ
    induction ℓ with
    | zero => exact fun i u => rfl
    | succ ℓ ih =>
      have h2 : (runOn (D.step n) ℓ (D.inputState a z, z)).2 = z := runOn_param _ ℓ _
      have h := D.step_complete ℓ a z _ ih
      have e : (runOn (D.step n) ℓ (D.inputState a z, z)) =
          ((runOn (D.step n) ℓ (D.inputState a z, z)).1, z) := Prod.ext rfl h2
      show D.IsCompleteState (ℓ + 1) a z (D.step n ℓ (runOn (D.step n) ℓ (D.inputState a z, z)))
      rw [e]
      exact h
  refine ⟨?_, fun ℓ _ => hc ℓ, ?_⟩
  · rw [admissibleComp]
    intro ℓ _
    have h2 : (runOn (D.step n) ℓ (D.inputState a z, z)).2 = z := runOn_param _ ℓ _
    refine ⟨by rw [h2]; exact ha.2.2.1, ?_⟩
    intro v h hv
    rw [h2]
    have hargs : (fun (j : Fin n) (u : {u : σ.graph.Vertex // σ.graph.edge u v}) =>
        D.valuesFrom ℓ (runOn (D.step n) ℓ (D.inputState a z, z)).1 z u.1 j) =
          fun (j : Fin n) (u : {u : σ.graph.Vertex // σ.graph.edge u v}) =>
            σ.value a z u.1 j := by
      funext j u
      have hu : D.Live ℓ u.1 ∨ ℓ < D.stage u.1 := by
        by_cases hu : D.stage u.1 ≤ ℓ
        · exact Or.inl ⟨hu, Or.inl ⟨v, u.2, by omega⟩⟩
        · exact Or.inr (by omega)
      rw [D.valuesFrom_complete ℓ a z _ (hc ℓ) u.1 hu]
    rw [hargs]
    exact ha.2.2.2.2 v h
  · unfold Division.readoutOf ArchitectureProfile.output
    congr 1
    funext i u
    exact hc D.numSteps i _

end Computation

/-! ### Definition 6 and Proposition 10, item 1 -/

section Factorization
variable {n : ℕ} {E F : Fin n → Type*} {Θ : Type*}

/-- Proposition 10, item 1: causality is the factorization through the attained values of the
projection onto the permitted positions, at each fixed parameter. -/
theorem dependsOnOn_iff_attained (J : Fin n → Fin n → Prop) (U : Set (State E × Θ))
    (f : State E × Θ → State F) :
    DependsOnOn J U f ↔
      ∀ (θ : Θ) (i : Fin n), ∃ φ : attainedValues J U θ i → F i,
        ∀ (x : State E) (hx : (x, θ) ∈ U), φ ⟨projectTo J i x, x, hx, rfl⟩ = f (x, θ) i := by
  classical
  constructor
  · intro h θ i
    refine ⟨fun z => f (Classical.choose z.2, θ) i, ?_⟩
    intro x hx
    have hs := Classical.choose_spec (show projectTo J i x ∈ attainedValues J U θ i from
      ⟨x, hx, rfl⟩)
    exact h _ _ hs.1 hx rfl i (fun j hj => congrFun hs.2 ⟨j, hj⟩)
  · intro h x y hx hy hθ i hxy
    obtain ⟨x, θ⟩ := x
    obtain ⟨y, θ'⟩ := y
    simp only at hθ
    subst hθ
    obtain ⟨φ, hφ⟩ := h θ i
    have e : projectTo J i x = projectTo J i y := funext fun j => hxy j.1 j.2
    have h1 := hφ x hx
    have h2 := hφ y hy
    have h3 : (⟨projectTo J i x, x, hx, rfl⟩ : attainedValues J U θ i) =
        ⟨projectTo J i y, y, hy, rfl⟩ := Subtype.ext e
    rw [← h1, ← h2, h3]

end Factorization

/-! ### Definition 9 and Proposition 10, item 7 -/

section Paths
variable {n : ℕ}

/-- The permitted paths of the dependence graph are the pairs of the relation `reach`. -/
theorem permittedPath_iff_reach (J : ℕ → Fin n → Fin n → Prop) (L : ℕ) (j i : Fin n) :
    PermittedPath J L j i ↔ reach J L i j := by
  have key : ∀ b : Fin (L + 1) × Fin n,
      Relation.ReflTransGen (dependenceEdge J L) (0, j) b → reach J b.1.val b.2 j := by
    intro b hb
    induction hb with
    | refl => exact rfl
    | @tail b c _ hc ih =>
      obtain ⟨h1, h2⟩ := hc
      rw [← h1]
      exact ⟨b.2, h2, ih⟩
  have key' : ∀ (ℓ : ℕ) (hℓ : ℓ ≤ L) (k : Fin n), reach J ℓ k j →
      Relation.ReflTransGen (dependenceEdge J L) (0, j) (⟨ℓ, Nat.lt_succ_of_le hℓ⟩, k) := by
    intro ℓ
    induction ℓ with
    | zero =>
      intro hℓ k hk
      have : k = j := hk
      subst this
      exact Relation.ReflTransGen.refl
    | succ ℓ ih =>
      intro hℓ k hk
      obtain ⟨m, hm, hr⟩ := hk
      exact Relation.ReflTransGen.tail (ih (by omega) m hr) ⟨rfl, hm⟩
  constructor
  · intro h
    exact key _ h
  · intro h
    exact key' L le_rfl i h

end Paths

/-! ### Proposition 10, item 7: an example of a permitted path without influence -/

/-- A permitted path does not by itself prove influence: for the zero operator, which is causal with
respect to any dependence, the full prefix dependence has a permitted path from the position `0` to
the position `0` in a chain of one step, but the input position does not influence the output. -/
theorem path_without_influence :
    ∃ (n' L : ℕ) (J : ℕ → Fin n' → Fin n' → Prop)
      (f : ParamStep (fun _ : ℕ => State (fun _ : Fin n' => ℝ)) Unit)
      (U : (ℓ : ℕ) → Set (State (fun _ : Fin n' => ℝ) × Unit)) (j i : Fin n'),
      (∀ ℓ, IsDependence (J ℓ)) ∧ (∀ ℓ, U ℓ = Set.univ) ∧
      (∀ ℓ < L, DependsOnOn (J ℓ) (U ℓ) (f ℓ)) ∧ PermittedPath J L j i ∧
        ¬ Influences (runDomain f U L) (fun z => (runOn f L z).1) j i := by
  refine ⟨1, 1, fun _ i j => j ≤ i, fun _ _ => 0, fun _ => Set.univ, 0, 0,
    fun _ _ _ h => h, fun _ => rfl, ?_, ?_, ?_⟩
  · intro ℓ _ x y _ _ _ i _
    rfl
  · exact Relation.ReflTransGen.single ⟨rfl, le_rfl⟩
  · rintro ⟨θ, x, y, _, _, _, hne⟩
    exact hne rfl

end
end LTIntRelease.LTInt.Ch1
