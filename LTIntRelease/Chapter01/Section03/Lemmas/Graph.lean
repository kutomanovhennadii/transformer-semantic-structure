/- Helper lemmas of Section 1.3 for Theorem 35 (compatible action on a computation). -/
import LTIntRelease.Chapter01.Section03.Definitions

namespace LTIntRelease.LTInt.Ch1
open LTIntRelease.LTabs
noncomputable section
universe u

section Graph
variable {V Ed Θ : Type u} (K : GraphComputation V Ed Θ)

/-- The edges of a finite acyclic graph form a well-founded relation, so the states can be computed
vertex by vertex. -/
theorem CompGraph.wf {V Ed : Type u} [Finite V] (G : CompGraph V Ed) : WellFounded G.Edge := by
  haveI : IsTrans V (Relation.TransGen G.Edge) :=
    ⟨fun _ _ _ h h' => Relation.TransGen.trans h h'⟩
  haveI : IsIrrefl V (Relation.TransGen G.Edge) := ⟨G.acyclic⟩
  exact Subrelation.wf (fun h => Relation.TransGen.single h)
    (Finite.wellFounded_of_trans_of_irrefl (Relation.TransGen G.Edge))

/-- On a finite acyclic graph a run is determined by its values on the input edges. -/
theorem GraphComputation.isRun_unique [Finite V] {θ : Θ} {s t : ∀ e, K.space e}
    (hs : K.IsRun θ s) (ht : K.IsRun θ t) (hin : ∀ e ∈ K.inputEdges, s e = t e) : s = t := by
  have key : ∀ v, ∀ e ∈ K.graph.outs v, s e = t e := by
    intro v
    refine K.graph.wf.induction (C := fun v => ∀ e ∈ K.graph.outs v, s e = t e) v ?_
    intro v ih e he
    have hins : (fun e : K.graph.ins v => s e) = (fun e : K.graph.ins v => t e) := by
      funext e'
      by_cases hin' : (e' : Ed) ∈ K.inputEdges
      · exact hin _ hin'
      · simp only [GraphComputation.inputEdges, Set.mem_setOf_eq, not_forall, not_not] at hin'
        obtain ⟨w, hw⟩ := hin'
        exact ih w ⟨e', hw, e'.2⟩ e' hw
    have h1 : s e = K.op v (fun e : K.graph.ins v => s e) (K.sel v θ) ⟨e, he⟩ :=
      congrFun (hs v).2 ⟨e, he⟩
    have h2 : t e = K.op v (fun e : K.graph.ins v => t e) (K.sel v θ) ⟨e, he⟩ :=
      congrFun (ht v).2 ⟨e, he⟩
    rw [h1, h2, hins]
  funext e
  by_cases he : e ∈ K.inputEdges
  · exact hin e he
  · simp only [GraphComputation.inputEdges, Set.mem_setOf_eq, not_forall, not_not] at he
    obtain ⟨v, hv⟩ := he
    exact key v e hv

variable {K}
variable (g : Θ ≃ Θ) (C : ∀ e, K.space e ≃ K.space e)
  (h_node : ∀ v (x : ∀ e : K.graph.ins v, K.space e) (θ : Θ), (x, θ) ∈ K.dom v →
    K.op v (fun e : K.graph.ins v => C e (x e)) (K.sel v (g θ)) =
      fun e : K.graph.outs v => C e (K.op v x (K.sel v θ) e))
  (h_dom : ∀ v (x : ∀ e : K.graph.ins v, K.space e) (θ : Θ), (x, θ) ∈ K.dom v ↔
    ((fun e : K.graph.ins v => C e (x e)), g θ) ∈ K.dom v)

include h_node h_dom

/-- The transformed state is a run of the transformed parameters. -/
theorem GraphComputation.isRun_map {θ : Θ} {s : ∀ e, K.space e} (hs : K.IsRun θ s) :
    K.IsRun (g θ) (fun e => C e (s e)) := by
  intro v
  obtain ⟨hd, he⟩ := hs v
  have h1 := h_node v (fun e : K.graph.ins v => s e) θ hd
  refine ⟨(h_dom v _ θ).1 hd, ?_⟩
  funext e
  show C e (s e) = K.op v (fun e : K.graph.ins v => C e (s e)) (K.sel v (g θ)) e
  rw [h1]
  show C e (s e) = C e (K.op v (fun e : K.graph.ins v => s e) (K.sel v θ) e)
  rw [← congrFun he e]

/-- The inverse transformation maps a run of the transformed parameters to a run. -/
theorem GraphComputation.isRun_map_symm {θ : Θ} {s' : ∀ e, K.space e}
    (hs : K.IsRun (g θ) s') : K.IsRun θ (fun e => (C e).symm (s' e)) := by
  intro v
  obtain ⟨hd, he⟩ := hs v
  have hCx : (fun e : K.graph.ins v => C e ((C e).symm (s' e))) =
      (fun e : K.graph.ins v => s' e) := by
    funext e; simp
  have hd' : ((fun e : K.graph.ins v => (C e).symm (s' e)), θ) ∈ K.dom v := by
    rw [h_dom v _ θ, hCx]; exact hd
  refine ⟨hd', ?_⟩
  have h1 := h_node v (fun e : K.graph.ins v => (C e).symm (s' e)) θ hd'
  rw [hCx] at h1
  funext e
  have h2 : s' e = K.op v (fun e : K.graph.ins v => s' e) (K.sel v (g θ)) e := congrFun he e
  have h3 := congrFun h1 e
  have h4 : s' e = C e (K.op v (fun e : K.graph.ins v => (C e).symm (s' e)) (K.sel v θ) e) :=
    h2.trans h3
  show (C e).symm (s' e) = K.op v (fun e : K.graph.ins v => (C e).symm (s' e)) (K.sel v θ) e
  rw [h4]
  simp

/-- The observation is equivariant: the transformed computation observes the transformed
output exactly when the original one observes the output. -/
theorem GraphComputation.observes_map (O : Set Ed) (θ : Θ) (x y : ∀ e, K.space e) :
    K.Observes O (g θ) (fun e => C e (x e)) (fun e => C e (y e)) ↔ K.Observes O θ x y := by
  constructor
  · rintro ⟨s', hs', hin, hout⟩
    refine ⟨fun e => (C e).symm (s' e), GraphComputation.isRun_map_symm g C h_node h_dom hs', ?_, ?_⟩
    · intro e he
      simp [hin e he]
    · intro e he
      simp [hout e he]
  · rintro ⟨s, hs, hin, hout⟩
    refine ⟨fun e => C e (s e), GraphComputation.isRun_map g C h_node h_dom hs, ?_, ?_⟩
    · intro e he
      simp [hin e he]
    · intro e he
      simp [hout e he]

omit h_node h_dom

/-- Only the values of `x` on the input edges and of `y` on the observed edges matter. -/
theorem GraphComputation.observes_congr (O : Set Ed) (θ : Θ) {x x' y y' : ∀ e, K.space e}
    (hx : ∀ e ∈ K.inputEdges, x e = x' e) (hy : ∀ e ∈ O, y e = y' e) :
    K.Observes O θ x y ↔ K.Observes O θ x' y' := by
  constructor
  · rintro ⟨s, hs, hin, hout⟩
    exact ⟨s, hs, fun e he => (hin e he).trans (hx e he), fun e he => (hout e he).trans (hy e he)⟩
  · rintro ⟨s, hs, hin, hout⟩
    exact ⟨s, hs, fun e he => (hin e he).trans (hx e he).symm,
      fun e he => (hout e he).trans (hy e he).symm⟩

end Graph

section Compatible
variable {V Ed Θ : Type u}

/-- The three conclusions of Theorem 35 for one computation `K` of one length: the states reached by
the computation are transformed by `x'_e = C_e x_e`; the observation is preserved when the boundary
maps are identities; in general it is equivariant. -/
theorem GraphComputation.compatible_states [Finite V] {K : GraphComputation V Ed Θ} (g : Θ ≃ Θ)
    (C : ∀ e, K.space e ≃ K.space e)
    (h_node : ∀ v (x : ∀ e : K.graph.ins v, K.space e) (θ : Θ), (x, θ) ∈ K.dom v →
      K.op v (fun e : K.graph.ins v => C e (x e)) (K.sel v (g θ)) =
        fun e : K.graph.outs v => C e (K.op v x (K.sel v θ) e))
    (h_dom : ∀ v (x : ∀ e : K.graph.ins v, K.space e) (θ : Θ), (x, θ) ∈ K.dom v ↔
      ((fun e : K.graph.ins v => C e (x e)), g θ) ∈ K.dom v) :
    ((∀ θ s, K.IsRun θ s → K.IsRun (g θ) (fun e => C e (s e))) ∧
      (∀ θ s', K.IsRun (g θ) s' → K.IsRun θ (fun e => (C e).symm (s' e))) ∧
      (∀ θ s s', K.IsRun θ s → K.IsRun (g θ) s' →
        (∀ e ∈ K.inputEdges, s' e = C e (s e)) → s' = fun e => C e (s e))) ∧
    (∀ O : Set Ed, (∀ e ∈ K.inputEdges ∪ O, C e = Equiv.refl _) →
      ∀ θ x y, K.Observes O (g θ) x y ↔ K.Observes O θ x y) ∧
    (∀ (O : Set Ed) θ (x y : ∀ e, K.space e),
      K.Observes O (g θ) (fun e => C e (x e)) (fun e => C e (y e)) ↔ K.Observes O θ x y) := by
  have hm := fun {θ : Θ} {s : ∀ e, K.space e} =>
    GraphComputation.isRun_map (K := K) g C h_node h_dom (θ := θ) (s := s)
  have hs := fun {θ : Θ} {s' : ∀ e, K.space e} =>
    GraphComputation.isRun_map_symm (K := K) g C h_node h_dom (θ := θ) (s' := s')
  have ho := GraphComputation.observes_map (K := K) g C h_node h_dom
  refine ⟨⟨fun θ s h => hm h, fun θ s' h => hs h, ?_⟩, ?_, fun O θ x y => ho O θ x y⟩
  · intro θ s s' hs1 hs2 hin
    exact GraphComputation.isRun_unique K hs2 (hm hs1) hin
  · intro O hO θ x y
    rw [← ho O θ x y]
    apply GraphComputation.observes_congr
    · intro e he
      simp [hO e (Set.mem_union_left O he)]
    · intro e he
      simp [hO e (Set.mem_union_right _ he)]

end Compatible

end
end LTIntRelease.LTInt.Ch1
