/- Helper lemmas of Section 1.3 for Theorem 35 (compatible action on a computation): the computation
of Definition 1 is a graph computation (the bridge lemma `ArchitectureProfile.graphComputation_isRun_iff`),
Theorem 35 for the computation of an architecture profile (`compatible_action_on_profile`), and the
preservation of the output of Definition 1 (`compatible_action_preserves_output`). -/
import LTIntRelease.Chapter01.Section01.Lemmas
import LTIntRelease.Chapter01.Section03.Lemmas.Graph

namespace LTIntRelease.LTInt.Ch1
open LTIntRelease.LTabs
noncomputable section

section Bridge
variable (σ : ArchitectureProfile)

/-- The condition at the output edge of a vertex: the state of the produced edge is the value of the
operator of the vertex. -/
theorem ArchitectureProfile.graphComputation_outs_iff {n : ℕ} (v : σ.graph.Vertex)
    (z : ↥σ.Theta × σ.Ext) (s : ∀ e, (σ.graphComputation n).space e) :
    ((fun e : σ.compGraph.outs v => s e) =
        (σ.graphComputation n).op v (fun e : σ.compGraph.ins v => s e) (σ.selParams v z)) ↔
      s (Sum.inl v) = σ.vertexOp n v (fun e : σ.compGraph.ins v => s e) (σ.selParams v z) := by
  constructor
  · intro h
    exact congrFun h ⟨Sum.inl v, Finset.mem_singleton_self _⟩
  · intro h
    funext e
    obtain ⟨e, he⟩ := e
    have he' : e = Sum.inl v := Finset.mem_singleton.1 he
    subst he'
    exact h

/-- If the states on the edges coming from other vertices are the values of these vertices, the
arguments of a vertex are the arguments of the computation of Definition 1. -/
theorem ArchitectureProfile.valueArg_eq {n : ℕ} (a : Fin n → σ.Token) (z : ↥σ.Theta × σ.Ext)
    (v : σ.graph.Vertex) (s : ∀ e, (σ.graphComputation n).space e)
    (hval : ∀ w, σ.graph.edge w v → s (Sum.inl w) = σ.value a (σ.paramPair z) w) :
    σ.valueArg n v (fun e : σ.compGraph.ins v => s e) =
      fun j (u : {u : σ.graph.Vertex // σ.graph.edge u v}) =>
        σ.value a (σ.paramPair z) u.1 j := by
  funext j u
  exact congrFun (hval u.1 u.2) j

/-- Bridge lemma for Theorem 35 (the computation of Definition 1 is a graph computation). For a text
length `1 ≤ n ≤ C_σ`, shared parameters `(θ, e)` with `θ ∈ Θ_σ` and a state `s` of the graph
computation `σ.graphComputation n` that carries the text `a` on its input edge, the state is a run
exactly when the text `a` is admissible for `(θ, e)` in the sense of Definition 1 and the states on
the vertex edges are the values `σ.value` of the vertices. -/
theorem ArchitectureProfile.graphComputation_isRun_iff {n : ℕ} (hn1 : 1 ≤ n)
    (hn2 : n ≤ σ.maxLength) (z : ↥σ.Theta × σ.Ext) (a : Fin n → σ.Token)
    (s : ∀ e, (σ.graphComputation n).space e) (hs : s (Sum.inr ()) = a) :
    (σ.graphComputation n).IsRun z s ↔
      σ.Admissible a (σ.paramPair z) ∧ ∀ u, s (Sum.inl u) = σ.value a (σ.paramPair z) u := by
  subst hs
  constructor
  · intro hrun
    have hval : ∀ u, s (Sum.inl u) = σ.value (s (Sum.inr ())) (σ.paramPair z) u := by
      intro u
      refine σ.graph.wf.induction
        (C := fun u => s (Sum.inl u) = σ.value (s (Sum.inr ())) (σ.paramPair z) u) u ?_
      intro u ih
      have h2 := (σ.graphComputation_outs_iff u z s).1 (hrun u).2
      by_cases hu : σ.graph.IsInput u
      · rw [σ.value_input _ _ u hu]
        refine h2.trans ?_
        unfold ArchitectureProfile.vertexOp
        rw [dif_pos hu]
        rfl
      · rw [σ.value_operate _ _ u hu]
        refine h2.trans ?_
        unfold ArchitectureProfile.vertexOp
        rw [dif_neg hu, σ.valueArg_eq _ z u s ih]
        rfl
    refine ⟨⟨hn1, hn2, z.1.2, fun v hv => (hrun v).1.1 hv, fun v hv => ?_⟩, hval⟩
    have hfun := σ.valueArg_eq (s (Sum.inr ())) z v s (fun w _ => hval w)
    show σ.OperateDefined v hv (fun j u => σ.value (s (Sum.inr ())) (σ.paramPair z) u.1 j)
      (σ.paramPair z)
    rw [← hfun]
    exact (hrun v).1.2 hv
  · rintro ⟨hadm, hval⟩ v
    have hfun := σ.valueArg_eq (s (Sum.inr ())) z v s (fun w _ => hval w)
    refine ⟨⟨fun hv => hadm.2.2.2.1 v hv, fun hv => ?_⟩, ?_⟩
    · have h1 := hadm.2.2.2.2 v hv
      rw [← hfun] at h1
      exact h1
    · refine (σ.graphComputation_outs_iff v z s).2 ?_
      rw [hval v]
      by_cases hv : σ.graph.IsInput v
      · rw [σ.value_input _ _ v hv]
        unfold ArchitectureProfile.vertexOp
        rw [dif_pos hv]
        rfl
      · rw [σ.value_operate _ _ v hv]
        unfold ArchitectureProfile.vertexOp
        rw [dif_neg hv, hfun]
        rfl

end Bridge

set_option linter.unusedVariables false in
/-- Theorem 35 for the computation of an architecture profile `σ` (Definition 1), obtained from the
statement for graph computations by the substitution `K n = σ.graphComputation n`, `cap = C_σ`.
The shared parameters are `(θ, e)` with `θ ∈ Θ_σ` and the external data `e`; the admissible
transformation `g` of the parameters `θ ∈ Θ_σ` acts as `g × id`. The graph computation is the
computation of Definition 1 by `ArchitectureProfile.graphComputation_isRun_iff`. -/
theorem compatible_action_on_profile (σ : ArchitectureProfile) (g : ↥σ.Theta ≃ ↥σ.Theta)
    (C : ∀ n e, (σ.graphComputation n).space e ≃ (σ.graphComputation n).space e)
    (Pos : σ.graph.Vertex ⊕ Unit → Prop) (Ep : ∀ e, Pos e → ℕ → Type)
    (pres : ∀ e (h : Pos e) n, (σ.graphComputation n).space e ≃ A01.FamilyState (Ep e h) n)
    (needPrefix : Prop)
    -- 1. the equivariance condition at each vertex
    (h_node : ∀ n, 0 < n → n ≤ σ.maxLength → ∀ v
      (x : ∀ e : (σ.graphComputation n).graph.ins v, (σ.graphComputation n).space e)
      (θ : ↥σ.Theta × σ.Ext), (x, θ) ∈ (σ.graphComputation n).dom v →
        (σ.graphComputation n).op v
            (fun e : (σ.graphComputation n).graph.ins v => C n e (x e))
            ((σ.graphComputation n).sel v ((g.prodCongr (Equiv.refl σ.Ext)) θ)) =
          fun e : (σ.graphComputation n).graph.outs v =>
            C n e ((σ.graphComputation n).op v x ((σ.graphComputation n).sel v θ) e))
    -- 2. the domains of definition are preserved in both directions
    (h_dom : ∀ n, 0 < n → n ≤ σ.maxLength → ∀ v
      (x : ∀ e : (σ.graphComputation n).graph.ins v, (σ.graphComputation n).space e)
      (θ : ↥σ.Theta × σ.Ext), (x, θ) ∈ (σ.graphComputation n).dom v ↔
        ((fun e : (σ.graphComputation n).graph.ins v => C n e (x e)),
          (g.prodCongr (Equiv.refl σ.Ext)) θ) ∈
          (σ.graphComputation n).dom v)
    -- 3. the maps on positional states are two-sided causal
    (h_causal : ∀ n, 0 < n → n ≤ σ.maxLength → ∀ e (h : Pos e),
      A02.BiCausal ((((pres e h n).symm.trans (C n e)).trans (pres e h n) :
        A01.FamilyState (Ep e h) n ≃ A01.FamilyState (Ep e h) n)))
    -- 4. when prefix consistency is required, they commute with the restrictions
    (h_prefix : needPrefix → ∀ e (h : Pos e),
      A02.PrefixCompatible σ.maxLength
        (fun n => ((pres e h n).symm.trans (C n e)).trans (pres e h n))) :
    ∀ n, 0 < n → n ≤ σ.maxLength →
      -- 1. all states that the computation reaches are transformed by the rule `x'_e = C_e x_e`
      ((∀ θ s, (σ.graphComputation n).IsRun θ s →
          (σ.graphComputation n).IsRun ((g.prodCongr (Equiv.refl σ.Ext)) θ) (fun e => C n e (s e))) ∧
        (∀ θ s', (σ.graphComputation n).IsRun ((g.prodCongr (Equiv.refl σ.Ext)) θ) s' →
          (σ.graphComputation n).IsRun θ (fun e => (C n e).symm (s' e))) ∧
        -- condition 5: on each input edge the computation with the parameters `g θ`
        -- receives `x'_e = C_e x_e`
        (∀ θ s s', (σ.graphComputation n).IsRun θ s →
          (σ.graphComputation n).IsRun ((g.prodCongr (Equiv.refl σ.Ext)) θ) s' →
          (∀ e ∈ (σ.graphComputation n).inputEdges, s' e = C n e (s e)) →
            s' = fun e => C n e (s e))) ∧
      -- 2. if the maps on the input and on the observed output boundaries are identities,
      -- the observation is preserved
      (∀ O : Set (σ.graph.Vertex ⊕ Unit),
        (∀ e ∈ (σ.graphComputation n).inputEdges ∪ O, C n e = Equiv.refl _) →
        ∀ θ x y, (σ.graphComputation n).Observes O ((g.prodCongr (Equiv.refl σ.Ext)) θ) x y ↔
          (σ.graphComputation n).Observes O θ x y) ∧
      -- 3. in general the observation is equivariant
      (∀ (O : Set (σ.graph.Vertex ⊕ Unit)) θ (x y : ∀ e, (σ.graphComputation n).space e),
        (σ.graphComputation n).Observes O ((g.prodCongr (Equiv.refl σ.Ext)) θ)
            (fun e => C n e (x e)) (fun e => C n e (y e)) ↔
          (σ.graphComputation n).Observes O θ x y) := by
  intro n hn hcap
  exact GraphComputation.compatible_states (K := σ.graphComputation n)
    (g.prodCongr (Equiv.refl σ.Ext)) (C n) (h_node n hn hcap) (h_dom n hn hcap)

/-- The state of the graph computation of a profile on the text `a`: the values of all vertices and the
text. -/
def ArchitectureProfile.runState (σ : ArchitectureProfile) {n : ℕ} (a : Fin n → σ.Token)
    (z : ↥σ.Theta × σ.Ext) : ∀ e, σ.edgeSpace n e
  | Sum.inl u => σ.value a (σ.paramPair z) u
  | Sum.inr _ => a

/-- Theorem 35, item 2, for the output of Definition 1. If a compatible action satisfies the conditions 1
and 2 of Theorem 35 at the length `n`, is the identity on the text and on the values of the vertices
that the output readout reads, and the readout itself gives the same result for the parameters
`g θ` and `θ`, then every admissible text stays admissible and the output `σ.output` is preserved. -/
theorem compatible_action_preserves_output (σ : ArchitectureProfile) (g : ↥σ.Theta ≃ ↥σ.Theta)
    {n : ℕ} (hn : 0 < n) (hcap : n ≤ σ.maxLength)
    (C : ∀ e, (σ.graphComputation n).space e ≃ (σ.graphComputation n).space e)
    (h_node : ∀ v (x : ∀ e : (σ.graphComputation n).graph.ins v, (σ.graphComputation n).space e)
      (θ : ↥σ.Theta × σ.Ext), (x, θ) ∈ (σ.graphComputation n).dom v →
        (σ.graphComputation n).op v (fun e : (σ.graphComputation n).graph.ins v => C e (x e))
            ((σ.graphComputation n).sel v ((g.prodCongr (Equiv.refl σ.Ext)) θ)) =
          fun e : (σ.graphComputation n).graph.outs v =>
            C e ((σ.graphComputation n).op v x ((σ.graphComputation n).sel v θ) e))
    (h_dom : ∀ v (x : ∀ e : (σ.graphComputation n).graph.ins v, (σ.graphComputation n).space e)
      (θ : ↥σ.Theta × σ.Ext), (x, θ) ∈ (σ.graphComputation n).dom v ↔
        ((fun e : (σ.graphComputation n).graph.ins v => C e (x e)),
          (g.prodCongr (Equiv.refl σ.Ext)) θ) ∈ (σ.graphComputation n).dom v)
    (h_in : C (Sum.inr ()) = Equiv.refl _) (h_out : ∀ u ∈ σ.readout, C (Sum.inl u) = Equiv.refl _)
    (h_read : ∀ (θ : ↥σ.Theta) (e : σ.Ext) (x : Fin n → (u : σ.readout) → σ.graph.OutSpace u.1),
      σ.readoutMap n x (fun k => (g θ).1 k.1) e = σ.readoutMap n x (fun k => θ.1 k.1) e)
    (θ : ↥σ.Theta) (e : σ.Ext) (a : Fin n → σ.Token)
    (ha : σ.Admissible a (σ.paramPair (θ, e))) :
    σ.Admissible a (σ.paramPair (g θ, e)) ∧
      σ.output a (σ.paramPair (g θ, e)) = σ.output a (σ.paramPair (θ, e)) := by
  have hrun := (σ.graphComputation_isRun_iff hn hcap (θ, e) a (σ.runState a (θ, e)) rfl).2
    ⟨ha, fun _ => rfl⟩
  have hrun' := (GraphComputation.compatible_states (K := σ.graphComputation n)
    (g.prodCongr (Equiv.refl σ.Ext)) C h_node h_dom).1.1 (θ, e) _ hrun
  have hinp : C (Sum.inr ()) (σ.runState a (θ, e) (Sum.inr ())) = a := by
    rw [h_in]
    rfl
  obtain ⟨hadm, hval⟩ := (σ.graphComputation_isRun_iff hn hcap (g θ, e) a _ hinp).1 hrun'
  refine ⟨hadm, ?_⟩
  have hu : ∀ u ∈ σ.readout,
      σ.value a (σ.paramPair (g θ, e)) u = σ.value a (σ.paramPair (θ, e)) u := by
    intro u hu
    refine (hval u).symm.trans ?_
    show C (Sum.inl u) (σ.runState a (θ, e) (Sum.inl u)) = _
    rw [h_out u hu]
    rfl
  have hx : (fun i (u : σ.readout) => σ.value a (σ.paramPair (g θ, e)) u.1 i) =
      fun i (u : σ.readout) => σ.value a (σ.paramPair (θ, e)) u.1 i := by
    funext i u
    rw [hu u.1 u.2]
  show σ.readoutMap n (fun i (u : σ.readout) => σ.value a (σ.paramPair (g θ, e)) u.1 i)
      (fun k => (g θ).1 k.1) e =
    σ.readoutMap n (fun i (u : σ.readout) => σ.value a (σ.paramPair (θ, e)) u.1 i)
      (fun k => θ.1 k.1) e
  rw [h_read, hx]

end
end LTIntRelease.LTInt.Ch1
