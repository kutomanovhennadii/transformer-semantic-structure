/- Helper lemmas of Section 2.4 of the paper. The numbered results are in `Section04.lean`. -/
import LTIntRelease.Chapter02.Section04.Definitions

namespace LTIntRelease.LTInt.Ch2
universe u v w z

variable {V : Type z}

/-- On a finite acyclic graph the relation `edge` is well founded. -/
theorem acyclic_wf [Finite V] {edge : V → V → Prop} (h : P01.Acyclic edge) :
    WellFounded edge := by
  haveI : IsTrans V (Relation.TransGen edge) := ⟨fun _ _ _ => Relation.TransGen.trans⟩
  haveI : IsIrrefl V (Relation.TransGen edge) := ⟨h⟩
  exact Subrelation.wf (fun {_ _} e => Relation.TransGen.single e)
    (Finite.wellFounded_of_trans_of_irrefl (Relation.TransGen edge))

/-- The rank of a finite acyclic graph exists. -/
theorem exists_isRank [Finite V] {edge : V → V → Prop} (h : P01.Acyclic edge) :
    ∃ d, IsRank edge d := by
  classical
  haveI : Fintype V := Fintype.ofFinite V
  have hwf := acyclic_wf h
  let F : ∀ v : V, (∀ u, edge u v → ℕ) → ℕ := fun v ih =>
    if ∃ u, edge u v then
      1 + (Finset.univ.filter (fun u => edge u v)).sup (fun u => if hu : edge u v then ih u hu else 0)
    else 0
  let d : V → ℕ := hwf.fix F
  have hd : ∀ v, d v = if ∃ u, edge u v then
      1 + (Finset.univ.filter (fun u => edge u v)).sup
        (fun u => if _ : edge u v then d u else 0)
    else 0 := fun v => hwf.fix_eq F v
  refine ⟨d, fun v => ⟨fun hno => ?_, fun hex => ?_⟩⟩
  · have hne : ¬ ∃ u, edge u v := fun ⟨u, hu⟩ => hno u hu
    rw [hd v, if_neg hne]
  · rw [hd v, if_pos hex]
    set s := Finset.univ.filter (fun u => edge u v) with hs
    have hsne : s.Nonempty := by
      obtain ⟨u, hu⟩ := hex
      exact ⟨u, by simp [hs, hu]⟩
    obtain ⟨u, hu, hsup⟩ := Finset.exists_mem_eq_sup s hsne
      (fun u => if _ : edge u v then d u else 0)
    have heu : edge u v := by simpa [hs] using hu
    refine ⟨u, heu, ?_, ?_⟩
    · rw [hsup]
      simp only [heu, dif_pos]
      omega
    · intro w hw
      have hle := Finset.le_sup (f := fun u => if _ : edge u v then d u else 0)
        (show w ∈ s by simp [hs, hw])
      rw [hsup] at hle
      simpa [hw, heu] using hle

/-- The rank of a finite acyclic graph is unique. -/
theorem isRank_unique [Finite V] {edge : V → V → Prop} (h : P01.Acyclic edge)
    {d e : V → ℕ} (hd : IsRank edge d) (he : IsRank edge e) : d = e := by
  have hwf := acyclic_wf h
  funext v
  induction v using hwf.induction with
  | _ v ih =>
    by_cases hex : ∃ u, edge u v
    · obtain ⟨u, hu, hdv, hdm⟩ := (hd v).2 hex
      obtain ⟨u', hu', hev, hem⟩ := (he v).2 hex
      have h1 := ih u' hu'
      have h2 := ih u hu
      have h3 := hdm u' hu'
      have h4 := hem u hu
      omega
    · have hno : ∀ u, ¬ edge u v := fun u hu => hex ⟨u, hu⟩
      rw [(hd v).1 hno, (he v).1 hno]

/-- A rank gives the specification of `P01.RankSpec`. -/
theorem IsRank.rankSpec {edge : V → V → Prop} {d : V → ℕ} (h : IsRank edge d) :
    P01.RankSpec edge d := by
  refine ⟨fun a b hab => ?_, fun b => ?_⟩
  · obtain ⟨u, -, hdb, hmax⟩ := (h b).2 ⟨a, hab⟩
    have := hmax a hab
    omega
  · by_cases hex : ∃ u, edge u b
    · obtain ⟨u, hu, hdb, -⟩ := (h b).2 hex
      exact Or.inr ⟨u, hu, hdb⟩
    · exact Or.inl ((h b).1 (fun u hu => hex ⟨u, hu⟩))

/-- A term graph has a rank, and its order is the rank. -/
theorem TermGraph.order_isRank {Q : Type u} {C : Q → Type v}
    {S : P01.Signature.{u, v, w} Q C} {A0 : ∀ q, Set (C q)} (T : TermGraph S A0) :
    IsRank T.edge T.order := by
  haveI : Finite (Σ q, T.V q) := T.finite
  have hex : ∃ d, IsRank T.edge d := exists_isRank T.acyclic
  have : T.order = Classical.choose hex := by
    funext v
    simp only [TermGraph.order, dif_pos hex]
  rw [this]
  exact Classical.choose_spec hex

/-! ### The union of the histories of a superimposed family

The sentence after Definition 126: the union of the histories of a superimposed family with the
shared nodes identified is a finite directed graph; if the identification is consistent, the
graph is acyclic (it is not taken as a hypothesis, because it follows), Lemma 125 applies to it,
and the rank of a shared node does not depend on the history in which it is considered. -/

section Union
variable {Q : Type u} {S : LangSignature.{u, v, w} Q} {A0 : ∀ q, Set (S.C q)} {Alph : Type z}
  {n : ℕ} {x : Fin n → Alph} {ι : Type} (F : SuperimposedFamily S A0 x ι)

/-- The map of the nodes of all histories of the family to the common set of nodes. -/
def SuperimposedFamily.unionMap : (Σ i : ι, Σ q, (F.graph i).V q) → Σ q, F.Node q :=
  fun p => ⟨p.2.1, F.node p.1 p.2.2⟩

/-- The nodes of the union of the histories with the shared nodes identified: the common nodes
that are images of nodes of some history. -/
abbrev SuperimposedFamily.UnionNode : Type u := ↥(Set.range F.unionMap)

/-- The node of the union that is the image of the node `v` of the history `i`. -/
def SuperimposedFamily.toUnion (i : ι) (v : Σ q, (F.graph i).V q) : F.UnionNode :=
  ⟨F.unionMap ⟨i, v⟩, ⟨i, v⟩, rfl⟩

/-- The edges of the union of the histories: `a → b` if it is the image of an edge `u → v` of some
history. -/
def SuperimposedFamily.unionEdge (a b : F.UnionNode) : Prop :=
  ∃ (i : ι) (u v : Σ q, (F.graph i).V q),
    F.toUnion i u = a ∧ F.toUnion i v = b ∧ (F.graph i).toTermGraph.edge u v

/-- The union of the histories of a superimposed family is a finite graph. -/
theorem SuperimposedFamily.finite_union : Finite F.UnionNode := by
  haveI := F.finite
  haveI : ∀ i, Finite (Σ q, (F.graph i).V q) := fun i => (F.graph i).finite
  exact (Set.finite_range F.unionMap).to_subtype

/-- Coinciding nodes of two histories have equal common nodes. -/
theorem SuperimposedFamily.node_eq_of_unionMap_eq {i j : ι} {q : Q} (v : (F.graph i).V q)
    (w : (F.graph j).V q) (h : F.unionMap ⟨i, ⟨q, v⟩⟩ = F.unionMap ⟨j, ⟨q, w⟩⟩) :
    F.node i v = F.node j w :=
  eq_of_heq (Sigma.mk.inj_iff.mp h).2

/-- The map of the nodes of one history to the union is injective. -/
theorem SuperimposedFamily.toUnion_injective (i : ι) : Function.Injective (F.toUnion i) := by
  intro u v h
  obtain ⟨q, u⟩ := u
  obtain ⟨q', v⟩ := v
  have h' : (⟨q, F.node i u⟩ : Σ q, F.Node q) = ⟨q', F.node i v⟩ := congrArg Subtype.val h
  obtain ⟨hq, hn⟩ := Sigma.mk.inj_iff.mp h'
  cases hq
  exact congrArg (Sigma.mk q) (F.node_injective i q u v (eq_of_heq hn))

/-- For a consistent identification, an edge of a history `i` whose end coincides with a node `w`
of a history `j` is matched by an edge of the history `j` into `w` from a node that coincides with
its beginning. -/
theorem SuperimposedFamily.edge_transfer (hF : F.ConsistentIdentification) {i j : ι}
    (u v : Σ q, (F.graph i).V q) (w : Σ q, (F.graph j).V q)
    (huv : (F.graph i).toTermGraph.edge u v) (hvw : F.unionMap ⟨i, v⟩ = F.unionMap ⟨j, w⟩) :
    ∃ u' : Σ q, (F.graph j).V q, F.unionMap ⟨j, u'⟩ = F.unionMap ⟨i, u⟩ ∧
      (F.graph j).toTermGraph.edge u' w := by
  obtain ⟨q, v⟩ := v
  obtain ⟨q', w⟩ := w
  have hq : q = q' := congrArg Sigma.fst hvw
  cases hq
  have hnode : F.node i v = F.node j w := F.node_eq_of_unionMap_eq v w hvw
  obtain ⟨f, p, hfv, k, rfl⟩ := huv
  obtain ⟨p', hfw, hk⟩ := (hF i j v w hnode).2 f p hfv
  refine ⟨⟨S.ctor.arg f k, p' k⟩, ?_, ?_⟩
  · show (⟨S.ctor.arg f k, F.node j (p' k)⟩ : Σ q, F.Node q) = ⟨S.ctor.arg f k, F.node i (p k)⟩
    rw [hk k]
  · exact ⟨f, p', hfw, k, rfl⟩

/-- For a consistent identification, an edge of the union into the image of a node `v` of a
history `i` is the image of an edge of the history `i` into `v`. -/
theorem SuperimposedFamily.edge_into (hF : F.ConsistentIdentification) {i : ι} (a : F.UnionNode)
    (v : Σ q, (F.graph i).V q) (h : F.unionEdge a (F.toUnion i v)) :
    ∃ u, F.toUnion i u = a ∧ (F.graph i).toTermGraph.edge u v := by
  obtain ⟨j, u0, v0, hu0, hv0, he⟩ := h
  have hvw : F.unionMap ⟨j, v0⟩ = F.unionMap ⟨i, v⟩ := congrArg Subtype.val hv0
  obtain ⟨u', hu', he'⟩ := F.edge_transfer hF u0 v0 v he hvw
  refine ⟨u', Subtype.ext ?_, he'⟩
  exact hu'.trans (congrArg Subtype.val hu0)

/-- For a consistent identification, a path of the union that ends in the image of a node `v` of a
history `i` is the image of a path of the history `i` that ends in `v`. -/
theorem SuperimposedFamily.path_into (hF : F.ConsistentIdentification) {i : ι} (a : F.UnionNode) :
    ∀ c : F.UnionNode, Relation.TransGen F.unionEdge a c → ∀ v : Σ q, (F.graph i).V q,
      c = F.toUnion i v →
        ∃ u, F.toUnion i u = a ∧ Relation.TransGen (F.graph i).toTermGraph.edge u v := by
  intro c hac
  induction hac with
  | single h =>
    intro v hv
    subst hv
    obtain ⟨u, hu, he⟩ := F.edge_into hF _ v h
    exact ⟨u, hu, Relation.TransGen.single he⟩
  | tail hab hbc ih =>
    intro v hv
    subst hv
    obtain ⟨m, hm, he⟩ := F.edge_into hF _ v hbc
    obtain ⟨u, hu, hp⟩ := ih m hm.symm
    exact ⟨u, hu, hp.tail he⟩

/-- For a consistent identification, the union of the histories is acyclic. -/
theorem SuperimposedFamily.union_acyclic (hF : F.ConsistentIdentification) :
    P01.Acyclic F.unionEdge := by
  intro a ha
  obtain ⟨⟨i, v⟩, hv⟩ := a.2
  have hav : a = F.toUnion i v := Subtype.ext hv.symm
  subst hav
  obtain ⟨u, hu, hp⟩ := F.path_into hF (F.toUnion i v) _ ha v rfl
  have huv : u = v := F.toUnion_injective i hu
  subst huv
  exact (F.graph i).acyclic u hp

/-- For a consistent identification, a rank of the union of the histories restricts to a rank of
every history. -/
theorem SuperimposedFamily.rank_restrict (hF : F.ConsistentIdentification)
    (d : F.UnionNode → ℕ) (hd : IsRank F.unionEdge d) (i : ι) :
    IsRank (F.graph i).toTermGraph.edge (fun v => d (F.toUnion i v)) := by
  intro v
  refine ⟨fun hno => ?_, fun hex => ?_⟩
  · refine (hd (F.toUnion i v)).1 (fun a ha => ?_)
    obtain ⟨u, -, he⟩ := F.edge_into hF a v ha
    exact hno u he
  · obtain ⟨u0, hu0⟩ := hex
    have hue : F.unionEdge (F.toUnion i u0) (F.toUnion i v) := ⟨i, u0, v, rfl, rfl, hu0⟩
    obtain ⟨a, ha, hdv, hmax⟩ := (hd (F.toUnion i v)).2 ⟨_, hue⟩
    obtain ⟨u, hua, he⟩ := F.edge_into hF a v ha
    subst hua
    refine ⟨u, he, hdv, fun w hw => ?_⟩
    exact hmax _ ⟨i, w, v, rfl, rfl, hw⟩

/-- The sentence after Definition 126. The union of the histories of a superimposed family, with
the shared nodes identified, is a finite directed graph. If the identification is consistent, the
graph is acyclic (this is not a hypothesis: it follows from the consistency), so Lemma 125 applies
to it: its rank exists and is unique; the rank of the image of a node in the union equals the order
of the node in its history, so the rank of a shared node does not depend on the history in which it
is considered. -/
theorem SuperimposedFamily.union_rank (hF : F.ConsistentIdentification) :
    -- the union of the histories is a finite directed graph
    Finite F.UnionNode ∧
    -- the graph is acyclic and its rank (Lemma 125) exists and is unique
    P01.Acyclic F.unionEdge ∧ (∃! d : F.UnionNode → ℕ, IsRank F.unionEdge d) ∧
    -- the rank of a node in the union is its order in every history that contains it
    (∀ d : F.UnionNode → ℕ, IsRank F.unionEdge d → ∀ (i : ι) (v : Σ q, (F.graph i).V q),
      d (F.toUnion i v) = (F.graph i).toTermGraph.order v) ∧
    -- the order of a shared node does not depend on the history
    (∀ (i j : ι) (v : Σ q, (F.graph i).V q) (w : Σ q, (F.graph j).V q),
      F.toUnion i v = F.toUnion j w →
        (F.graph i).toTermGraph.order v = (F.graph j).toTermGraph.order w) := by
  have hfin := F.finite_union
  have hac := F.union_acyclic hF
  have hrank : ∀ d : F.UnionNode → ℕ, IsRank F.unionEdge d → ∀ (i : ι) (v : Σ q, (F.graph i).V q),
      d (F.toUnion i v) = (F.graph i).toTermGraph.order v := by
    intro d hd i v
    haveI : Finite (Σ q, (F.graph i).V q) := (F.graph i).finite
    have h := isRank_unique (edge := (F.graph i).toTermGraph.edge) (F.graph i).acyclic
      (F.rank_restrict hF d hd i) (F.graph i).toTermGraph.order_isRank
    exact congrFun h v
  refine ⟨hfin, hac, ?_, hrank, ?_⟩
  · obtain ⟨d, hd⟩ := exists_isRank hac
    exact ⟨d, hd, fun e he => isRank_unique hac he hd⟩
  · intro i j v w h
    obtain ⟨d, hd⟩ := exists_isRank hac
    rw [← hrank d hd i v, ← hrank d hd j w, h]

end Union

end LTIntRelease.LTInt.Ch2
