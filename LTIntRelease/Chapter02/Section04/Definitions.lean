/- Definitions of Section 2.4 of the paper: "Recursive Formation of Patterns and the Term Graph".
Definitions 120, 123 and 126. The numbered results are in `Section04.lean`.

The generated hierarchy of Definition 120 is the existing `P01.Level` and `P01.Generated` of
`Chapter02/Core/Patterns.lean`. A term graph is a finite acyclic graph of occurrences, each of
which is elementary or is formed by a constructor from a tuple of occurrences with labeled roles. -/
import LTIntRelease.Chapter02.Section02.Definitions
import LTIntRelease.Chapter02.Core.Hierarchy

namespace LTIntRelease.LTInt.Ch2
universe u v w z

/-! ### Definition 123. Term graph -/

section TermGraph
variable {Q : Type u} {C : Q → Type v}

/-- Definition 123. The edge `u → v` of a term graph: the value `u` is used as an immediate
constituent of `v`, that is, `u` is one of the predecessors in the tuple by which `v` is formed.
Occurrences are pairs of a type and a node of this type. -/
def formationEdge (S : P01.Signature.{u, v, w} Q C) (V : Q → Type)
    (formation : ∀ {q : Q}, V q → Option (Σ f : S.Op q, ∀ i, V (S.arg f i))) :
    (Σ q, V q) → (Σ q, V q) → Prop :=
  fun u v => ∃ (f : S.Op v.1) (p : ∀ i, V (S.arg f i)), formation v.2 = some ⟨f, p⟩ ∧
    ∃ i, (⟨S.arg f i, p i⟩ : Σ q, V q) = u

/-- Definition 123. A finite term graph over the signature `S` and the initial family `A0`: a
finite directed acyclic graph of occurrences `V`. A nonelementary node has a tuple of
predecessors with roles `i`, a constructor `f` of the required type and its defined result; the
nodes without predecessors are elementary and have values from `A0`. -/
structure TermGraph (S : P01.Signature.{u, v, w} Q C) (A0 : ∀ q, Set (C q)) where
  /-- the occurrences of type `q`. -/
  V : Q → Type
  /-- the graph is finite. -/
  finite : Finite (Σ q, V q)
  /-- how a node is formed: by a constructor `f` from the tuple `p` of predecessors, or not. -/
  formation : ∀ {q : Q}, V q → Option (Σ f : S.Op q, ∀ i, V (S.arg f i))
  /-- the value of a node. -/
  value : ∀ {q : Q}, V q → C q
  /-- the value of a formed node is the defined result of the constructor on the values of the
  predecessors. -/
  formed_value : ∀ {q : Q} (v : V q) (f : S.Op q) (p : ∀ i, V (S.arg f i)),
    formation v = some ⟨f, p⟩ → S.run f (fun i => value (p i)) = some (value v)
  /-- the nodes without predecessors have values from `A0`. -/
  elementary_value : ∀ {q : Q} (v : V q),
    (∀ u, ¬ formationEdge S V formation u ⟨q, v⟩) → value v ∈ A0 q
  /-- the graph is acyclic. -/
  acyclic : P01.Acyclic (formationEdge S V formation)

/-- Definition 123. The edge relation of a term graph. -/
def TermGraph.edge {S : P01.Signature.{u, v, w} Q C} {A0 : ∀ q, Set (C q)}
    (T : TermGraph S A0) : (Σ q, T.V q) → (Σ q, T.V q) → Prop :=
  formationEdge S T.V T.formation

/-- Definition 123. A root: a node whose value is not used as a constituent of another node. -/
def TermGraph.IsRoot {S : P01.Signature.{u, v, w} Q C} {A0 : ∀ q, Set (C q)}
    (T : TermGraph S A0) (r : Σ q, T.V q) : Prop :=
  ∀ v, ¬ T.edge r v

/-- Definition 123. A term graph with a distinguished root is the history of formation of the
value of this root. -/
structure History (S : P01.Signature.{u, v, w} Q C) (A0 : ∀ q, Set (C q)) extends
    TermGraph S A0 where
  /-- the type of the root. -/
  rootTy : Q
  /-- the root. -/
  root : V rootTy
  /-- the root is not used as a constituent of another node. -/
  is_root : toTermGraph.IsRoot ⟨rootTy, root⟩

/-- Definition 123. The value of the root of a history. -/
def History.rootValue {S : P01.Signature.{u, v, w} Q C} {A0 : ∀ q, Set (C q)}
    (H : History S A0) : C H.rootTy :=
  H.value H.root

end TermGraph

/-! ### Definition 126. Order of an occurrence and superimposed family of occurrences -/

/-- Lemma 125 and Definition 126. The function `d` is the rank of the graph `edge`: `d(v) = 0` if
`v` has no predecessors, and otherwise `d(v) = 1 + max_{u → v} d(u)`. -/
def IsRank {V : Type z} (edge : V → V → Prop) (d : V → ℕ) : Prop :=
  ∀ v, ((∀ u, ¬ edge u v) → d v = 0) ∧
    ((∃ u, edge u v) → ∃ u, edge u v ∧ d v = d u + 1 ∧ ∀ w, edge w v → d w ≤ d u)

section Order
variable {Q : Type u} {C : Q → Type v}

/-- Definition 126. The order of an occurrence `v` in a term graph: the number `d(v)`, where `d`
is the rank of the graph (Lemma 125 shows that it exists and is unique for a term graph). -/
noncomputable def TermGraph.order {S : P01.Signature.{u, v, w} Q C} {A0 : ∀ q, Set (C q)}
    (T : TermGraph S A0) (v : Σ q, T.V q) : ℕ := by
  classical
  exact if h : ∃ d, IsRank T.edge d then Classical.choose h v else 0

end Order

/-- Definition 126. A superimposed family of pattern occurrences in the string `x` of length `n`
over the alphabet `Alph`: a finite family indexed by `ι` of triples `(p_i, J_i, V_i)`, where `p_i`
is a pattern of which the occurrence `i` is an instance, `J_i ⊆ [n]` is the carrier of the
occurrence, not necessarily contiguous, and `V_i` is the term graph of the occurrence, whose root
gives its instance. The carriers of different occurrences are subsets of the same `Fin n`, so they
may intersect and coincide. The history nodes of different occurrences may coincide too: all nodes
of the histories are mapped injectively into a common set `Node` of nodes (by type), and nodes with
the same image denote shared constituents. Whether the identification of the nodes is consistent is
the separate condition `SuperimposedFamily.ConsistentIdentification`. -/
structure SuperimposedFamily {Q : Type u} (S : LangSignature.{u, v, w} Q)
    (A0 : ∀ q, Set (S.C q)) {Alph : Type z} {n : ℕ} (x : Fin n → Alph) (ι : Type) where
  /-- the family is finite. -/
  finite : Finite ι
  /-- the term graph `V_i` of the occurrence `i`, with the root. -/
  graph : ι → History S.ctor A0
  /-- the pattern `p_i`. -/
  pattern : ∀ i, Pattern S (graph i).rootTy
  /-- the carrier `J_i` of the occurrence. -/
  carrier : ι → Set (Fin n)
  /-- the occurrence is an instance of the pattern. -/
  instance_mem : ∀ i, (graph i).rootValue ∈ (pattern i).inst
  /-- the common set of nodes of the histories, by type. -/
  Node : Q → Type
  /-- the node of the history `i` as a common node; nodes of different histories with the same
  image coincide and denote a shared constituent. -/
  node : ∀ i {q : Q}, (graph i).V q → Node q
  /-- the nodes of one history are distinct common nodes. -/
  node_injective : ∀ i (q : Q) (v w : (graph i).V q), node i v = node i w → v = w

/-- Definition 126. The identification of the nodes of the histories of a superimposed family is
consistent if coinciding nodes have equal values and corresponding formation: if a node `v` of the
history `i` is formed by a constructor `f` from the tuple `p` of predecessors, then every node `w`
of a history `j` that coincides with `v` is formed by the same constructor `f` from a tuple `p'` of
predecessors that coincide with those of `p`, role by role. The condition is required for every
ordered pair of histories, so the coinciding nodes are either both elementary or both formed. -/
def SuperimposedFamily.ConsistentIdentification {Q : Type u} {S : LangSignature.{u, v, w} Q}
    {A0 : ∀ q, Set (S.C q)} {Alph : Type z} {n : ℕ} {x : Fin n → Alph} {ι : Type}
    (F : SuperimposedFamily S A0 x ι) : Prop :=
  ∀ (i j : ι) {q : Q} (v : (F.graph i).V q) (w : (F.graph j).V q), F.node i v = F.node j w →
    (F.graph i).value v = (F.graph j).value w ∧
      ∀ (f : S.ctor.Op q) (p : ∀ k, (F.graph i).V (S.ctor.arg f k)),
        (F.graph i).formation v = some ⟨f, p⟩ →
          ∃ p' : ∀ k, (F.graph j).V (S.ctor.arg f k),
            (F.graph j).formation w = some ⟨f, p'⟩ ∧ ∀ k, F.node i (p k) = F.node j (p' k)

end LTIntRelease.LTInt.Ch2
