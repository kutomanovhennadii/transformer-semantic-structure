/- Definitions of Section 1.1 of the paper, "The Abstract Causal Evaluator" (Chapter 1).
Numbered definitions: 1, 3, 6, 8, 9. The statements are in `Section01.lean`. -/
import LTIntRelease.Support.LTabs.A01.Algebra

namespace LTIntRelease.LTInt.Ch1
open LTIntRelease.LTabs.A01
noncomputable section

/-! ### Definition 1. Architecture profile and instance -/

/-- Definition 1. A computation graph: a finite directed acyclic graph whose vertices are operators
and whose edges are the values passed between them, with the dimensions of the interfaces. The input
vertices are the operators that read the text (for example the token embedding); they receive no
values from other vertices. -/
structure ComputationGraph where
  /-- the vertices, that is, the operators. -/
  Vertex : Type
  [vertexFintype : Fintype Vertex]
  /-- the edges: `edge u v` means that the value computed at `u` is passed to `v`. -/
  edge : Vertex → Vertex → Prop
  /-- the graph is acyclic. -/
  acyclic : ∀ v, ¬ Relation.TransGen edge v v
  /-- the dimension of the output space of a vertex (at one position). -/
  outDim : Vertex → ℕ
  /-- the vertices that read the text. -/
  IsInput : Vertex → Prop
  input_source : ∀ u v, edge u v → ¬ IsInput v

attribute [instance] ComputationGraph.vertexFintype

/-- Definition 1. The output space of a vertex at one position. -/
abbrev ComputationGraph.OutSpace (G : ComputationGraph) (v : G.Vertex) : Type :=
  Fin (G.outDim v) → ℝ

/-- Definition 1. The input space of a vertex at one position: the product of the output spaces of the
vertices from which it receives values. -/
abbrev ComputationGraph.InSpace (G : ComputationGraph) (v : G.Vertex) : Type :=
  (u : {u : G.Vertex // G.edge u v}) → G.OutSpace u.1

open scoped Classical in
/-- Definition 1. The dimension of the input space of a vertex. -/
def ComputationGraph.inDim (G : ComputationGraph) (v : G.Vertex) : ℕ :=
  ∑ u : {u : G.Vertex // G.edge u v}, G.outDim u.1

/-- The edges of the graph form a well-founded relation, so the values of the vertices can be computed
one after another. -/
theorem ComputationGraph.wf (G : ComputationGraph) : WellFounded G.edge := by
  haveI : IsTrans G.Vertex (Relation.TransGen G.edge) :=
    ⟨fun _ _ _ h h' => Relation.TransGen.trans h h'⟩
  haveI : IsIrrefl G.Vertex (Relation.TransGen G.edge) := ⟨G.acyclic⟩
  exact Subrelation.wf (fun h => Relation.TransGen.single h)
    (Finite.wellFounded_of_trans_of_irrefl (Relation.TransGen G.edge))

/-- Definition 1. An operator type: the formula by which a vertex computes its output at one position,
with its domain. The arguments are the own argument of the position, the arguments of the positions
that the mask permits to read, the parameters used by the vertex, and the external data (if they are
used). Each argument comes together with its positional datum. The arguments read under the mask form
a multiset, so the number of a position enters the computation only through the positional data. The
operator is given on its domain only: outside the domain the formula has the conventional value `0`, so
two operators that agree on their common domain are equal. -/
structure OperatorType (In Pos Par Ext Out : Type) [Zero Out] where
  /-- the formula of the operator. -/
  map : In × Pos → Multiset (In × Pos) → Par → Ext → Out
  /-- the domain of the operator. -/
  dom : Set ((In × Pos) × Multiset (In × Pos) × Par × Ext)
  /-- outside the domain the formula has the conventional value `0`. -/
  map_undefined : ∀ x s p e, (x, s, p, e) ∉ dom → map x s p e = 0

/-- Definition 1. An architecture profile `σ`: a finite token alphabet, a maximal context length, a
computation graph with the dimensions of the interfaces and with an operator type at each vertex,
masks, positional rules, a scheme of parameter storage and sharing with the set `Θ_σ ⊆ ℝ^{P_σ}` of
admissible parameters, and the output readout. -/
structure ArchitectureProfile where
  /-- the finite token alphabet `𝒜`. -/
  Token : Type
  [tokenFintype : Fintype Token]
  /-- the maximal context length `C_σ`. -/
  maxLength : ℕ
  /-- the computation graph with the dimensions of the interfaces. -/
  graph : ComputationGraph
  /-- the mask of a vertex at length `n`: `mask v n i j` says that position `i` may read the
  argument of position `j`. -/
  mask : graph.Vertex → (n : ℕ) → Fin n → Fin n → Prop
  /-- the type of the positional data of a vertex: numbers, vectors, matrices of rotations. -/
  Pos : graph.Vertex → Type
  /-- the positional rule of a vertex: the datum with which the pair of positions `(i, j)` enters the
  computation at length `n` (a rule of absolute type depends on one of the two positions). -/
  posRule : (v : graph.Vertex) → (n : ℕ) → Fin n → Fin n → Pos v
  /-- the number `P_σ` of independent real parameters. -/
  paramCount : ℕ
  /-- the scheme of parameter storage and sharing: the coordinates of the parameter vector that a
  vertex uses. Each parameter is stored once; two vertices share the parameters that both use. -/
  paramUse : graph.Vertex → Set (Fin paramCount)
  /-- the set `Θ_σ ⊆ ℝ^{P_σ}` of admissible parameters. -/
  Theta : Set (Fin paramCount → ℝ)
  /-- the external data, as a separately declared argument; `Unit` if there are none. -/
  Ext : Type
  /-- the operator type of a vertex that reads the text. -/
  inputType : (v : graph.Vertex) → graph.IsInput v →
    OperatorType Token (Pos v) (paramUse v → ℝ) Ext (graph.OutSpace v)
  /-- the operator type of a vertex that receives values from other vertices. -/
  opType : (v : graph.Vertex) → ¬ graph.IsInput v →
    OperatorType (graph.InSpace v) (Pos v) (paramUse v → ℝ) Ext (graph.OutSpace v)
  /-- the vertices whose values the output readout reads. -/
  readout : Set graph.Vertex
  /-- the space of outputs at length `n`. -/
  Output : ℕ → Type
  /-- the scheme of parameter storage and sharing for the output readout: the coordinates of the
  parameter vector that it uses (for example the embedding matrix that is common to the input and the
  output). -/
  readoutUse : Set (Fin paramCount)
  /-- the output readout. An operation with a restricted domain is written as a vertex of the graph. -/
  readoutMap : (n : ℕ) → (Fin n → (u : readout) → graph.OutSpace u.1) → (readoutUse → ℝ) →
    Ext → Output n

attribute [instance] ArchitectureProfile.tokenFintype

/-- Definition 1. The space `ℝ^{P_σ}` of the parameters. -/
abbrev ArchitectureProfile.ParamSpace (σ : ArchitectureProfile) : Type :=
  Fin σ.paramCount → ℝ

section Values
variable (σ : ArchitectureProfile) {n : ℕ}

open scoped Classical in
/-- What position `i` reads at the vertex `v` when the arguments of the positions are `y`: its own
argument and the arguments of the positions permitted by the mask, with their positional data. -/
def ArchitectureProfile.reads (v : σ.graph.Vertex) {In : Type} (y : Fin n → In) (i : Fin n) :
    (In × σ.Pos v) × Multiset (In × σ.Pos v) :=
  ((y i, σ.posRule v n i i),
    (Finset.univ.filter (σ.mask v n i)).val.map fun j => (y j, σ.posRule v n i j))

/-- The parameters that the vertex `v` uses, out of the shared parameter vector `θ`. -/
def ArchitectureProfile.vertexParams (v : σ.graph.Vertex) (θ : σ.ParamSpace) : σ.paramUse v → ℝ :=
  fun k => θ k.1

/-- The values of an input vertex at all positions of the text `a`. -/
def ArchitectureProfile.embed (v : σ.graph.Vertex) (h : σ.graph.IsInput v) (a : Fin n → σ.Token)
    (z : σ.ParamSpace × σ.Ext) : Fin n → σ.graph.OutSpace v :=
  fun i => (σ.inputType v h).map (σ.reads v a i).1 (σ.reads v a i).2 (σ.vertexParams v z.1) z.2

/-- The values at all positions of a vertex that receives the arguments `y` from other vertices. -/
def ArchitectureProfile.operate (v : σ.graph.Vertex) (h : ¬ σ.graph.IsInput v)
    (y : Fin n → σ.graph.InSpace v) (z : σ.ParamSpace × σ.Ext) : Fin n → σ.graph.OutSpace v :=
  fun i => (σ.opType v h).map (σ.reads v y i).1 (σ.reads v y i).2 (σ.vertexParams v z.1) z.2

/-- The arguments of an input vertex are in the domain of its operator at all positions. -/
def ArchitectureProfile.EmbedDefined (v : σ.graph.Vertex) (h : σ.graph.IsInput v)
    (a : Fin n → σ.Token) (z : σ.ParamSpace × σ.Ext) : Prop :=
  ∀ i, ((σ.reads v a i).1, (σ.reads v a i).2, (σ.vertexParams v z.1), z.2) ∈ (σ.inputType v h).dom

/-- The arguments `y` of a vertex are in the domain of its operator at all positions. -/
def ArchitectureProfile.OperateDefined (v : σ.graph.Vertex) (h : ¬ σ.graph.IsInput v)
    (y : Fin n → σ.graph.InSpace v) (z : σ.ParamSpace × σ.Ext) : Prop :=
  ∀ i, ((σ.reads v y i).1, (σ.reads v y i).2, (σ.vertexParams v z.1), z.2) ∈ (σ.opType v h).dom

open scoped Classical in
/-- Definition 1. The value of the vertex `v` at all positions of the text `a`, for the parameters and
the external data `z = (θ, e)`: the graph is computed vertex by vertex. -/
def ArchitectureProfile.value (a : Fin n → σ.Token) (z : σ.ParamSpace × σ.Ext) :
    (v : σ.graph.Vertex) → Fin n → σ.graph.OutSpace v :=
  σ.graph.wf.fix fun v prev =>
    if h : σ.graph.IsInput v then σ.embed v h a z
    else σ.operate v h (fun j u => prev u.1 u.2 j) z

/-- Definition 1. The text `a` of length `n` is admissible for `z = (θ, e)`: `1 ≤ n ≤ C_σ`, `θ ∈ Θ_σ`,
and at every vertex the arguments are in the domain of the operator. -/
def ArchitectureProfile.Admissible (a : Fin n → σ.Token) (z : σ.ParamSpace × σ.Ext) : Prop :=
  1 ≤ n ∧ n ≤ σ.maxLength ∧ z.1 ∈ σ.Theta ∧
    (∀ v (h : σ.graph.IsInput v), σ.EmbedDefined v h a z) ∧
    ∀ v (h : ¬ σ.graph.IsInput v), σ.OperateDefined v h (fun j u => σ.value a z u.1 j) z

/-- Definition 1. The output of the computation: the readout of the values of the graph. -/
def ArchitectureProfile.output (a : Fin n → σ.Token) (z : σ.ParamSpace × σ.Ext) : σ.Output n :=
  σ.readoutMap n (fun i u => σ.value a z u.1 i) (fun k => z.1 k.1) z.2

end Values

/-- Definition 1. An instance of the abstract transformer: a profile `σ` and one set of parameters
`θ ∈ Θ_σ`, common to all input lengths `n ≤ C_σ`. The profile and `θ` determine the values of all
vertices and the output; with a division of the graph into steps they determine the input map, the
steps and the readout (Definition 3: `Division.inputState`, `Division.step`, `Division.readoutOf`). -/
structure ArchitectureInstance (σ : ArchitectureProfile) where
  /-- the set of parameters `θ ∈ Θ_σ`, the same at all steps and lengths. -/
  theta : σ.ParamSpace
  theta_mem : theta ∈ σ.Theta

/-! ### Definition 3. Computation steps and the complete live boundary -/

/-- Definition 3, the division of the computation into `L` successive steps; it is a matter of choice.
The vertices are assigned to the stages `0, …, L`: the vertices of stage `0` are computed by the
input map, the vertices of stage `ℓ + 1` are computed during step `ℓ`, for `ℓ = 0, …, L - 1`. A value
is never passed to an earlier stage, so the vertices can be ordered as required. Boundary `ℓ` is the
place before step `ℓ`, and boundary `L` is the place after the last step. -/
structure Division (σ : ArchitectureProfile) where
  /-- the number `L` of steps. -/
  numSteps : ℕ
  /-- the stage of a vertex. -/
  stage : σ.graph.Vertex → ℕ
  stage_le : ∀ v, stage v ≤ numSteps
  /-- each vertex comes after all the vertices from which it receives values. -/
  stage_mono : ∀ u v, σ.graph.edge u v → stage u ≤ stage v
  /-- the vertices that read the text belong to the input map. -/
  stage_input : ∀ v, σ.graph.IsInput v → stage v = 0

section Steps
variable {σ : ArchitectureProfile} (D : Division σ) {n : ℕ}

/-- Definition 3. The vertex `u` (its value is an argument) is live at boundary `ℓ` if it has been
computed before this boundary and is used by at least one of the subsequent steps or by the output
readout. -/
def Division.Live (ℓ : ℕ) (u : σ.graph.Vertex) : Prop :=
  D.stage u ≤ ℓ ∧ ((∃ v, σ.graph.edge u v ∧ ℓ < D.stage v) ∨ u ∈ σ.readout)

/-- Definition 3. The value of the vertex `u` is a bypass branch of step `ℓ`: it is computed before this
step, is passed around it and is live after it, as in a residual connection. -/
def Division.IsBypass (ℓ : ℕ) (u : σ.graph.Vertex) : Prop := D.stage u ≤ ℓ ∧ D.Live (ℓ + 1) u

instance (ℓ : ℕ) : Fintype {u : σ.graph.Vertex // D.Live ℓ u} := Fintype.ofFinite _

/-- Definition 3. The finite-dimensional real space `E_{ℓ,i,n}` of the live arguments of one position
at boundary `ℓ`: the product of the output spaces of the live vertices. Bypass branches, stored values
and the cache are values of vertices, so they belong to it while they are live. -/
abbrev Division.LiveSpace (ℓ : ℕ) : Type :=
  (u : {u : σ.graph.Vertex // D.Live ℓ u}) → σ.graph.OutSpace u.1

/-- Definition 3. The space `X_{ℓ,n} = ∏ E_{ℓ,i,n}` of the complete state at boundary `ℓ`. -/
abbrev Division.StateSpace (ℓ n : ℕ) : Type :=
  State (fun _ : Fin n => D.LiveSpace ℓ)

/-- Definition 3. The state `x` at boundary `ℓ` is the complete state of the computation of the text
`a`: it contains the values of all the arguments that are live at this boundary. A boundary at which
the computation of every admissible text has such a state is a complete live boundary; by
`complete_live_boundaries` in `Section01/Lemmas.lean` all the boundaries `0, …, L` are such. -/
def Division.IsCompleteState (ℓ : ℕ) (a : Fin n → σ.Token) (z : σ.ParamSpace × σ.Ext)
    (x : D.StateSpace ℓ n) : Prop :=
  ∀ i u, x i u = σ.value a z u.1 i

open scoped Classical in
/-- The values that step `ℓ` obtains from the state `x` at boundary `ℓ`: the values of the live
vertices are taken from the state, the later vertices are computed by their operators. -/
def Division.valuesFrom (ℓ : ℕ) (x : D.StateSpace ℓ n) (z : σ.ParamSpace × σ.Ext) :
    (v : σ.graph.Vertex) → Fin n → σ.graph.OutSpace v :=
  σ.graph.wf.fix fun v prev =>
    if h : D.Live ℓ v then fun i => x i ⟨v, h⟩
    else if hs : ℓ < D.stage v then
      σ.operate v (fun hi => by have := D.stage_input v hi; omega) (fun j u => prev u.1 u.2 j) z
    else 0

/-- Definition 3. The input map: the vertices of stage `0` are computed from the text. -/
def Division.inputState (a : Fin n → σ.Token) (z : σ.ParamSpace × σ.Ext) : D.StateSpace 0 n :=
  fun i u => σ.value a z u.1 i

/-- Definition 3. The step `F_{ℓ,n}`: the state at boundary `ℓ + 1` is computed from the state at
boundary `ℓ`, the parameters and the external data. -/
def Division.step (n : ℕ) : ParamStep (fun ℓ => D.StateSpace ℓ n) (σ.ParamSpace × σ.Ext) :=
  fun ℓ w i u => D.valuesFrom ℓ w.1 w.2 u.1 i

/-- Definition 3. The domain `U_{ℓ,n}` of the step `ℓ`: the parameters are admissible, and the
arguments of all the operators of the step are in their domains. -/
def Division.stepDomain (n ℓ : ℕ) : Set (D.StateSpace ℓ n × (σ.ParamSpace × σ.Ext)) :=
  {w | w.2.1 ∈ σ.Theta ∧ ∀ v (h : ¬ σ.graph.IsInput v), D.stage v = ℓ + 1 →
    σ.OperateDefined v h (fun j u => D.valuesFrom ℓ w.1 w.2 u.1 j) w.2}

/-- Definition 3. The output readout applied to the state at boundary `L`. -/
def Division.readoutOf (x : D.StateSpace D.numSteps n) (z : σ.ParamSpace × σ.Ext) : σ.Output n :=
  σ.readoutMap n (fun i u => x i ⟨u.1, D.stage_le u.1, Or.inr u.2⟩) (fun k => z.1 k.1) z.2

end Steps

/-! ### Definition 6. Dependence and causality -/

/- Definition 6: `DependsOnOn` (causality of a step with respect to a dependence, a relation
`J i j` that says `j ∈ 𝒥(i)`; the parameters, and external data if there are any, are the second
component of the argument and must coincide) and `PrefixCausalOn` (full prefix causality) are in
`Support/LTabs/A01/Spaces.lean`. The notions below complete the definition. -/

section Dependence
variable {n : ℕ} {E F G : Fin n → Type*} {Θ : Type*}

/-- Definition 6. A dependence is a family of sets `𝒥(i) ⊆ {1, …, i}`. The statements about "every
dependence" are proved for every relation `J`, without this condition; the examples satisfy it. -/
def IsDependence (J : Fin n → Fin n → Prop) : Prop := ∀ i j, J i j → j ≤ i

/-- Definition 6. The projection `x|_J` of a state onto the permitted positions `J = 𝒥(i)`. -/
def projectTo (J : Fin n → Fin n → Prop) (i : Fin n) (x : State E) :
    (j : {j : Fin n // J i j}) → E j.1 :=
  fun j => x j.1

/-- Definition 6. The set of attained values of the projection onto `𝒥(i)` at the parameters
`θ`: the values `x|_{𝒥(i)}` for the states `x` with `(x, θ) ∈ U`. -/
def attainedValues (J : Fin n → Fin n → Prop) (U : Set (State E × Θ)) (θ : Θ) (i : Fin n) :
    Set ((j : {j : Fin n // J i j}) → E j.1) :=
  {z | ∃ x : State E, (x, θ) ∈ U ∧ projectTo J i x = z}

end Dependence

/-! ### Definition 8. Prefix consistency -/

/-- Definition 8. A family of steps `F_{ℓ,n}`, `ℓ < L`, of the lengths `1 ≤ n ≤ C` is prefix
consistent: the types of the first `m` positions do not depend on the length (`E ℓ i` is the space
of position `i` at boundary `ℓ`, for all lengths), and every step, for all `1 ≤ m ≤ n ≤ C`, takes
the restriction of an admissible pair to an admissible pair and commutes with the restriction. The
restriction `R^n_{ℓ,m}` is `restrictPrefix`, and the condition for one step is `PrefixConsistentOn`
in `Support/LTabs/A01/Spaces.lean`. -/
def PrefixConsistentSteps {E : ℕ → ℕ → Type*} {Θ : Type*} (C L : ℕ)
    (U : (ℓ n : ℕ) → Set (FamilyState (E ℓ) n × Θ))
    (F : (ℓ n : ℕ) → FamilyState (E ℓ) n × Θ → FamilyState (E (ℓ + 1)) n) : Prop :=
  ∀ ℓ, ℓ < L → PrefixConsistentOn C (U ℓ) (F ℓ)

/-! ### Definition 9. Connections of steps -/

section Connections
variable {n : ℕ} {E F G : Fin n → Type*} {Θ : Type*}

/-- Definition 9. The composite dependence `i ↦ ⋃_{j ∈ 𝒥_{ℓ+1}(i)} 𝒥_ℓ(j)` of the dependence `J₁`
of the second step and the dependence `J₀` of the first step. -/
def compositeDependence (J₁ J₀ : Fin n → Fin n → Prop) : Fin n → Fin n → Prop :=
  fun i k => ∃ j, J₁ i j ∧ J₀ j k

/-- Definition 9. The union of dependences `i ↦ 𝒥(i) ∪ 𝒦(i)`. -/
def unionDependence (J K : Fin n → Fin n → Prop) : Fin n → Fin n → Prop :=
  fun i j => J i j ∨ K i j

/-- Definition 9. The composition `F_{ℓ+1,n} ∘ F_{ℓ,n}` of the step `f` followed by the step `g`; the
parameters are carried over unchanged. -/
def composeStep (f : State E × Θ → State F) (g : State F × Θ → State G) :
    State E × Θ → State G :=
  fun z => g (f z, z.2)

/-- Definition 9. The domain of the composition of `f` (with domain `U`) and `g` (with domain `V`):
the pairs that are admissible for `f` and whose result is admissible for `g`. -/
def composeDomain (U : Set (State E × Θ)) (V : Set (State F × Θ)) (f : State E × Θ → State F) :
    Set (State E × Θ) :=
  U ∩ (fun z => (f z, z.2)) ⁻¹' V

/-- Definition 9. The sum `(x; θ) ↦ F(x; θ) + G(x; θ)` of two steps with values in the same space. -/
def stepSum [∀ i, Add (F i)] (f g : State E × Θ → State F) : State E × Θ → State F :=
  fun z => f z + g z

/-- Definition 9. The parallel union `(x; θ) ↦ (F(x; θ), G(x; θ))` of two steps; its component at
position `i` is the pair of the components. -/
def parallelUnion (f : State E × Θ → State F) (g : State E × Θ → State G) :
    State E × Θ → State (fun i => F i × G i) :=
  fun z i => (f z i, g z i)

/-- Definition 9. The edges of the dependence graph of a chain of `L` steps with the dependences
`J ℓ`: its vertices are `(ℓ, i)` with `0 ≤ ℓ ≤ L` and `1 ≤ i ≤ n`, and there is an edge
`(ℓ, j) → (ℓ + 1, i)` for `j ∈ 𝒥_ℓ(i)`. -/
def dependenceEdge (J : ℕ → Fin n → Fin n → Prop) (L : ℕ) :
    Fin (L + 1) × Fin n → Fin (L + 1) × Fin n → Prop :=
  fun a b => a.1.val + 1 = b.1.val ∧ J a.1.val b.2 a.2

/-- Definition 9. A permitted path from the input position `j` to the output position `i`: a path
in the dependence graph from `(0, j)` to `(L, i)`. -/
def PermittedPath (J : ℕ → Fin n → Fin n → Prop) (L : ℕ) (j i : Fin n) : Prop :=
  Relation.ReflTransGen (dependenceEdge J L) (0, j) (Fin.last L, i)

/-- Definition 9. The input position `j` influences the output position `i` of the map `f` on the
admissible inputs `U` if for some `θ` there are two admissible inputs that differ only at the
position `j` and whose results differ at the position `i`. -/
def Influences (U : Set (State E × Θ)) (f : State E × Θ → State F) (j i : Fin n) : Prop :=
  ∃ (θ : Θ) (x y : State E), (x, θ) ∈ U ∧ (y, θ) ∈ U ∧ (∀ k, k ≠ j → x k = y k) ∧
    f (x, θ) i ≠ f (y, θ) i

end Connections

end
end LTIntRelease.LTInt.Ch1
