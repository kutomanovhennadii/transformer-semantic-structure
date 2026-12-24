/- Definitions of Section 3.1 "The object and admissible transformations" of the paper (Chapter 3).
Numbered definitions: 238, 239, 241, 242. The section has no numbered results.
The statements of Sections 3.2 and 3.3 use the objects defined here. Positions are numbered from
`0` to `n - 1` in Lean (they are `1, …, n` in the paper); the prefix of length `i` consists of the
positions `j` with `j < i`. -/
import Mathlib
import LTIntRelease.Chapter01.Section01.Definitions
import LTIntRelease.Chapter01.Section03.Definitions

namespace LTIntRelease.LTInt.Ch3
open LTIntRelease.LTInt.Ch1
open LTIntRelease.LTabs
noncomputable section
universe u v w

/-! ### Definition 238. Complete boundary of the computation -/

/-- Definition 238. A boundary of the computation of one instance on the texts of one length. The
data are the abstract transformer `σ` of Definition 1 with a division of its computation into steps
(Definition 3, `Division`), the instance `I` (the parameters `θ ∈ Θ_σ`), the external data, the
length `n` with `1 ≤ n ≤ C_σ`, and the boundary `ℓ ≤ L` between steps. -/
structure Boundary (σ : ArchitectureProfile) where
  /-- the division of the computation into `L` steps (Definition 3). -/
  D : Division σ
  /-- the instance: the parameters `θ` of one fixed instance of the model (Definition 1). -/
  I : ArchitectureInstance σ
  /-- the external data, as a separately declared argument (`Unit` if there are none). -/
  external : σ.Ext
  /-- the length `n` of the input. -/
  n : ℕ
  n_pos : 1 ≤ n
  n_le : n ≤ σ.maxLength
  /-- the number `ℓ` of the boundary: the place before step `ℓ`. -/
  ell : ℕ
  ell_le : ell ≤ D.numSteps

namespace Boundary
variable {σ : ArchitectureProfile} (B : Boundary σ)

/-- Definition 238. The parameters `θ` together with the external data of the instance. -/
def params : σ.ParamSpace × σ.Ext := (B.I.theta, B.external)

/-- Definition 238. `E_{ℓ,j}`: the finite-dimensional real space of the state of one position,
the product of the output spaces of the live vertices (Definition 3, `Division.LiveSpace`). It is
the same for all positions `j`. -/
abbrev PositionSpace : Type := B.D.LiveSpace B.ell

/-- Definition 238. `X_{ℓ,n} = ∏_{j=1}^n E_{ℓ,j}`: the space of the complete state of the sequence
at the boundary `ℓ` for the length `n`. -/
abbrev StateSpace : Type := B.D.StateSpace B.ell B.n

/-- Definition 238. The prefix computation up to the boundary `ℓ`: the composition of the steps
that precede this boundary, applied to the state that the input map computes from the text.
It is the composition of the steps `Division.prefixSteps` (a map of the state at the boundary `0`,
defined at the end of this file) after the input map `Division.inputState`; the bridge lemma
`Boundary.prefixComputation_eq` in `Section01/Lemmas.lean` identifies the two. -/
def prefixComputation (a : Fin B.n → σ.Token) : B.StateSpace :=
  (A01.runOn (B.D.step B.n) B.ell (B.D.inputState a B.params, B.params)).1

/-- Definition 238. The boundary `ℓ` is complete: for every admissible text, the state at it
contains the values of all the arguments that are live at it, including the bypass branches and
the stored components that the subsequent computation uses (Definition 3, `Division.IsCompleteState`).
By `Boundary.isComplete` in `Section01/Lemmas.lean` every boundary of the division is complete. -/
def IsComplete : Prop :=
  ∀ a : Fin B.n → σ.Token, σ.Admissible a B.params →
    B.D.IsCompleteState B.ell a B.params (B.prefixComputation a)

end Boundary

/-! ### Definition 239. Diagram of the computation and its alignment -/

section DiagramSection
variable {V Ed : Type u}

/-- Definition 239. The diagram of the computation: the computation graph of Definition 1 with the
values as vertices and the operators as arrows. Of the graph computation `GraphComputation` of
`Chapter01/Section03/Definitions.lean` (its edges are the values and its vertices are the
operators) the diagram keeps the typed spaces `space e` of the values `e`, and the operators `op v`
of the arrows `v` with their parameters and their domains. The graph `G` is a parameter, so that
two diagrams of one scheme are two terms of the same type `Diagram G Θ`. The arrow `v` has the
values `G.ins v` as arguments and the values `G.outs v` as results. -/
structure Diagram (G : CompGraph V Ed) (Θ : Type u) where
  /-- the typed space of the value `e`. -/
  space : Ed → Type u
  /-- the space of the parameters used by the arrow `v`. -/
  par : V → Type u
  /-- the parameters used by the arrow, out of the shared parameters `θ ∈ Θ`. -/
  sel : ∀ v, Θ → par v
  /-- the operator `A_v` of the arrow. -/
  op : ∀ v, (∀ e : G.ins v, space e) → par v → ∀ e : G.outs v, space e
  /-- the domain of the arrow: the admissible arguments with the shared parameters. -/
  dom : ∀ v, Set ((∀ e : G.ins v, space e) × Θ)

/-- Definition 239. The diagram of a graph computation (Definition 1): the same data, read with the
values as vertices and the operators as arrows. -/
def Diagram.ofComputation {Θ : Type u} (K : GraphComputation V Ed Θ) : Diagram K.graph Θ where
  space := K.space
  par := K.par
  sel := K.sel
  op := K.op
  dom := K.dom

variable {G : CompGraph V Ed} {Θ Θ' : Type u}

/-- Definition 239. An alignment of two diagrams `K`, `K'` of one scheme `G`, for the parameters
`θ` of the first and `θ'` of the second: a family of invertible maps `C e : K.space e ≃ K'.space e`
on the spaces of the values (the vertices) such that every arrow `v` satisfies
`C_out ∘ A_v = A'_v ∘ C_in`. Here `C_in` is the product of the maps of the arguments of the arrow
and `C_out` the product of the maps of its results. The domains correspond to each other
(`(C_in x, θ') ∈ dom' ↔ (x, θ) ∈ dom`), and the equality is required on the domain of the arrow.
The definition does not fix the external boundaries of the diagrams: the map on an input value
(for the diagram of a computation, the text) is any invertible map. When the labels of the texts and
the coordinates of the output are fixed, the maps on the text and on the output are required to be
the identity; this is `ArchitectureProfile.IsMarkedAlignment` at the end of this file. -/
def Diagram.IsAlignment (K : Diagram G Θ) (K' : Diagram G Θ') (θ : Θ) (θ' : Θ')
    (C : ∀ e, K.space e ≃ K'.space e) : Prop :=
  ∀ (v : V) (x : ∀ e : G.ins v, K.space e),
    (((fun e : G.ins v => C e.1 (x e)), θ') ∈ K'.dom v ↔ (x, θ) ∈ K.dom v) ∧
    ((x, θ) ∈ K.dom v →
      (fun e : G.outs v => C e.1 (K.op v x (K.sel v θ) e)) =
        K'.op v (fun e : G.ins v => C e.1 (x e)) (K'.sel v θ'))

end DiagramSection

/-! #### Granularity of a diagram

The granularity of a diagram is the level of detail of the partition of the computation into arrows.
The two granularities that the paper names are the following diagrams of a profile `σ`. -/

/-- Definition 239. The elementary diagram of the computation of the profile `σ` on a text of length
`n`: its arrows are the operators of the profile (addition in a residual connection, a linear map,
a normalization, and so on), that is, the vertices of the graph of Definition 1. The output readout
`readoutMap` of the profile is not an arrow of this diagram (it is a part of the profile outside the
graph), and the text is the value on the input edge, so that an alignment of elementary diagrams
alone neither fixes the output nor the labels of the texts; the alignment that keeps them is
`ArchitectureProfile.IsMarkedAlignment` at the end of this file. -/
def ArchitectureProfile.elementaryDiagram (σ : ArchitectureProfile) (n : ℕ) :
    Diagram σ.compGraph (↥σ.Theta × σ.Ext) :=
  Diagram.ofComputation (σ.graphComputation n)

/-- Definition 239, auxiliary. The scheme of a chain of `L` steps: the arrow `ℓ` reads the value
`ℓ` (the state at the boundary `ℓ`) and produces the value `ℓ + 1`. -/
def stepGraph (L : ℕ) : CompGraph (Fin L) (Fin (L + 1)) where
  ins ℓ := {ℓ.castSucc}
  outs ℓ := {ℓ.succ}
  producer_unique v w e hv hw := by
    simp only [Finset.mem_singleton] at hv hw
    exact Fin.succ_injective _ (hv.symm.trans hw)
  acyclic v h := by
    have h2 : Relation.TransGen (fun u w : Fin L => u.val < w.val) v v := by
      refine Relation.TransGen.mono ?_ h
      rintro u w ⟨e, he1, he2⟩
      simp only [Finset.mem_singleton] at he1 he2
      have := congrArg Fin.val (he1.symm.trans he2)
      simp at this
      omega
    have key : ∀ b, Relation.TransGen (fun u w : Fin L => u.val < w.val) v b → v.val < b.val := by
      intro b hb
      induction hb with
      | single h => exact h
      | tail _ h ih => exact ih.trans h
    exact lt_irrefl _ (key v h2)

/-- Definition 239. The coarse diagram of the computation of the profile `σ` on a text of length `n`
for a division `D` into steps (Definition 3): its arrows are the whole steps `F_{ℓ,n}` and its
values are the states `X_{ℓ,n}` at the boundaries. The shared parameters are `(θ, e)` with
`θ ∈ Θ_σ` and the external data `e`, as in the elementary diagram. -/
def Division.coarseDiagram {σ : ArchitectureProfile} (D : Division σ) (n : ℕ) :
    Diagram (stepGraph D.numSteps) (↥σ.Theta × σ.Ext) where
  space e := D.StateSpace e.val n
  par _ := σ.ParamSpace × σ.Ext
  sel _ z := σ.paramPair z
  op ℓ x z e :=
    Eq.rec (motive := fun e' _ => D.StateSpace e'.val n)
      (D.step n ℓ.val (x ⟨ℓ.castSucc, Finset.mem_singleton_self _⟩, z))
      (Finset.mem_singleton.1 e.2).symm
  dom ℓ := {w | (w.1 ⟨ℓ.castSucc, Finset.mem_singleton_self _⟩, σ.paramPair w.2) ∈
    D.stepDomain n ℓ.val}

/-- Definition 239. The coarse diagram of a chain of `L` steps of one scheme (`stepGraph L`): the
value `ℓ` is the space `X ℓ`, the arrow `ℓ` is the step `F ℓ` with the domain `U ℓ`, and the shared
parameters `θ ∈ Θ` give the parameters of the steps by `ρ : Θ → P`. For `Θ = P` and `ρ = id` the
alignment of two such diagrams by linear maps is the consistent change of coordinates of
Definition 22 (`stepDiagram_isAlignment_iff` in `Section01/Lemmas.lean`). The coarse diagram of a
division, `Division.coarseDiagram`, is the instance with `X ℓ = X_{ℓ,n}`, `F = D.step n`,
`U = D.stepDomain n` and `ρ = σ.paramPair`. -/
def stepDiagram {Θ P : Type} (L : ℕ) (X : ℕ → Type) (ρ : Θ → P) (F : A01.ParamStep X P)
    (U : ∀ l, Set (X l × P)) : Diagram (stepGraph L) Θ where
  space e := X e.val
  par _ := P
  sel _ := ρ
  op ℓ x p e :=
    Eq.rec (motive := fun e' _ => X e'.val)
      (F ℓ.val (x ⟨ℓ.castSucc, Finset.mem_singleton_self _⟩, p))
      (Finset.mem_singleton.1 e.2).symm
  dom ℓ := {w | (w.1 ⟨ℓ.castSucc, Finset.mem_singleton_self _⟩, ρ w.2) ∈ U ℓ.val}

/-! ### Definition 241. Representation of labeled texts -/

section RepresentationSection
variable {Ω : Type u} {n : ℕ} {E : Fin n → Type v}

/-- Definition 241. The space `E_{ℓ,1} × ⋯ × E_{ℓ,i}` of the states of the first `i` positions:
the product of the spaces of the positions `j < i`. For `i ≥ n` it is the space of all positions. -/
abbrev PrefixState (E : Fin n → Type v) (i : ℕ) : Type v :=
  (j : {j : Fin n // j.val < i}) → E j.1

/-- Definition 8, the restriction `R` to the first `m` positions: the map from the states of the
first `i` positions to the states of the first `m` positions, `m ≤ i`. -/
def PrefixState.restrict {i m : ℕ} (h : m ≤ i) (s : PrefixState E i) : PrefixState E m :=
  fun j => s ⟨j.1, lt_of_lt_of_le j.2 h⟩

/-- Definition 241. The representation of labeled texts: the table of states. The texts are the
labels `ω ∈ Ω` (the set `Ω` of the admissible texts is finite and nonempty in the paper; where a
statement needs it, it is a hypothesis) and `state j ω = x_j(ω) ∈ E_j` is the state of the
position `j` on the text `ω` at the fixed boundary. -/
structure Representation (Ω : Type u) {n : ℕ} (E : Fin n → Type v) where
  /-- `x_j(ω)`: the state of the position `j` on the text `ω`. -/
  state : (j : Fin n) → Ω → E j

namespace Representation
variable (X : Representation Ω E)

/-- Definition 241. The representation of the first `i` positions (the prefix of length `i`):
`X_i(ω) = (x_1(ω), …, x_i(ω))`. -/
def prefixMap (i : ℕ) : Ω → PrefixState E i := fun ω j => X.state j.1 ω

/-- Definition 241. The set of reached states of the prefix of length `i`: `S_i = X_i(Ω)`. -/
def reached (i : ℕ) : Set (PrefixState E i) := Set.range (X.prefixMap i)

/-- Definition 241. The state `X_n(ω)` of the whole sequence on the text `ω`, as an element of the
product `∏_j E_j` of all the positions. -/
def fullState (ω : Ω) : (j : Fin n) → E j := fun j => X.state j ω

/-- Definition 241. Maps `C_i : S_i → S'_i` align the representations `X_i` and `X'_i` of one set of
texts (the texts with equal labels are compared) if `C_i(X_i(ω)) = X'_i(ω)` for all `ω ∈ Ω`. -/
def AlignsPrefix (X X' : Representation Ω E) (i : ℕ) (C : X.reached i → X'.reached i) : Prop :=
  ∀ ω, (C ⟨X.prefixMap i ω, ω, rfl⟩ : PrefixState E i) = X'.prefixMap i ω

end Representation

end RepresentationSection

/-- Definition 241. A finite nonempty set `Ω` of admissible texts of the length `n` of a boundary
(Definition 238): the texts are admissible for the parameters of the instance (Definition 1). -/
structure Boundary.TextFamily {σ : ArchitectureProfile} (B : Boundary σ) where
  /-- the set `Ω` of the texts. -/
  texts : Finset (Fin B.n → σ.Token)
  nonempty : texts.Nonempty
  admissible : ∀ a ∈ texts, σ.Admissible a B.params

/-- Definition 241. The labels of the texts of a family: each text keeps its name. -/
abbrev Boundary.TextFamily.Label {σ : ArchitectureProfile} {B : Boundary σ} (Ω : B.TextFamily) :
    Type :=
  {a // a ∈ Ω.texts}

/-- Definition 241. The representation of the labeled texts of a family `Ω` at the boundary `B`:
`x_j(ω)` is the component at the position `j` of the state at the boundary on the text `ω`, that is,
of the prefix computation (Definition 238). -/
def Boundary.representation {σ : ArchitectureProfile} (B : Boundary σ) (Ω : B.TextFamily) :
    Representation Ω.Label (fun _ : Fin B.n => B.PositionSpace) where
  state j a := B.prefixComputation a.1 j

/-! ### Definition 242. Invariant and complete invariant -/

/-- Definition 242. A class of admissible transformations of representations. The transformations
are the terms of `Transformation`. The relation `admissible t X X'` says that `t` is an admissible
transformation (a recoding) from `X` to `X'`; in the classes of the paper it does not depend on the
representations, except for the bijections of the reached sets of Lemma 251, whose domains are the
reached sets of `X` and `X'`. The relation `aligns t X X'` says that `t` aligns `X` with `X'`. -/
structure TransformationClass (Rep : Type u) where
  /-- the transformations. -/
  Transformation : Type v
  /-- the transformation is admissible between the two representations. -/
  admissible : Transformation → Rep → Rep → Prop
  /-- the transformation aligns the first representation with the second. -/
  aligns : Transformation → Rep → Rep → Prop

namespace TransformationClass
variable {Rep : Type u} (𝒯 : TransformationClass.{u, v} Rep)

/-- Definition 242. Two representations are equivalent if some admissible transformation aligns
them. -/
def Equivalent (X X' : Rep) : Prop := ∃ t, 𝒯.admissible t X X' ∧ 𝒯.aligns t X X'

/-- Definition 242. An invariant is a map that assigns a value to each representation so that
equivalent representations receive equal values. -/
def IsInvariant {V : Type w} (f : Rep → V) : Prop := ∀ X X', 𝒯.Equivalent X X' → f X = f X'

/-- Definition 242. An invariant is complete if, conversely, equality of its values on two
representations implies their equivalence. -/
def IsCompleteInvariant {V : Type w} (f : Rep → V) : Prop :=
  𝒯.IsInvariant f ∧ ∀ X X', f X = f X' → 𝒯.Equivalent X X'

end TransformationClass

/-! ### Additions to Definitions 238 and 239 -/

/-- Definition 238. The composition of the steps that precede the boundary `ℓ`, as a map of the state
at the boundary `0`, for the parameters and the external data `z`: it does not contain the input map.
This is the form in which the prefix computation is used for the full real space of the states
(Section 3.5). `Boundary.prefixComputation` is this map applied to the input state of a text
(`Boundary.prefixComputation_eq` in `Section01/Lemmas.lean`). -/
def Division.prefixSteps {σ : ArchitectureProfile} (D : Division σ) (n ℓ : ℕ)
    (x : D.StateSpace 0 n) (z : σ.ParamSpace × σ.Ext) : D.StateSpace ℓ n :=
  (A01.runOn (D.step n) ℓ (x, z)).1

/-- Definition 239. An alignment of the elementary diagrams of two instances of one profile, the first
with the shared parameters `z` and the second with `z'`, that keeps the labels of the texts and the
output: the map on the text (the input edge) is the identity, and the maps on the values read by the
output readout carry the readout of the second instance to that of the first. The output readout
`readoutMap` is not an arrow of the diagram (Definition 1), so its agreement is a separate
condition. A marked alignment gives equal outputs of the two instances on every text admissible for
the first one (`ArchitectureProfile.IsMarkedAlignment.output_eq` in `Section01/Lemmas.lean`). -/
def ArchitectureProfile.IsMarkedAlignment (σ : ArchitectureProfile) (n : ℕ)
    (z z' : ↥σ.Theta × σ.Ext)
    (C : ∀ e, (ArchitectureProfile.elementaryDiagram σ n).space e ≃
      (ArchitectureProfile.elementaryDiagram σ n).space e) : Prop :=
  (ArchitectureProfile.elementaryDiagram σ n).IsAlignment
    (ArchitectureProfile.elementaryDiagram σ n) z z' C ∧
  C (Sum.inr ()) = Equiv.refl _ ∧
  ∀ x : Fin n → (u : σ.readout) → σ.graph.OutSpace u.1,
    σ.readoutMap n (fun i u => C (Sum.inl u.1) (fun k => x k u) i) (fun k => z'.1.1 k.1) z'.2 =
      σ.readoutMap n x (fun k => z.1.1 k.1) z.2

end

end LTIntRelease.LTInt.Ch3
