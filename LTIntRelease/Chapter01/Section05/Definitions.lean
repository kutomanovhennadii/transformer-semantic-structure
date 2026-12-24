/- Definitions of Section 1.5 "Structural and Causal Interventions" of the paper.
Numbered definitions: 60, 63, 65, 67, 68, 70, 72, 73. The statements are in `Section05.lean`. -/
import LTIntRelease.Chapter01.Section01.Definitions
import LTIntRelease.Support.LTabs.A01.Spaces
import LTIntRelease.Support.LTabs.A06.Operations
import LTIntRelease.Support.LTabs.A06.Configuration
import LTIntRelease.Support.LTabs.A09.Operations
import LTIntRelease.Support.LTabs.A09.Configurations
import Mathlib

namespace LTIntRelease.LTInt.Ch1
open LTIntRelease.LTabs
open scoped BigOperators
noncomputable section

/-! ### Definition 60. Structural intervention -/

/-- Definition 60. A mechanism: an architecture profile together with an instance of it, that is, a set
of admissible parameters (Definition 1). The profile contains the computation graph with the
computation operators, their interfaces and their domains of definition, so a mechanism is a complete
description of a computation. -/
structure Mechanism where
  /-- the architecture profile, with the operators, their interfaces and domains -/
  profile : ArchitectureProfile
  /-- the parameters -/
  inst : ArchitectureInstance profile

/-- Definition 60. A type `α` of mechanisms, given by the set `𝔐_α` of admissible mechanisms of this
type. The set may specify a profile and restrictions on the interfaces. -/
abbrev MechType : Type 1 := Set Mechanism

/-- Definition 60. An intervention `I : D_I ⊆ 𝔐_α → 𝔐_β` is a partial operation with an explicit
domain of admissibility `D_I`; its value `I(m)` is the changed mechanism. -/
abbrev MechIntervention (α β : MechType) : Type 1 := A06.Intervention ↥α ↥β

/-- Definition 60. An operation is total if its domain of admissibility is the whole set of
mechanisms of its type. -/
def IsTotal {M N : Type*} (I : A06.Intervention M N) : Prop := I.dom = Set.univ

/-- Definition 60. The mechanism `m'` is obtained from `m` by a change of the value of the parameters
only: the profile, and with it the operators, their interfaces and domains, is kept. -/
def Mechanism.SameStructure (m m' : Mechanism) : Prop :=
  ∃ i : ArchitectureInstance m.profile, m' = ⟨m.profile, i⟩

/-- Definition 60. A parametric shift: the intervention changes only the parameters, within a
fixed profile and a fixed computation. -/
def MechIntervention.IsParametric {α β : MechType} (I : MechIntervention α β) : Prop :=
  ∀ m ∈ I.dom, Mechanism.SameStructure m.1 (I.act m).1

/-- Definition 60. A structural intervention changes a declared part of the computation or of the
profile: for some mechanism of its domain the profile, an operator, its interface or its domain is
changed. This is a discrete change of structure, in contrast to a parametric shift. -/
def MechIntervention.IsStructural {α β : MechType} (I : MechIntervention α β) : Prop :=
  ∃ m ∈ I.dom, ¬ Mechanism.SameStructure m.1 (I.act m).1

/-! ### Definition 63. Assignment and word of operations -/

/- Definition 63 (assignment `R_a^v`): `A06.assignSlot` in `Support/LTabs/A06/Operations.lean`.
It replaces only the coordinate `a` of an element of the full product `∀ j, G j` by `v`. -/

/-- Definition 63. The result of a word of operations: the composition of these operations,
the first operation of the list being applied first. -/
def wordResult {M : Type*} : List (A06.Intervention M M) → A06.Intervention M M
  | [] => A06.Intervention.identity M
  | I :: w => (wordResult w).comp I

/-- Supporting definition for Proposition 62, item 4. The total endomorphisms of a set `M`: the
interventions `M → M` whose domain is all of `M`. The product `A * B` is the composition
"first `B`, then `A`", and the unit is the identity operation. -/
def TotalEnd (M : Type*) : Type _ := {I : A06.Intervention M M // I.dom = Set.univ}

instance {M : Type*} : Monoid (TotalEnd M) where
  mul A B := ⟨A.1.comp B.1, by
    ext m
    simp [A06.Intervention.comp, A.2, B.2]⟩
  one := ⟨A06.Intervention.identity M, rfl⟩
  mul_assoc A B C := Subtype.ext (A06.intervention_comp_assoc A.1 B.1 C.1)
  one_mul A := Subtype.ext (A06.intervention_identity_left A.1)
  mul_one A := Subtype.ext (A06.intervention_identity_right A.1)

/-! ### Definition 65. Contribution multipliers -/

/- Definition 65: `A06.gateSum` in `Support/LTabs/A06/Operations.lean`:
`gateSum R b C g x = R x + b x + ∑ j, g j • C j x` over a finite index type with real multipliers
`g`; the paper's multipliers `g_j ∈ {0, 1}` are a special case. The branches `R`, `b`, `C j` do not
depend on `g`. -/

/-! ### Definition 67. Admissible configuration function -/

/-- Definition 67. The data of a configuration function: a set `E` of labels of interventions
(here a type; its finiteness is not used), a map `op` that assigns an operation on the type `M`
of mechanisms to each label, the set `D ⊆ 2^E` of admissible configurations, the original
mechanism `m`, and for each admissible configuration `S` an admissible word of operations with
labels from `S` (the choice of the word fixes the order and the resolution of conflicts). The word
is admissible if it is defined on `m`. -/
structure ConfigurationSystem (M E : Type*) where
  /-- the operation with the given label -/
  op : E → A06.Intervention M M
  /-- the set `𝒟` of admissible configurations -/
  D : Set (Finset E)
  /-- the original mechanism -/
  m : M
  /-- the word of operations chosen for each admissible configuration -/
  word : D → List E
  /-- the labels of the word of `S` belong to `S` -/
  word_labels : ∀ S : D, ∀ e ∈ word S, e ∈ S.1
  /-- the word of `S` is defined on the original mechanism -/
  word_defined : ∀ S : D, m ∈ (wordResult ((word S).map op)).dom

/-- Definition 67. The mechanism `m_S`: the result of executing the word of `S` on `m`. -/
def ConfigurationSystem.mechanism {M E : Type*} (c : ConfigurationSystem M E)
    (S : c.D) : M :=
  (wordResult ((c.word S).map c.op)).act c.m

/-- Definition 67. The configuration function `f : 𝒟 → Y`, `f(S) = q(m_S)`, for one declared
observation `q` of the mechanisms with values in a real vector space `Y`. -/
def ConfigurationSystem.configFunction {M E : Type*} (c : ConfigurationSystem M E)
    {Y : Type*} [AddCommGroup Y] [Module ℝ Y] (q : M → Y) : c.D → Y :=
  fun S => q (c.mechanism S)

/-- Definition 67, the case `𝒟 = 2^E` used in Definition 68: the configuration function as a
function on all finite sets of labels. -/
def ConfigurationSystem.fullFunction {M E : Type*} (c : ConfigurationSystem M E)
    (hD : c.D = Set.univ) {Y : Type*} [AddCommGroup Y] [Module ℝ Y] (q : M → Y) :
    Finset E → Y :=
  fun U => c.configFunction q ⟨U, by rw [hD]; exact Set.mem_univ U⟩

/-! ### Definition 68. Interaction coefficient -/

/-- Definition 68. The interaction coefficient `μ(T) = ∑_{U ⊆ T} (-1)^{|T \ U|} f(U)` of a function
`f` on the subsets of `E`; the number `|T|` is the order of the coefficient. Applied to
`c.fullFunction hD q` this is the interaction coefficient of the configuration function. -/
def interactionCoefficient {E : Type*} [DecidableEq E] {Y : Type*} [AddCommGroup Y]
    [Module ℝ Y] (f : Finset E → Y) (T : Finset E) : Y :=
  ∑ U ∈ T.powerset, ((-1 : ℝ) ^ (T \ U).card) • f U

/-! ### Definition 70. Consistent intervention -/

/- Definition 70: `A09.transport` in `Support/LTabs/A09/Operations.lean`, with the equalities
`A09.transport_dom` (the domain of the transport is `a(D_I)`) and `A09.transport_act`
(`I'(a m) = b (I m)`). -/

/-! ### Definition 72. Configuration and observation -/

/-- Definition 72. A configuration observation for a fixed model `model` of the type `M`: a set
`E` of names of interventions, a family `D ⊆ 2^E` of admissible configurations, for each
`S ∈ D` an operation `I_S` defined on the model, and an observation `O` of the changed model on a
task of the type `P` with the space of values `V`. If the empty configuration is admissible, it
corresponds to the original model. -/
structure ConfigurationObservation (M P V E : Type*) where
  /-- the family `𝒟` of admissible configurations -/
  D : Set (Finset E)
  /-- the operation `I_S` of the configuration `S`, including the order or the joint way of
  performing the interventions -/
  op : D → A06.Intervention M M
  /-- the model `M` -/
  model : M
  /-- each operation `I_S` is defined on the model -/
  defined : ∀ S : D, model ∈ (op S).dom
  /-- the observation `O(·, p)` of a model on a task `p` -/
  obs : M → P → V
  /-- the empty configuration, if admissible, corresponds to the original model -/
  empty_original : ∀ h : (∅ : Finset E) ∈ D, (op ⟨∅, h⟩).act model = model

/-- Definition 72. The configuration observation `v_M(S, p) = O(I_S(M), p)`. -/
def ConfigurationObservation.value {M P V E : Type*} (c : ConfigurationObservation M P V E)
    (S : c.D) (p : P) : V :=
  c.obs ((c.op S).act c.model) p

/-! ### Definition 73. Minimal cardinality of a satisfying configuration -/

/-- Definition 73. The function `S ↦ v_M(S, p)` on `𝒟` for a fixed task `p`. -/
def ConfigurationObservation.slice {M P V E : Type*} (c : ConfigurationObservation M P V E)
    (p : P) : c.D → V :=
  fun S => c.value S p

/-- Definition 73. The satisfying configurations `𝒟_Q = {S ∈ 𝒟 : Q_p(v_M(S, p))}`. -/
def ConfigurationObservation.satisfying {M P V E : Type*} (c : ConfigurationObservation M P V E)
    (p : P) (Q : V → Prop) : Set (Finset E) :=
  A09.goodConfigs c.D (c.slice p) Q

/-- Definition 73. The minimal cardinality `m_Q = min {|S| : S ∈ 𝒟_Q} ∈ ℕ ∪ {∞}`, with the
convention `min ∅ = ∞` (the value `⊤`). -/
def ConfigurationObservation.minimalCardinality {M P V E : Type*}
    (c : ConfigurationObservation M P V E) (p : P) (Q : V → Prop) : WithTop ℕ :=
  A09.minCard c.D (c.slice p) Q

/-- Definition 73. A configuration is minimal by cardinality if it belongs to `𝒟_Q` and has
cardinality `m_Q`. -/
def ConfigurationObservation.IsMinimalByCardinality {M P V E : Type*}
    (c : ConfigurationObservation M P V E) (p : P) (Q : V → Prop) (S : Finset E) : Prop :=
  S ∈ c.satisfying p Q ∧ (S.card : WithTop ℕ) = c.minimalCardinality p Q

/-- Definition 73. A configuration is minimal by inclusion if it belongs to `𝒟_Q` and none of
its proper subsets belongs to `𝒟_Q`. -/
def ConfigurationObservation.IsMinimalByInclusion {M P V E : Type*}
    (c : ConfigurationObservation M P V E) (p : P) (Q : V → Prop) (S : Finset E) : Prop :=
  S ∈ c.satisfying p Q ∧ ∀ T : Finset E, T ⊂ S → T ∉ c.satisfying p Q

end
end LTIntRelease.LTInt.Ch1
