/- Definitions of Section 8.3 of the paper. The statements are in `Section03.lean`. -/
import LTIntRelease.Chapter08.Section01
import LTIntRelease.Chapter06.Section08

namespace LTIntRelease.LTInt.Ch8
open Finset
noncomputable section
universe u v w x y z

/-! ### Definition 749. Representations of a semantic unit at sites -/

/-- A verified representation of classes at one site. `Port` is the declared group of physical
ports, `covered` is `L_i` and `rep` is `J_i`: the value in the ports depends only on the class.
A `Use` is a separating use: an actual receiving operator together with the full state of the
remaining live arguments; `read u v` is the response of this operator when the ports hold `v`
(`none` when the computation is not executed). The record is traced: substituted into every
admissible use, it gives the answer specified independently by the language. -/
structure SiteRepresentation (S : Type u) where
  Port : Type v
  covered : Set S
  rep : covered → Port
  Use : Type v
  Answer : Type v
  read : Use → Port → Option Answer
  target : covered → Use → Answer
  admissible : covered → Use → Prop
  /-- the system of uses is sufficient: distinct classes are separated at a common receiving
  operator with the same remaining arguments. -/
  separating : ∀ s t : covered, s ≠ t →
    ∃ k, admissible s k ∧ admissible t k ∧ target s k ≠ target t k
  /-- the actual response to the substituted record is the independent answer. -/
  correct : ∀ (s : covered) (k : Use), admissible s k → read k (rep s) = some (target s k)

/-- The declared sites of each type, with a verified representation at each of them. -/
structure SiteSystem {Q : Type u} (A : LanguageAlgebra.{u, v, w, x, y} Q) where
  Site : Q → Type z
  site : ∀ q, Site q → SiteRepresentation.{w, z} (A.SemClass q)

namespace SiteSystem
variable {Q : Type u} {A : LanguageAlgebra.{u, v, w, x, y} Q} (M : SiteSystem.{u, v, w, x, y, z} A)

/-- The union of the covered domains of the sites of type `q`. -/
def Covered (q : Q) : Set (A.SemClass q) := ⋃ i, (M.site q i).covered

/-- The disjoint union of the labeled natural images `J_i(L_i)`. -/
def Image (q : Q) : Type z := Σ i : M.Site q, Set.range (M.site q i).rep

/-- The labeled representation `(i, J_i(s))`. -/
def image (q : Q) (i : M.Site q) (s : (M.site q i).covered) : M.Image q :=
  ⟨i, (M.site q i).rep s, s, rfl⟩

/-- The identification: `(i, J_i(s))` and `(j, J_j(t))` are identified if and only if `s = t`. -/
def Identified (q : Q) (a b : M.Image q) : Prop :=
  ∃ (s : (M.site q a.1).covered) (t : (M.site q b.1).covered),
    (M.site q a.1).rep s = a.2.1 ∧ (M.site q b.1).rep t = b.2.1 ∧ s.1 = t.1

/-- `I_q^int`: the quotient set of the natural images. -/
def Internal (q : Q) : Type z := Quot (M.Identified q)

/-- The class of the labeled representation of `s` at the site `i`. -/
def internalOf (q : Q) (i : M.Site q) (s : (M.site q i).covered) : M.Internal q :=
  Quot.mk _ (M.image q i s)

/-- `φ_int`: the class of the representation of `s` at a site that covers `s`. -/
def secondMap (q : Q) (s : M.Covered q) : M.Internal q :=
  M.internalOf q (Set.mem_iUnion.mp s.2).choose ⟨s.1, (Set.mem_iUnion.mp s.2).choose_spec⟩

end SiteSystem

/-! ### Theorem 752. Internal homomorphism on sites -/

namespace SiteSystem
variable {Q : Type u} {A : LanguageAlgebra.{u, v, w, x, y} Q} (M : SiteSystem.{u, v, w, x, y, z} A)

/-- An actual computational segment for the constructor `f`, given independently of the second
map. `run t` is the actual outcome on the full input tuple `t`: `none` when the segment is not
executed, `some none` for the prescribed value "undefined", `some (some o)` for a normal output.
The declared admissible tuples are natural and mixed ones. -/
structure Segment {q : Q} (f : A.sem.Op q) where
  In : Type z
  Out : Type z
  inSite : ∀ k, M.Site (A.sem.arg f k)
  outSite : M.Site q
  readIn : ∀ k, In → (M.site _ (inSite k)).Port
  readOut : Out → (M.site q outSite).Port
  run : In → Option (Option Out)
  admissible : Set In
  /-- condition 1: all required operands have been formed and are read from the input ports. -/
  operands_formed : ∀ t ∈ admissible, ∃ s : ∀ k, (M.site _ (inSite k)).covered,
    ∀ k, readIn k t = (M.site _ (inSite k)).rep (s k)
  /-- condition 2, defined row: the output ports hold the representation of the result. -/
  defined_row : ∀ t ∈ admissible, ∀ s : ∀ k, (M.site _ (inSite k)).covered,
    (∀ k, readIn k t = (M.site _ (inSite k)).rep (s k)) →
    ∀ s' : A.SemClass q, A.quotientOp f (fun k => (s k).1) = some s' →
      ∃ (h : s' ∈ (M.site q outSite).covered) (o : Out),
        run t = some (some o) ∧ readOut o = (M.site q outSite).rep ⟨s', h⟩
  /-- condition 2, undefined row: the prescribed value "undefined" is observed. -/
  undefined_row : ∀ t ∈ admissible, ∀ s : ∀ k, (M.site _ (inSite k)).covered,
    (∀ k, readIn k t = (M.site _ (inSite k)).rep (s k)) →
    A.quotientOp f (fun k => (s k).1) = none → run t = some none

variable {M}

/-- The projection of the actual relation between the input groups and the output group onto
the quotient sets `I^int`. It uses the readings of the ports and not the semantic operation. -/
def Segment.Projection {q : Q} {f : A.sem.Op q} (F : M.Segment f)
    (a : ∀ k, M.Internal (A.sem.arg f k)) (b : Option (M.Internal q)) : Prop :=
  ∃ t ∈ F.admissible, ∃ s : ∀ k, (M.site _ (F.inSite k)).covered,
    (∀ k, F.readIn k t = (M.site _ (F.inSite k)).rep (s k)) ∧
    (∀ k, a k = M.internalOf _ (F.inSite k) (s k)) ∧
    ((F.run t = some none ∧ b = none) ∨
      ∃ (o : F.Out) (s' : (M.site q F.outSite).covered), F.run t = some (some o) ∧
        F.readOut o = (M.site q F.outSite).rep s' ∧ b = some (M.internalOf q F.outSite s'))

/-- The row of covered classes `s` is covered by an admissible tuple of the segment. -/
def Segment.CoversRow {q : Q} {f : A.sem.Op q} (F : M.Segment f)
    (s : ∀ k, M.Covered (A.sem.arg f k)) : Prop :=
  ∃ t ∈ F.admissible, ∃ s₀ : ∀ k, (M.site _ (F.inSite k)).covered,
    (∀ k, F.readIn k t = (M.site _ (F.inSite k)).rep (s₀ k)) ∧ ∀ k, (s₀ k).1 = (s k).1

end SiteSystem

/-- A declared history of constructors over the roles `V`: the roles have types, step `i`
applies the constructor `constructor i` to roles of the required types. -/
structure SemanticHistory {Q : Type u} (A : LanguageAlgebra.{u, v, w, x, y} Q) (V : Type z)
    [DecidableEq V] where
  roleType : V → Q
  length : ℕ
  live : ℕ → Finset V
  result : ℕ → V
  constructor : ∀ i, A.sem.Op (roleType (result i))
  operand : ∀ i, Fin (A.sem.arity (constructor i)) → V
  operand_type : ∀ i j, roleType (operand i j) = A.sem.arg (constructor i) j
  operand_live : ∀ i < length, ∀ j, operand i j ∈ live i
  live_succ : ∀ i < length, live (i + 1) ⊆ insert (result i) (live i)
  result_fresh : ∀ i < length, ∀ k ≤ i, result i ∉ live k

/-- Transport of a class along an equality of types. -/
def LanguageAlgebra.castClass {Q : Type u} (A : LanguageAlgebra.{u, v, w, x, y} Q) {q q' : Q}
    (h : q = q') (s : A.SemClass q) : A.SemClass q' := h ▸ s

/-- The joint states of a semantic history (Definition 742): the constructors act by the
quotient operations. -/
def SemanticHistory.joint {Q : Type u} {A : LanguageAlgebra.{u, v, w, x, y} Q} {V : Type z}
    [DecidableEq V] (H : SemanticHistory A V) :
    JointHistory V (fun r => A.SemClass (H.roleType r)) where
  length := H.length
  live := H.live
  arity i := A.sem.arity (H.constructor i)
  operand := H.operand
  result := H.result
  op i a := A.quotientOp (H.constructor i) (fun j => A.castClass (H.operand_type i j) (a j))
  operand_live := H.operand_live
  live_succ := H.live_succ
  result_fresh := H.result_fresh

/-- The actual execution of a history by consecutive segments. `Phys i` is the complete live
state before step `i`; each live role is read at a declared site, `none` being the mark of the
value "undefined". -/
structure HistoryRealization {Q : Type u} {A : LanguageAlgebra.{u, v, w, x, y} Q}
    (M : SiteSystem.{u, v, w, x, y, z} A) {V : Type z} [DecidableEq V]
    (H : SemanticHistory A V) where
  Phys : ℕ → Type z
  siteOf : ℕ → ∀ r : V, M.Site (H.roleType r)
  read : ∀ (i : ℕ) (r : V), Phys i → Option (M.site _ (siteOf i r)).Port
  admissible : ∀ i, Set (Phys i)
  segment : ∀ i, M.Segment (H.constructor i)
  /-- the input tuple of the segment of step `i`, taken from the actually reached state. -/
  input : ∀ i, Phys i → (segment i).In
  /-- the next complete state: the output of the segment together with the preserved data. -/
  next : ∀ i, Phys i → Option (segment i).Out → Phys (i + 1)

namespace HistoryRealization
variable {Q : Type u} {A : LanguageAlgebra.{u, v, w, x, y} Q} {M : SiteSystem.{u, v, w, x, y, z} A}
  {V : Type z} [DecidableEq V] {H : SemanticHistory A V} (P : HistoryRealization M H)

/-- The ports of the role `r` before step `i` hold the representation of the class `c`, or the
mark "undefined" when `c = none`. -/
def Represents (i : ℕ) (r : V) (p : P.Phys i) (c : Option (A.SemClass (H.roleType r))) : Prop :=
  (c = none ∧ P.read i r p = none) ∨
    ∃ s : (M.site _ (P.siteOf i r)).covered, c = some s.1 ∧
      P.read i r p = some ((M.site _ (P.siteOf i r)).rep s)

/-- The actual outcome of step `i`: the segment is run when all operands are defined; an
undefined operand gives the value "undefined". -/
def outcome (i : ℕ) (p : P.Phys i) : Option (Option (P.segment i).Out) :=
  open Classical in
  if ∀ j, (P.read i (H.operand i j) p).isSome then (P.segment i).run (P.input i p) else some none

/-- The actual step on complete states. -/
def step (i : ℕ) (p : P.Phys i) : Option (P.Phys (i + 1)) := (P.outcome i p).map (P.next i p)

/-- The actual run of the first `i` steps on the recursively reached states. -/
def run : ∀ i, P.Phys 0 → Option (P.Phys i)
  | 0, p => some p
  | i + 1, p => (run i p).bind (P.step i)

/-- Condition 3 of Theorem 752 for sequential interventions: on every admissible reached state
the transfer gives the input ports the required representations, writes the result to the ports
of its role, preserves the other needed live data and gives an admissible state. -/
structure Transfer : Prop where
  input_correct : ∀ i < H.length, ∀ p ∈ P.admissible i,
    ∀ s : ∀ j, A.SemClass (A.sem.arg (H.constructor i) j),
      (∀ j, P.Represents i (H.operand i j) p
        (some (A.castClass (H.operand_type i j).symm (s j)))) →
      P.input i p ∈ (P.segment i).admissible ∧
        ∀ j, ∃ h : s j ∈ (M.site _ ((P.segment i).inSite j)).covered,
          (P.segment i).readIn j (P.input i p) = (M.site _ ((P.segment i).inSite j)).rep ⟨s j, h⟩
  result_defined : ∀ i < H.length, ∀ p ∈ P.admissible i, ∀ o,
    P.outcome i p = some (some o) → ∀ s : (M.site _ (P.segment i).outSite).covered,
      (P.segment i).readOut o = (M.site _ (P.segment i).outSite).rep s →
      H.result i ∈ H.live (i + 1) →
      P.Represents (i + 1) (H.result i) (P.next i p (some o)) (some s.1)
  result_undefined : ∀ i < H.length, ∀ p ∈ P.admissible i, P.outcome i p = some none →
    H.result i ∈ H.live (i + 1) →
    P.Represents (i + 1) (H.result i) (P.next i p none) none
  preserved : ∀ i < H.length, ∀ p ∈ P.admissible i, ∀ o, P.outcome i p = some o →
    ∀ r ∈ H.live (i + 1), r ≠ H.result i → ∀ c, P.Represents i r p c →
      P.Represents (i + 1) r (P.next i p o) c
  admissible_next : ∀ i < H.length, ∀ p ∈ P.admissible i, ∀ o, P.outcome i p = some o →
    P.next i p o ∈ P.admissible (i + 1)

/-- The complete state `p` before step `i` represents the joint semantic state `s`. -/
def RepresentsState (i : ℕ) (p : P.Phys i) (s : H.joint.State i) : Prop :=
  ∀ r : H.live i, P.Represents i r.1 p (s r)

end HistoryRealization

/-! ### Lemma 756. Economic condition for the output trial -/

/-- The conditions of Corollary 662 and of Proposition 690 for a declared group: the ports of the
group with the price `T`, whose arguments can be varied independently, and a configuration `θ` that
attains the cost minimum, while for every `η > 0` there is an admissible exact competitor of price at
most `a + η`. -/
structure DonorEconomy (X : Type u) [Fintype X] (C : Type u) [Fintype C] (I : Type u) [Fintype I]
    (K : I → Type v) [∀ i, NormedAddCommGroup (K i)] [∀ i, InnerProductSpace ℝ (K i)]
    (O : Type w) [NormedAddCommGroup O] [InnerProductSpace ℝ O] where
  T : Ch6.PortPrice X C I K O
  independent : T.Independent
  P : Ch6.CostProblem.{z}
  θ : P.Config
  minimal : P.AttainsMinimum θ
  price : P.cost θ = T.cost
  competitor : ∀ η : ℝ, 0 < η → ∃ φ, P.Competitor θ φ ∧ P.cost φ ≤ T.a + η

/-! ### Theorem 757. Exact correspondence of functional actions -/

/-- The covered external joint types, the actual reached full states of the declared histories,
and the declared generators of actions. `target` is the independent linguistic target of a
state. `act g z o` says that the action `g` was executed on the state `z` with the outcome `o`;
`none` is the observed value "undefined". -/
structure ActionSystem where
  Ob : Type u
  Cls : Ob → Type v
  State : Ob → Type v
  target : ∀ i, State i → Cls i
  /-- every declared external type is reached. -/
  target_surjective : ∀ i, Function.Surjective (target i)
  Gen : Ob → Ob → Type v
  ext : ∀ {i j}, Gen i j → Cls i → Option (Cls j)
  act : ∀ {i j}, Gen i j → State i → Option (State j) → Prop
  Obs : Ob → Type v
  obsExt : ∀ i, Cls i → Obs i
  obsAct : ∀ i, State i → Obs i
  Sig : Ob → Type v
  /-- the sufficient actual signature of a reached state. -/
  signature : ∀ i, State i → Sig i

namespace ActionSystem
variable (S : ActionSystem.{u, v})

/-- Finite compositions of the declared generators. -/
inductive Word : S.Ob → S.Ob → Type (max u v)
  | id (i : S.Ob) : Word i i
  | then {i j k : S.Ob} (a : Word i j) (g : S.Gen j k) : Word i k

variable {S}

/-- Composition of words: first `a`, then `b`. -/
def Word.comp {i j k : S.Ob} (a : S.Word i j) : S.Word j k → S.Word i k
  | .id _ => a
  | .then b g => .then (Word.comp a b) g

/-- The external action of a word. -/
def extWord {i j : S.Ob} : S.Word i j → S.Cls i → Option (S.Cls j)
  | .id _, s => some s
  | .then a g, s => (extWord a s).bind (S.ext g)

/-- The actual executions of a word: each generator acts on the actually reached state. -/
def actWord {i j : S.Ob} : S.Word i j → S.State i → Option (S.State j) → Prop
  | .id _, z, o => o = some z
  | .then a g, z, o => (actWord a z none ∧ o = none) ∨ ∃ z', actWord a z (some z') ∧ S.act g z' o

/-- The contextual equivalence of actual states: in every declared continuation the possible
observations, including the definiteness, coincide. -/
def ContextEquivalent {i : S.Ob} (z z' : S.State i) : Prop :=
  ∀ (j : S.Ob) (a : S.Word i j) (b : Option (S.Obs j)),
    (∃ o, actWord a z o ∧ o.map (S.obsAct j) = b) ↔
      ∃ o, actWord a z' o ∧ o.map (S.obsAct j) = b

variable (S)

/-- The contextual quotient of the actual states. -/
def ContextClass (i : S.Ob) : Type v := Quot (fun z z' : S.State i => ContextEquivalent z z')

/-- The class `[z]` in the contextual quotient. -/
def contextClass (i : S.Ob) (z : S.State i) : S.ContextClass i := Quot.mk _ z

/-- Conditions 1-3 of Theorem 757. -/
structure Correct : Prop where
  /-- 1. the signature is determined by the declared observations in the contexts. -/
  signature_contextual : ∀ i (z z' : S.State i), ContextEquivalent z z' →
    S.signature i z = S.signature i z'
  /-- 1. the linguistic target is recovered from the signature. -/
  recovered : ∀ i (z z' : S.State i), S.signature i z = S.signature i z' →
    S.target i z = S.target i z'
  /-- 1. the observations correspond to the external responses of the same label. -/
  observed : ∀ i (z : S.State i), S.obsAct i z = S.obsExt i (S.target i z)
  /-- 2. every admissible outcome has the independent target label of the external operation,
  and the definiteness agrees with the language. -/
  outcome : ∀ {i j} (g : S.Gen i j) z o, S.act g z o → S.ext g (S.target i z) = o.map (S.target j)
  /-- 2-3. from each representative the action is executed on the actually reached state. -/
  lift : ∀ {i j} (g : S.Gen i j) z, ∃ o, S.act g z o

end ActionSystem
end
end LTIntRelease.LTInt.Ch8
