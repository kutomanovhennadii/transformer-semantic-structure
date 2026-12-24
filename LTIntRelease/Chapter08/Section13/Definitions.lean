/- Definitions of Section 8.13 of the paper. The statements are in `Section13.lean`. -/
import LTIntRelease.Chapter08.Section10
import Mathlib.Topology.Instances.EReal.Lemmas

namespace LTIntRelease.LTInt.Ch8
open Finset P04 Ch5 Ch6 Filter Topology
noncomputable section
universe u v w x y z s

/-! ### Definition 794. Accommodation homomorphism -/

/-- The actual execution of the histories of a catalog along the trajectory `θ`, with the
assignment `φ_{t,q}` of the semantic classes to their physical realizations. For finite `t` the
presence of the representations is not assumed: `none` means that a required representation is
absent, cannot be traced or that the act has not been executed. -/
structure TracedExecution {Q : Type u} (A : LanguageAlgebra.{u, v, w, x, y} Q)
    {C : TrialCatalog.{z}} {Θ : Type s} (X : CatalogExecution C Θ) (θ : ℕ → Θ) where
  /-- the declared sites of each type and their ports. -/
  Site : Q → Type z
  Port : ∀ q, Site q → Type z
  [portNormed : ∀ q i, NormedAddCommGroup (Port q i)]
  /-- `φ_{t,q}`: the reference representation of a class at a site at the step `t`. -/
  ref : ℕ → ∀ q (i : Site q), A.SemClass q → Option (Port q i)
  /-- the semantic side of a history: its roles, its constructors and, for a history without
  ambiguity, its initial joint state. -/
  Role : C.History → Type z
  [roleDecidable : ∀ h, DecidableEq (Role h)]
  history : ∀ h, SemanticHistory A (Role h)
  start : ∀ h, (history h).joint.State 0
  /-- the complete live physical state before the act `i` and the initial state; the initial
  state may hold natural, mixed or reference representations. -/
  Phys : C.History → ℕ → Type z
  init : ℕ → ∀ h, Phys h 0
  /-- `F_{t,f}`: the actual segment of the act `i` at the step `t`. -/
  exec : ℕ → ∀ h i, Phys h i → Option (Phys h (i + 1))
  /-- the site at which a role is read before the act `i`, and the reading in its ports;
  `some none` is the mark "undefined". -/
  siteOf : ∀ h, ℕ → ∀ r : Role h, Site ((history h).roleType r)
  read : ℕ → ∀ h (i : ℕ) (r : Role h), Phys h i → Option (Option (Port _ (siteOf h i r)))
  /-- the criteria of Chapters 6 and 7 for the representation read for a role before the act `i`:
  its origin, its actual use and the admissibility of its transfer. -/
  Traced : ℕ → ∀ h : C.History, ℕ → Role h → Prop
  /-- a reading without them is not accepted: it is `none`. -/
  read_traced : ∀ t h i r p, (read t h i r p).isSome → Traced t h i r

attribute [instance] TracedExecution.portNormed TracedExecution.roleDecidable

namespace TracedExecution
variable {Q : Type u} {A : LanguageAlgebra.{u, v, w, x, y} Q} {C : TrialCatalog.{z}}
  {Θ : Type s} {X : CatalogExecution C Θ} {θ : ℕ → Θ} (P : TracedExecution A X θ)

/-- The state actually reached before the act `i` by the preceding acts. -/
def reached (t : ℕ) (h : C.History) : ∀ i, Option (P.Phys h i)
  | 0 => some (P.init t h)
  | i + 1 => (reached t h i).bind (P.exec t h i)

/-- The actual reading of the role `r` on the reached state before the act `i`. -/
def actual (t : ℕ) (h : C.History) (i : ℕ) (r : P.Role h) :
    Option (Option (P.Port _ (P.siteOf h i r))) := (P.reached t h i).bind (P.read t h i r)

/-- The semantic value of the role `r` before the act `i`, given by the language. -/
def semantic (h : C.History) (i : ℕ) (r : P.Role h) :
    Option (A.SemClass ((P.history h).roleType r)) :=
  (P.history h).joint.value ((P.history h).joint.compose i (P.start h)) r

/-- At the step `t` the reading of the role `r` before the act `i` differs from the reference
representation of the class `c` by less than `ε` in the ports of the recipient. -/
def Close (ε : ℝ) (t : ℕ) (h : C.History) (i : ℕ) (r : P.Role h)
    (c : A.SemClass ((P.history h).roleType r)) : Prop :=
  ∃ v w, P.actual t h i r = some (some v) ∧ P.ref t _ (P.siteOf h i r) c = some w ∧ ‖v - w‖ < ε

/-- Transport of a site along an equality of types. -/
def castSite {q q' : Q} (e : q = q') (i : P.Site q) : P.Site q' := e ▸ i

/-- Transport of a reading along an equality of types. -/
def castReading {q q' : Q} (e : q = q') (i : P.Site q) (a : Option (Option (P.Port q i))) :
    Option (Option (P.Port q' (P.castSite e i))) := by
  subst e
  exact a

/-- A row of the declared domain: a constructor, the values of its operands (`none` is the value
"undefined"), the sites at which the operands are read and the representations that stand there
at each step `t`. -/
structure Row where
  type : Q
  op : A.sem.Op type
  value : ∀ k, Option (A.SemClass (A.sem.arg op k))
  site : ∀ k, P.Site (A.sem.arg op k)
  rep : ℕ → ∀ k, Option (Option (P.Port _ (site k)))

/-- `f̄(s_1, …, s_n)`; it is undefined when an operand is undefined or the tuple lies outside the
domain of the operation. -/
def Row.result {P : TracedExecution A X θ} (row : P.Row) : Option (A.SemClass row.type) :=
  strictApply (A.quotientOp row.op) row.value

/-- The row with the same constructor, values and sites whose operands are the reference
representations `φ_{t,q_k}(s_k)`. -/
def Row.reference {P : TracedExecution A X θ} (row : P.Row) : P.Row :=
  { row with
    rep := fun t k => match row.value k with
      | none => some none
      | some c => (P.ref t _ (row.site k) c).map some }

/-- The row executed by the act `i` of the history `h` on the actually reached state. -/
@[reducible] def rowOf (h : C.History) (i : ℕ) : P.Row where
  type := (P.history h).roleType ((P.history h).result i)
  op := (P.history h).constructor i
  value k := (P.semantic h i ((P.history h).operand i k)).map
    (A.castClass ((P.history h).operand_type i k))
  site k := P.castSite ((P.history h).operand_type i k)
    (P.siteOf h i ((P.history h).operand i k))
  rep t k := P.castReading ((P.history h).operand_type i k) _
    (P.actual t h i ((P.history h).operand i k))

/-- The verification of the joint law of a history with ambiguity: `Interp` are the joint
interpretations with the weights `ρ`. Before each act and after the last one a trial compares the
law read from the actually reached state with the joint law of the states of all roles that are
still needed, so the shared roles keep their values in each interpretation. -/
structure JointLawCheck (h : C.History) where
  Interp : Type z
  [interpFintype : Fintype Interp]
  ρ : Interp → ℝ
  law : IsLaw ρ
  startOf : Interp → (P.history h).joint.State 0
  /-- the trial of the joint law before the act `i`. -/
  trial : ℕ → C.Trial h
  /-- the outcome that corresponds to a joint state. -/
  label : ∀ i, (P.history h).joint.State i → X.Outcome ⟨h, trial i⟩
  label_injective : ∀ i ≤ (P.history h).length, Set.InjOn (label i)
    (Set.range fun k => (P.history h).joint.compose i (startOf k))
  /-- the actual joint law, read from the complete physical state at the step `t`. -/
  reader : ℕ → ∀ i, P.Phys h i → X.Outcome ⟨h, trial i⟩ → ℝ

attribute [instance] JointLawCheck.interpFintype

open Classical in
/-- The target joint law before the act `i`, given by the language. -/
def JointLawCheck.target {P : TracedExecution A X θ} {h : C.History} (J : P.JointLawCheck h)
    (i : ℕ) : X.Outcome ⟨h, J.trial i⟩ → ℝ := fun a =>
  ∑ k ∈ univ.filter (fun k =>
    J.label i ((P.history h).joint.compose i (J.startOf k)) = a), J.ρ k

/-- The declared covering: the rows with the declared representatives of their operands, the
histories with ambiguity and the classes compared at each site. -/
structure DeclaredCovering where
  /-- the declared rows; natural and consistently mixed tuples of representatives and the rows
  with the value "undefined" are among them. -/
  rows : Set P.Row
  /-- the reference representations belong to the declared representatives. -/
  reference_mem : ∀ row ∈ rows, row.reference ∈ rows
  /-- the histories with ambiguity; for them the joint law is verified. -/
  ambiguous : Set C.History
  joint : ∀ h ∈ ambiguous, P.JointLawCheck h
  /-- the classes compared at each site: all the classes that occur there in the histories. -/
  compared : ∀ q, P.Site q → Set (A.SemClass q)
  occurring : ∀ h ∉ ambiguous, ∀ i ≤ (P.history h).length, ∀ r ∈ (P.history h).live i, ∀ c,
    P.semantic h i r = some c → c ∈ compared _ (P.siteOf h i r)
  occurring_joint : ∀ h (hh : h ∈ ambiguous) k, ∀ i ≤ (P.history h).length,
    ∀ r ∈ (P.history h).live i, ∀ c, (P.history h).joint.value
      ((P.history h).joint.compose i ((joint h hh).startOf k)) r = some c →
        c ∈ compared _ (P.siteOf h i r)

/-- Definition 794. Accommodation homomorphism on the declared covering `K`. The convergence is
uniform over all acts of the finite catalog. -/
structure IsAccommodationHomomorphism (K : P.DeclaredCovering) : Prop where
  /-- 1. for each necessary link, from some step on there are traceable representations and
  admissible trials. -/
  links : ∀ᶠ t in atTop, (∀ i, X.accounted (θ t) i ≠ .failure) ∧
    (∀ h, (P.reached t h (P.history h).length).isSome) ∧
    (∀ h ∉ K.ambiguous, ∀ i ≤ (P.history h).length, ∀ r ∈ (P.history h).live i,
      (P.actual t h i r).isSome ∧ P.Traced t h i r ∧
        ∀ c, P.semantic h i r = some c → (P.ref t _ (P.siteOf h i r) c).isSome) ∧
    ∀ h ∈ K.ambiguous, ∀ i ≤ (P.history h).length, ∀ r ∈ (P.history h).live i, P.Traced t h i r
  /-- 2. in the limit the distinguishability of the classes is preserved, -/
  distinguishable : ∀ q i, ∀ c ∈ K.compared q i, ∀ c' ∈ K.compared q i, c ≠ c' →
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ t in atTop, ∃ v w, P.ref t q i c = some v ∧ P.ref t q i c' = some w ∧
      δ ≤ ‖v - w‖
  /-- the definiteness is preserved, the prescribed value "undefined" being reproduced, -/
  definite : ∀ᶠ t in atTop, ∀ h ∉ K.ambiguous, ∀ i ≤ (P.history h).length,
    ∀ r ∈ (P.history h).live i, P.actual t h i r = some none ↔ P.semantic h i r = none
  /-- and the shared roles and the actual transfer are preserved: every live role, on each
  recursively reached state, approaches the reference representation of its value. -/
  transfer : ∀ ε : ℝ, 0 < ε → ∀ᶠ t in atTop, ∀ h ∉ K.ambiguous, ∀ i ≤ (P.history h).length,
    ∀ r ∈ (P.history h).live i, ∀ c, P.semantic h i r = some c → P.Close ε t h i r c
  /-- 3. for each constructor `f̄` and each act of a declared history, the output of the actual
  segment approaches the reference representation of `f̄(s_1, …, s_n)`; -/
  homomorphism : ∀ ε : ℝ, 0 < ε → ∀ᶠ t in atTop, ∀ h ∉ K.ambiguous,
    ∀ i < (P.history h).length, ∀ c', (P.rowOf h i).result = some c' →
      P.Close ε t h (i + 1) ((P.history h).result i) c'
  /-- on the undefined rows the prescribed value is reproduced; -/
  undefined_rows : ∀ᶠ t in atTop, ∀ h ∉ K.ambiguous, ∀ i < (P.history h).length,
    (P.rowOf h i).result = none → P.actual t h (i + 1) ((P.history h).result i) = some none
  /-- the comparison extends to all declared rows, the ones with the reference representations
  of the operands included. -/
  covered : ∀ row ∈ K.rows, ∃ h ∉ K.ambiguous, ∃ i < (P.history h).length, row = P.rowOf h i
  /-- for joint distributions, the joint law on each reached state approaches the target one. -/
  joint : ∀ ε : ℝ, 0 < ε → ∀ᶠ t in atTop, ∀ h (hh : h ∈ K.ambiguous),
    ∀ i ≤ (P.history h).length, ∃ p, P.reached t h i = some p ∧
      lawDist ((K.joint h hh).reader t i p) ((K.joint h hh).target i) < ε
  /-- the laws of all probabilistic trials approach their targets. -/
  laws : ∀ ε : ℝ, 0 < ε → ∀ᶠ t in atTop, ∀ i q p hq hp, X.result (θ t) i = .law q p hq hp →
    lawDist q p < ε

end TracedExecution

/-! ### Proposition 798. Functional defect along the training trajectory -/

/-- The state with the same weights and the same semantic space, with the table `Z` of natural
physical states and the response `G`. -/
def movedState {X : Type u} [Fintype X] {C : Type u} [Fintype C]
    {V : Type v} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {W : Type w} [NormedAddCommGroup W] [InnerProductSpace ℝ W] (T : JointState X C V W)
    (Z : X → V) (G : V → V → C → W) : JointState X C V W := { T with Z := Z, G := G }

/-- `ξ = K^exec - a`: the excess of the cost of execution over its lower bound, for the constants
`L_J`, `L_R` of the cost rule. -/
def priceExcess {X : Type u} [Fintype X] {C : Type u} [Fintype C]
    {V : Type v} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {W : Type w} [NormedAddCommGroup W] [InnerProductSpace ℝ W] (T : JointState X C V W)
    (LJ LR : ℝ) : ℝ := LJ * rowNorm T.μ T.J + LR * rowNorm T.μ T.R - T.a

end
end LTIntRelease.LTInt.Ch8
