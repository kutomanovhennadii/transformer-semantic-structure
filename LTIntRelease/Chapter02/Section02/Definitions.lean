/- Definitions of Section 2.2 of the paper: "Pattern, Its Invariants, and Instances".
Definitions 101, 103 and 105. The numbered results are in `Section02.lean`.

A scheme of type `q` is an expression over generators, typed variables and constructors with a
predicate of admissible joint substitutions, or a structural predicate on the carrier `C_q`
(Definition 101). The expression is a syntax tree `SchemeExpr`; its value under a substitution is
defined when all constructors used are defined. A parameterized scheme (Definition 105) is the
existing `P01.Scheme` on the set of assignments of the variables. -/
import LTIntRelease.Chapter02.Section01.Definitions

namespace LTIntRelease.LTInt.Ch2
universe u v w

variable {Q : Type u}

/-! ### Definition 101. Pattern -/

/-- Definition 101. A finite expression over generators, typed variables and constructors, as a
syntax tree. The variables are the elements of `X` with the types `ty`. The type of an expression
is its index. -/
inductive SchemeExpr (S : LangSignature.{u, v, w} Q) {X : Type v} (ty : X → Q) :
    Q → Type (max u v w)
  /-- a typed variable. -/
  | var (x : X) : SchemeExpr S ty (ty x)
  /-- an elementary generator. -/
  | gen {q : Q} (g : S.vocab.Gen q) : SchemeExpr S ty q
  /-- a constructor applied to expressions of the argument types. -/
  | app {q : Q} (f : S.ctor.Op q)
      (args : ∀ i : Fin (S.ctor.arity f), SchemeExpr S ty (S.ctor.arg f i)) : SchemeExpr S ty q

/-- Definition 101. An assignment (joint substitution) of values to the variables. One variable
has one value in all its occurrences. -/
abbrev Valuation (S : LangSignature.{u, v, w} Q) {X : Type v} (ty : X → Q) : Type (max u v) :=
  ∀ x : X, S.C (ty x)

/-- Definition 101. The value of an expression under a substitution `u`; it is `none` when a
constructor used is not defined on the values of its arguments. -/
noncomputable def SchemeExpr.eval {S : LangSignature.{u, v, w} Q} {X : Type v} {ty : X → Q}
    (u : Valuation S ty) : {q : Q} → SchemeExpr S ty q → Option (S.C q)
  | _, .var x => some (u x)
  | _, .gen g => some (S.elem g)
  | _, .app f args =>
      if h : ∀ i, (SchemeExpr.eval u (args i)).isSome then
        S.ctor.run f (fun i => (SchemeExpr.eval u (args i)).get (h i))
      else none

/-- Definition 101, a constructive scheme of type `q`: a finite set of typed variables `X`, an
expression `e` over generators, these variables and constructors, and a predicate `H` of
admissible joint substitutions. -/
structure ConstructiveScheme (S : LangSignature.{u, v, w} Q) (q : Q) where
  /-- the typed variables. -/
  X : Type v
  /-- the types of the variables. -/
  ty : X → Q
  /-- the set of variables is finite. -/
  finite : Finite X
  /-- the expression `e`. -/
  e : SchemeExpr S ty q
  /-- the predicate `H_P` of admissible joint substitutions. -/
  H : Set (Valuation S ty)

/-- Definition 101. The instances of a constructive scheme: the values of `e` under the
substitutions from `H_P` for which all constructors used are defined. -/
def ConstructiveScheme.inst {S : LangSignature.{u, v, w} Q} {q : Q} (P : ConstructiveScheme S q) :
    Set (S.C q) :=
  {s | ∃ u ∈ P.H, P.e.eval u = some s}

/-- Definition 101. A scheme of type `q`: either a constructive scheme or a structural predicate
on `C_q`. The instances lie in the carrier `C_q` of regular configurations by the typing, which is
the regularity of a scheme. -/
inductive PatternScheme (S : LangSignature.{u, v, w} Q) (q : Q) : Type (max u (v + 1) w)
  /-- a constructive scheme. -/
  | constructive (P : ConstructiveScheme S q)
  /-- a structural predicate on `C_q`. -/
  | structural (pred : Set (S.C q))

/-- Definition 101. `Inst(P)`: the instances of a scheme. -/
def PatternScheme.inst {S : LangSignature.{u, v, w} Q} {q : Q} : PatternScheme S q → Set (S.C q)
  | .constructive P => P.inst
  | .structural pred => pred

/-- Definition 101. A scheme is realizable if its set of instances is nonempty. -/
def PatternScheme.Realizable {S : LangSignature.{u, v, w} Q} {q : Q} (P : PatternScheme S q) :
    Prop :=
  P.inst.Nonempty

/-- Definition 101. A pattern of type `q`: a regular scheme with a nonempty set of instances
`Inst(P) ⊆ C_q`. -/
structure Pattern (S : LangSignature.{u, v, w} Q) (q : Q) where
  /-- the scheme. -/
  scheme : PatternScheme S q
  /-- the scheme is realizable. -/
  realizable : scheme.Realizable

/-- Definition 101. `Inst(P)` of a pattern. -/
def Pattern.inst {S : LangSignature.{u, v, w} Q} {q : Q} (P : Pattern S q) : Set (S.C q) :=
  P.scheme.inst

/-! ### Definition 103. Invariance of a pattern -/

/-- Definition 103. The set of instances of a pattern `P` is invariant under a group `G` acting on
the carriers (the action preserves types, since it acts on each `C_q`) if `h Inst(P) = Inst(P)`
for every `h ∈ G`. -/
def Pattern.InvariantUnder {S : LangSignature.{u, v, w} Q} {q : Q} (G : Type*) [Group G]
    [∀ q, MulAction G (S.C q)] (P : Pattern S q) : Prop :=
  ∀ h : G, (fun c => h • c) '' P.inst = P.inst

/-! ### Definition 105. Parameterized scheme -/

/-- Definition 105. A parameterized scheme `P = (e, H)` over the finite set `X` of typed
variables is the existing `P01.Scheme` on the set `Val(X)` of assignments: the expression is
the evaluation of `e` and `H ⊆ Val(X)` is the set of admissible assignments. For `X = ∅` the set
`Val(X)` has one element. The graph `G(P)` is `P01.Scheme.graph` and `Inst(P)` is
`P01.Scheme.instances`; Lemma `ConstructiveScheme.inst_eq_instances` shows that `Inst(P)` is
the projection of `G(P)` onto the result. -/
noncomputable def ConstructiveScheme.toScheme {S : LangSignature.{u, v, w} Q} {q : Q}
    (P : ConstructiveScheme S q) : P01.Scheme (Valuation S P.ty) (S.C q) :=
  ⟨fun u => P.e.eval u, P.H⟩

/-! ### Substitution of expressions into a scheme (used by Lemma 107) -/

/-- Substitution of the typed expressions `t x` for the variables `x` of an expression. -/
def SchemeExpr.subst {S : LangSignature.{u, v, w} Q} {X Y : Type v} {tx : X → Q} {ty : Y → Q}
    (t : ∀ x, SchemeExpr S ty (tx x)) : {q : Q} → SchemeExpr S tx q → SchemeExpr S ty q
  | _, .var x => t x
  | _, .gen g => .gen g
  | _, .app f args => .app f (fun i => SchemeExpr.subst t (args i))

/-- Lemma 107, the substitution into a scheme `P = (e, H)`. Each variable `x` of `P` is given a
typed expression `t x` over the common finite set `Y` of variables and a constraint `Hx x` on the
assignments of `Y`. The substituted scheme has the expression `e[t]` and admits an assignment `v`
of `Y` exactly when all `Hx x` hold at `v`, all `t x` are defined at `v` and the assignment
`u = (t x (v))_x` belongs to `H`. -/
def ConstructiveScheme.substitute {S : LangSignature.{u, v, w} Q} {q : Q}
    (P : ConstructiveScheme S q) {Y : Type v} (hY : Finite Y) (ty : Y → Q)
    (t : ∀ x : P.X, SchemeExpr S ty (P.ty x)) (Hx : P.X → Set (Valuation S ty)) :
    ConstructiveScheme S q where
  X := Y
  ty := ty
  finite := hY
  e := P.e.subst t
  H := {v | (∀ x, v ∈ Hx x) ∧ ∃ u ∈ P.H, ∀ x, (t x).eval v = some (u x)}

end LTIntRelease.LTInt.Ch2
