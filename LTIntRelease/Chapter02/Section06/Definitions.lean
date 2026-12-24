/- Chapter 2, Section 2.6 of the paper: "Equivalence, Distinguishability, and Admissibility of
Substitution". Definitions 134, 136. The statements are in `Section06.lean`. -/
import LTIntRelease.Chapter02.Core.Observation

namespace LTIntRelease.LTInt.Ch2
open P01
noncomputable section
universe u v w t z

variable {Q : Type u} {C : Q → Type v} {Y : Q → Type t}

/-! ### Definition 134. Contextual equivalence -/

/- Definition 134. A partial algebra with observations is a signature `S : P01.Signature Q C` (the
constructors are partial operations with the value `none` for "undefined") together with the
observations `O : ∀ q, C q → Y q`. The strict totalization is the type `Option (C q)` with `none`
for `⊥_q`; a totalized operation gives `none` if an argument is `none` or the original operation is
undefined, and the extended observation of `none` is `none`, different from every original value
(`Option.map (O q)`). The context of the paper is written below as it is: a finite typed expression
built from the totalized operations, with fixed admissible arguments and one occurrence of a hole. -/

/-- The strict totalization of a family of arguments: the family of values if every argument is
defined, and `⊥` (`none`) if at least one argument is `⊥`. -/
def strictArgs {I : Type*} {A : I → Type*} (x : ∀ i, Option (A i)) : Option (∀ i, A i) := by
  classical
  exact if h : ∀ i, (x i).isSome then some (fun i => (x i).get (h i)) else none

/-- Definition 134. A closed expression of type `q`, without a hole: it is built from fixed
admissible arguments (the elements of the carriers, `const`) and the operations of `S` (`app`). -/
inductive ClosedExpr (S : Signature.{u, v, w} Q C) : Q → Type (max u v w)
  /-- a fixed admissible argument. -/
  | const {q : Q} (c : C q) : ClosedExpr S q
  /-- an operation applied to closed expressions of the argument types. -/
  | app {q : Q} (f : S.Op q) (args : ∀ i : Fin (S.arity f), ClosedExpr S (S.arg f i)) :
      ClosedExpr S q

/-- Definition 134. The value of a closed expression in the strict totalization: the operations are
totalized, that is, an undefined argument or an undefined original operation gives `⊥` (`none`). -/
def ClosedExpr.eval {S : Signature.{u, v, w} Q C} : ∀ {q : Q}, ClosedExpr S q → Option (C q)
  | _, .const c => some c
  | _, .app f args =>
      (strictArgs (A := fun i => C (S.arg f i)) (fun i => (args i).eval)).bind (S.run f)

/-- Definition 134. A context `C[-]` with input `q` and output type `r`: a finite typed expression
built from the totalized operations and fixed admissible arguments with exactly one occurrence of a
hole. The identity context is `hole`; the expression `app f j side inner` applies the operation `f`
to the context `inner` at the position `j` of the hole and to the closed expressions `side i` at
all other positions `i`. The input of the context is the type `q` of the hole and its output type is
the type `r` of the value of the expression. -/
inductive HoleExpr (S : Signature.{u, v, w} Q C) (q : Q) : Q → Type (max u v w)
  /-- the hole itself, the identity context. -/
  | hole : HoleExpr S q q
  /-- an operation `f` whose argument at the position `j` is a context and whose other arguments
  are closed expressions. -/
  | app {r : Q} (f : S.Op r) (j : Fin (S.arity f))
      (side : ∀ i, j ≠ i → ClosedExpr S (S.arg f i))
      (inner : HoleExpr S q (S.arg f j)) : HoleExpr S q r

/-- The family of arguments of an operation with the value `y` at the position `j` of the hole and
the values `side i` at the other positions `i`. -/
def fillArg {n : ℕ} {A : Fin n → Type*} (j : Fin n) (y : Option (A j))
    (side : ∀ i, j ≠ i → Option (A i)) : ∀ i, Option (A i) :=
  fun i => if h : j = i then h ▸ y else side i h

/-- Definition 134. The value `C[a]` of a context when `a` is substituted into the hole, in the
strict totalization: `⊥` (`none`) can be substituted, and an undefined argument or an undefined
original operation gives `⊥`. -/
def HoleExpr.eval {S : Signature.{u, v, w} Q C} {q : Q} :
    ∀ {r : Q}, HoleExpr S q r → Option (C q) → Option (C r)
  | _, .hole, x => x
  | _, .app f j side inner, x =>
      (strictArgs (fillArg (A := fun i => C (S.arg f i)) j (inner.eval x)
        (fun i h => (side i h).eval))).bind (S.run f)

/-- Definition 134. Contextual equivalence `a ≈_q b` for `a, b` in the extended carrier of type `q`
(for `a, b ∈ C_q` take `some a`, `some b`): for every context `C[-]` with input `q` and output type
`t` the values of the extended observation `O_t` on `C[a]` and `C[b]` are equal. By
`contextualEquiv_iff` in `Section06/Lemmas.lean` (Remark 142) this is `P01.ContextEquiv`. -/
def ContextualEquiv (S : Signature.{u, v, w} Q C) (O : ∀ q, C q → Y q) (q : Q)
    (a b : Option (C q)) : Prop :=
  ∀ (t : Q) (D : HoleExpr S q t), (D.eval a).map (O t) = (D.eval b).map (O t)

/-! ### Definition 136. Strong congruence -/

/- Definition 136: `P01.StrongCongruence` in `Chapter02/Core/Observation.lean` (a family of
equivalences such that for each constructor and arguments related componentwise the results are both
defined or both undefined, and related when defined; `P01.LiftRel` expresses "both undefined, or
both defined and related"). The second notion of the definition is the following. -/

/-- Definition 136. A family `θ` is contained in the kernel of the observations if
`θ_q ⊆ ker O_q` for all `q`. -/
def ContainedInKernel (O : ∀ q, C q → Y q) (θ : ∀ q, C q → C q → Prop) : Prop :=
  ∀ q (a b : C q), θ q a b → O q a = O q b

/-! ### Notions of Theorems 137 and 138 -/

/-- The class `[a]` of an element `a : C q` under the contextual equivalence `≈_q`
(the quotient map `π_q`). -/
def classOf (S : Signature.{u, v, w} Q C) (O : ∀ q, C q → Y q) (q : Q) (a : C q) :
    Quotient (contextEquiv_setoid S O q) :=
  Quotient.mk (contextEquiv_setoid S O q) a

/-- The partial operation `f̄` induced on the classes (Theorem 137, item 4): apply `f` to
representatives and take the class of the result. By Theorem 137 it does not depend on the choice of
representatives. -/
def classOp (S : Signature.{u, v, w} Q C) (O : ∀ q, C q → Y q) {q : Q} (f : S.Op q)
    (s : ∀ i, Quotient (contextEquiv_setoid S O (S.arg f i))) :
    Option (Quotient (contextEquiv_setoid S O q)) :=
  (S.run f (fun i => (s i).out)).map (classOf S O q)

/-- The observation induced on the classes (Theorem 137, item 4): the observation of a
representative. By Theorem 137 it does not depend on the choice of the representative. -/
def classObs (S : Signature.{u, v, w} Q C) (O : ∀ q, C q → Y q) (q : Q)
    (l : Quotient (contextEquiv_setoid S O q)) : Y q :=
  O q l.out

/-- The notion used in Theorem 138. All contextual observations are determined by the
representation `h : C q → H`: for every context `D` with input `q` there is a function of the value
of `h` that gives the observation of `D` on each element. -/
def ObservationsDetermined (S : Signature.{u, v, w} Q C) (O : ∀ q, C q → Y q) {q : Q}
    {H : Type z} (h : C q → H) : Prop :=
  ∀ r (D : Option (C q) → Option (C r)), IsContext S q r D →
    ∃ φ : H → Option (Y r), ∀ a, (D (some a)).map (O r) = φ (h a)

end

end LTIntRelease.LTInt.Ch2
