/- Definitions of Section 8.1 of the paper. The statements are in `Section01.lean`. -/
import LTIntRelease.Chapter02.Revised.Graded
import Mathlib.Data.Matrix.Mul

namespace LTIntRelease.LTInt.Ch8
open Finset P01 P01R
noncomputable section
universe u v w x y

/-! ### Definition 739. Semantic classes and quotient operations -/

/-- Definition 739. The syntactic and the semantic algebra of a language with one common
signature. `Q` is the set of types; a type may carry the shared roles, the world, the horizon
and the remaining semantic depth. `none` is the value "undefined". -/
structure LanguageAlgebra (Q : Type u) where
  /-- `X_q`: admissible parses of expressions of type `q`. -/
  Parse : Q → Type v
  /-- `C_q`: contents of type `q`. -/
  Content : Q → Type w
  /-- values of the observation of type `q`. -/
  Obs : Q → Type x
  /-- semantic constructors, partial operations on contents. -/
  sem : Signature.{u, w, y} Q Content
  /-- the observations `O_q`. -/
  obs : ∀ q, Content q → Obs q
  /-- the content map `d_q : X_q → C_q`. -/
  content : ∀ q, Parse q → Content q
  /-- the syntactic operation `f_X` that corresponds to the semantic constructor `f`. -/
  syn : ∀ {q : Q} (f : sem.Op q), (∀ i, Parse (sem.arg f i)) → Option (Parse q)
  /-- the compositional contract: on the domain of `f_X` the content of the result is the
  result of the semantic constructor on the contents of the operands. -/
  compositional : ∀ {q : Q} (f : sem.Op q) (p : ∀ i, Parse (sem.arg f i)) (z : Parse q),
    syn f p = some z → sem.run f (fun i => content _ (p i)) = some (content q z)

namespace LanguageAlgebra
variable {Q : Type u} (A : LanguageAlgebra.{u, v, w, x, y} Q)

/-- `L_q = C_q/≈_q`: the semantic classes of type `q`. -/
def SemClass (q : Q) : Type w := Quotient (contextEquiv_setoid A.sem A.obs q)

/-- The class `[c]` of a content. -/
def classOf (q : Q) (c : A.Content q) : A.SemClass q :=
  Quotient.mk (contextEquiv_setoid A.sem A.obs q) c

/-- The quotient operation `f̄` on semantic classes. -/
def quotientOp {q : Q} (f : A.sem.Op q) (s : ∀ i, A.SemClass (A.sem.arg f i)) :
    Option (A.SemClass q) :=
  (A.sem.run f (fun i => (s i).out)).map (A.classOf q)

/-- The first map `d̄_q(x) = [d_q(x)]`. -/
def firstMap (q : Q) (p : A.Parse q) : A.SemClass q := A.classOf q (A.content q p)

/-- The classes of k-equivalence for `k = n` (Definition 140). -/
def GradedClass (n : ℕ) (q : Q) : Type w :=
  Quotient (gradedSetoid A.sem A.obs n q)

/-- The class of a content under k-equivalence. -/
def gradedClassOf (n : ℕ) (q : Q) (c : A.Content q) : A.GradedClass n q :=
  Quotient.mk (gradedSetoid A.sem A.obs n q) c

end LanguageAlgebra

/-! ### Definition 742. Joint states of roles -/

/-- Strict totalization of a partial operation (Definition 134): the value is undefined when
an argument is undefined or the operation is undefined on the arguments. -/
def strictApply {n : ℕ} {D : Fin n → Type v} {B : Type w} (f : (∀ j, D j) → Option B)
    (a : ∀ j, Option (D j)) : Option B :=
  if h : ∀ j, (a j).isSome then f (fun j => (a j).get (h j)) else none

/-- A declared history of `length` steps over the roles `V`; the role `r` has the carrier
`C r`, and the undefined value is added to it by `Option`. Step `i` applies one constructor to
roles that are live before the step and adds its result as a new role. -/
structure JointHistory (V : Type u) [DecidableEq V] (C : V → Type v) where
  /-- number of steps. -/
  length : ℕ
  /-- the roles needed in the remainder of the history before step `i`. -/
  live : ℕ → Finset V
  /-- number of operands of the constructor of step `i`. -/
  arity : ℕ → ℕ
  /-- the operands of step `i`; one role may be used several times. -/
  operand : ∀ i, Fin (arity i) → V
  /-- the role of the result of step `i`. -/
  result : ℕ → V
  /-- the constructor of step `i`, a partial operation. -/
  op : ∀ i, (∀ j, C (operand i j)) → Option (C (result i))
  operand_live : ∀ i < length, ∀ j, operand i j ∈ live i
  /-- after step `i` nothing but the result is added. -/
  live_succ : ∀ i < length, live (i + 1) ⊆ insert (result i) (live i)
  /-- the result is a new role. -/
  result_fresh : ∀ i < length, ∀ k ≤ i, result i ∉ live k

namespace JointHistory
variable {V : Type u} [DecidableEq V] {C : V → Type v} (T : JointHistory V C)

/-- `X_i`: the joint states of the roles needed in the remainder of the history. -/
abbrev State (i : ℕ) : Type (max u v) := ∀ r : T.live i, Option (C r)

/-- The value of the role `r` in a joint state; `none` when the role is not live. -/
def value {i : ℕ} (s : T.State i) (r : V) : Option (C r) :=
  if h : r ∈ T.live i then s ⟨r, h⟩ else none

/-- `G_i`: the operation of step `i`. It applies the strict totalization of the constructor,
adds the result and keeps the roles that are still needed. -/
def step (i : ℕ) (s : T.State i) : T.State (i + 1) := fun r =>
  if h : T.result i = r.1 then
    h ▸ strictApply (T.op i) (fun j => T.value s (T.operand i j))
  else T.value s r.1

/-- `G_{i-1} ∘ ⋯ ∘ G_0`. -/
def compose : ∀ i, T.State 0 → T.State i
  | 0 => id
  | i + 1 => T.step i ∘ compose i

end JointHistory

/-! ### Proposition 743. Composition of joint semantic operations -/

/-- The matrix `B_i(y,x) = 1_{y = G_i(x)}` of a step operation. -/
def stepMatrix {X : Type u} {Y : Type v} [DecidableEq Y] (G : X → Y) : Matrix Y X ℝ :=
  fun y x => if y = G x then 1 else 0

/-- The product `K_{i-1} ⋯ K_0` of consecutive kernels. -/
def chainProduct {X : ℕ → Type u} [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    (K : ∀ i, Matrix (X (i + 1)) (X i) ℝ) : ∀ i, Matrix (X i) (X 0) ℝ
  | 0 => 1
  | i + 1 => K i * chainProduct K i

/-- A stochastic kernel written by columns: nonnegative, each column has sum one. -/
def IsStochastic {X : Type u} {Y : Type v} [Fintype Y] (K : Matrix Y X ℝ) : Prop :=
  (∀ y x, 0 ≤ K y x) ∧ ∀ x, ∑ y, K y x = 1

end
end LTIntRelease.LTInt.Ch8
