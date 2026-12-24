/- Chapter 2, Section 2.7 of the paper: "Transfer of k-Equivalence and Finite Systems of Contexts".
Definitions 140, 146, 149, 151. The statements are in `Section07.lean`. -/
import LTIntRelease.Chapter02.Revised.Graded
import LTIntRelease.Chapter02.Section05.Definitions
import LTIntRelease.Chapter02.Section06.Definitions

namespace LTIntRelease.LTInt.Ch2
open P01 P01R
noncomputable section
universe u v w t z

variable {Q : Type u} {C : Q → Type v} {Y : Q → Type t}

/-! ### Definition 140. Elementary context, depth, and k-equivalence -/

/- Definition 140: `P01R.IsContextN` and `P01R.GradedRec` in `Chapter02/Revised/Graded.lean`.
`IsContextN S q r D n` says that `D : Option (C q) → Option (C r)` is a composition of `n` elementary
contexts `f(c₁, …, -, …, c_m)` (`P01.frame`); the elementary contexts with input `q` are the
contexts of depth `1`, and the identity context is the context of depth `0`. `GradedRec S O r q a b`
is the `k`-equivalence `a ≈^r_q b` on the extended carriers (`Option (C q)`), defined by the
recursion `a ≈^0 b ⟺ O_q a = O_q b` and `a ≈^{r+1} b ⟺ a ≈^r b ∧ ∀ E ∈ 𝓔_q, E[a] ≈^r E[b]`. -/

/-! ### Definition 146. System of contexts and its equivalence -/

/- Definition 146: `P01R.ContextSystem` and `P01R.KEquiv` in `Chapter02/Revised/Graded.lean`.
`K : ContextSystem S` is a family of contexts `K.K q r D` (all contexts of the family with input `q`
and output type `r`) that contains the identity context; `KEquiv S O K q a b` is the equivalence
`a ≈^K_q b` on the extended carrier. The sufficiency of the system is the following. -/

/-- Definition 146. A system of contexts `K` is sufficient if `≈^K_q = ≈_q` on `C_q` for all `q`. -/
def SufficientSystem (S : Signature.{u, v, w} Q C) (O : ∀ q, C q → Y q)
    (K : ContextSystem S) : Prop :=
  ∀ q (a b : C q), KEquiv S O K q (some a) (some b) ↔ ContextEquiv S O q (some a) (some b)

/-- Definition 146 with the contexts of the paper: a family of sets `𝒦_q` of expressions with one hole
(Definition 134) that contain the identity context. Identically undefined contexts are permitted. -/
structure ExprContextSystem (S : Signature.{u, v, w} Q C) where
  /-- `K q t D`: the context `D` with input `q` and output type `t` belongs to the system. -/
  K : ∀ q t, HoleExpr S q t → Prop
  has_id : ∀ q, K q q .hole

/-- Definition 146. The equivalence `a ≈^𝒦_q b` on the extended carrier: `O_t(C[a]) = O_t(C[b])` for
all contexts `C` of the system with input `q`. -/
def ExprContextSystem.Equiv {S : Signature.{u, v, w} Q C} (K : ExprContextSystem S)
    (O : ∀ q, C q → Y q) (q : Q) (a b : Option (C q)) : Prop :=
  ∀ (t : Q) (D : HoleExpr S q t), K.K q t D → (D.eval a).map (O t) = (D.eval b).map (O t)

/-- A single check of item 1 of Theorem 147: an elementary context, given by a constructor `op`, the
position `hole` of the hole and the fixed arguments `fixed` (the entry at `hole` is not used), and
two arguments `left`, `right` to put into the hole. The type of all checks is finite when the types,
the carriers and the constructors are finite. -/
structure ElementaryTest (S : Signature.{u, v, w} Q C) where
  /-- the output type of the elementary context. -/
  out : Q
  /-- the constructor `f`. -/
  op : S.Op out
  /-- the position `i` of the hole. -/
  hole : Fin (S.arity op)
  /-- the fixed arguments. -/
  fixed : ∀ i, C (S.arg op i)
  /-- the first element put into the hole. -/
  left : C (S.arg op hole)
  /-- the second element put into the hole. -/
  right : C (S.arg op hole)

/-- The check of an `ElementaryTest` for a system `K`: if `left ≈^K right` then
`E[left] ≈^K E[right]`, where `E = f(c₁, …, -, …, c_m)`. -/
def ElementaryTest.Holds {S : Signature.{u, v, w} Q C} (O : ∀ q, C q → Y q)
    (K : ContextSystem S) (τ : ElementaryTest S) : Prop :=
  KEquiv S O K (S.arg τ.op τ.hole) (some τ.left) (some τ.right) →
    KEquiv S O K τ.out (S.run τ.op (replaceArg τ.fixed τ.hole τ.left))
      (S.run τ.op (replaceArg τ.fixed τ.hole τ.right))

/-! ### Definition 149. Quotient structure of language and its covered part -/

/-- Definition 149. The quotient structure `L = A/≈` of the partial algebra with observations
`A = (C, S, O)` has the carriers `L_q = C_q/≈_q` (`Quotient (contextEquiv_setoid S O q)`), the
induced partial operations `classOp` (Theorem 137) as the signature below, and the induced
observations `classObs`. -/
def quotientSignature (S : Signature.{u, v, w} Q C) (O : ∀ q, C q → Y q) :
    Signature.{u, v, w} Q (fun q => Quotient (contextEquiv_setoid S O q)) where
  Op := S.Op
  arity := S.arity
  arg := S.arg
  run := fun f s => classOp S O f s

/- Definition 149, signature of an element: `P01R.signature` in `Chapter02/Revised/Graded.lean`.
For a system of contexts `K`, `signature S O K a` is the tuple `P_q(a) = (O_t(C[a]))_{C ∈ K_q}`;
for a sufficient system (`SufficientSystem`) equality of signatures is contextual equivalence
(`P01R.signature_eq_iff`). -/

/-- Definition 149. The covered part of the quotient structure for a family of reached objects
`reach q ⊆ C_q`: `L^cov_q = {[a] : a ∈ A^reach_q}`. -/
def coveredPart (S : Signature.{u, v, w} Q C) (O : ∀ q, C q → Y q) (reach : ∀ q, Set (C q))
    (q : Q) : Set (Quotient (contextEquiv_setoid S O q)) :=
  classOf S O q '' reach q

/-! ### Definition 151. Semantic unit -/

/-- Definition 151. The semantic units of an expression system `E` with observations `O` on the
contents: the algebra of contents has the carriers `S_q` and the semantic constructors as
operations; a semantic unit is a pair `(q, [s])` of a type `q` and the class `[s]` of a content `s`
of type `q` under the contextual equivalence of Definition 134. For a fixed type the class `[s]` is
the value of the unit. -/
def SemanticUnit {Alph : Type*} {World : Type*} {UseCtx : Type*}
    (E : ExpressionSystem Q Alph World UseCtx) {Yo : Q → Type t}
    (O : ∀ q, E.S q → Yo q) : Type _ :=
  Σ q : Q, Quotient (contextEquiv_setoid E.sem O q)

namespace ExpressionSystem
variable {Alph : Type*} {World : Type*} {UseCtx : Type*}
  (E : ExpressionSystem Q Alph World UseCtx) {Yo : Q → Type t} (O : ∀ q, E.S q → Yo q)

/-- Definition 151. The value `φ_q(c) = [d_q(c)]` of the unit that the parse `c` expresses. -/
def valueOf (q : Q) (c : E.X q) : Quotient (contextEquiv_setoid E.sem O q) :=
  classOf E.sem O q (E.d q c)

/-- Definition 151. The unit `(q, [d_q(c)])` that the parse `c ∈ X_q` expresses. -/
def expressedUnit {q : Q} (c : E.X q) : SemanticUnit E O :=
  ⟨q, E.valueOf O q c⟩

/-- Definition 151. The parse `c` expresses the unit `u`. -/
def Expresses {q : Q} (c : E.X q) (u : SemanticUnit E O) : Prop :=
  u = E.expressedUnit O c

end ExpressionSystem

end

end LTIntRelease.LTInt.Ch2
