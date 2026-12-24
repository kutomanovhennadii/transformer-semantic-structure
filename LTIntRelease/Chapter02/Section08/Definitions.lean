/- Chapter 2, Section 2.8 of the paper: "Composite Regularities and Closure of Semantic Operations".
Definitions 154, 157. The statements are in `Section08.lean`. -/
import LTIntRelease.Chapter02.Core.Language

namespace LTIntRelease.LTInt.Ch2
open P01
noncomputable section
universe u v b e x

/-! ### Definition 154. Semantic operation and correctness of inference -/

/-- Definition 154. A semantic operation `R : S_{q₁} × ⋯ × S_{q_m} ⇀ S_q` is a partial function with
a given domain of definition: `R a = none` outside the domain. A semantic constructor `f` of a
signature `S` is the semantic operation `fun a => S.run f a` (with `qs = S.arg f`). -/
abbrev SemanticOperation {Q : Type u} (S : Q → Type v) {m : ℕ} (qs : Fin m → Q) (q : Q) :=
  (∀ i, S (qs i)) → Option (S q)

/-- Definition 154. The truth data of the propositions: the types `q` whose contents are
propositions (`IsProp q`) and the predicate `True_W(p)` of the truth of a proposition `p` in a
world `W`. The predicate is given only for propositions: it takes a proof that the type is
propositional, so that no value of it outside the propositions is available. -/
structure TruthData {Q : Type u} (S : Q → Type v) (World : Type b) where
  /-- the types whose contents are propositions. -/
  IsProp : Q → Prop
  /-- `True_W(p)`: the truth of a proposition `p` of a propositional type in a world `W`. -/
  True : World → ∀ q, IsProp q → S q → Prop

/-- Definition 154. All propositional premises of the arguments `a` are true in the world `W`:
the truth of the argument `a i` is required exactly for the indices `i` with a propositional type. -/
def TruthData.PremisesTrue {Q : Type u} {S : Q → Type v} {World : Type b}
    (T : TruthData S World) (W : World) {m : ℕ} {qs : Fin m → Q} (a : ∀ i, S (qs i)) : Prop :=
  ∀ (i : Fin m) (h : T.IsProp (qs i)), T.True W (qs i) h (a i)

/-- Definition 154. A semantic operation `R` is correct under the declared conditions `declared` of
the world and of applicability (a condition on the world together with the arguments) if the
definedness of `R` on the arguments, the truth of all propositional premises and the fulfillment of
the `additional` conditions imply the `conclusion` on the result. The conclusion is the truth of the
result for an inference (`CorrectInference`) and the denotational contract for object and
relational operations (`SatisfiesContract`). -/
def CorrectOperation {Q : Type u} {S : Q → Type v} {World : Type b} {m : ℕ} {qs : Fin m → Q}
    {q : Q} (T : TruthData S World) (R : SemanticOperation S qs q)
    (declared additional : World → (∀ i, S (qs i)) → Prop)
    (conclusion : World → (∀ i, S (qs i)) → S q → Prop) : Prop :=
  ∀ (W : World) (a : ∀ i, S (qs i)) (r : S q),
    R a = some r → declared W a → T.PremisesTrue W a → additional W a → conclusion W a r

/-- Definition 154. An inference whose result type `q` is propositional (`hq`) is correct under the
declared conditions of the world and of applicability if the definedness of the operation, the
truth of all propositional premises and the fulfillment of the additional conditions imply the
truth of the propositional result. -/
def CorrectInference {Q : Type u} {S : Q → Type v} {World : Type b} {m : ℕ} {qs : Fin m → Q}
    {q : Q} (T : TruthData S World) (hq : T.IsProp q) (R : SemanticOperation S qs q)
    (declared additional : World → (∀ i, S (qs i)) → Prop) : Prop :=
  CorrectOperation T R declared additional (fun W _ r => T.True W q hq r)

/-- Definition 154. For an object or relational operation a denotational contract is specified
instead of the truth of the result: a requirement `contract W a` on the denotation `den W q r` of
the result `r` (`den` is the denotation of Definition 128). The operation satisfies the contract
under the declared conditions of the world and of applicability if the definedness of the operation,
the truth of all propositional premises and the fulfillment of the additional conditions imply the
contract for the denotation of the result. -/
def SatisfiesContract {Q : Type u} {S : Q → Type v} {World : Type b} {m : ℕ} {qs : Fin m → Q}
    {q : Q} {Y : World → Q → Type x} (den : ∀ (W : World) (q : Q), S q → Y W q)
    (T : TruthData S World) (R : SemanticOperation S qs q)
    (declared additional : World → (∀ i, S (qs i)) → Prop)
    (contract : ∀ W : World, (∀ i, S (qs i)) → Y W q → Prop) : Prop :=
  CorrectOperation T R declared additional (fun W a r => contract W a (den W q r))

/-! ### Definition 157. Description of a law -/

/-- Definition 157 (the language of formal expressions). `Name` is the set of names of relations.
`Expr` is the set of formal expressions in terms of relations; `names e` is the set of names of the
relations that occur in the expression `e`; the relation that `e` denotes on a set of objects `U` is
computed from the relations on `U` assigned to names (`denote`). The denotation receives the set of
objects and the relations of the names, but not the world. It depends only on the relations of the
names that occur in `e` (`denote_congr`) and does not change under a renaming of the objects
(`denote_equiv`), so an expression contains no relation other than the named ones. -/
structure RelationExprs (Name : Type e) where
  /-- the formal expressions in terms of relations. -/
  Expr : Type v
  /-- the names of the relations that occur in an expression. -/
  names : Expr → Set Name
  /-- the relation denoted by an expression on the set of objects `U`, given the relation of each
  name. -/
  denote : ∀ {U : Type u}, (Name → U → U → Prop) → Expr → U → U → Prop
  /-- the denotation depends only on the relations of the names that occur in the expression. -/
  denote_congr : ∀ {U : Type u} (I I' : Name → U → U → Prop) (e : Expr),
    (∀ n ∈ names e, I n = I' n) → denote I e = denote I' e
  /-- the denotation does not change under a renaming `σ` of the objects. -/
  denote_equiv : ∀ {U U' : Type u} (σ : U ≃ U') (I : Name → U → U → Prop) (e : Expr) (a b : U),
    denote (fun n x y => I n (σ.symm x) (σ.symm y)) e (σ a) (σ b) ↔ denote I e a b

/-- Definition 157. A description of a law is a structured linguistic object that contains the name
of the relation being defined and a formal expression in terms of other relations: the defined
name does not occur among the names of the expression (`other`). -/
structure LawDescription {Name : Type e} (L : RelationExprs.{u, v, e} Name) where
  /-- the name of the relation being defined. -/
  name : Name
  /-- the formal expression in terms of other relations. -/
  body : L.Expr
  /-- the expression is in terms of other relations: the defined name does not occur in it. -/
  other : name ∉ L.names body

/-- Definition 157. Each world `W` has its own objects `Obj W`. The truth of a description of a law
in a world `W` is the equality of the corresponding relations in the world: the relation
`named W D.name` that the world assigns to the defined name equals the relation that the expression
`D.body` denotes through the relations `named W` assigned to the names. -/
def LawDescription.IsTrue {Name : Type e} {World : Type b} {Obj : World → Type u}
    {L : RelationExprs.{u, v, e} Name}
    (named : ∀ W : World, Name → Obj W → Obj W → Prop) (D : LawDescription L) (W : World) : Prop :=
  named W D.name = L.denote (named W) D.body

end

end LTIntRelease.LTInt.Ch2
