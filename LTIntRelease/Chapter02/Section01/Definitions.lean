/- Definitions of Section 2.1 of the paper: "Generators, Bonds, and Regular Configurations".
Definitions 98 and 99. The numbered results of this section are in `Section01.lean`.

The existing vocabulary `P01.Signature` (types, finite arities, partial constructors on carriers)
is the part of Definition 98 that concerns constructors. The generators, the bond types, the
places of binding and the regularity constraints are added here, and the carrier is the set of
regular configurations of Definition 99. -/
import LTIntRelease.Chapter02.Core.Patterns

namespace LTIntRelease.LTInt.Ch2
universe u v w

/-! ### Definition 98. Signature and constructors -/

/-- Definition 98, the data of the generators and of the bonds. For every type `q` there is a
set `Gen q` of elementary generators `G_q`; there are bond types `Bond` and for each bond type its
arity (Definition 99: bonds may have arity greater than two); for each generator there are the
places `Place g` where it is bound. `Role` is the set of names of roles and `Param` the set of
parameters of external binding places (Definition 99). -/
structure Vocabulary (Q : Type u) where
  /-- `G_q`: the elementary generators of type `q`. -/
  Gen : Q → Type v
  /-- the types of bonds. -/
  Bond : Type v
  /-- the arity of a bond type. -/
  bondArity : Bond → ℕ
  /-- the places where the generator `g` is bound. -/
  Place : {q : Q} → Gen q → Type v
  /-- the names of roles. -/
  Role : Type v
  /-- the parameters of external binding places. -/
  Param : Type v

/-! ### Definition 99. Regular configuration -/

/-- Definition 99, the data of a configuration before the regularity check. The occurrences
(separate uses of generators) are `Fin n`; the label of an occurrence is the generator that it
uses; every occurrence has a named role; a bond is a typed relation: its bond type and the
tuple of (occurrence, place) pairs that it binds; an external binding place is a pair
(occurrence, place) with a parameter. `type` is the type `q` of the configuration. -/
structure RawConfig {Q : Type u} (V : Vocabulary.{u, v} Q) where
  /-- the type of the configuration. -/
  type : Q
  /-- the number of occurrences. -/
  n : ℕ
  /-- the label of an occurrence: the generator used. -/
  label : Fin n → Σ q, V.Gen q
  /-- the named role of an occurrence. -/
  role : Fin n → V.Role
  /-- the number of bonds. -/
  nb : ℕ
  /-- the type of a bond. -/
  bondType : Fin nb → V.Bond
  /-- the occurrences and places bound by a bond, one for each of its argument places. -/
  bondEnd : (b : Fin nb) → Fin (V.bondArity (bondType b)) → Σ o : Fin n, V.Place (label o).2
  /-- the number of external binding places. -/
  ne : ℕ
  /-- the occurrence and place of an external binding place. -/
  extPlace : Fin ne → Σ o : Fin n, V.Place (label o).2
  /-- the parameter of an external binding place. -/
  extParam : Fin ne → V.Param

/-- Definition 99. The external interface of a configuration: the external binding places
together with their parameters. -/
def RawConfig.externalInterface {Q : Type u} {V : Vocabulary.{u, v} Q} (c : RawConfig V) :
    Fin c.ne → (Σ o : Fin c.n, V.Place (c.label o).2) × V.Param :=
  fun k => (c.extPlace k, c.extParam k)

/-- Definition 99. An end of a bond, as seen by local regularity: the role of the occurrence
that the bond binds, its label (the generator used) and the place of the generator where the bond
is bound. -/
abbrev Vocabulary.BondEnd {Q : Type u} (V : Vocabulary.{u, v} Q) : Type (max u v) :=
  V.Role × Σ g : (Σ q, V.Gen q), V.Place g.2

/-- Definition 99. The ends of the bond `b` of a configuration: for each argument place of the
bond, the role, the label and the binding place of the occurrence bound there. -/
def RawConfig.bondEnds {Q : Type u} {V : Vocabulary.{u, v} Q} (c : RawConfig V) (b : Fin c.nb) :
    Fin (V.bondArity (c.bondType b)) → V.BondEnd :=
  fun k => (c.role (c.bondEnd b k).1, ⟨c.label (c.bondEnd b k).1, (c.bondEnd b k).2⟩)

/-- Definition 99. The regularity constraints: local regularity decides the admissibility of
an individual bond, and sees only the type of the bond and its ends (not the rest of the
configuration); global regularity decides the admissibility of the configuration as a whole,
including the consistency of shared parameters. -/
structure Regularity {Q : Type u} (V : Vocabulary.{u, v} Q) where
  /-- local regularity of a bond: it depends on the bond type and the ends of the bond only. -/
  localRegular : (β : V.Bond) → (Fin (V.bondArity β) → V.BondEnd) → Prop
  /-- global regularity of the configuration. -/
  globalRegular : RawConfig V → Prop

/-- Definition 99. A configuration is regular if all its bonds are locally regular and it is
globally regular. -/
def Regularity.Regular {Q : Type u} {V : Vocabulary.{u, v} Q} (R : Regularity V)
    (c : RawConfig V) : Prop :=
  (∀ b, R.localRegular (c.bondType b) (c.bondEnds b)) ∧ R.globalRegular c

/-- Definition 99. The carrier `C_q`: the regular configurations of type `q`. -/
def Regularity.Carrier {Q : Type u} {V : Vocabulary.{u, v} Q} (R : Regularity V) (q : Q) :
    Type (max u v) :=
  {c : RawConfig V // c.type = q ∧ R.Regular c}

/-- Definition 98. A signature of an algebra of language: the generators, bond types and places
(`vocab`), the regularity constraints that define the carriers `C_q` (`reg`), and the family of
constructors `F` as a `P01.Signature` over these carriers (`ctor`; the partial function
`f : C_{q_1} × ⋯ × C_{q_m} ⇀ C_q` is `ctor.run f`, and `ctor.arity`, `ctor.arg` give the list of
argument types). `elem g` is the elementary configuration of a single occurrence of the
elementary generator `g` (the field `elem_spec`: one occurrence labelled by `g`, no bonds), and
the nullary constructors belong to the elementary generators (the field `nullary_elem`: every value
of a nullary constructor is `elem g` for some generator `g`). -/
structure LangSignature (Q : Type u) where
  /-- generators, bond types, places, roles and parameters. -/
  vocab : Vocabulary.{u, v} Q
  /-- the regularity constraints. -/
  reg : Regularity vocab
  /-- the constructors, partial functions on the carriers. -/
  ctor : P01.Signature.{u, max u v, w} Q reg.Carrier
  /-- the elementary configuration formed by an elementary generator. -/
  elem : {q : Q} → vocab.Gen q → reg.Carrier q
  /-- the elementary configuration of `g` consists of one occurrence, labelled by `g`, and has
  no bonds. -/
  elem_spec : ∀ {q : Q} (g : vocab.Gen q),
    (elem g).1.n = 1 ∧ (elem g).1.nb = 0 ∧ ∀ o, (elem g).1.label o = ⟨q, g⟩
  /-- nullary constructors belong to the elementary generators: a value of a constructor without
  arguments is the elementary configuration of a generator. -/
  nullary_elem : ∀ {q : Q} (f : ctor.Op q) (a : ∀ i, reg.Carrier (ctor.arg f i))
    (x : reg.Carrier q), ctor.arity f = 0 → ctor.run f a = some x →
      ∃ g : vocab.Gen q, x = elem g

/-- Definition 98. The carrier `C_q` of the signature. -/
abbrev LangSignature.C {Q : Type u} (S : LangSignature.{u, v, w} Q) (q : Q) :
    Type (max u v) :=
  S.reg.Carrier q

/-- Definition 98. `Dom(f)`: the set of admissible argument tuples of a constructor, that is the
domain of definition of the partial function `f`. It is defined for every `P01.Signature`. -/
def ctorDom {Q : Type u} {C : Q → Type v} (S : P01.Signature.{u, v, w} Q C) {q : Q}
    (f : S.Op q) : Set (∀ i, C (S.arg f i)) :=
  {a | ∃ x, S.run f a = some x}

end LTIntRelease.LTInt.Ch2
