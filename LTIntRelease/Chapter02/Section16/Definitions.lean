/- Chapter 2, Section 2.16 of the paper: "A Constructive Multilevel Speech Class".
Definitions 213, 214, 216 and 220. The statements are in `Section16.lean`.

The carriers, the worlds, the denotations, the truth formulas, the lexicon, the rules of the grammar
(`P01.Tok`, `P01.NT`, `P01.Rule`), the canonical strings and the semantic operations are the objects
of `Chapter02/Core/Language.lean` and `Chapter02/Core/Grammar.lean`. The definitions below put the
paper's data around them (Definition 213), add the denotation of all nonterminals (Definition 214),
the rule trees with the attributes that the rules compute (Definition 216), and the operations as
semantic operations in the sense of Definition 154 (Definition 220). -/
import LTIntRelease.Chapter02.Core.Grammar
import LTIntRelease.Chapter02.Section05.Definitions
import LTIntRelease.Chapter02.Section08.Definitions

namespace LTIntRelease.LTInt.Ch2
open P01
noncomputable section

/-! ### Definition 213. Carriers of the speech class -/

/-- Definition 213. The data of the speech class: a finite set `U` of objects with `|U| ≥ 4`, a finite
nonempty set `B` of names of basic binary relations with a distinguished name `E ∈ B` (immediate
succession; `E : B` also says that `B` is nonempty), and the integers `J, K, D ≥ 3`: the largest depth
of an object description, the largest length of a composition of relations and the largest number of
distinct members of a conjunction. The additional relation name `r ∉ B` is the constructor `unknown`
of `P01.RelExpr`, which is distinct from every name in `B`. -/
structure SpeechClass (U B : Type) where
  /-- `U` is finite. -/
  finite_U : Finite U
  /-- `|U| ≥ 4`. -/
  four_le_card : 4 ≤ Nat.card U
  /-- `B` is finite. -/
  finite_B : Finite B
  /-- the distinguished name `E ∈ B`, immediate succession. -/
  E : B
  /-- the largest depth of an object description. -/
  J : ℕ
  /-- the largest length of a composition of relations. -/
  K : ℕ
  /-- the largest number of distinct members of a conjunction. -/
  D : ℕ
  /-- `J ≥ 3`. -/
  three_le_J : 3 ≤ J
  /-- `K ≥ 3`. -/
  three_le_K : 3 ≤ K
  /-- `D ≥ 3`. -/
  three_le_D : 3 ≤ D

namespace SpeechClass
variable {U B : Type} (Cl : SpeechClass U B)

theorem one_le_K : 1 ≤ Cl.K := by have := Cl.three_le_K; omega

theorem one_le_D : 1 ≤ Cl.D := by have := Cl.three_le_D; omega

/-- Definition 213. The object descriptions `T = U × B_±^{≤J}`: an object `a` and a word of at most
`J` pairs `(b, ±)`; the sign `+` is `true` and the sign `-` is `false`. A named object `a` is the
pair `(a, ε)` (`P01.namedObj`). -/
abbrev T : Type := ObjExpr U B Cl.J

/-- Definition 213. The names and formal composite relations `R = B ⊔ {r} ⊔ B^{2..K}`: a basic name
(`base`), the additional name `r` (`unknown`) and a word of length `2..K` (`composite`). -/
abbrev R : Type := RelExpr B Cl.K

/-- Definition 213. The propositions `P = T × R × T`. -/
abbrev P : Type := Atom U B Cl.J Cl.K

/-- Definition 213. The conjunctions `C = {A ⊆ P : 1 ≤ |A| ≤ D}`. -/
abbrev C : Type := Conj U B Cl.J Cl.K Cl.D

/-- Definition 213. The law descriptions `L = {r} × B^{2..K}`. The first component is always `r`, so
a law description `(r, w)` is represented by the word `w` of length `2..K`. -/
abbrev L : Type := Law B Cl.K

/-- Definition 213. The semantic carrier `S = T ⊔ R ⊔ P ⊔ C ⊔ L`, a tagged union. -/
abbrev S : Type := Content U B Cl.J Cl.K Cl.D

end SpeechClass

/-! ### Definition 214. World, denotation, and truth -/

/- Definition 214: the world `P01.World` (the relations `E_b` and `E_r`), the denotation of object
descriptions `P01.denObj`, of relations `P01.denRel` (with the words `E_w = P01.wordDen`), and the
truth `P01.TrueAtom`, `P01.TrueConj`, `P01.TrueLaw` in `Chapter02/Core/Language.lean`. Below the
denotation is extended to all nonterminals of the grammar. -/

/-- The nonterminals of the grammar: the five main ones NP, REL, PROP, CONJ, LAW, which correspond to
the carriers `T, R, P, C, L`, and the auxiliary ones NAME, BASE, UNKNOWN, WORD (Definition 216). -/
inductive Cat
  | name | base | unknown | np | word | rel | prop | conj | law
  deriving DecidableEq

/-- The carrier of the attributes of a nonterminal: NAME the objects `U` (the object `a` stands for
the name `(a, ε)`), BASE the set `B`, UNKNOWN the single name `r`, NP the set `T`, WORD the words
`B^{1..K}`, and REL, PROP, CONJ, LAW the carriers `R, P, C, L`. -/
@[reducible] def SpeechClass.Carrier {U B : Type} (Cl : SpeechClass U B) : Cat → Type
  | .name => U
  | .base => B
  | .unknown => PUnit
  | .np => Cl.T
  | .word => Word B Cl.K
  | .rel => Cl.R
  | .prop => Cl.P
  | .conj => Cl.C
  | .law => Cl.L

/-- The carrier of the denotations of a nonterminal: a set of objects for NAME and NP, a binary
relation for BASE, UNKNOWN, WORD and REL, a truth value for PROP, CONJ and LAW. -/
@[reducible] def Den (U : Type) : Cat → Type
  | .name => Set U
  | .base => U → U → Prop
  | .unknown => U → U → Prop
  | .np => Set U
  | .word => U → U → Prop
  | .rel => U → U → Prop
  | .prop => Prop
  | .conj => Prop
  | .law => Prop

/-- Definition 214. The denotation of an attribute in a world `W`. The denotation of a name `a` is
`{a}`, of a basic name `b` the relation `E_b`, of `r` the relation `E_r`, of an object description
`den_W(t)`, of a word `w` the relation `E_w`, and of a relation of `R` the relation `den_W(ρ)`. The
denotation of a proposition, a conjunction and a law description is their truth `True_W`. -/
def SpeechClass.den {U B : Type} (Cl : SpeechClass U B) (W : World U B) :
    (q : Cat) → Cl.Carrier q → Den U q
  | .name, a => {a}
  | .base, b => W.base b
  | .unknown, _ => W.unknown
  | .np, t => denObj W t
  | .word, w => wordDen W w.val
  | .rel, r => denRel W r
  | .prop, p => TrueAtom W p
  | .conj, c => TrueConj W c
  | .law, l => TrueLaw W l

/-! ### Definition 216. Grammar of the speech class -/

/- Definition 216: the lexicon and the alphabet are `P01.Tok` (the words `n_a`, `n'_a`, `n_*`, `l_b`,
`l_r` and the service words, each a separate terminal); the main and auxiliary nonterminals are
`Cat` (and `P01.NT` with an attribute); the rules are `P01.Rule` (below `SpeechGrammar.rule`); the
input is a `List (Tok U B)`. -/

/-- Definition 216. The speech class together with the two distinct names `A, D` that the special
lexeme `n_*` denotes. -/
structure SpeechGrammar (U B : Type) extends SpeechClass U B where
  /-- the name `A` denoted by `n_*`. -/
  nameA : U
  /-- the name `D` denoted by `n_*`. -/
  nameD : U
  /-- `A` and `D` are distinct. -/
  nameA_ne_nameD : nameA ≠ nameD

/-- Definition 216. A rule tree: a tree of applications of the rules of the grammar, with the
nonterminal of its root as an index. The constructors are the rules NAME, BASE, UNKNOWN, NP, WORD, REL,
PROP, CONJ and LAW of Appendix "The Complete List of Rules"; the constructors with a `Bool` give the
direct and the inverse forms (`positive` is the sign `+`). The leaves `base` and `unknown` are the
lexemes `l_b` and `l_r`. -/
inductive RuleTree (U B : Type) : Cat → Type
  | nameCanon (a : U) : RuleTree U B .name
  | nameAlias (a : U) : RuleTree U B .name
  | nameAmbA : RuleTree U B .name
  | nameAmbD : RuleTree U B .name
  | base (b : B) : RuleTree U B .base
  | unknown : RuleTree U B .unknown
  | npName (n : RuleTree U B .name) : RuleTree U B .np
  | npNext (positive : Bool) (b : RuleTree U B .base) (t : RuleTree U B .np) : RuleTree U B .np
  | wordOne (b : RuleTree U B .base) : RuleTree U B .word
  | wordMore (b : RuleTree U B .base) (w : RuleTree U B .word) : RuleTree U B .word
  | relBase (b : RuleTree U B .base) : RuleTree U B .rel
  | relUnknown (u : RuleTree U B .unknown) : RuleTree U B .rel
  | relPath (w : RuleTree U B .word) : RuleTree U B .rel
  | propLong (reverse : Bool) (t : RuleTree U B .np) (r : RuleTree U B .rel)
      (t' : RuleTree U B .np) : RuleTree U B .prop
  | propShort (reverse : Bool) (a b : RuleTree U B .name) : RuleTree U B .prop
  | conjOne (p : RuleTree U B .prop) : RuleTree U B .conj
  | conjMore (c c' : RuleTree U B .conj) : RuleTree U B .conj
  | law (u : RuleTree U B .unknown) (w : RuleTree U B .word) : RuleTree U B .law

/-- Definition 216. The word of the paper that a terminal of `P01.Tok` stands for. The strings of the
paper are over the alphabet in which "of" and "some" are single words: the terminals `iz` ("of" after
"some") and `ot` ("of" after a relation name) are the word "of" (represented by `ot`), and the terminals
`someWord` ("some" that opens a proposition) and `someOblique` ("some" after "with") are the word "some"
(represented by `someWord`). Every other terminal is its own word. -/
def _root_.LTIntRelease.LTInt.P01.Tok.word {U B : Type*} : Tok U B → Tok U B
  | .iz => .ot
  | .someOblique => .someWord
  | x => x

/-- Definition 216. The string of terminals that a rule tree reads off: the terminals of its leaves and
of its rules from left to right. The service words are the terminals of `P01.Tok`; the string of the
paper over the alphabet of the paper is `t.yield.map Tok.word`. -/
def RuleTree.yield {U B : Type} : {q : Cat} → RuleTree U B q → List (Tok U B)
  | _, .nameCanon a => [.name a]
  | _, .nameAlias a => [.aliasName a]
  | _, .nameAmbA => [.ambiguous]
  | _, .nameAmbD => [.ambiguous]
  | _, .base b => [.base b]
  | _, .unknown => [.unknown]
  | _, .npName n => n.yield
  | _, .npNext positive b t =>
      [if positive then .successors else .predecessors, .po] ++ b.yield ++ [.ot] ++ t.yield
  | _, .wordOne b => b.yield
  | _, .wordMore b w => b.yield ++ [.thenWord] ++ w.yield
  | _, .relBase b => b.yield
  | _, .relUnknown u => u.yield
  | _, .relPath w => [.pathWord, .po] ++ w.yield ++ [.kWord]
  | _, .propLong false t r t' =>
      [.someWord, .iz] ++ t.yield ++ [.linked, .po] ++ r.yield ++ [.sWord, .someOblique, .iz] ++
        t'.yield
  | _, .propLong true t r t' =>
      [.someWord, .iz] ++ t.yield ++ [.linked, .reverseWord, .po] ++ r.yield ++
        [.sWord, .someOblique, .iz] ++ t'.yield
  | _, .propShort false a b => a.yield ++ [.directly, .precedes] ++ b.yield
  | _, .propShort true a b => a.yield ++ [.follows, .directly, .za] ++ b.yield
  | _, .conjOne p => p.yield
  | _, .conjMore c c' => c.yield ++ [.andWord] ++ c'.yield
  | _, .law u w => u.yield ++ [.means, .pathWord, .po] ++ w.yield

namespace SpeechGrammar
variable {U B : Type} [DecidableEq U] [DecidableEq B] (G : SpeechGrammar U B)

/-- Definition 216. The rules of the grammar: the instances of the rule schemes of the appendix in
the finite declared domains, as productions from an attributed nonterminal to a string of words and
attributed nonterminals (`P01.Rule`). -/
def rule : NT U B G.J G.K G.D → List (Sym U B G.J G.K G.D) → Prop :=
  Rule G.E G.nameA G.nameD G.one_le_K G.one_le_D

/-- Definition 216. The attribute function of the rule trees: a rule determines the attribute of its
parent node from the attributes of its children. It is `none` if a condition attached to a rule fails
(the depth `J`, the length `K` or the number of members `D` is exceeded). A tree is admissible
(`Admissible`, below) if each of its nodes is an instance of a rule of the list `SpeechGrammar.rule`
with the attributes of the children (`IsParse`); the attribute of an admissible tree is `some` of its
attribute (`SpeechGrammar.isParse_iff`). -/
def attr : {q : Cat} → RuleTree U B q → Option (G.Carrier q)
  | _, .nameCanon a => some a
  | _, .nameAlias a => some a
  | _, .nameAmbA => some G.nameA
  | _, .nameAmbD => some G.nameD
  | _, .base b => some b
  | _, .unknown => some PUnit.unit
  | _, .npName n => (attr n).map (fun a => (namedObj a : ObjExpr U B G.J))
  | _, .npNext positive b t => do
      let b' ← attr b
      let t' ← attr t
      (appendObj t' (b', positive) : Option (ObjExpr U B G.J))
  | _, .wordOne b => (attr b).map (fun b' => (oneWord G.one_le_K b' : Word B G.K))
  | _, .wordMore b w => do
      let b' ← attr b
      let w' ← attr w
      (wordCons b' w' : Option (Word B G.K))
  | _, .relBase b => (attr b).map (fun b' => (RelExpr.base b' : RelExpr B G.K))
  | _, .relUnknown _ => (some (RelExpr.unknown : RelExpr B G.K))
  | _, .relPath w => (attr w).map (fun w' => (relOfWord w' : RelExpr B G.K))
  | _, .propLong reverse t r t' => do
      let x ← attr t
      let ρ ← attr r
      let y ← attr t'
      if reverse then
        (some (⟨y, ρ, x⟩ : Atom U B G.J G.K))
      else
        (some (⟨x, ρ, y⟩ : Atom U B G.J G.K))
  | _, .propShort reverse a b => do
      let x ← attr a
      let y ← attr b
      if reverse then
        (some (namedAtom y (RelExpr.base G.E) x : Atom U B G.J G.K))
      else
        (some (namedAtom x (RelExpr.base G.E) y : Atom U B G.J G.K))
  | _, .conjOne p => (attr p).map (fun p' => (singletonConj G.one_le_D p' : Conj U B G.J G.K G.D))
  | _, .conjMore c c' => do
      let c1 ← attr c
      let c2 ← attr c'
      (joinConj c1 c2 : Option (Conj U B G.J G.K G.D))
  | _, .law _ w => (attr w).bind (fun w' => (describeLaw w' : Option (Law B G.K)))

end SpeechGrammar

/-! ### Definition 216 (continued). The grammar as an expression system of Definition 128 -/

/-- The labels of the rules of Definition 216: the syntactic constructors of the grammar. The rule
`nameCanon a` is the rule NAME`[(a, ε)] → n_a`, and so on; a label with a `Bool` is the direct or the
inverse form. -/
inductive RuleLabel (U B : Type) : Cat → Type
  | nameCanon (a : U) : RuleLabel U B .name
  | nameAlias (a : U) : RuleLabel U B .name
  | nameAmbA : RuleLabel U B .name
  | nameAmbD : RuleLabel U B .name
  | base (b : B) : RuleLabel U B .base
  | unknown : RuleLabel U B .unknown
  | npName : RuleLabel U B .np
  | npNext (positive : Bool) : RuleLabel U B .np
  | wordOne : RuleLabel U B .word
  | wordMore : RuleLabel U B .word
  | relBase : RuleLabel U B .rel
  | relUnknown : RuleLabel U B .rel
  | relPath : RuleLabel U B .rel
  | propLong (reverse : Bool) : RuleLabel U B .prop
  | propShort (reverse : Bool) : RuleLabel U B .prop
  | conjOne : RuleLabel U B .conj
  | conjMore : RuleLabel U B .conj
  | law : RuleLabel U B .law

/-- The number of nonterminals on the right-hand side of a rule. -/
@[reducible] def RuleLabel.arity {U B : Type} : {q : Cat} → RuleLabel U B q → ℕ
  | _, .nameCanon _ => 0
  | _, .nameAlias _ => 0
  | _, .nameAmbA => 0
  | _, .nameAmbD => 0
  | _, .base _ => 0
  | _, .unknown => 0
  | _, .npName => 1
  | _, .npNext _ => 2
  | _, .wordOne => 1
  | _, .wordMore => 2
  | _, .relBase => 1
  | _, .relUnknown => 1
  | _, .relPath => 1
  | _, .propLong _ => 3
  | _, .propShort _ => 2
  | _, .conjOne => 1
  | _, .conjMore => 2
  | _, .law => 2

/-- The nonterminals on the right-hand side of a rule, in order. -/
def RuleLabel.arg {U B : Type} : {q : Cat} → (f : RuleLabel U B q) → Fin f.arity → Cat
  | _, .nameCanon _ => Fin.elim0
  | _, .nameAlias _ => Fin.elim0
  | _, .nameAmbA => Fin.elim0
  | _, .nameAmbD => Fin.elim0
  | _, .base _ => Fin.elim0
  | _, .unknown => Fin.elim0
  | _, .npName => ![.name]
  | _, .npNext _ => ![.base, .np]
  | _, .wordOne => ![.base]
  | _, .wordMore => ![.base, .word]
  | _, .relBase => ![.base]
  | _, .relUnknown => ![.unknown]
  | _, .relPath => ![.word]
  | _, .propLong _ => ![.np, .rel, .np]
  | _, .propShort _ => ![.name, .name]
  | _, .conjOne => ![.prop]
  | _, .conjMore => ![.conj, .conj]
  | _, .law => ![.unknown, .word]

/-- The semantic constructor of a rule: the function that computes the attribute of the parent from
the attributes of the children, partial because of the conditions attached to the rules. -/
def RuleLabel.run {U B : Type} [DecidableEq U] [DecidableEq B] (G : SpeechGrammar U B) :
    {q : Cat} → (f : RuleLabel U B q) → (∀ i : Fin f.arity, G.Carrier (f.arg i)) →
      Option (G.Carrier q)
  | _, .nameCanon a, _ => some a
  | _, .nameAlias a, _ => some a
  | _, .nameAmbA, _ => some G.nameA
  | _, .nameAmbD, _ => some G.nameD
  | _, .base b, _ => some b
  | _, .unknown, _ => some PUnit.unit
  | _, .npName, a => some (namedObj (a 0) : ObjExpr U B G.J)
  | _, .npNext positive, a => (appendObj (a 1) (a 0, positive) : Option (ObjExpr U B G.J))
  | _, .wordOne, a => some (oneWord G.one_le_K (a 0) : Word B G.K)
  | _, .wordMore, a => (wordCons (a 0) (a 1) : Option (Word B G.K))
  | _, .relBase, a => some (RelExpr.base (a 0) : RelExpr B G.K)
  | _, .relUnknown, _ => some (RelExpr.unknown : RelExpr B G.K)
  | _, .relPath, a => some (relOfWord (a 0) : RelExpr B G.K)
  | _, .propLong reverse, a =>
      if reverse then some (⟨a 2, a 1, a 0⟩ : Atom U B G.J G.K)
      else some (⟨a 0, a 1, a 2⟩ : Atom U B G.J G.K)
  | _, .propShort reverse, a =>
      if reverse then some (namedAtom (a 1) (RelExpr.base G.E) (a 0) : Atom U B G.J G.K)
      else some (namedAtom (a 0) (RelExpr.base G.E) (a 1) : Atom U B G.J G.K)
  | _, .conjOne, a => some (singletonConj G.one_le_D (a 0) : Conj U B G.J G.K G.D)
  | _, .conjMore, a => (joinConj (a 0) (a 1) : Option (Conj U B G.J G.K G.D))
  | _, .law, a => (describeLaw (a 1) : Option (Law B G.K))

/-- The syntactic constructor of a rule: the rule tree with the root rule `f` and the given
subtrees. -/
def RuleLabel.node {U B : Type} : {q : Cat} → (f : RuleLabel U B q) →
    (∀ i : Fin f.arity, RuleTree U B (f.arg i)) → RuleTree U B q
  | _, .nameCanon a, _ => .nameCanon a
  | _, .nameAlias a, _ => .nameAlias a
  | _, .nameAmbA, _ => .nameAmbA
  | _, .nameAmbD, _ => .nameAmbD
  | _, .base b, _ => .base b
  | _, .unknown, _ => .unknown
  | _, .npName, ts => .npName (ts 0)
  | _, .npNext positive, ts => .npNext positive (ts 0) (ts 1)
  | _, .wordOne, ts => .wordOne (ts 0)
  | _, .wordMore, ts => .wordMore (ts 0) (ts 1)
  | _, .relBase, ts => .relBase (ts 0)
  | _, .relUnknown, ts => .relUnknown (ts 0)
  | _, .relPath, ts => .relPath (ts 0)
  | _, .propLong reverse, ts => .propLong reverse (ts 0) (ts 1) (ts 2)
  | _, .propShort reverse, ts => .propShort reverse (ts 0) (ts 1)
  | _, .conjOne, ts => .conjOne (ts 0)
  | _, .conjMore, ts => .conjMore (ts 0) (ts 1)
  | _, .law, ts => .law (ts 0) (ts 1)

/-- Definition 216. The nonterminal of type `q` with the attribute `a`, an element of `P01.NT`. -/
def SpeechGrammar.nt {U B : Type} (G : SpeechGrammar U B) :
    (q : Cat) → G.Carrier q → NT U B G.J G.K G.D
  | .name, a => .name a
  | .base, b => .base b
  | .unknown, _ => .unknown
  | .np, t => .np t
  | .word, w => .word w
  | .rel, r => .rel r
  | .prop, p => .prop p
  | .conj, c => .conj c
  | .law, l => .law l

/-- Definition 216. The right-hand side of the rule that the label `f` applies to the children with the
attributes `as`: the terminals of the rule and the nonterminals of the children with their attributes,
a list of symbols of `P01.Sym`. For the label `law` the child of type WORD carries the word of the law
description. -/
def RuleLabel.rhs {U B : Type} (G : SpeechGrammar U B) :
    {q : Cat} → (f : RuleLabel U B q) → (∀ i : Fin f.arity, G.Carrier (f.arg i)) →
      List (Sym U B G.J G.K G.D)
  | _, .nameCanon a, _ => [.inl (.name a)]
  | _, .nameAlias a, _ => [.inl (.aliasName a)]
  | _, .nameAmbA, _ => [.inl .ambiguous]
  | _, .nameAmbD, _ => [.inl .ambiguous]
  | _, .base b, _ => [.inl (.base b)]
  | _, .unknown, _ => [.inl .unknown]
  | _, .npName, a => [.inr (.name (a 0))]
  | _, .npNext positive, a =>
      [.inl (if positive then .successors else .predecessors), .inl .po, .inr (.base (a 0)),
        .inl .ot, .inr (.np (a 1))]
  | _, .wordOne, a => [.inr (.base (a 0))]
  | _, .wordMore, a => [.inr (.base (a 0)), .inl .thenWord, .inr (.word (a 1))]
  | _, .relBase, a => [.inr (.base (a 0))]
  | _, .relUnknown, _ => [.inr .unknown]
  | _, .relPath, a => [.inl .pathWord, .inl .po, .inr (.word (a 0)), .inl .kWord]
  | _, .propLong false, a =>
      [.inl .someWord, .inl .iz, .inr (.np (a 0)), .inl .linked, .inl .po, .inr (.rel (a 1)),
        .inl .sWord, .inl .someOblique, .inl .iz, .inr (.np (a 2))]
  | _, .propLong true, a =>
      [.inl .someWord, .inl .iz, .inr (.np (a 0)), .inl .linked, .inl .reverseWord, .inl .po,
        .inr (.rel (a 1)), .inl .sWord, .inl .someOblique, .inl .iz, .inr (.np (a 2))]
  | _, .propShort false, a =>
      [.inr (.name (a 0)), .inl .directly, .inl .precedes, .inr (.name (a 1))]
  | _, .propShort true, a =>
      [.inr (.name (a 0)), .inl .follows, .inl .directly, .inl .za, .inr (.name (a 1))]
  | _, .conjOne, a => [.inr (.prop (a 0))]
  | _, .conjMore, a => [.inr (.conj (a 0)), .inl .andWord, .inr (.conj (a 1))]
  | _, .law, a => [.inr .unknown, .inl .means, .inl .pathWord, .inl .po, .inr (.word (a 1))]

/-- Definition 216. A rule tree `t` is a parse with the attribute `a` if each of its nodes is an
instance of a rule of the grammar with the attributes of its children: the node is the rule `f` applied
to subtrees `ts` that are parses with attributes `as`, the rule `f` determines the attribute `a` of the
parent from `as` (`RuleLabel.run`), and the production `NT[a] → rhs` with the right-hand side of `f` on
`as` belongs to the list of rules `SpeechGrammar.rule` of the appendix. (The label `f` is part of the
condition: the rules NAME[A] → n_* and NAME[D] → n_* have the same right-hand side, and the label tells
which of the two the node applies.) -/
inductive SpeechGrammar.IsParse {U B : Type} [DecidableEq U] [DecidableEq B] (G : SpeechGrammar U B) :
    {q : Cat} → RuleTree U B q → G.Carrier q → Prop
  | node {q : Cat} (f : RuleLabel U B q) (ts : ∀ i, RuleTree U B (f.arg i))
      (as : ∀ i, G.Carrier (f.arg i)) (a : G.Carrier q) :
      (∀ i, IsParse G (ts i) (as i)) → RuleLabel.run G f as = some a →
        G.rule (G.nt q a) (f.rhs G as) → IsParse G (RuleLabel.node f ts) a

namespace SpeechGrammar
variable {U B : Type} [DecidableEq U] [DecidableEq B] (G : SpeechGrammar U B)

/-- Definition 216. A rule tree is admissible if it is a parse, that is, if each of its nodes is an
instance of a rule of the grammar with the attributes of the children (`IsParse`). -/
def Admissible {q : Cat} (t : RuleTree U B q) : Prop := ∃ a, G.IsParse t a

/-- Definition 216. The attribute of the root of an admissible rule tree. -/
noncomputable def rootAttr {q : Cat} (t : RuleTree U B q) (h : G.Admissible t) : G.Carrier q :=
  Classical.choose h

/-- Definition 216 and Definition 214. The local semantic rule of a rule: the formula of Definition 214
that expresses the denotation `d` of the parent attribute through the denotations `c i` of the
children. Names denote `{a}`, BASE the relation `E_b` and UNKNOWN the relation `E_r`; the image
operators of NP, the composition `E_{bw} = E_b ; E_w` of WORD, the equality `den(rel(w)) = E_w` of
REL, the existential truth formula of PROP (for the inverse form with the arguments permuted), the
truth of a union as the conjunction of the truths of both sets of members, and the equality
`E_r = E_w` of LAW. -/
def localRule (W : World U B) :
    {q : Cat} → (f : RuleLabel U B q) → (∀ i : Fin f.arity, Den U (f.arg i)) → Den U q → Prop
  | _, .nameCanon a, _, d => d = ({a} : Set U)
  | _, .nameAlias a, _, d => d = ({a} : Set U)
  | _, .nameAmbA, _, d => d = ({G.nameA} : Set U)
  | _, .nameAmbD, _, d => d = ({G.nameD} : Set U)
  | _, .base b, _, d => d = W.base b
  | _, .unknown, _, d => d = W.unknown
  | _, .npName, c, d => d = c 0
  | _, .npNext positive, c, d =>
      d = (if positive then {v | ∃ u, c 1 u ∧ c 0 u v} else {v | ∃ u, c 1 u ∧ c 0 v u})
  | _, .wordOne, c, d => d = c 0
  | _, .wordMore, c, d => d = relComp (c 0) (c 1)
  | _, .relBase, c, d => d = c 0
  | _, .relUnknown, c, d => d = c 0
  | _, .relPath, c, d => d = c 0
  | _, .propLong reverse, c, d =>
      d ↔ ∃ u v, c 0 u ∧ c 2 v ∧ (if reverse then c 1 v u else c 1 u v)
  | _, .propShort reverse, c, d =>
      d ↔ ∃ u v, c 0 u ∧ c 1 v ∧ (if reverse then W.base G.E v u else W.base G.E u v)
  | _, .conjOne, c, d => d ↔ c 0
  | _, .conjMore, c, d => d ↔ (c 0 ∧ c 1)
  | _, .law, c, d => d ↔ c 0 = c 1

/-- The semantic constructors of the grammar as a typed partial algebra on the attributes: the
constructors are the rules, the input types are the nonterminals on the right-hand side. -/
def signature : Signature Cat G.Carrier where
  Op := RuleLabel U B
  arity := RuleLabel.arity
  arg := RuleLabel.arg
  run := RuleLabel.run G

open Classical in
/-- Definition 216 and Definition 128. The grammar as an expression system: the syntactic
configurations of type `q` are the admissible rule trees with root `q`; the content of a
configuration is the attribute of its root (`rootAttr`); its expression is its yield in the alphabet of
the paper (`Tok.word` of the yield, in which the terminals `iz` and `ot` are the one word "of" and the
terminals `someOblique` and `someWord` are the one word "some"); the denotation is
`SpeechClass.den`; a context of use is a bound `k` on the length of a segment (`⊤` for no bound), and
the admissible configurations in it are those with a yield of length at most `k`; the semantic
constructors are those of `signature`, and the syntactic constructor of a rule builds the tree of the
rule from the subtrees, and is defined if the tree is admissible. -/
def expressionSystem : ExpressionSystem Cat (Tok U B) (World U B) ℕ∞ where
  X q := {t : RuleTree U B q // G.Admissible t}
  S := G.Carrier
  Y := fun _ q => Den U q
  d := fun _ t => G.rootAttr t.1 t.2
  y := fun _ t => t.1.yield.map Tok.word
  den := fun W q => G.den W q
  admissible := fun k _ => {t | ((t.1.yield.length : ℕ) : ℕ∞) ≤ k}
  sem := G.signature
  SynOp := RuleLabel U B
  semOf := fun f => f
  syn := fun f p =>
    if h : G.Admissible (RuleLabel.node f (fun i => (p i).1)) then
      some ⟨RuleLabel.node f (fun i => (p i).1), h⟩
    else none

/-- The set `Sem_{q,k}(x)` of the contents of the parses of the string `x` of the expected type `q`
in the context of use `k` (the length bound) in the sense of Definition 128. -/
def Sem (k : ℕ∞) (q : Cat) (x : List (Tok U B)) : Set (G.Carrier q) :=
  G.expressionSystem.Sem k q x

end SpeechGrammar

/-! ### Definition 216 (continued). The final types and the canonical strings -/

/-- The final types NP, REL, PROP, CONJ, LAW: the main nonterminals. -/
inductive FinalType
  | np | rel | prop | conj | law

/-- The nonterminal of a final type. -/
def FinalType.toCat : FinalType → Cat
  | .np => .np
  | .rel => .rel
  | .prop => .prop
  | .conj => .conj
  | .law => .law

/-- The bound on the number of words of the canonical forms (Theorem 219):
`M_NP = 1 + 4J`, `M_REL = 2K + 2`, `M_PROP = 11 + 8J + 2K`, `M_CONJ = D(12 + 8J + 2K) - 1`,
`M_LAW = 2K + 3`. -/
def SpeechClass.bound {U B : Type} (Cl : SpeechClass U B) : FinalType → ℕ
  | .np => 1 + 4 * Cl.J
  | .rel => 2 * Cl.K + 2
  | .prop => 11 + 8 * Cl.J + 2 * Cl.K
  | .conj => Cl.D * (12 + 8 * Cl.J + 2 * Cl.K) - 1
  | .law => 2 * Cl.K + 3

/-- Definition 216, Appendix "Canonical Form and Uniqueness of the Content". The canonical string
`verb_q(s)` of a content `s` of a final type `q`: for NP the successive operators and the name, for
REL a basic lexeme, `l_r` or the phrase "path by" with the word and the ending "to", for PROP the
complete direct form, for CONJ the canonical forms of the distinct members in the previously fixed
linear order on the finite `P`, for LAW `l_r`, "means path by" and the word. These are the functions
`P01.canonNP`, `P01.canonRel`, `P01.canonProp`, `P01.canonConj`, `P01.canonLaw`. -/
def SpeechGrammar.verb {U B : Type} [DecidableEq U] [DecidableEq B] (G : SpeechGrammar U B)
    [LinearOrder G.P] : (q : FinalType) → G.Carrier q.toCat → List (Tok U B)
  | .np, t => (canonNP t).map Tok.word
  | .rel, r => (canonRel r).map Tok.word
  | .prop, p => (canonProp p).map Tok.word
  | .conj, c => (canonConj c).map Tok.word
  | .law, l => (canonLaw l).map Tok.word

/-- The canonical string of a content `s` of the final type `q` gives exactly the content `s` as its
meaning, and it has at most `M_q` words. -/
def SpeechGrammar.CanonicallyExpressible {U B : Type} [DecidableEq U] [DecidableEq B]
    (G : SpeechGrammar U B) [LinearOrder G.P] (q : FinalType) (s : G.Carrier q.toCat) : Prop :=
  G.Sem ⊤ q.toCat (G.verb q s) = {s} ∧ (G.verb q s).length ≤ G.bound q

/-! ### Definition 220. Semantic operations of the speech class -/

/- Definition 220: the partial operations are the existing
1. extension of a description `P01.appendObj t (b, ±)`;
2. composition of relations `P01.relCompPartial`;
3. one-element conjunction `P01.singletonConj` and union `P01.joinConj`; the triple of a proposition
   is the structure `P01.Atom` (below `SpeechClass.propTriple` and `SpeechClass.propInverse`);
4. path joining `P01.path`;
5. use of a law `P01.useLaw`;
6. law description `P01.describeLaw`;
and `P01.isNamed`. Below the operations whose contracts Theorem 221 states are also given as semantic
operations of Definition 154. -/

namespace SpeechClass
variable {U B : Type} (Cl : SpeechClass U B)

/-- Definition 220, item 3. The triple of a proposition `Prop(t, ρ, t') = (t, ρ, t')`. -/
def propTriple (t : Cl.T) (ρ : Cl.R) (t' : Cl.T) : Cl.P := ⟨t, ρ, t'⟩

/-- Definition 220, item 3. The inverse formulation swaps the arguments of the triple:
`(t, ρ, t') ↦ (t', ρ, t)`. -/
def propInverse (t : Cl.T) (ρ : Cl.R) (t' : Cl.T) : Cl.P := ⟨t', ρ, t⟩

/-- Definition 220. A proposition is named if both its descriptions are names of objects. -/
def IsNamedProp (p : Cl.P) : Prop := isNamed p.src ∧ isNamed p.dst

/-- Definition 220, item 3, as a semantic operation of Definition 154: the triple of a proposition
(or, for `inverse = true`, the inverse formulation) on the arguments `(t, ρ, t')`. -/
def propOperation (inverse : Bool) :
    SemanticOperation Cl.Carrier ![Cat.np, Cat.rel, Cat.np] Cat.prop :=
  fun a => some (if inverse then Cl.propInverse (a 0) (a 1) (a 2) else Cl.propTriple (a 0) (a 1) (a 2))

/-- Definition 220, item 3, as a semantic operation of Definition 154: the one-element
conjunction. -/
def singletonOperation : SemanticOperation Cl.Carrier ![Cat.prop] Cat.conj :=
  fun a => some (singletonConj Cl.one_le_D (a 0) : Cl.C)

/-- Definition 220, item 3, as a semantic operation of Definition 154: the union `A ∪ A'`, defined
for `|A ∪ A'| ≤ D`. -/
def joinOperation [DecidableEq U] [DecidableEq B] :
    SemanticOperation Cl.Carrier ![Cat.conj, Cat.conj] Cat.conj :=
  fun a => (joinConj (a 0) (a 1) : Option Cl.C)

/-- Definition 220, item 6, as a semantic operation of Definition 154: the law description `(r, w)`
formed from a formal word `w`, defined for `2 ≤ |w| ≤ K`. -/
def lawOperation : SemanticOperation Cl.Carrier ![Cat.word] Cat.law :=
  fun a => (describeLaw (a 0) : Option Cl.L)

/-- Definition 220, item 1, as a semantic operation of Definition 154: the extension `append_{b,±}` of
an object description by the operator `s = (b, ±)`, defined while the depth is at most `J`. -/
def appendOperation (s : B × Bool) : SemanticOperation Cl.Carrier ![Cat.np] Cat.np :=
  fun a => (appendObj (a 0) s : Option Cl.T)

/-- Definition 220, item 2, as a semantic operation of Definition 154: the composition `rel_comp` of
the relations given by formal words, defined for `|vw| ≤ K`. -/
def relCompOperation : SemanticOperation Cl.Carrier ![Cat.rel, Cat.rel] Cat.rel :=
  fun a => (relCompPartial Cl.one_le_K (a 0) (a 1) : Option Cl.R)

/-- Definition 220, item 4, as a semantic operation of Definition 154: the joining `Path` of two
propositions. -/
def pathOperation [DecidableEq U] : SemanticOperation Cl.Carrier ![Cat.prop, Cat.prop] Cat.prop :=
  fun a => (path Cl.one_le_K (a 0) (a 1) : Option Cl.P)

/-- Definition 220, item 5, as a semantic operation of Definition 154: the use `UseLaw` of a law
description in a proposition. -/
def useLawOperation [DecidableEq B] : SemanticOperation Cl.Carrier ![Cat.law, Cat.prop] Cat.prop :=
  fun a => (useLaw (a 0) (a 1) : Option Cl.P)

/-- The truth data of Definition 154 for the speech class: the contents of the types PROP, CONJ and
LAW are propositions, and their truth in a world is `P01.TrueAtom`, `P01.TrueConj`, `P01.TrueLaw`. -/
def truthData : TruthData Cl.Carrier (World U B) where
  IsProp q := q = Cat.prop ∨ q = Cat.conj ∨ q = Cat.law
  True W q _ x :=
    match q, x with
    | .prop, x => TrueAtom W x
    | .conj, x => TrueConj W x
    | .law, x => TrueLaw W x
    | _, _ => False

/-- The truth data of Definition 154 without propositional premises: no type is propositional, so
no premise is assumed true. It is used for the denotational contracts that do not depend on the
truth of the arguments. -/
def noPremises : TruthData Cl.Carrier (World U B) where
  IsProp _ := False
  True _ _ h _ := h.elim

/-- Definition 220, item 4. Repeated application of `Path` to a sequence of propositions: the first
proposition is joined successively with the next ones; the result is `none` if one of the joinings is
not defined or the sequence is empty. -/
def pathChain [DecidableEq U] : List Cl.P → Option Cl.P
  | [] => none
  | p :: ps => ps.foldl (fun acc q => acc.bind (fun a => path Cl.one_le_K a q)) (some p)

end SpeechClass

end

end LTIntRelease.LTInt.Ch2
