/- Chapter 2, Section 2.5 of the paper: "Linguistic Expression and Semantics".
Definitions 128, 130, 132. The statements are in `Section05.lean`. -/
import LTIntRelease.Chapter02.Core.Language

namespace LTIntRelease.LTInt.Ch2
open P01
noncomputable section
universe u v w x s a b c p o e

/-! ### Definition 128. Expression, content, and denotation -/

/-- Definition 128. For each type `q` of `Q` there are given the syntactic configurations `X q`,
the structured contents `S q`, the content map `d q : X q → S q`, the expression map
`y q : X q → Σ*` (strings are `List Alph`), and for each world `W` the denotation
`den W q : S q → Y W q`. A context of use `k` of `UseCtx` gives the admissible configurations
`X_{q,k}` (`admissible k q`). The semantic constructors are the operations of `sem`. The syntactic
constructors are the elements of `SynOp q`; to each syntactic constructor `g` corresponds the
semantic constructor `semOf g`, and several syntactic constructors may correspond to one semantic
constructor (the paper does not require a one-to-one correspondence). The syntactic constructor
`g` is a partial operation `syn g` (`none` outside the domain of admissibility of `g`). The
compositionality requirement is the predicate `ExpressionSystem.Compositional`; it is a requirement
of the definition, not a field. -/
structure ExpressionSystem (Q : Type u) (Alph : Type a) (World : Type b) (UseCtx : Type c) where
  /-- `X_q`: syntactic configurations of type `q`. -/
  X : Q → Type v
  /-- `S_q`: structured contents of type `q`. -/
  S : Q → Type w
  /-- `Y_{W,q}`: the carrier of denotations in the world `W`. -/
  Y : World → Q → Type x
  /-- `d_q`: the content of a configuration. -/
  d : ∀ q, X q → S q
  /-- `y`: the expression (observable string) of a configuration. -/
  y : ∀ q, X q → List Alph
  /-- `den_{W,q}`: the denotation of a content. -/
  den : ∀ (W : World) (q : Q), S q → Y W q
  /-- `X_{q,k} ⊆ X_q`: the configurations admissible in the context of use `k`. -/
  admissible : UseCtx → ∀ q, Set (X q)
  /-- the semantic constructors `f_S`, partial operations on contents. -/
  sem : Signature.{u, w, s} Q S
  /-- the syntactic constructors `f_X` of the output type `q`. -/
  SynOp : Q → Type o
  /-- the semantic constructor `f_S` that corresponds to the syntactic constructor `f_X`. -/
  semOf : ∀ {q : Q}, SynOp q → sem.Op q
  /-- the syntactic constructor `f_X` as a partial operation on configurations; the argument types
  are those of the corresponding semantic constructor. -/
  syn : ∀ {q : Q} (g : SynOp q), (∀ i, X (sem.arg (semOf g) i)) → Option (X q)

namespace ExpressionSystem
variable {Q : Type u} {Alph : Type a} {World : Type b} {UseCtx : Type c}
  (E : ExpressionSystem Q Alph World UseCtx)

/-- Compositionality: for every syntactic constructor `g` (`f_X`) with the corresponding semantic
constructor `semOf g` (`f_S`), `d (f_X c) = f_S (d c)` on the domain of admissibility of `f_X`; the
right-hand side is then defined. The converse requirement is not imposed. -/
def Compositional : Prop :=
  ∀ {q : Q} (g : E.SynOp q) (p : ∀ i, E.X (E.sem.arg (E.semOf g) i)) (z : E.X q),
    E.syn g p = some z → E.sem.run (E.semOf g) (fun i => E.d _ (p i)) = some (E.d q z)

/-- The content and the expression of a configuration, as the general interface of
`P01.LanguageInterface`. -/
def interface : LanguageInterface Q Alph E.X E.S := ⟨E.d, E.y⟩

/-- The parses of a string `x` in a context `k`: the configurations `c ∈ X_{q,k}` with `y c = x`. -/
def Parses (k : UseCtx) (q : Q) (x : List Alph) : Set (E.X q) :=
  {c | c ∈ E.admissible k q ∧ E.y q c = x}

/-- `Sem_{q,k}(x) = {d_q c : c ∈ X_{q,k}, y c = x}`: the contents of the parses of `x`
(`P01.meanings`). -/
def Sem (k : UseCtx) (q : Q) (x : List Alph) : Set (E.S q) :=
  meanings E.interface q (E.admissible k q) x

/-! ### Definition 130. Expressibility -/

/-- Definition 130. `L_{q,k}(s) = {x : Sem_{q,k}(x) = {s}}`: the strings that have a parse in the
context `k` and all of whose parses have the content `s` (`P01.languageOf`). -/
def L (k : UseCtx) (q : Q) (s : E.S q) : Set (List Alph) :=
  languageOf E.interface q (E.admissible k q) s

/-- Definition 130. The content `s` is weakly expressible in the context `k` if some string has a
parse with the content `s`. -/
def WeaklyExpressible (k : UseCtx) (q : Q) (s : E.S q) : Prop :=
  ∃ x, s ∈ E.Sem k q x

/-- Definition 130. The content `s` is unambiguously expressible in the context `k` if `L_{q,k}(s)`
is nonempty. -/
def UnambiguouslyExpressible (k : UseCtx) (q : Q) (s : E.S q) : Prop :=
  (E.L k q s).Nonempty

end ExpressionSystem

/-! ### Definition 132. Unconditionally asserted propositions -/

/-- The data of Definition 132 over an expression system: the propositions `Prp` and the speech
acts `Act`. The string `x` is a complete speech segment when it is a finished utterance
(`finished k x`) for which the context `k` determines the expected type and the speech act
(`expected k x = some (q, act)`; `none` when the context determines no such pair). A speech act is
assertive or not (`assertive`). `Att_{q,k}(c)` is the set of the propositions asserted by a
complete parse `c`; for a nonassertive speech act it is empty (`att_empty`). -/
structure AssertionData {Q : Type u} {Alph : Type a} {World : Type b} {UseCtx : Type c}
    (E : ExpressionSystem Q Alph World UseCtx) (Prp : Type p) (Act : Type e) where
  /-- `x` is a finished utterance in the context `k`. -/
  finished : UseCtx → List Alph → Prop
  /-- the expected type `q` and the speech act that the context `k` determines for `x`. -/
  expected : UseCtx → List Alph → Option (Q × Act)
  /-- the speech act is assertive. -/
  assertive : Act → Prop
  /-- `Att_{q,k}(c)`: the propositions asserted by the parse `c`. -/
  Att : UseCtx → ∀ q : Q, E.X q → Set Prp
  /-- for a nonassertive speech act, a complete parse asserts no proposition. -/
  att_empty : ∀ (k : UseCtx) (x : List Alph) (q : Q) (act : Act),
    finished k x → expected k x = some (q, act) → ¬ assertive act →
      ∀ c ∈ E.Parses k q x, Att k q c = ∅

namespace AssertionData
variable {Q : Type u} {Alph : Type a} {World : Type b} {UseCtx : Type c}
  {E : ExpressionSystem Q Alph World UseCtx} {Prp : Type p} {Act : Type e}
  (D : AssertionData E Prp Act)

/-- `x` is a complete speech segment in the context `k` with the expected type `q`: a finished
utterance for which the context `k` determines the expected type `q` and a speech act. -/
def complete (k : UseCtx) (q : Q) (x : List Alph) : Prop :=
  D.finished k x ∧ ∃ act, D.expected k x = some (q, act)

open Classical in
/-- Definition 132. For a complete speech segment `x` with at least one parse, the unconditionally
asserted propositions are `⋂_{c ∈ X_{q,k}, y c = x} Att_{q,k}(c)`, returned as `some`. If `x` is
not a complete speech segment or has no parse, the string has no admissible assertion (`none`). -/
def unconditional (k : UseCtx) (q : Q) (x : List Alph) : Option (Set Prp) :=
  if D.complete k q x then assertedCommon (E.Parses k q x) (D.Att k q) else none

end AssertionData

end

end LTIntRelease.LTInt.Ch2
