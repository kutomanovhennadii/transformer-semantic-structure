/- Language and semantic patterns.
In the paper: Section 2.16.
Related paper statements: Theorem 217, Theorem 218, Theorem 219. -/
import LTIntRelease.Chapter02.Core.Language

namespace LTIntRelease.LTInt.P01

-- Every constructor below is a single lexical terminal; the names after
-- the comments correspond exactly to the phrases of the controlled language.

inductive Tok (U B : Type*)
  | name : U → Tok U B
  | aliasName : U → Tok U B
  | ambiguous
  | base : B → Tok U B
  | unknown
  | successors | predecessors | po | ot | thenWord | pathWord | kWord
  | someWord | iz | linked | reverseWord | sWord | someOblique
  | directly | precedes | follows | za | andWord | means
  deriving DecidableEq

inductive NT (U B : Type*) (J K D : Nat)
  | name : U → NT U B J K D
  | base : B → NT U B J K D
  | unknown
  | np : ObjExpr U B J → NT U B J K D
  | word : Word B K → NT U B J K D
  | rel : RelExpr B K → NT U B J K D
  | prop : Atom U B J K → NT U B J K D
  | conj : Conj U B J K D → NT U B J K D
  | law : Law B K → NT U B J K D

abbrev Sym (U B : Type*) (J K D : Nat) :=
  Sum (Tok U B) (NT U B J K D)

variable {U B : Type*} {J K D : Nat}

def oneWord (hK : 1 ≤ K) (b : B) : Word B K :=
  ⟨[b],by simpa using hK⟩

def longAsWord (w : LongWord B K) : Word B K :=
  ⟨w.val,⟨by have h := w.property.1; omega,w.property.2⟩⟩

-- NAME, BASE, UNKNOWN, NP, WORD, REL, PROP, CONJ, LAW:
-- all and only the productions of the grammar, with explicit local guards.

/- Paper: Theorem 217 "Semantic correctness of the grammar" (Section 2.16). -/
inductive Rule [DecidableEq U] [DecidableEq B]
    (E : B) (aliasA aliasD : U) (hK : 1 ≤ K) (hD : 1 ≤ D) :
    NT U B J K D → List (Sym U B J K D) → Prop
  | nameCanon (a : U) : Rule E aliasA aliasD hK hD (.name a) [.inl (.name a)]
  | nameAlias (a : U) : Rule E aliasA aliasD hK hD (.name a) [.inl (.aliasName a)]
  | nameAmbA : Rule E aliasA aliasD hK hD (.name aliasA) [.inl .ambiguous]
  | nameAmbD : Rule E aliasA aliasD hK hD (.name aliasD) [.inl .ambiguous]
  | base (b : B) : Rule E aliasA aliasD hK hD (.base b) [.inl (.base b)]
  | unknown : Rule E aliasA aliasD hK hD .unknown [.inl .unknown]
  | npName (a : U) : Rule E aliasA aliasD hK hD (.np (namedObj a)) [.inr (.name a)]
  | npNext (b : B) (t z : ObjExpr U B J) (hz : appendObj t (b,true) = some z) :
      Rule E aliasA aliasD hK hD (.np z)
        [.inl .successors,.inl .po,.inr (.base b),.inl .ot,.inr (.np t)]
  | npPrev (b : B) (t z : ObjExpr U B J) (hz : appendObj t (b,false) = some z) :
      Rule E aliasA aliasD hK hD (.np z)
        [.inl .predecessors,.inl .po,.inr (.base b),.inl .ot,.inr (.np t)]
  | wordOne (b : B) : Rule E aliasA aliasD hK hD (.word (oneWord hK b)) [.inr (.base b)]
  | wordMore (b : B) (w z : Word B K) (hz : wordCons b w = some z) :
      Rule E aliasA aliasD hK hD (.word z) [.inr (.base b),.inl .thenWord,.inr (.word w)]
  | relBase (b : B) : Rule E aliasA aliasD hK hD (.rel (.base b)) [.inr (.base b)]
  | relUnknown : Rule E aliasA aliasD hK hD (.rel .unknown) [.inr .unknown]
  | relPath (w : Word B K) : Rule E aliasA aliasD hK hD (.rel (relOfWord w))
      [.inl .pathWord,.inl .po,.inr (.word w),.inl .kWord]
  | propDirect (t t' : ObjExpr U B J) (r : RelExpr B K) :
      Rule E aliasA aliasD hK hD (.prop ⟨t,r,t'⟩)
        [.inl .someWord,.inl .iz,.inr (.np t),.inl .linked,.inl .po,.inr (.rel r),
         .inl .sWord,.inl .someOblique,.inl .iz,.inr (.np t')]
  | propReverse (t t' : ObjExpr U B J) (r : RelExpr B K) :
      Rule E aliasA aliasD hK hD (.prop ⟨t',r,t⟩)
        [.inl .someWord,.inl .iz,.inr (.np t),.inl .linked,.inl .reverseWord,
         .inl .po,.inr (.rel r),.inl .sWord,.inl .someOblique,.inl .iz,.inr (.np t')]
  | propShort (a b : U) : Rule E aliasA aliasD hK hD (.prop (namedAtom a (.base E) b))
      [.inr (.name a),.inl .directly,.inl .precedes,.inr (.name b)]
  | propShortReverse (a b : U) : Rule E aliasA aliasD hK hD (.prop (namedAtom b (.base E) a))
      [.inr (.name a),.inl .follows,.inl .directly,.inl .za,.inr (.name b)]
  | conjOne (p : Atom U B J K) :
      Rule E aliasA aliasD hK hD (.conj (singletonConj hD p)) [.inr (.prop p)]
  | conjMore (s t z : Conj U B J K D) (hz : joinConj s t = some z) :
      Rule E aliasA aliasD hK hD (.conj z) [.inr (.conj s),.inl .andWord,.inr (.conj t)]
  | law (w : Law B K) : Rule E aliasA aliasD hK hD (.law w)
      [.inr .unknown,.inl .means,.inl .pathWord,.inl .po,.inr (.word (longAsWord w))]

universe uN uT

mutual
  /- Paper: Theorem 217 "Semantic correctness of the grammar" (Section 2.16). -/
  inductive Derives {N : Type uN} {T : Type uT} (P : N → List (Sum T N) → Prop) :
      N → List T → Prop
    | rule {n rhs xs} : P n rhs → DerivesSeq P rhs xs → Derives P n xs
  /- Paper: Theorem 217 "Semantic correctness of the grammar" (Section 2.16). -/
  inductive DerivesSeq {N : Type uN} {T : Type uT} (P : N → List (Sum T N) → Prop) :
      List (Sum T N) → List T → Prop
    | nil : DerivesSeq P [] []
    | terminal {t rhs xs} : DerivesSeq P rhs xs → DerivesSeq P (.inl t::rhs) (t::xs)
    | nonterminal {n rhs xs ys} : Derives P n xs → DerivesSeq P rhs ys →
        DerivesSeq P (.inr n::rhs) (xs++ys)
end

-- Full-segment restriction N is separate from the grammar and from D.

def Segment {N T : Type*} (P : N → List (Sum T N) → Prop)
    (cap : Nat) (n : N) (xs : List T) : Prop :=
  xs.length ≤ cap ∧ Derives P n xs

def meaningsFor {N T S : Type*} (P : N → List (Sum T N) → Prop)
    (tag : S → N) (cap : Nat) (xs : List T) : Set S :=
  {s | Segment P cap (tag s) xs}

-- Canonical strings: constructive local serialization, not a lookup by
-- complete input. The ordering of conjunction members is fixed separately.

def canonNP (t : ObjExpr U B J) : List (Tok U B) :=
  t.2.val.foldl (fun xs st =>
    [if st.2 then .successors else .predecessors,.po,.base st.1,.ot] ++ xs)
    [.name t.1]

def canonWordList : List B → List (Tok U B)
  | [] => []
  | b::bs => [.base b] ++ (if bs.isEmpty then [] else .thenWord :: canonWordList bs)

def canonRel : RelExpr B K → List (Tok U B)
  | .base b => [.base b]
  | .unknown => [.unknown]
  | .composite w => [.pathWord,.po] ++ canonWordList w.val ++ [.kWord]

def canonProp (p : Atom U B J K) : List (Tok U B) :=
  [.someWord,.iz] ++ canonNP p.src ++ [.linked,.po] ++ canonRel p.rel ++
    [.sWord,.someOblique,.iz] ++ canonNP p.dst

def canonConjList : List (Atom U B J K) → List (Tok U B)
  | [] => []
  | p::ps => canonProp p ++ (if ps.isEmpty then [] else .andWord :: canonConjList ps)

-- The finite linear order is an explicit external choice of serialization
-- convention. It is not a choice of parse or a choice of the unknown law.

def canonConj [DecidableEq U] [DecidableEq B] [LinearOrder (Atom U B J K)]
    (s : Conj U B J K D) : List (Tok U B) :=
  canonConjList (s.val.sort (· ≤ ·))

def canonLaw (l : Law B K) : List (Tok U B) :=
  [.unknown,.means,.pathWord,.po] ++ canonWordList l.val

/- Paper: Theorem 219 "Canonical expressibility" (Section 2.16). -/
theorem canonNP_length (t : ObjExpr U B J) :
    (canonNP t).length = 1 + 4 * t.2.val.length := by
  have aux : ∀ (w : List (B × Bool)) (xs : List (Tok U B)),
      (w.foldl (fun xs st =>
        [if st.2 then .successors else .predecessors,.po,.base st.1,.ot] ++ xs) xs).length
        = xs.length + 4 * w.length := by
    intro w
    induction w with
    | nil => intro xs; simp
    | cons st w ih =>
      intro xs
      simp only [List.foldl_cons,ih,List.length_append,List.length_cons,List.length_nil]
      omega
  exact aux t.2.val [.name t.1]

/- Paper: Theorem 219 "Canonical expressibility" (Section 2.16). -/
theorem canonNP_bound (t : ObjExpr U B J) :
    (canonNP t).length ≤ 1 + 4 * J := by
  rw [canonNP_length]
  have h := t.2.property
  omega

/- Paper: Theorem 219 "Canonical expressibility" (Section 2.16). -/
theorem canonWord_length_bound (w : List B) (h : w ≠ []) :
    (canonWordList (U:=U) w).length ≤ 2 * w.length - 1 := by
  induction w with
  | nil => exact (h rfl).elim
  | cons b w ih =>
    cases w with
    | nil => simp [canonWordList]
    | cons c w =>
      have hi := ih (by simp)
      simp [canonWordList] at *
      omega

def canonicalLengthBound (J K D : Nat) : Nat :=
  max (1+4*J) (max (2*K+2) (max (11+8*J+2*K)
    (max (D*(12+8*J+2*K)-1) (2*K+3))))

/- Paper: Theorem 219 "Canonical expressibility" (Section 2.16). -/
theorem bound_333 : canonicalLengthBound 3 3 3 = 125 := by decide

-- Binary form specification. The explicit rule transformation and
-- proof of equivalence are the analytical bridge; no binary parser
-- or equivalence is assumed as a hypothesis of the grammar.

inductive BinaryRHS (N T : Type*)
  | token : T → BinaryRHS N T
  | pair : N → N → BinaryRHS N T

def binaryRhsSymbols {N T : Type*} : BinaryRHS N T → List (Sum T N)
  | .token a => [.inl a]
  | .pair b c => [.inr b,.inr c]

def BinaryDerives {N T : Type*} (P : N → BinaryRHS N T → Prop)
    (n : N) (xs : List T) : Prop :=
  Derives (fun a rhs => ∃ r, P a r ∧ binaryRhsSymbols r = rhs) n xs

/- Paper: Theorem 218 "Finiteness of the semantic class" (Section 2.16). -/
theorem rule_rhs_bound [DecidableEq U] [DecidableEq B]
    {E : B} {aliasA aliasD : U} {hK : 1 ≤ K} {hD : 1 ≤ D}
    {n : NT U B J K D} {rhs : List (Sym U B J K D)}
    (h : Rule E aliasA aliasD hK hD n rhs) : rhs.length ≤ 11 := by
  cases h <;> simp only [List.length_cons, List.length_nil] <;> omega

/- Paper: Theorem 219 "Canonical expressibility" (Section 2.16). -/
theorem canonRel_bound (r : RelExpr B K) :
    (canonRel (U:=U) r).length ≤ 2*K+2 := by
  cases r with
  | base b => simp [canonRel]
  | unknown => simp [canonRel]
  | composite w =>
    have hn : w.val ≠ [] := by
      intro h
      have hh := w.property.1
      simp [h] at hh
    have hb := canonWord_length_bound (U:=U) w.val hn
    have hk := w.property.2
    have hpos := w.property.1
    simp only [canonRel,List.length_append,List.length_cons,List.length_nil]
    omega

/- Paper: Theorem 219 "Canonical expressibility" (Section 2.16). -/
theorem canonProp_bound (p : Atom U B J K) :
    (canonProp p).length ≤ 11+8*J+2*K := by
  have h1 := canonNP_bound p.src
  have h2 := canonNP_bound p.dst
  have h3 := canonRel_bound (U:=U) p.rel
  simp only [canonProp,List.length_append,List.length_cons,List.length_nil]
  omega

/- Paper: Theorem 219 "Canonical expressibility" (Section 2.16). -/
theorem canonLaw_bound (l : Law B K) :
    (canonLaw (U:=U) l).length ≤ 2*K+3 := by
  have hn : l.val ≠ [] := by
    intro h
    have hl := l.property.1
    simp [h] at hl
  have hb := canonWord_length_bound (U:=U) l.val hn
  have hk := l.property.2
  have hp := l.property.1
  simp only [canonLaw,List.length_append,List.length_cons,List.length_nil]
  omega

/- Paper: Theorem 219 "Canonical expressibility" (Section 2.16). -/
theorem canonConjList_bound (ps : List (Atom U B J K)) (h : ps ≠ []) :
    (canonConjList ps).length ≤ ps.length*(12+8*J+2*K)-1 := by
  induction ps with
  | nil => exact (h rfl).elim
  | cons p ps ih =>
    have hp := canonProp_bound p
    cases ps with
    | nil =>
      simp [canonConjList]
      omega
    | cons q qs =>
      have hi := ih (by simp)
      simp [canonConjList,List.length_cons,Nat.add_mul] at *
      omega

end LTIntRelease.LTInt.P01

