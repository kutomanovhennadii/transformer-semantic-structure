/- Language and semantic patterns.
In the paper: Sections 2.5, 2.8, 2.16.
Related paper statements: Definition 128, Definition 154, Definition 157, Theorem 217,
  Theorem 218, Theorem 221. -/
import LTIntRelease.Chapter02.Core.Patterns

import LTIntRelease.Chapter02.Core.Relations

namespace LTIntRelease.LTInt.P01

open Set

-- General language interface, independent of any concrete witness.

/- Paper: Definition 128 "Expression, content, and denotation" (Section 2.5). -/
structure LanguageInterface (Q : Type*) (Tok : Type*) (X S : Q → Type*) where
  content : ∀ q, X q → S q
  surface : ∀ q, X q → List Tok

/- Paper: Definition 128 "Expression, content, and denotation" (Section 2.5). -/
def meanings {Q Tok : Type*} {X S : Q → Type*}
    (L : LanguageInterface Q Tok X S) (q : Q)
    (allowed : Set (X q)) (text : List Tok) : Set (S q) :=
  {s | ∃ x ∈ allowed, L.surface q x = text ∧ L.content q x = s}

/- Paper: Definition 128 "Expression, content, and denotation" (Section 2.5). -/
def languageOf {Q Tok : Type*} {X S : Q → Type*}
    (L : LanguageInterface Q Tok X S) (q : Q)
    (allowed : Set (X q)) (s : S q) : Set (List Tok) :=
  {text | meanings L q allowed text = {s}}

noncomputable def assertedCommon {X P : Type*}
    (parses : Set X) (att : X → Set P) : Option (Set P) := by
  classical
  exact if parses.Nonempty then some {p | ∀ x ∈ parses, p ∈ att x} else none

theorem assertedCommon_empty {X P : Type*} (att : X → Set P) :
    assertedCommon (∅ : Set X) att = none := by
  simp [assertedCommon]

abbrev ObjExpr (U B : Type*) (J : Nat) :=
  U × {w : List (B × Bool) // w.length ≤ J}

abbrev Word (B : Type*) (K : Nat) :=
  {w : List B // 1 ≤ w.length ∧ w.length ≤ K}

abbrev LongWord (B : Type*) (K : Nat) :=
  {w : List B // 2 ≤ w.length ∧ w.length ≤ K}

inductive RelExpr (B : Type*) (K : Nat)
  | base : B → RelExpr B K
  | unknown : RelExpr B K
  | composite : LongWord B K → RelExpr B K
  deriving DecidableEq

structure Atom (U B : Type*) (J K : Nat) where
  src : ObjExpr U B J
  rel : RelExpr B K
  dst : ObjExpr U B J
  deriving DecidableEq

abbrev Conj (U B : Type*) (J K D : Nat) :=
  {s : Finset (Atom U B J K) // s.Nonempty ∧ s.card ≤ D}

/- Paper: Definition 157 "Description of a law" (Section 2.8). -/
abbrev Law (B : Type*) (K : Nat) := LongWord B K

inductive Content (U B : Type*) (J K D : Nat)
  | obj : ObjExpr U B J → Content U B J K D
  | rel : RelExpr B K → Content U B J K D
  | atom : Atom U B J K → Content U B J K D
  | conj : Conj U B J K D → Content U B J K D
  | law : Law B K → Content U B J K D

structure World (U B : Type*) where
  base : B → U → U → Prop
  unknown : U → U → Prop

variable {U B : Type*} {J K D : Nat}

def namedObj (a : U) : ObjExpr U B J := (a,⟨[],by simp⟩)

def namedAtom (a : U) (r : RelExpr B K) (b : U) : Atom U B J K :=
  ⟨namedObj a,r,namedObj b⟩

def applyStep (W : World U B) (S : Set U) (step : B × Bool) : Set U :=
  if step.2 then {v | ∃ u ∈ S, W.base step.1 u v}
  else {v | ∃ u ∈ S, W.base step.1 v u}

/- Paper: Definition 128 "Expression, content, and denotation" (Section 2.5). -/
def denObj (W : World U B) (t : ObjExpr U B J) : Set U :=
  t.2.val.foldl (applyStep W) {t.1}

def wordDen (W : World U B) : List B → U → U → Prop
  | [] => Eq
  | b::w => relComp (W.base b) (wordDen W w)

theorem relComp_id_left (R : U → U → Prop) :
    relComp Eq R = R := by
  funext a b
  apply propext
  simp [relComp]

theorem relComp_id_right (R : U → U → Prop) :
    relComp R Eq = R := by
  funext a b
  apply propext
  simp [relComp]

/- Paper: Theorem 221 "Closure and correctness of the semantic operations" (Section 2.16). -/
theorem wordDen_append (W : World U B) (v w : List B) :
    wordDen W (v ++ w) = relComp (wordDen W v) (wordDen W w) := by
  induction v with
  | nil => simp [wordDen,relComp_id_left]
  | cons b v ih =>
    simp only [List.cons_append,wordDen,ih,relComp_assoc]

/- Paper: Definition 128 "Expression, content, and denotation" (Section 2.5). -/
def denRel (W : World U B) : RelExpr B K → U → U → Prop
  | .base b => W.base b
  | .unknown => W.unknown
  | .composite w => wordDen W w.val

/- Paper: Definition 128 "Expression, content, and denotation" (Section 2.5);
   Definition 154 "Semantic operation and correctness of inference" (Section 2.8). -/
def TrueAtom (W : World U B) (p : Atom U B J K) : Prop :=
  ∃ u ∈ denObj W p.src, ∃ v ∈ denObj W p.dst, denRel W p.rel u v

def TrueConj (W : World U B) (s : Conj U B J K D) : Prop :=
  ∀ p ∈ s.val, TrueAtom W p

/- Paper: Definition 154 "Semantic operation and correctness of inference" (Section 2.8);
   Definition 157 "Description of a law" (Section 2.8). -/
def TrueLaw (W : World U B) (l : Law B K) : Prop :=
  W.unknown = wordDen W l.val

def BaseWorld (W : World U B) (E : B) (g : Nat) : Prop :=
  (g = 2 ∨ g = 3) ∧ W.unknown = wordDen W (List.replicate g E)

/- Paper: Theorem 217 "Semantic correctness of the grammar" (Section 2.16). -/
theorem trueNamed_iff (W : World U B) (a b : U) (r : RelExpr B K) :
    TrueAtom W (namedAtom (J:=J) a r b) ↔ denRel W r a b := by
  simp [TrueAtom,namedAtom,namedObj,denObj]

/- Paper: Theorem 221 "Closure and correctness of the semantic operations" (Section 2.16). -/
def appendObj (t : ObjExpr U B J) (s : B × Bool) : Option (ObjExpr U B J) :=
  if h : (t.2.val ++ [s]).length ≤ J then
    some (t.1,⟨t.2.val ++ [s],h⟩)
  else none

/- Paper: Theorem 217 "Semantic correctness of the grammar" (Section 2.16);
   Theorem 221 "Closure and correctness of the semantic operations" (Section 2.16). -/
theorem append_denote (W : World U B) (t out : ObjExpr U B J)
    (s : B × Bool) (h : appendObj t s = some out) :
    denObj W out = applyStep W (denObj W t) s := by
  unfold appendObj at h
  split at h
  next hc =>
    have he := Option.some.inj h
    subst out
    simp [denObj,List.foldl_append]
  next => simp at h

def relOfWord : Word B K → RelExpr B K
  | ⟨[],h⟩ => False.elim (by simp at h)
  | ⟨[b],_⟩ => .base b
  | ⟨b::c::w,h⟩ => .composite ⟨b::c::w,⟨by simp,h.2⟩⟩

/- Paper: Theorem 217 "Semantic correctness of the grammar" (Section 2.16). -/
theorem denRel_relOfWord (W : World U B) (w : Word B K) :
    denRel W (relOfWord w) = wordDen W w.val := by
  rcases w with ⟨w,hw⟩
  cases w with
  | nil => simp at hw
  | cons b w =>
    cases w with
    | nil => simp [relOfWord,denRel,wordDen,relComp_id_right]
    | cons c w => rfl

def relWord (hK : 1 ≤ K) : RelExpr B K → Option (Word B K)
  | .base b => some ⟨[b],by simpa using hK⟩
  | .unknown => none
  | .composite w => some ⟨w.val,⟨by have h := w.property.1; omega,w.property.2⟩⟩

def wordCons (b : B) (w : Word B K) : Option (Word B K) :=
  if h : (b::w.val).length ≤ K then some ⟨b::w.val,by
    exact ⟨by simp,h⟩⟩ else none

def wordCat (v w : Word B K) : Option (Word B K) :=
  if h : (v.val ++ w.val).length ≤ K then some ⟨v.val ++ w.val,by
    have hv := v.property.1
    simp only [List.length_append] at h ⊢
    omega⟩ else none

/- Paper: Theorem 221 "Closure and correctness of the semantic operations" (Section 2.16). -/
def relCompPartial (hK : 1 ≤ K) (r s : RelExpr B K) : Option (RelExpr B K) := do
  let v ← relWord hK r
  let w ← relWord hK s
  let z ← wordCat v w
  pure (relOfWord z)

/- Paper: Theorem 221 "Closure and correctness of the semantic operations" (Section 2.16). -/
theorem relword_comp_denote (W : World U B) (v w z : Word B K)
    (h : z.val = v.val ++ w.val) :
    denRel W (relOfWord z) =
      relComp (denRel W (relOfWord v)) (denRel W (relOfWord w)) := by
  simp only [denRel_relOfWord,h,wordDen_append]

/- Paper: Theorem 221 "Closure and correctness of the semantic operations" (Section 2.16). -/
def singletonConj (hD : 1 ≤ D) (p : Atom U B J K) : Conj U B J K D :=
  ⟨{p},by simp [hD]⟩

/- Paper: Theorem 221 "Closure and correctness of the semantic operations" (Section 2.16). -/
def joinConj [DecidableEq U] [DecidableEq B] (s t : Conj U B J K D) :
    Option (Conj U B J K D) :=
  if h : (s.val ∪ t.val).card ≤ D then
    some ⟨s.val ∪ t.val,⟨by
      obtain ⟨p,hp⟩ := s.property.1
      exact ⟨p,Finset.mem_union_left _ hp⟩,h⟩⟩
  else none

/- Paper: Theorem 217 "Semantic correctness of the grammar" (Section 2.16);
   Theorem 221 "Closure and correctness of the semantic operations" (Section 2.16). -/
theorem conj_true_iff [DecidableEq U] [DecidableEq B] (W : World U B)
    (s t z : Conj U B J K D) (h : z.val = s.val ∪ t.val) :
    TrueConj W z ↔ TrueConj W s ∧ TrueConj W t := by
  simp only [TrueConj,h,Finset.mem_union]
  constructor
  · intro ht
    exact ⟨fun p hp => ht p (Or.inl hp),fun p hp => ht p (Or.inr hp)⟩
  · rintro ⟨hs,ht⟩ p (hp | hp)
    · exact hs p hp
    · exact ht p hp

def isNamed (t : ObjExpr U B J) : Prop := t.2.val.length = 0

/- Paper: Theorem 221 "Closure and correctness of the semantic operations" (Section 2.16). -/
def path [DecidableEq U] (hK : 1 ≤ K) (p q : Atom U B J K) :
    Option (Atom U B J K) :=
  if p.src.2.val.length = 0 ∧ p.dst.2.val.length = 0 ∧
     q.src.2.val.length = 0 ∧ q.dst.2.val.length = 0 ∧ p.dst.1 = q.src.1 then
    match relCompPartial (B:=B) (K:=K) hK p.rel q.rel with
    | some r => some (namedAtom (J:=J) (B:=B) p.src.1 r q.dst.1)
    | none => none
  else none

/- Paper: Definition 154 "Semantic operation and correctness of inference" (Section 2.8);
   Theorem 221 "Closure and correctness of the semantic operations" (Section 2.16). -/
theorem path_sound (W : World U B) (a b c : U) (v w z : Word B K)
    (h : z.val = v.val ++ w.val)
    (hp : TrueAtom W (namedAtom (J:=J) a (relOfWord v) b))
    (hq : TrueAtom W (namedAtom (J:=J) b (relOfWord w) c)) :
    TrueAtom W (namedAtom (J:=J) a (relOfWord z) c) := by
  apply (trueNamed_iff W a c _).mpr
  rw [relword_comp_denote W v w z h]
  exact relComp_intro ((trueNamed_iff W a b _).mp hp)
    ((trueNamed_iff W b c _).mp hq)

/- Paper: Theorem 221 "Closure and correctness of the semantic operations" (Section 2.16). -/
def useLaw [DecidableEq B] (l : Law B K) (p : Atom U B J K) :
    Option (Atom U B J K) :=
  if p.src.2.val.length = 0 ∧ p.dst.2.val.length = 0 then
    if p.rel = .composite l then some (namedAtom p.src.1 .unknown p.dst.1)
    else if p.rel = .unknown then some (namedAtom p.src.1 (.composite l) p.dst.1)
    else none
  else none

/- Paper: Definition 154 "Semantic operation and correctness of inference" (Section 2.8);
   Theorem 221 "Closure and correctness of the semantic operations" (Section 2.16). -/
theorem useLaw_sound (W : World U B) (l : Law B K) (a b : U)
    (hl : TrueLaw W l) :
    TrueAtom W (namedAtom (J:=J) a (.composite l) b) ↔
    TrueAtom W (namedAtom (J:=J) a (.unknown : RelExpr B K) b) := by
  simp only [trueNamed_iff,denRel,TrueLaw] at *
  rw [hl]

/- Paper: Definition 157 "Description of a law" (Section 2.8);
   Theorem 221 "Closure and correctness of the semantic operations" (Section 2.16). -/
def describeLaw (w : Word B K) : Option (Law B K) :=
  if h : 2 ≤ w.val.length then some ⟨w.val,⟨h,w.property.2⟩⟩ else none

/- Paper: Theorem 221 "Closure and correctness of the semantic operations" (Section 2.16). -/
theorem describeLaw_typed (w : Word B K) (l : Law B K)
    (h : describeLaw w = some l) : l.val = w.val := by
  unfold describeLaw at h
  split at h
  next => exact congrArg Subtype.val (Option.some.inj h).symm
  next => simp at h

theorem list_get_none_after {A : Type*} (xs : List A) (n : Nat)
    (h : xs.length ≤ n) : xs[n]? = none := by
  induction xs generalizing n with
  | nil => simp
  | cons a xs ih =>
    cases n with
    | zero => simp at h
    | succ n =>
      have h' : xs.length ≤ n := by simpa using h
      simpa using ih n h'

theorem list_get_injective {A : Type*} (a b : List A)
    (h : ∀ n : Nat, a[n]? = b[n]?) : a = b := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => rfl
    | cons b bs => have h0 := h 0; simp at h0
  | cons a as ih =>
    cases b with
    | nil => have h0 := h 0; simp at h0
    | cons b bs =>
      have h0 : a = b := by simpa using h 0
      subst b
      have he : as = bs := ih bs (fun n => by simpa using h (n+1))
      rw [he]

/- Paper: Theorem 218 "Finiteness of the semantic class" (Section 2.16). -/
theorem finite_bounded_list (A : Type*) [Finite A] (n : Nat) :
    Finite {w : List A // w.length ≤ n} := by
  classical
  letI : Fintype A := Fintype.ofFinite A
  refine Finite.of_injective (fun (w : {w : List A // w.length ≤ n})
    (i : Fin n) => w.val[i.val]?) ?_
  intro a b h
  apply Subtype.ext
  apply list_get_injective
  intro i
  by_cases hi : i < n
  · exact congrFun h ⟨i,hi⟩
  · rw [list_get_none_after _ _ (by have ha := a.property; omega),
        list_get_none_after _ _ (by have hb := b.property; omega)]

/- Paper: Theorem 218 "Finiteness of the semantic class" (Section 2.16). -/
theorem finite_word (B : Type*) [Finite B] (K : Nat) : Finite (Word B K) := by
  letI := finite_bounded_list B K
  exact Finite.of_injective (fun w : Word B K =>
    (⟨w.val,w.property.2⟩ : {w : List B // w.length ≤ K})) (by
      intro a b h
      exact Subtype.ext (congrArg (fun w : {w : List B // w.length ≤ K} => w.val) h))

/- Paper: Theorem 218 "Finiteness of the semantic class" (Section 2.16). -/
theorem finite_long_word (B : Type*) [Finite B] (K : Nat) :
    Finite (LongWord B K) := by
  letI := finite_bounded_list B K
  exact Finite.of_injective (fun w : LongWord B K =>
    (⟨w.val,w.property.2⟩ : {w : List B // w.length ≤ K})) (by
      intro a b h
      exact Subtype.ext (congrArg (fun w : {w : List B // w.length ≤ K} => w.val) h))

/- Paper: Theorem 218 "Finiteness of the semantic class" (Section 2.16). -/
theorem finite_obj (U B : Type*) [Finite U] [Finite B] (J : Nat) :
    Finite (ObjExpr U B J) := by
  letI := finite_bounded_list (B × Bool) J
  infer_instance

/- Paper: Theorem 218 "Finiteness of the semantic class" (Section 2.16). -/
theorem finite_rel (B : Type*) [Finite B] (K : Nat) : Finite (RelExpr B K) := by
  letI := finite_long_word B K
  let enc : RelExpr B K → Sum B (Sum Unit (LongWord B K))
    | .base b => .inl b
    | .unknown => .inr (.inl ())
    | .composite w => .inr (.inr w)
  exact Finite.of_injective enc (by
    intro a b h
    cases a <;> cases b <;> simp_all [enc])

/- Paper: Theorem 218 "Finiteness of the semantic class" (Section 2.16). -/
theorem finite_atom (U B : Type*) [Finite U] [Finite B] (J K : Nat) :
    Finite (Atom U B J K) := by
  letI := finite_obj U B J
  letI := finite_rel B K
  exact Finite.of_injective (fun p : Atom U B J K => (p.src,p.rel,p.dst)) (by
    intro a b h
    cases a
    cases b
    simp_all)

/- Paper: Theorem 218 "Finiteness of the semantic class" (Section 2.16). -/
theorem finite_conj (U B : Type*) [Finite U] [Finite B] (J K D : Nat) :
    Finite (Conj U B J K D) := by
  classical
  letI := finite_atom U B J K
  letI := Fintype.ofFinite (Atom U B J K)
  infer_instance

/- Paper: Theorem 218 "Finiteness of the semantic class" (Section 2.16). -/
theorem finite_semantic_carriers (U B : Type*) [Finite U] [Finite B] (J K D : Nat) :
    Finite (Content U B J K D) := by
  letI := finite_obj U B J
  letI := finite_rel B K
  letI := finite_atom U B J K
  letI := finite_conj U B J K D
  letI := finite_long_word B K
  let enc : Content U B J K D →
      Sum (ObjExpr U B J) (Sum (RelExpr B K) (Sum (Atom U B J K)
        (Sum (Conj U B J K D) (Law B K))))
    | .obj t => .inl t
    | .rel r => .inr (.inl r)
    | .atom p => .inr (.inr (.inl p))
    | .conj s => .inr (.inr (.inr (.inl s)))
    | .law l => .inr (.inr (.inr (.inr l)))
  exact Finite.of_injective enc (by
    intro a b h
    cases a <;> cases b <;> simp_all [enc])

/- Paper: Theorem 218 "Finiteness of the semantic class" (Section 2.16). -/
theorem finite_bounded_strings (T : Type*) [Finite T] (N : Nat) :
    Finite {xs : List T // xs.length ≤ N} := finite_bounded_list T N

end LTIntRelease.LTInt.P01

