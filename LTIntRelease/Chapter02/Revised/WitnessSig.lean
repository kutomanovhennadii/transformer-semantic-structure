/- Language and semantic patterns.
In the paper: Sections 2.15, 2.17, 8.4.
Related paper statements: Definition 211, Proposition 236, Theorem 758. -/
import LTIntRelease.Chapter02.Revised.Postfix

import LTIntRelease.Chapter02.Revised.Law

import LTIntRelease.Chapter02.Core.Patterns

/- A language for the full signature. The algebra is a typed partial algebra S : P01.Signature Q C with finite types, carriers and constructors. Terms are postfix strings over names n_a and constructors σ_f; TD is the typed parse tree; strict totalization defines the term value. A text has the form t ?_s y EOS. Question symbol ?_s records type q and value s in C_q ∪ {⊥_q}, with none representing ⊥_q. -/

namespace LTIntRelease.LTInt.P01R

noncomputable section

open Finset

section FullSignature

variable {Q : Type} {C : Q → Type} (S : P01.Signature.{0, 0, 0} Q C)

/- Term symbols: names n_a and constructor symbols σ_f. -/

abbrev TSym := (Σ q, C q) ⊕ (Σ q, S.Op q)

/- Derivation of a typed term of type q is its parse tree. -/

inductive TD : Q → List (TSym S) → Type
  | name (q : Q) (a : C q) : TD q [Sum.inl ⟨q, a⟩]
  | op (q : Q) (f : S.Op q) (ts : Fin (S.arity f) → List (TSym S))
      (ds : ∀ i, TD (S.arg f i) (ts i)) : TD q ((List.ofFn ts).flatten ++ [Sum.inr ⟨q, f⟩])

/- Strict totalization returns none (⊥) if any argument or the constructor itself is undefined. -/

def strictRun {q : Q} (f : S.Op q) (x : ∀ i, Option (C (S.arg f i))) : Option (C q) :=
  if h : ∀ i, (x i).isSome then S.run f (fun i => (x i).get (h i)) else none

/- Term value from the derivation: val(n_a) = a and val(t₁ ⋯ t_m σ_f) = f⁺(val t₁,…,val t_m). -/

def TD.val : {q : Q} → {t : List (TSym S)} → TD S q t → Option (C q)
  | _, _, .name _ a => some a
  | _, _, .op _ f _ ds => strictRun S f (fun i => TD.val (ds i))

/- Arity of a term symbol; names are nullary. -/

def tsAr : TSym S → ℕ
  | .inl _ => 0
  | .inr ⟨_, f⟩ => S.arity f

/- A typed term is a postfix term with arity tsAr. -/

theorem TD.isTerm {q : Q} {t : List (TSym S)} (d : TD S q t) : IsTerm (tsAr S) t := by
  induction d with
  | name q a => exact isTerm_of_ar_zero (tsAr S) rfl
  | op q f ts _ ih => exact IsTerm.mk (ar := tsAr S) (Sum.inr ⟨q, f⟩) ts ih

/- Paper: Proposition 236 "Language of the full signature" (Section 2.17). -/
theorem td_heq {q : Q} {t : List (TSym S)} (d : TD S q t) :
    ∀ {q' : Q} {t' : List (TSym S)} (d' : TD S q' t'), t = t' → q = q' ∧ HEq d d' := by
  induction d with
  | name q a =>
    intro q' t' d' h
    cases d' with
    | name _ a₂ =>
      have h1 : (⟨q, a⟩ : Σ q, C q) = ⟨_, a₂⟩ := by simpa using h
      cases h1
      exact ⟨rfl, HEq.rfl⟩
    | op _ f₂ ts₂ ds₂ =>
      exfalso
      have h1 := congrArg List.getLast? h
      simp at h1
  | op q f ts ds ih =>
    intro q' t' d' h
    cases d' with
    | name _ a₂ =>
      exfalso
      have h1 := congrArg List.getLast? h
      simp at h1
    | op _ f₂ ts₂ ds₂ =>
      obtain ⟨h1, h2⟩ := List.append_inj' h rfl
      have h3 : (⟨q, f⟩ : Σ q, S.Op q) = ⟨_, f₂⟩ := by simpa using h2
      cases h3
      have hts : List.ofFn ts = List.ofFn ts₂ := terms_flatten_inj (tsAr S)
        (fun t ht => by
          obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ht
          exact TD.isTerm S (ds i))
        (fun t ht => by
          obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ht
          exact TD.isTerm S (ds₂ i)) h1
      have hts2 : ts = ts₂ := List.ofFn_injective hts
      subst hts2
      have hds : ds = ds₂ := funext (fun i => eq_of_heq (ih i (ds₂ i) rfl).2)
      subst hds
      exact ⟨rfl, HEq.rfl⟩

/- A typed term has a unique parse tree. -/

instance instSubsingletonTD (q : Q) (t : List (TSym S)) : Subsingleton (TD S q t) :=
  ⟨fun d d' => eq_of_heq (td_heq S d d' rfl).2⟩

/- The term's type is determined by its string, in particular the last symbol. -/

/- Paper: Proposition 236 "Language of the full signature" (Section 2.17). -/
theorem td_type_unique {q q' : Q} {t : List (TSym S)} (d : TD S q t) (d' : TD S q' t) :
    q = q' :=
  (td_heq S d d' rfl).1

/- Use of constructor f on names a₁,…,a_m: term n_{a₁} ⋯ n_{a_m} σ_f. -/

def useTerm {q : Q} (f : S.Op q) (a : ∀ i, C (S.arg f i)) : List (TSym S) :=
  (List.ofFn (fun i => [Sum.inl ⟨S.arg f i, a i⟩])).flatten ++ [Sum.inr ⟨q, f⟩]

/- Derivation of a use with name arguments. Any derivation of the required type, whether a name or a composite term, can be an argument, so a result term is used just like a name of its type. -/

def useTD {q : Q} (f : S.Op q) (a : ∀ i, C (S.arg f i)) : TD S q (useTerm S f a) :=
  TD.op q f (fun i => [Sum.inl ⟨S.arg f i, a i⟩]) (fun i => TD.name (S.arg f i) (a i))

theorem flatten_ofFn_singleton {β : Type*} (n : ℕ) (g : Fin n → β) :
    (List.ofFn (fun i => [g i])).flatten = List.ofFn g := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, List.ofFn_succ, List.flatten_cons, ih (fun i => g i.succ)]
    rfl

theorem useTerm_length {q : Q} (f : S.Op q) (a : ∀ i, C (S.arg f i)) :
    (useTerm S f a).length = S.arity f + 1 := by
  rw [useTerm, List.length_append, flatten_ofFn_singleton, List.length_ofFn]
  rfl

/- The value of a use on defined arguments equals f(a). -/

theorem val_useTD {q : Q} (f : S.Op q) (a : ∀ i, C (S.arg f i)) :
    TD.val S (useTD S f a) = S.run f a := by
  have h : ∀ i, (some (a i) : Option (C (S.arg f i))).isSome := fun i => rfl
  simp only [useTD, TD.val, strictRun, dif_pos h, Option.get_some]

open Classical in
/- Value of term string t of type q; independent of the chosen derivation. -/

def valP (p : Q × List (TSym S)) : Option (C p.1) :=
  if h : Nonempty (TD S p.1 p.2) then TD.val S (Classical.choice h) else none

theorem valP_eq {q : Q} {t : List (TSym S)} (d : TD S q t) : valP S (q, t) = TD.val S d := by
  have h : Nonempty (TD S q t) := ⟨d⟩
  rw [valP, dif_pos h]
  exact congrArg (TD.val S) (Subsingleton.elim _ d)

variable [Fintype Q] [DecidableEq Q] [∀ q, Fintype (C q)] [∀ q, DecidableEq (C q)]
  [∀ q, Fintype (S.Op q)] [∀ q, DecidableEq (S.Op q)]

/- The set 𝒯_M of typed terms of length at most M, together with their types. -/

def termSet (M : ℕ) : Set (Q × List (TSym S)) :=
  {p | Nonempty (TD S p.1 p.2) ∧ p.2.length ≤ M}

omit [DecidableEq Q] [∀ q, DecidableEq (C q)] [∀ q, DecidableEq (S.Op q)] in
theorem termSet_finite (M : ℕ) : (termSet S M).Finite :=
  (Set.finite_univ.prod (List.finite_length_le (TSym S) M)).subset
    (fun _ hp => ⟨trivial, hp.2⟩)

/- 𝒯_M as a finite set. -/

def termFin (M : ℕ) : Finset (Q × List (TSym S)) := (termSet_finite S M).toFinset

omit [DecidableEq Q] [∀ q, DecidableEq (C q)] [∀ q, DecidableEq (S.Op q)] in
theorem mem_termFin {M : ℕ} {p : Q × List (TSym S)} :
    p ∈ termFin S M ↔ Nonempty (TD S p.1 p.2) ∧ p.2.length ≤ M := by
  simp [termFin, termSet]

/- Language symbols: term symbols, questions ?_s, answers (yes is true) and EOS. -/

abbrev LSym := TSym S ⊕ ((Σ q, Option (C q)) ⊕ (Bool ⊕ Unit))

/- Question symbol ?_s for s in C_q ∪ {⊥_q}. -/

abbrev quesL (q : Q) (s : Option (C q)) : LSym S := Sum.inr (Sum.inl ⟨q, s⟩)

/- Answer: true for yes, false for no. -/

abbrev ansL (y : Bool) : LSym S := Sum.inr (Sum.inr (Sum.inl y))

/- End-of-text symbol. -/

abbrev eosL : LSym S := Sum.inr (Sum.inr (Sum.inr ()))

/- A fully labeled realization: typed term in 𝒯_M, question and answer. -/

abbrev RealSig (M : ℕ) := Σ p : termFin S M, Option (C p.1.1) × Bool

/- Realization text t ?_s y EOS. -/

def textSig (M : ℕ) (ω : RealSig S M) : List (LSym S) :=
  ω.1.1.2.map Sum.inl ++ [quesL S ω.1.1.1 ω.2.1, ansL S ω.2.2, eosL S]

/- The probability of yes is 3/4 if val(t) = s and 1/4 otherwise. -/

def ansProb (hit y : Bool) : ℝ :=
  if y then (if hit then 3 / 4 else 1 / 4) else (if hit then 1 / 4 else 3 / 4)

theorem ansProb_sum (hit : Bool) : ansProb hit true + ansProb hit false = 1 := by
  cases hit <;> norm_num [ansProb]

/- Language law: the term is uniform on 𝒯_M and the question is uniform on C_q ∪ {⊥_q}. -/

def muSig (M : ℕ) (ω : RealSig S M) : ℝ :=
  1 / (termFin S M).card * (1 / Fintype.card (Option (C ω.1.1.1))) *
    ansProb (decide (valP S ω.1.1 = ω.2.1)) ω.2.2

omit [DecidableEq Q] [∀ q, DecidableEq (S.Op q)] in
theorem muSig_nonneg (M : ℕ) (ω : RealSig S M) : 0 ≤ muSig S M ω := by
  unfold muSig ansProb
  have h1 : (0 : ℝ) ≤ 1 / (termFin S M).card := by positivity
  have h2 : (0 : ℝ) ≤ 1 / Fintype.card (Option (C ω.1.1.1)) := by positivity
  split_ifs <;> positivity

/- Prefix composed of term symbols, question and continuation. -/

theorem map_inl_prefix {α β : Type*} (a a' : List α) (x x' : β) (r r' : List (α ⊕ β)) :
    a.map Sum.inl ++ Sum.inr x :: r <+: a'.map Sum.inl ++ Sum.inr x' :: r' ↔
      a = a' ∧ x = x' ∧ r <+: r' := by
  induction a generalizing a' with
  | nil =>
    cases a' with
    | nil => simp
    | cons b bs => simp
  | cons c as ih =>
    cases a' with
    | nil => simp
    | cons b bs => simp [ih, and_assoc]

omit [DecidableEq Q] [∀ q, DecidableEq (C q)] [∀ q, DecidableEq (S.Op q)] in
theorem textSig_prefix_iff {M : ℕ} (ω : RealSig S M) (t : List (TSym S)) (q : Q)
    (s : Option (C q)) (r : List (LSym S)) :
    t.map Sum.inl ++ quesL S q s :: r <+: textSig S M ω ↔
      t = ω.1.1.2 ∧ (⟨q, s⟩ : Σ q, Option (C q)) = ⟨ω.1.1.1, ω.2.1⟩ ∧
        r <+: [ansL S ω.2.2, eosL S] := by
  unfold textSig
  rw [map_inl_prefix]
  simp only [Sum.inl.injEq]

omit [DecidableEq Q] [∀ q, DecidableEq (C q)] [∀ q, DecidableEq (S.Op q)] in
/- The text is uniquely parsed into term, question, answer and EOS, and determines the realization. -/

/- Paper: Proposition 236 "Language of the full signature" (Section 2.17). -/
theorem textSig_injective (M : ℕ) : Function.Injective (textSig S M) := by
  rintro ⟨⟨⟨q, t⟩, hp⟩, s, y⟩ ⟨⟨⟨q', t'⟩, hp'⟩, s', y'⟩ h
  unfold textSig at h
  obtain ⟨h1, h2⟩ := List.append_inj' h (by simp)
  have ht : t = t' := (List.map_injective_iff.mpr Sum.inl_injective) h1
  simp only [List.cons.injEq, Sum.inr.injEq, Sum.inl.injEq, Sigma.mk.inj_iff, and_true] at h2
  obtain ⟨⟨hq, hs⟩, hy⟩ := h2
  subst ht
  subst hq
  subst hy
  cases eq_of_heq hs
  rfl

omit [DecidableEq Q] [∀ q, DecidableEq (C q)] [∀ q, DecidableEq (S.Op q)] in
theorem termFin_card_pos {M : ℕ} {p : Q × List (TSym S)} (hp : p ∈ termFin S M) :
    (0 : ℝ) < (termFin S M).card := by
  exact_mod_cast Finset.card_pos.mpr ⟨p, hp⟩

/- Two realizations of the same term t and question ?_s differing only in their answers. -/

def quesEmb {M : ℕ} {q : Q} {t : List (TSym S)} (hp : (q, t) ∈ termFin S M)
    (s : Option (C q)) : Bool ↪ RealSig S M :=
  ⟨fun y => ⟨⟨(q, t), hp⟩, (s, y)⟩, fun _ _ h => congrArg (fun ω : RealSig S M => ω.2.2) h⟩

theorem mem_cyl_ques {M : ℕ} {q : Q} {t : List (TSym S)} (hp : (q, t) ∈ termFin S M)
    (s : Option (C q)) (ω : RealSig S M) :
    ω ∈ cyl (textSig S M) (t.map Sum.inl ++ [quesL S q s]) ↔
      ω = ⟨⟨(q, t), hp⟩, (s, ω.2.2)⟩ := by
  simp only [cyl, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [textSig_prefix_iff]
  constructor
  · rcases ω with ⟨⟨⟨q', t'⟩, hp'⟩, s', y⟩
    rintro ⟨rfl, h2, -⟩
    simp only [Sigma.mk.inj_iff] at h2
    obtain ⟨rfl, hs⟩ := h2
    cases eq_of_heq hs
    rfl
  · intro h
    rw [h]
    exact ⟨rfl, rfl, List.nil_prefix⟩

theorem cyl_ques {M : ℕ} {q : Q} {t : List (TSym S)} (hp : (q, t) ∈ termFin S M)
    (s : Option (C q)) :
    cyl (textSig S M) (t.map Sum.inl ++ [quesL S q s]) = Finset.univ.map (quesEmb S hp s) := by
  ext ω
  rw [mem_cyl_ques S hp s ω, Finset.mem_map]
  constructor
  · intro h
    exact ⟨ω.2.2, Finset.mem_univ _, h.symm⟩
  · rintro ⟨y, -, rfl⟩
    rfl

theorem cyl_ques_yes {M : ℕ} {q : Q} {t : List (TSym S)} (hp : (q, t) ∈ termFin S M)
    (s : Option (C q)) :
    cyl (textSig S M) (t.map Sum.inl ++ [quesL S q s, ansL S true]) =
      {(⟨⟨(q, t), hp⟩, (s, true)⟩ : RealSig S M)} := by
  ext ⟨⟨⟨q', t'⟩, hmem⟩, s', y⟩
  simp only [cyl, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  rw [textSig_prefix_iff]
  constructor
  · rintro ⟨rfl, h2, h3⟩
    simp only [Sigma.mk.inj_iff] at h2
    obtain ⟨rfl, hs⟩ := h2
    cases eq_of_heq hs
    simp only [List.cons_prefix_cons, Sum.inr.injEq, Sum.inl.injEq, List.nil_prefix,
      and_true] at h3
    subst h3
    rfl
  · intro h
    simp only [Sigma.mk.inj_iff, Subtype.mk.injEq, Prod.mk.injEq] at h
    obtain ⟨⟨rfl, rfl⟩, h'⟩ := h
    simp only [heq_eq_eq, Prod.mk.injEq] at h'
    obtain ⟨rfl, rfl⟩ := h'
    exact ⟨rfl, rfl, by simp⟩

theorem cylP_ques {M : ℕ} {q : Q} {t : List (TSym S)} (hp : (q, t) ∈ termFin S M)
    (s : Option (C q)) :
    cylP (muSig S M) (textSig S M) (t.map Sum.inl ++ [quesL S q s]) =
      1 / (termFin S M).card * (1 / Fintype.card (Option (C q))) := by
  unfold cylP
  rw [cyl_ques S hp s, Finset.sum_map, Fintype.sum_bool]
  simp only [quesEmb, Function.Embedding.coeFn_mk, muSig]
  rw [← mul_add, ansProb_sum, mul_one]

theorem cylP_ques_yes {M : ℕ} {q : Q} {t : List (TSym S)} (hp : (q, t) ∈ termFin S M)
    (s : Option (C q)) :
    cylP (muSig S M) (textSig S M) (t.map Sum.inl ++ [quesL S q s, ansL S true]) =
      1 / (termFin S M).card * (1 / Fintype.card (Option (C q))) *
        (if valP S (q, t) = s then 3 / 4 else 1 / 4) := by
  unfold cylP
  rw [cyl_ques_yes S hp s, Finset.sum_singleton]
  simp only [muSig, ansProb]
  by_cases h : valP S (q, t) = s <;> simp [h]

/- P(yes | t ?_s) = 3/4 when val(t) = s and 1/4 otherwise. -/

/- Paper: Proposition 236 "Language of the full signature" (Section 2.17). -/
theorem fullsig_answer {M : ℕ} {q : Q} {t : List (TSym S)} (hp : (q, t) ∈ termFin S M)
    (s : Option (C q)) :
    contP (muSig S M) (textSig S M) (t.map Sum.inl ++ [quesL S q s]) [ansL S true] =
      if valP S (q, t) = s then 3 / 4 else 1 / 4 := by
  unfold contP
  have e : t.map Sum.inl ++ [quesL S q s] ++ [ansL S true] =
      t.map Sum.inl ++ [quesL S q s, ansL S true] := by simp
  rw [e, cylP_ques_yes S hp s, cylP_ques S hp s]
  have h1 := termFin_card_pos S hp
  have h2 : (0 : ℝ) < Fintype.card (Option (C q)) := by exact_mod_cast Fintype.card_pos
  field_simp

/- Continuation laws in question contexts ?_s identify term value, including undefinedness. -/

/- Paper: Proposition 236 "Language of the full signature" (Section 2.17);
   Theorem 758 "Existence and learning of the operations of the full signature" (Section 8.4). -/
theorem fullsig_val_determined {M : ℕ} {q : Q} {t t' : List (TSym S)}
    (hp : (q, t) ∈ termFin S M) (hp' : (q, t') ∈ termFin S M)
    (h : ∀ s : Option (C q),
      contP (muSig S M) (textSig S M) (t.map Sum.inl ++ [quesL S q s]) [ansL S true] =
        contP (muSig S M) (textSig S M) (t'.map Sum.inl ++ [quesL S q s]) [ansL S true]) :
    valP S (q, t) = valP S (q, t') := by
  have hs := h (valP S (q, t))
  rw [fullsig_answer S hp, fullsig_answer S hp', if_pos rfl] at hs
  by_contra hne
  rw [if_neg (Ne.symm hne)] at hs
  norm_num at hs

/- Functional completeness: the use n_{a₁} ⋯ n_{a_m} σ_f belongs to 𝒯_M, has positive mass and output type q; its value is f⁺(a), and continuation laws in contexts ?_s determine its result class. -/

/- Paper: Definition 211 "Functionally complete language" (Section 2.15);
   Proposition 236 "Language of the full signature" (Section 2.17);
   Theorem 758 "Existence and learning of the operations of the full signature" (Section 8.4). -/
theorem fullsig_functional_complete {M : ℕ} {q : Q} (f : S.Op q) (a : ∀ i, C (S.arg f i))
    (hM : S.arity f + 1 ≤ M) :
    (q, useTerm S f a) ∈ termFin S M ∧
      0 < cylP (muSig S M) (textSig S M) ((useTerm S f a).map Sum.inl) ∧
      valP S (q, useTerm S f a) = S.run f a ∧
      ∀ s : Option (C q),
        contP (muSig S M) (textSig S M) ((useTerm S f a).map Sum.inl ++ [quesL S q s])
            [ansL S true] = if S.run f a = s then 3 / 4 else 1 / 4 := by
  have hp : (q, useTerm S f a) ∈ termFin S M :=
    (mem_termFin S).mpr ⟨⟨useTD S f a⟩, by rw [useTerm_length]; exact hM⟩
  have hval : valP S (q, useTerm S f a) = S.run f a := by
    rw [valP_eq S (useTD S f a), val_useTD]
  refine ⟨hp, ?_, hval, fun s => by rw [fullsig_answer S hp, hval]⟩
  have hle := cylP_mono (textSig S M) (muSig_nonneg S M) ((useTerm S f a).map Sum.inl)
    [quesL S q none]
  rw [cylP_ques S hp none] at hle
  have h1 := termFin_card_pos S hp
  have h2 : (0 : ℝ) < Fintype.card (Option (C q)) := by exact_mod_cast Fintype.card_pos
  have h3 : (0 : ℝ) < 1 / (termFin S M).card * (1 / Fintype.card (Option (C q))) := by
    positivity
  linarith

/- The structure is demanded: context ?_a separates manifestations n_a and n_b of distinct elements, with P(yes | n_a ?_a) = 3/4 ≠ 1/4 = P(yes | n_b ?_a). -/

/- Paper: Proposition 236 "Language of the full signature" (Section 2.17);
   Theorem 758 "Existence and learning of the operations of the full signature" (Section 8.4). -/
theorem fullsig_demanded {M : ℕ} (hM : 1 ≤ M) {q : Q} {a b : C q} (hab : a ≠ b) :
    contP (muSig S M) (textSig S M) ([Sum.inl ⟨q, a⟩].map Sum.inl ++ [quesL S q (some a)])
        [ansL S true] = 3 / 4 ∧
      contP (muSig S M) (textSig S M) ([Sum.inl ⟨q, b⟩].map Sum.inl ++ [quesL S q (some a)])
        [ansL S true] = 1 / 4 := by
  have hpa : (q, [Sum.inl ⟨q, a⟩]) ∈ termFin S M :=
    (mem_termFin S).mpr ⟨⟨TD.name q a⟩, by simpa using hM⟩
  have hpb : (q, [Sum.inl ⟨q, b⟩]) ∈ termFin S M :=
    (mem_termFin S).mpr ⟨⟨TD.name q b⟩, by simpa using hM⟩
  have hva : valP S (q, [Sum.inl ⟨q, a⟩]) = some a := valP_eq S (TD.name q a)
  have hvb : valP S (q, [Sum.inl ⟨q, b⟩]) = some b := valP_eq S (TD.name q b)
  refine ⟨?_, ?_⟩
  · rw [fullsig_answer S hpa, hva, if_pos rfl]
  · rw [fullsig_answer S hpb, hvb, if_neg (fun h => hab (Option.some.inj h).symm)]

end FullSignature

end

end LTIntRelease.LTInt.P01R

