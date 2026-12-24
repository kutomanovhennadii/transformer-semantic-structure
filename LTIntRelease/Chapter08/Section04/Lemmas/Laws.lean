/- Chapter 8, Section 8.4 of the paper: "A Single Learnable Witness". Helper statements for item 2
of Theorem 758: conditional laws of the texts, the gap of the expected risk and the empirical
choice in a finite family. -/
import LTIntRelease.Chapter08.Section04.Definitions

namespace LTIntRelease.LTInt.Ch8
open Finset P01 P01R
noncomputable section

section Laws
variable {Q : Type} {C : Q → Type} {S : P01.Signature.{0, 0, 0} Q C}
  [Fintype Q] [DecidableEq Q] [∀ q, Fintype (C q)] [∀ q, DecidableEq (C q)]
  [∀ q, Fintype (S.Op q)] [∀ q, DecidableEq (S.Op q)]

/-- The conditional law of the token number `i` of the text `ω` when the term has the value `c`.
Only the token after the question depends on `c`; the law of the other tokens is common to all
tables. -/
def conditionalLaw {M : ℕ} (lam : ℝ) (G : Background S) (ω : WitnessText S M) (c : TypedValue C)
    (i : ℕ) (y : LSym S) : ℝ :=
  if i = ω.1.1.2.length + 1 then answerLaw lam G ω.1.1 ⟨ω.1.1.1, ω.2.1⟩ c y
  else contP (witnessLaw (M := M) lam G (languageTable S)) witnessString
    ((witnessString ω).take i) [y]

/-- The probabilities of the answers are positive. -/
theorem witness_ansProb_pos (hit y : Bool) : 0 < ansProb hit y := by
  unfold ansProb
  split_ifs <;> norm_num

/-- The answer law is nonnegative. -/
theorem witness_answerLaw_nonneg {lam : ℝ} (h0 : 0 < lam) (h1 : lam ≤ 1) (G : Background S)
    (p : Q × List (TSym S)) (s c : TypedValue C) (y : LSym S) : 0 ≤ answerLaw lam G p s c y := by
  rcases y with a | b | b | u
  · exact mul_nonneg (by linarith) (G.nonneg _ _ _)
  · exact mul_nonneg (by linarith) (G.nonneg _ _ _)
  · exact mul_nonneg h0.le (witness_ansProb_pos _ _).le
  · exact mul_nonneg (by linarith) (G.nonneg _ _ _)

/-- The answer law is a probability law on the symbols. -/
theorem witness_answerLaw_sum (lam : ℝ) (G : Background S) (p : Q × List (TSym S))
    (s c : TypedValue C) : ∑ y, answerLaw lam G p s c y = 1 := by
  have hz : ∀ b : Bool, G.law p s (Sum.inr (Sum.inr (Sum.inl b))) = 0 := G.answers_zero p s
  have key : ∀ y : LSym S, answerLaw lam G p s c y = (1 - lam) * G.law p s y +
      lam * ((if y = ansL S true then ansProb (decide (c = s)) true else 0) +
        (if y = ansL S false then ansProb (decide (c = s)) false else 0)) := by
    intro y
    rcases y with a | b | b | u
    · simp [answerLaw, ansL]
    · simp [answerLaw, ansL]
    · cases b <;> simp [answerLaw, ansL, hz]
    · simp [answerLaw, ansL]
  simp only [key]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, G.sum_one, ← Finset.mul_sum,
    Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
  simp only [Finset.mem_univ, if_true]
  rw [ansProb_sum]
  ring

/-- A nonzero value of the answer law stays nonzero when the value of the term changes. -/
theorem witness_answerLaw_ne_zero {lam : ℝ} (h0 : 0 < lam) (G : Background S)
    (p : Q × List (TSym S)) (s c c' : TypedValue C) (y : LSym S)
    (h : answerLaw lam G p s c y ≠ 0) : answerLaw lam G p s c' y ≠ 0 := by
  rcases y with a | b | b | u
  · exact h
  · exact h
  · exact (mul_pos h0 (witness_ansProb_pos _ _)).ne'
  · exact h

/-- The real computation behind the relative entropy of the two answers. -/
theorem witness_kl_real {lam : ℝ} (h0 : 0 < lam) (b1 b2 : Bool) :
    lam * ansProb b1 true * (Real.log (lam * ansProb b1 true) - Real.log (lam * ansProb b2 true)) +
    lam * ansProb b1 false *
      (Real.log (lam * ansProb b1 false) - Real.log (lam * ansProb b2 false)) =
      if b1 = b2 then 0 else lam * Real.log 3 / 2 := by
  have hg : Real.log (lam * (3 / 4)) - Real.log (lam * (1 / 4)) = Real.log 3 := by
    rw [← Real.log_div (by positivity) (by positivity)]
    congr 1
    field_simp
  have a1 : ansProb true true = 3 / 4 := by simp [ansProb]
  have a2 : ansProb true false = 1 / 4 := by simp [ansProb]
  have a3 : ansProb false true = 1 / 4 := by simp [ansProb]
  have a4 : ansProb false false = 3 / 4 := by simp [ansProb]
  cases b1 <;> cases b2
  · simp only [if_true]
    ring
  · rw [if_neg (by decide), a3, a4, a1, a2]
    linear_combination (lam / 2) * hg
  · rw [if_neg (by decide), a1, a2, a3, a4]
    linear_combination (lam / 2) * hg
  · simp only [if_true]
    ring

/-- The relative entropy of the answer law: it vanishes if both values give the same hit and
equals `λ log 3 / 2` otherwise. -/
theorem witness_answerLaw_kl {lam : ℝ} (h0 : 0 < lam) (G : Background S)
    (p : Q × List (TSym S)) (s c c' : TypedValue C) :
    ∑ y, answerLaw lam G p s c y *
        (Real.log (answerLaw lam G p s c y) - Real.log (answerLaw lam G p s c' y)) =
      if decide (c = s) = decide (c' = s) then 0 else lam * Real.log 3 / 2 := by
  have key : ∀ y : LSym S, answerLaw lam G p s c y *
        (Real.log (answerLaw lam G p s c y) - Real.log (answerLaw lam G p s c' y)) =
      (if y = ansL S true then lam * ansProb (decide (c = s)) true *
        (Real.log (lam * ansProb (decide (c = s)) true) -
          Real.log (lam * ansProb (decide (c' = s)) true)) else 0) +
      (if y = ansL S false then lam * ansProb (decide (c = s)) false *
        (Real.log (lam * ansProb (decide (c = s)) false) -
          Real.log (lam * ansProb (decide (c' = s)) false)) else 0) := by
    intro y
    rcases y with a | b | b | u
    · simp [answerLaw, ansL]
    · simp [answerLaw, ansL]
    · cases b <;> simp [answerLaw, ansL]
    · simp [answerLaw, ansL]
  simp only [key]
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
  simp only [Finset.mem_univ, if_true]
  rw [witness_kl_real h0]

/-- The prefix of a text of the form `term ?_s r`. -/
theorem witness_prefix_iff {M : ℕ} (ω : WitnessText S M) (t : List (TSym S)) (q : Q)
    (s : Option (C q)) (r : List (LSym S)) :
    t.map Sum.inl ++ quesL S q s :: r <+: witnessString ω ↔
      t = ω.1.1.2 ∧ (⟨q, s⟩ : Σ q, Option (C q)) = ⟨ω.1.1.1, ω.2.1⟩ ∧
        r <+: ω.2.2 :: (if ω.2.2 = eosL S then [] else [eosL S]) := by
  unfold witnessString
  rw [map_inl_prefix]
  simp only [Sum.inl.injEq]

/-- A string of term symbols is a prefix of a text with a question after the term exactly when
it is a prefix of the term. -/
theorem witness_map_inl_prefix_term {α β : Type*} (u v : List α) (x : β) (r : List (α ⊕ β)) :
    u.map Sum.inl <+: v.map Sum.inl ++ Sum.inr x :: r ↔ u <+: v := by
  induction u generalizing v with
  | nil => simp
  | cons c us ih =>
    cases v with
    | nil => simp
    | cons b bs => simp [ih]

/-- The prefix condition of a string of term symbols does not depend on the token after the
question. -/
theorem witness_prefix_term {M : ℕ} (u : List (TSym S)) (p : termFin S M)
    (s : Option (C p.1.1)) (y y' : LSym S) :
    u.map Sum.inl <+: witnessString (⟨p, (s, y)⟩ : WitnessText S M) ↔
      u.map Sum.inl <+: witnessString (⟨p, (s, y')⟩ : WitnessText S M) := by
  simp only [witnessString]
  rw [witness_map_inl_prefix_term, witness_map_inl_prefix_term]

/-- The same for a string of term symbols followed by one more symbol. -/
theorem witness_prefix_term_snoc {M : ℕ} (u : List (TSym S)) (y₁ : LSym S) (p : termFin S M)
    (s : Option (C p.1.1)) (y y' : LSym S) :
    u.map Sum.inl ++ [y₁] <+: witnessString (⟨p, (s, y)⟩ : WitnessText S M) ↔
      u.map Sum.inl ++ [y₁] <+: witnessString (⟨p, (s, y')⟩ : WitnessText S M) := by
  rcases y₁ with a | x
  · have e : u.map Sum.inl ++ [(Sum.inl a : LSym S)] = (u ++ [a]).map Sum.inl := by simp
    rw [e]
    exact witness_prefix_term _ p s y y'
  · simp only [witnessString, List.cons_append, List.nil_append]
    simp only [witnessString, map_inl_prefix, List.nil_prefix, and_true]

/-- If the prefix condition of a string does not depend on the token after the question, then
the mass of its cylinder does not depend on the table. -/
theorem witness_cylP_indep {M : ℕ} (lam : ℝ) (G : Background S) (h h' : OperationTable S)
    (z : List (LSym S))
    (hz : ∀ (p : termFin S M) (s : Option (C p.1.1)) (y y' : LSym S),
      z <+: witnessString (⟨p, (s, y)⟩ : WitnessText S M) ↔
        z <+: witnessString (⟨p, (s, y')⟩ : WitnessText S M)) :
    cylP (witnessLaw (M := M) lam G h) witnessString z =
      cylP (witnessLaw (M := M) lam G h') witnessString z := by
  have key : ∀ hh : OperationTable S, cylP (witnessLaw (M := M) lam G hh) witnessString z =
      ∑ p : termFin S M, ∑ s : Option (C p.1.1),
        if z <+: witnessString (⟨p, (s, eosL S)⟩ : WitnessText S M)
          then (1 : ℝ) / (termFin S M).card * (1 / Fintype.card (Option (C p.1.1))) else 0 := by
    intro hh
    unfold cylP cyl
    rw [Finset.sum_filter, Fintype.sum_sigma]
    apply Finset.sum_congr rfl
    intro p _
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro s _
    by_cases hc : z <+: witnessString (⟨p, (s, eosL S)⟩ : WitnessText S M)
    · rw [if_pos hc]
      calc _ = ∑ y, 1 / (termFin S M).card * (1 / Fintype.card (Option (C p.1.1))) *
            answerLaw lam G p.1 ⟨p.1.1, s⟩ ⟨p.1.1, valueOf hh p.1⟩ y := by
            refine Finset.sum_congr rfl (fun y _ => ?_)
            rw [if_pos ((hz p s y _).2 hc)]
            rfl
        _ = _ := by rw [← Finset.mul_sum, witness_answerLaw_sum, mul_one]
    · rw [if_neg hc]
      refine Finset.sum_eq_zero (fun y _ => ?_)
      rw [if_neg (fun hy => hc ((hz p s y _).1 hy))]
  rw [key h, key h']

/-- Before the question the conditional law does not depend on the table. -/
theorem witness_contP_term {M : ℕ} (lam : ℝ) (G : Background S) (h h' : OperationTable S)
    (u : List (TSym S)) (y : LSym S) :
    contP (witnessLaw (M := M) lam G h) witnessString (u.map Sum.inl) [y] =
      contP (witnessLaw (M := M) lam G h') witnessString (u.map Sum.inl) [y] := by
  unfold contP
  rw [witness_cylP_indep lam G h h' (u.map Sum.inl ++ [y])
      (fun p s y₂ y' => witness_prefix_term_snoc u y p s y₂ y'),
    witness_cylP_indep lam G h h' (u.map Sum.inl)
      (fun p s y₂ y' => witness_prefix_term u p s y₂ y')]

/-- The mass of the cylinder of a prefix `t ?_s r`. -/
theorem witness_cylP_ques {M : ℕ} (lam : ℝ) (G : Background S) (h : OperationTable S) {q : Q}
    {t : List (TSym S)} (hp : (q, t) ∈ termFin S M) (s : Option (C q)) (r : List (LSym S)) :
    cylP (witnessLaw (M := M) lam G h) witnessString (t.map Sum.inl ++ quesL S q s :: r) =
      1 / (termFin S M).card * (1 / Fintype.card (Option (C q))) *
        ∑ y : LSym S, if r <+: y :: (if y = eosL S then [] else [eosL S])
          then answerLaw lam G (q, t) ⟨q, s⟩ ⟨q, valueOf h (q, t)⟩ y else 0 := by
  let e : LSym S ↪ WitnessText S M :=
    ⟨fun y => ⟨⟨(q, t), hp⟩, (s, y)⟩,
      fun _ _ hh => congrArg (fun ω : WitnessText S M => ω.2.2) hh⟩
  haveI hdec : DecidablePred
      (fun y : LSym S => r <+: y :: (if y = eosL S then [] else [eosL S])) :=
    fun y => inferInstance
  have hcyl : cyl (witnessString (S := S) (M := M)) (t.map Sum.inl ++ quesL S q s :: r) =
      (Finset.univ.filter
        (fun y : LSym S => r <+: y :: (if y = eosL S then [] else [eosL S]))).map e := by
    ext ω
    rcases ω with ⟨⟨⟨q', t'⟩, hp'⟩, s', y'⟩
    simp only [cyl, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
    rw [witness_prefix_iff]
    constructor
    · rintro ⟨rfl, h2, h3⟩
      simp only [Sigma.mk.inj_iff] at h2
      obtain ⟨rfl, hs⟩ := h2
      cases eq_of_heq hs
      exact ⟨y', h3, rfl⟩
    · rintro ⟨y, hy, he⟩
      simp only [e, Function.Embedding.coeFn_mk] at he
      simp only [Sigma.mk.inj_iff, Subtype.mk.injEq, Prod.mk.injEq] at he
      obtain ⟨⟨rfl, rfl⟩, h'⟩ := he
      simp only [heq_eq_eq, Prod.mk.injEq] at h'
      obtain ⟨rfl, rfl⟩ := h'
      exact ⟨rfl, rfl, hy⟩
  unfold cylP
  rw [hcyl, Finset.sum_map, Finset.sum_filter, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  by_cases hy : r <+: y :: (if y = eosL S then [] else [eosL S])
  · rw [if_pos hy, if_pos hy]
    rfl
  · rw [if_neg hy, if_neg hy, mul_zero]

/-- The share of the pair of a term and a question is positive. -/
theorem witness_share_pos {M : ℕ} {q : Q} {t : List (TSym S)} (hp : (q, t) ∈ termFin S M) :
    (0 : ℝ) < 1 / (termFin S M).card * (1 / Fintype.card (Option (C q))) := by
  have h1 := termFin_card_pos S hp
  have h2 : (0 : ℝ) < Fintype.card (Option (C q)) := by exact_mod_cast Fintype.card_pos
  positivity

/-- The sum over the symbols after the question, without a condition, is one. -/
theorem witness_sum_nil (lam : ℝ) (G : Background S) (h : OperationTable S) (q : Q)
    (t : List (TSym S)) (s : Option (C q)) :
    (∑ y' : LSym S, if ([] : List (LSym S)) <+: y' :: (if y' = eosL S then [] else [eosL S])
      then answerLaw lam G (q, t) ⟨q, s⟩ ⟨q, valueOf h (q, t)⟩ y' else 0) = 1 := by
  rw [← witness_answerLaw_sum lam G (q, t) ⟨q, s⟩ ⟨q, valueOf h (q, t)⟩]
  exact Finset.sum_congr rfl (fun y' _ => if_pos List.nil_prefix)

/-- The conditional law of the token after the question. -/
theorem witness_contP_answer {M : ℕ} (lam : ℝ) (G : Background S) (h : OperationTable S) {q : Q}
    {t : List (TSym S)} (hp : (q, t) ∈ termFin S M) (s : Option (C q)) (y : LSym S) :
    contP (witnessLaw (M := M) lam G h) witnessString (t.map Sum.inl ++ [quesL S q s]) [y] =
      answerLaw lam G (q, t) ⟨q, s⟩ ⟨q, valueOf h (q, t)⟩ y := by
  have e1 : t.map Sum.inl ++ [quesL S q s] ++ [y] = t.map Sum.inl ++ quesL S q s :: [y] := by simp
  unfold contP
  rw [e1, witness_cylP_ques lam G h hp s [y], witness_cylP_ques lam G h hp s []]
  have hpos := witness_share_pos hp
  have hnum : (∑ y' : LSym S, if [y] <+: y' :: (if y' = eosL S then [] else [eosL S])
      then answerLaw lam G (q, t) ⟨q, s⟩ ⟨q, valueOf h (q, t)⟩ y' else 0) =
      answerLaw lam G (q, t) ⟨q, s⟩ ⟨q, valueOf h (q, t)⟩ y := by
    rw [Finset.sum_eq_single y]
    · rw [if_pos]
      rw [List.cons_prefix_cons]
      exact ⟨rfl, List.nil_prefix⟩
    · intro b _ hb
      rw [if_neg]
      rw [List.cons_prefix_cons]
      exact fun hh => hb hh.1.symm
    · intro hy
      exact absurd (Finset.mem_univ y) hy
  rw [hnum, witness_sum_nil, mul_one]
  exact mul_div_cancel_left₀ _ hpos.ne'

/-- The conditional law of the token after the answer: the text ends. -/
theorem witness_contP_next {M : ℕ} (lam : ℝ) (G : Background S) (h : OperationTable S) {q : Q}
    {t : List (TSym S)} (hp : (q, t) ∈ termFin S M) (s : Option (C q)) {y₀ : LSym S}
    (hy₀ : y₀ ≠ eosL S) (hA : answerLaw lam G (q, t) ⟨q, s⟩ ⟨q, valueOf h (q, t)⟩ y₀ ≠ 0)
    (y : LSym S) :
    contP (witnessLaw (M := M) lam G h) witnessString (t.map Sum.inl ++ [quesL S q s, y₀]) [y] =
      if y = eosL S then 1 else 0 := by
  have e1 : t.map Sum.inl ++ [quesL S q s, y₀] ++ [y] =
      t.map Sum.inl ++ quesL S q s :: [y₀, y] := by simp
  unfold contP
  rw [e1, witness_cylP_ques lam G h hp s [y₀, y], witness_cylP_ques lam G h hp s [y₀]]
  have hpos := witness_share_pos hp
  have e2 : ∀ y' : LSym S, ([y₀, y] <+: y' :: (if y' = eosL S then [] else [eosL S])) ↔
      (y₀ = y' ∧ y = eosL S) := by
    intro y'
    by_cases h' : y₀ = y'
    · subst h'
      simp [hy₀]
    · simp [List.cons_prefix_cons, h']
  have e3 : ∀ y' : LSym S, ([y₀] <+: y' :: (if y' = eosL S then [] else [eosL S])) ↔ y₀ = y' := by
    intro y'
    rw [List.cons_prefix_cons]
    exact ⟨fun hh => hh.1, fun hh => ⟨hh, List.nil_prefix⟩⟩
  have hnum : (∑ y' : LSym S, if [y₀, y] <+: y' :: (if y' = eosL S then [] else [eosL S])
      then answerLaw lam G (q, t) ⟨q, s⟩ ⟨q, valueOf h (q, t)⟩ y' else 0) =
      if y = eosL S then answerLaw lam G (q, t) ⟨q, s⟩ ⟨q, valueOf h (q, t)⟩ y₀ else 0 := by
    rw [Finset.sum_eq_single y₀]
    · by_cases hy : y = eosL S
      · rw [if_pos ((e2 y₀).2 ⟨rfl, hy⟩), if_pos hy]
      · rw [if_neg (fun hh => hy ((e2 y₀).1 hh).2), if_neg hy]
    · intro b _ hb
      rw [if_neg (fun hh => hb ((e2 b).1 hh).1.symm)]
    · intro hy
      exact absurd (Finset.mem_univ y₀) hy
  have hden : (∑ y' : LSym S, if [y₀] <+: y' :: (if y' = eosL S then [] else [eosL S])
      then answerLaw lam G (q, t) ⟨q, s⟩ ⟨q, valueOf h (q, t)⟩ y' else 0) =
      answerLaw lam G (q, t) ⟨q, s⟩ ⟨q, valueOf h (q, t)⟩ y₀ := by
    rw [Finset.sum_eq_single y₀]
    · rw [if_pos ((e3 y₀).2 rfl)]
    · intro b _ hb
      rw [if_neg (fun hh => hb ((e3 b).1 hh).symm)]
    · intro hy
      exact absurd (Finset.mem_univ y₀) hy
  rw [hnum, hden]
  by_cases hy : y = eosL S
  · rw [if_pos hy, if_pos hy]
    exact div_self (mul_ne_zero hpos.ne' hA)
  · rw [if_neg hy, if_neg hy, mul_zero, zero_div]

/-- The conditional probabilities of the tokens of a text of positive mass under the law of the
table `h`. -/
theorem contP_witnessLaw {M : ℕ} {lam : ℝ} (h0 : 0 < lam) (h1 : lam ≤ 1) (G : Background S)
    (h : OperationTable S) (ω : WitnessText S M)
    (hω : 0 < witnessLaw lam G (languageTable S) ω) {i : ℕ} (hi : i < (witnessString ω).length)
    (y : LSym S) :
    contP (witnessLaw (M := M) lam G h) witnessString ((witnessString ω).take i) [y] =
      conditionalLaw lam G ω ⟨ω.1.1.1, valueOf h ω.1.1⟩ i y := by
  rcases ω with ⟨⟨⟨q, t⟩, hp⟩, s, y₀⟩
  have hws : witnessString (⟨⟨(q, t), hp⟩, s, y₀⟩ : WitnessText S M) =
      t.map Sum.inl ++ quesL S q s :: y₀ :: (if y₀ = eosL S then [] else [eosL S]) := rfl
  have hA : answerLaw lam G (q, t) ⟨q, s⟩ ⟨q, valueOf (languageTable S) (q, t)⟩ y₀ ≠ 0 := by
    intro hA0
    have h2 : witnessLaw lam G (languageTable S) (⟨⟨(q, t), hp⟩, s, y₀⟩ : WitnessText S M) = 0 := by
      simp only [witnessLaw]
      rw [hA0, mul_zero]
    exact absurd h2 hω.ne'
  have hA' : answerLaw lam G (q, t) ⟨q, s⟩ ⟨q, valueOf h (q, t)⟩ y₀ ≠ 0 :=
    witness_answerLaw_ne_zero h0 G _ _ _ _ _ hA
  rw [hws] at hi
  rcases Nat.lt_or_ge i (t.length + 1) with hle | hge
  · -- the prefix consists of term symbols
    have e : (witnessString (⟨⟨(q, t), hp⟩, s, y₀⟩ : WitnessText S M)).take i =
        (t.take i).map Sum.inl := by
      rw [hws, List.take_append_of_le_length (by simp; omega), List.map_take]
    have hne : ¬ (i = t.length + 1) := by omega
    simp only [conditionalLaw, if_neg hne]
    rw [e]
    exact witness_contP_term lam G h _ _ _
  · rcases Nat.eq_or_lt_of_le hge with heq | hlt
    · -- the token after the question
      subst heq
      have e : (witnessString (⟨⟨(q, t), hp⟩, s, y₀⟩ : WitnessText S M)).take (t.length + 1) =
          t.map Sum.inl ++ [quesL S q s] := by
        have e0 : witnessString (⟨⟨(q, t), hp⟩, s, y₀⟩ : WitnessText S M) =
            (t.map Sum.inl ++ [quesL S q s]) ++ y₀ :: (if y₀ = eosL S then [] else [eosL S]) := by
          rw [hws]
          simp
        rw [e0]
        exact List.take_left' (by simp)
      simp only [conditionalLaw, if_true]
      rw [e]
      exact witness_contP_answer lam G h hp s y
    · -- the token after the answer
      have hi2 : i = t.length + 2 := by
        by_cases hy : y₀ = eosL S
        · simp [hy] at hi
          omega
        · simp [hy] at hi
          omega
      have hy₀ : y₀ ≠ eosL S := by
        intro hy
        simp [hy] at hi
        omega
      subst hi2
      have e : (witnessString (⟨⟨(q, t), hp⟩, s, y₀⟩ : WitnessText S M)).take (t.length + 2) =
          t.map Sum.inl ++ [quesL S q s, y₀] := by
        have e0 : witnessString (⟨⟨(q, t), hp⟩, s, y₀⟩ : WitnessText S M) =
            (t.map Sum.inl ++ [quesL S q s, y₀]) ++ [eosL S] := by
          rw [hws]
          simp [hy₀]
        rw [e0]
        exact List.take_left' (by simp)
      have hne : ¬ (t.length + 2 = t.length + 1) := by omega
      simp only [conditionalLaw, if_neg hne]
      rw [e]
      rw [witness_contP_next lam G h hp s hy₀ hA' y, witness_contP_next lam G _ hp s hy₀ hA y]

/-- The value of a single-use term is the entry of the table. -/
theorem valueOf_useTerm (h : OperationTable S) {q : Q} (f : S.Op q) (a : ∀ i, C (S.arg f i)) :
    valueOf h (q, useTerm S f a) = h q f a := by
  have hne : Nonempty (TD S q (useTerm S f a)) := ⟨useTD S f a⟩
  unfold valueOf
  rw [dif_pos hne, Subsingleton.elim hne.some (useTD S f a)]
  show strictApply (h q f) (fun i => some (a i)) = h q f a
  unfold strictApply
  simp

/-- The law of the texts is nonnegative. -/
theorem witness_witnessLaw_nonneg {M : ℕ} {lam : ℝ} (h0 : 0 < lam) (h1 : lam ≤ 1)
    (G : Background S) (h : OperationTable S) (ω : WitnessText S M) :
    0 ≤ witnessLaw lam G h ω := by
  unfold witnessLaw
  exact mul_nonneg (by positivity) (witness_answerLaw_nonneg h0 h1 G _ _ _ _)

/-- Under the law of the language, the loss of a table differs from the loss of the language
table only by the logarithm of the answer. -/
theorem witness_loss_diff {M : ℕ} {lam : ℝ} (h0 : 0 < lam) (h1 : lam ≤ 1) (G : Background S)
    (h : OperationTable S) (ω : WitnessText S M) :
    witnessLaw lam G (languageTable S) ω *
        (tokenLoss lam G h ω - tokenLoss lam G (languageTable S) ω) =
      witnessLaw lam G (languageTable S) ω *
        (Real.log (answerLaw lam G ω.1.1 ⟨ω.1.1.1, ω.2.1⟩
            ⟨ω.1.1.1, valueOf (languageTable S) ω.1.1⟩ ω.2.2) -
          Real.log (answerLaw lam G ω.1.1 ⟨ω.1.1.1, ω.2.1⟩ ⟨ω.1.1.1, valueOf h ω.1.1⟩ ω.2.2)) := by
  rcases (witness_witnessLaw_nonneg h0 h1 G (languageTable S) ω).eq_or_lt with hz | hpos
  · rw [← hz, zero_mul, zero_mul]
  · congr 1
    have hterm : ∀ (x : OperationTable S) (i : Fin (witnessString ω).length),
        -Real.log (contP (witnessLaw (M := M) lam G x) witnessString
            ((witnessString ω).take i) [(witnessString ω).get i]) =
          -Real.log (conditionalLaw lam G ω ⟨ω.1.1.1, valueOf x ω.1.1⟩ i
            ((witnessString ω).get i)) := by
      intro x i
      rw [contP_witnessLaw h0 h1 G x ω hpos i.2]
    unfold tokenLoss
    rw [← Finset.sum_sub_distrib]
    simp only [hterm]
    rcases ω with ⟨⟨⟨q, t⟩, hp⟩, s, y₀⟩
    have hws : witnessString (⟨⟨(q, t), hp⟩, s, y₀⟩ : WitnessText S M) =
        t.map Sum.inl ++ quesL S q s :: y₀ :: (if y₀ = eosL S then [] else [eosL S]) := rfl
    have hlen : t.length + 1 <
        (witnessString (⟨⟨(q, t), hp⟩, s, y₀⟩ : WitnessText S M)).length := by
      rw [hws]
      by_cases hy : y₀ = eosL S <;> simp [hy]
    have hget : (witnessString (⟨⟨(q, t), hp⟩, s, y₀⟩ : WitnessText S M)).get
        ⟨t.length + 1, hlen⟩ = y₀ := by
      have key : ∀ (l : List (LSym S))
          (hl : l = t.map Sum.inl ++ quesL S q s :: y₀ :: (if y₀ = eosL S then [] else [eosL S]))
          (hlen' : t.length + 1 < l.length), l.get ⟨t.length + 1, hlen'⟩ = y₀ := by
        intro l hl
        subst hl
        intro hlen'
        simp
      exact key _ hws hlen
    rw [Finset.sum_eq_single (⟨t.length + 1, hlen⟩ :
      Fin (witnessString (⟨⟨(q, t), hp⟩, s, y₀⟩ : WitnessText S M)).length)]
    · have hif : ∀ c : TypedValue C,
          conditionalLaw lam G (⟨⟨(q, t), hp⟩, s, y₀⟩ : WitnessText S M) c (t.length + 1) y₀ =
            answerLaw lam G (q, t) ⟨q, s⟩ c y₀ := fun c => by simp [conditionalLaw]
      rw [hget]
      dsimp only
      rw [hif, hif]
      ring
    · intro i _ hi
      have hne : (i : ℕ) ≠ t.length + 1 := fun e => hi (Fin.ext e)
      simp [conditionalLaw, hne]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem

/-- The difference of the risks of a table and of the language table. -/
theorem witness_risk_diff {M : ℕ} {lam : ℝ} (h0 : 0 < lam) (h1 : lam ≤ 1) (G : Background S)
    (h : OperationTable S) :
    tableRisk M lam G h - tableRisk M lam G (languageTable S) =
      ∑ p : termFin S M, ∑ s : Option (C p.1.1),
        1 / (termFin S M).card * (1 / Fintype.card (Option (C p.1.1))) *
          (if decide ((⟨p.1.1, valueOf (languageTable S) p.1⟩ : TypedValue C) = ⟨p.1.1, s⟩) =
              decide ((⟨p.1.1, valueOf h p.1⟩ : TypedValue C) = ⟨p.1.1, s⟩)
            then 0 else lam * Real.log 3 / 2) := by
  have e : tableRisk M lam G h - tableRisk M lam G (languageTable S) =
      ∑ ω : WitnessText S M, witnessLaw lam G (languageTable S) ω *
        (tokenLoss lam G h ω - tokenLoss lam G (languageTable S) ω) := by
    unfold tableRisk
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun ω _ => by ring)
  rw [e, Finset.sum_congr rfl (fun ω _ => witness_loss_diff h0 h1 G h ω), Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro p _
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro s _
  have hkl := witness_answerLaw_kl h0 G p.1 ⟨p.1.1, s⟩ ⟨p.1.1, valueOf (languageTable S) p.1⟩
    ⟨p.1.1, valueOf h p.1⟩
  rw [← hkl, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  simp only [witnessLaw]
  ring

/-- The mass of a diagnostic prefix. -/
theorem witness_diagnosticMass {M : ℕ} (hM : ∀ q (f : S.Op q) (a : ∀ i, C (S.arg f i)),
    (useTerm S f a).length ≤ M) (lam : ℝ) (G : Background S)
    (r : Σ r : SignatureRow S, Option (C r.1)) :
    diagnosticMass S M lam G r =
      1 / (termFin S M).card * (1 / Fintype.card (Option (C r.1.1))) := by
  have hp : (r.1.1, useTerm S r.1.2.1 r.1.2.2) ∈ termFin S M :=
    (mem_termFin S).mpr ⟨⟨useTD S r.1.2.1 r.1.2.2⟩, hM _ _ _⟩
  unfold diagnosticMass
  rw [witness_cylP_ques lam G (languageTable S) hp r.2 [], witness_sum_nil, mul_one]

/-- A sum of nonnegative terms is at least the sum of two of its terms. -/
theorem witness_two_terms {α : Type} [Fintype α] {β : α → Type} [∀ a, Fintype (β a)]
    (F : ∀ a, β a → ℝ) (hF : ∀ a b, 0 ≤ F a b) (a₀ : α) (u v : β a₀) (huv : u ≠ v) :
    F a₀ u + F a₀ v ≤ ∑ a, ∑ b, F a b := by
  classical
  calc F a₀ u + F a₀ v = ∑ b ∈ {u, v}, F a₀ b := (Finset.sum_pair huv).symm
    _ ≤ ∑ b, F a₀ b :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun b _ _ => hF a₀ b)
    _ ≤ ∑ a, ∑ b, F a b :=
      Finset.single_le_sum (f := fun a => ∑ b, F a b)
        (fun a _ => Finset.sum_nonneg (fun b _ => hF a b)) (Finset.mem_univ a₀)

/-- The risk gap `δ = μ_min λ log 3` of item 2. -/
theorem risk_gap {M : ℕ} (hM : ∀ q (f : S.Op q) (a : ∀ i, C (S.arg f i)),
    (useTerm S f a).length ≤ M) {lam : ℝ} (h0 : 0 < lam) (h1 : lam ≤ 1) (G : Background S)
    (h : OperationTable S) (hh : h ≠ languageTable S) :
    0 < riskGap S M lam G ∧
      tableRisk M lam G (languageTable S) + riskGap S M lam G ≤ tableRisk M lam G h := by
  obtain ⟨q, f, a, hne⟩ : ∃ (q : Q) (f : S.Op q) (a : ∀ i, C (S.arg f i)),
      h q f a ≠ languageTable S q f a := by
    by_contra hcon
    push_neg at hcon
    exact hh (funext fun q => funext fun f => funext fun a => hcon q f a)
  have hp0 : (q, useTerm S f a) ∈ termFin S M :=
    (mem_termFin S).mpr ⟨⟨useTD S f a⟩, hM q f a⟩
  let p0 : termFin S M := ⟨(q, useTerm S f a), hp0⟩
  let u : Option (C q) := languageTable S q f a
  let v : Option (C q) := h q f a
  have huv : u ≠ v := fun e => hne e.symm
  haveI : Nonempty (Σ r : SignatureRow S, Option (C r.1)) := ⟨⟨⟨q, f, a⟩, u⟩⟩
  have hbdd : BddBelow (Set.range fun r : (Σ r : SignatureRow S, Option (C r.1)) =>
      diagnosticMass S M lam G r) := (Set.finite_range _).bddBelow
  have hinf : ∀ r, ⨅ r', diagnosticMass S M lam G r' ≤ diagnosticMass S M lam G r :=
    fun r => ciInf_le hbdd r
  have hinfpos : 0 < ⨅ r', diagnosticMass S M lam G r' := by
    obtain ⟨i0, hi0⟩ := exists_eq_ciInf_of_finite
      (f := fun r' : (Σ r : SignatureRow S, Option (C r.1)) => diagnosticMass S M lam G r')
    rw [← hi0, witness_diagnosticMass hM]
    exact witness_share_pos ((mem_termFin S).mpr ⟨⟨useTD S i0.1.2.1 i0.1.2.2⟩, hM _ _ _⟩)
  have hlog : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hδ : 0 < riskGap S M lam G := by
    unfold riskGap
    exact mul_pos (mul_pos hinfpos h0) hlog
  refine ⟨hδ, ?_⟩
  let K : ∀ p : termFin S M, Option (C p.1.1) → ℝ := fun p s =>
    if decide ((⟨p.1.1, valueOf (languageTable S) p.1⟩ : TypedValue C) = ⟨p.1.1, s⟩) =
        decide ((⟨p.1.1, valueOf h p.1⟩ : TypedValue C) = ⟨p.1.1, s⟩)
      then 0 else lam * Real.log 3 / 2
  let F : ∀ p : termFin S M, Option (C p.1.1) → ℝ := fun p s =>
    1 / (termFin S M).card * (1 / Fintype.card (Option (C p.1.1))) * K p s
  have hdiff : tableRisk M lam G h - tableRisk M lam G (languageTable S) =
      ∑ p : termFin S M, ∑ s : Option (C p.1.1), F p s := witness_risk_diff h0 h1 G h
  have hF : ∀ (p : termFin S M) (s : Option (C p.1.1)), 0 ≤ F p s := by
    intro p s
    refine mul_nonneg (witness_share_pos (q := p.1.1) (t := p.1.2) p.2).le ?_
    show 0 ≤ K p s
    simp only [K]
    split_ifs
    · exact le_rfl
    · exact div_nonneg (mul_nonneg h0.le hlog.le) zero_le_two
  have hKu : K p0 u = lam * Real.log 3 / 2 := by
    show (if decide ((⟨q, valueOf (languageTable S) (q, useTerm S f a)⟩ : TypedValue C) = ⟨q, u⟩) =
        decide ((⟨q, valueOf h (q, useTerm S f a)⟩ : TypedValue C) = ⟨q, u⟩)
      then 0 else lam * Real.log 3 / 2) = _
    rw [valueOf_useTerm, valueOf_useTerm]
    have e1 : decide ((⟨q, languageTable S q f a⟩ : TypedValue C) = ⟨q, u⟩) = true :=
      decide_eq_true rfl
    have e2 : decide ((⟨q, h q f a⟩ : TypedValue C) = ⟨q, u⟩) = false := by
      apply decide_eq_false
      intro e
      exact hne (eq_of_heq (Sigma.mk.inj_iff.mp e).2)
    rw [e1, e2]
    rfl
  have hKv : K p0 v = lam * Real.log 3 / 2 := by
    show (if decide ((⟨q, valueOf (languageTable S) (q, useTerm S f a)⟩ : TypedValue C) = ⟨q, v⟩) =
        decide ((⟨q, valueOf h (q, useTerm S f a)⟩ : TypedValue C) = ⟨q, v⟩)
      then 0 else lam * Real.log 3 / 2) = _
    rw [valueOf_useTerm, valueOf_useTerm]
    have e1 : decide ((⟨q, languageTable S q f a⟩ : TypedValue C) = ⟨q, v⟩) = false := by
      apply decide_eq_false
      intro e
      exact hne (eq_of_heq (Sigma.mk.inj_iff.mp e).2).symm
    have e2 : decide ((⟨q, h q f a⟩ : TypedValue C) = ⟨q, v⟩) = true := decide_eq_true rfl
    rw [e1, e2]
    rfl
  have hmin : ⨅ r', diagnosticMass S M lam G r' ≤
      1 / (termFin S M).card * (1 / Fintype.card (Option (C q))) := by
    have := hinf ⟨⟨q, f, a⟩, u⟩
    rwa [witness_diagnosticMass hM] at this
  have hsum := witness_two_terms (β := fun p : termFin S M => Option (C p.1.1)) F hF p0 u v huv
  have hFu : F p0 u = 1 / (termFin S M).card * (1 / Fintype.card (Option (C q))) *
      (lam * Real.log 3 / 2) := by
    show 1 / (termFin S M).card * (1 / Fintype.card (Option (C q))) * K p0 u = _
    rw [hKu]
  have hFv : F p0 v = 1 / (termFin S M).card * (1 / Fintype.card (Option (C q))) *
      (lam * Real.log 3 / 2) := by
    show 1 / (termFin S M).card * (1 / Fintype.card (Option (C q))) * K p0 v = _
    rw [hKv]
  have hge : riskGap S M lam G ≤ tableRisk M lam G h - tableRisk M lam G (languageTable S) := by
    rw [hdiff, riskGap]
    refine le_trans ?_ hsum
    rw [hFu, hFv]
    calc (⨅ r', diagnosticMass S M lam G r') * lam * Real.log 3
        = (⨅ r', diagnosticMass S M lam G r') * (lam * Real.log 3) := by ring
      _ ≤ (1 / (termFin S M).card * (1 / Fintype.card (Option (C q)))) * (lam * Real.log 3) :=
          mul_le_mul_of_nonneg_right hmin (mul_pos h0 hlog).le
      _ = _ := by ring
  linarith

end Laws

open MeasureTheory ProbabilityTheory Filter in
/-- Almost surely the empirical frequencies of an independent identically distributed sequence
with values in a finite set converge to the law. -/
theorem selects_freq_ae {Ω : Type} [Fintype Ω] [DecidableEq Ω] (μ : Ω → ℝ) {X : Type}
    [MeasurableSpace X] (Pr : Measure X) [IsProbabilityMeasure Pr] (Y : ℕ → X → Ω)
    (hmeas : ∀ j ω, MeasurableSet (Y j ⁻¹' {ω}))
    (hindep : iIndepFun (m := fun _ => (⊤ : MeasurableSpace Ω)) Y Pr)
    (hlaw : ∀ j ω, Pr.real (Y j ⁻¹' {ω}) = μ ω) :
    ∀ᵐ x ∂Pr, ∀ ω : Ω, Tendsto
      (fun n : ℕ => (∑ j ∈ range n, if Y j x = ω then (1 : ℝ) else 0) / n) atTop (nhds (μ ω)) := by
  letI mΩ : MeasurableSpace Ω := ⊤
  haveI : MeasurableSingletonClass Ω := ⟨fun _ => MeasurableSpace.measurableSet_top⟩
  have hY : ∀ j, Measurable (Y j) := fun j => measurable_to_countable' (hmeas j)
  have hident : ∀ i, IdentDistrib (Y i) (Y 0) Pr Pr := by
    intro i
    refine ⟨(hY i).aemeasurable, (hY 0).aemeasurable, ?_⟩
    haveI : IsProbabilityMeasure (Pr.map (Y i)) := isProbabilityMeasure_map (hY i).aemeasurable
    haveI : IsProbabilityMeasure (Pr.map (Y 0)) := isProbabilityMeasure_map (hY 0).aemeasurable
    rw [ext_iff_measureReal_singleton]
    intro ω
    rw [map_measureReal_apply (hY i) (MeasurableSet.singleton ω),
      map_measureReal_apply (hY 0) (MeasurableSet.singleton ω), hlaw i ω, hlaw 0 ω]
  have hind : iIndepFun Y Pr := hindep
  rw [ae_all_iff]
  intro ω
  have hu : Measurable (fun y : Ω => if y = ω then (1 : ℝ) else 0) := measurable_from_top
  have hind' : iIndepFun (fun j => (fun y : Ω => if y = ω then (1 : ℝ) else 0) ∘ Y j) Pr :=
    hind.comp (fun _ => fun y : Ω => if y = ω then (1 : ℝ) else 0) (fun _ => hu)
  have hint : Integrable ((fun y : Ω => if y = ω then (1 : ℝ) else 0) ∘ Y 0) Pr := by
    refine (integrable_const (1 : ℝ)).mono' (hu.comp (hY 0)).aestronglyMeasurable ?_
    refine Filter.Eventually.of_forall (fun x => ?_)
    by_cases hx : Y 0 x = ω <;> simp [hx]
  have hI : ∫ x, ((fun y : Ω => if y = ω then (1 : ℝ) else 0) ∘ Y 0) x ∂Pr = μ ω := by
    have e : ∀ x, ((fun y : Ω => if y = ω then (1 : ℝ) else 0) ∘ Y 0) x =
        (Y 0 ⁻¹' {ω}).indicator (1 : X → ℝ) x := by
      intro x
      by_cases hx : Y 0 x = ω <;> simp [Set.indicator, hx]
    simp only [e]
    rw [integral_indicator_one (hmeas 0 ω), hlaw 0 ω]
  have hlim := strong_law_ae_real
    (fun j => (fun y : Ω => if y = ω then (1 : ℝ) else 0) ∘ Y j) hint
    (fun i j hij => hind'.indepFun hij) (fun i => (hident i).comp hu)
  filter_upwards [hlim] with x hx
  rw [← hI]
  exact hx

/-- The empirical choice in a finite family on a finite sample space: if `h₀` is the unique
minimum of the expected loss, then almost surely, from some sample size on, every minimizer of the
empirical risk equals `h₀`. -/
theorem eventually_selects_of_gap {T Ω : Type} [Finite T] [Fintype Ω] (μ : Ω → ℝ)
    (loss : T → Ω → ℝ) (h₀ : T)
    (hgap : ∀ h, h ≠ h₀ → ∑ ω, μ ω * loss h₀ ω < ∑ ω, μ ω * loss h ω) :
    EventuallySelects μ loss h₀ := by
  classical
  intro X _ Pr _ Y hmeas hindep hlaw
  filter_upwards [selects_freq_ae μ Pr Y hmeas hindep hlaw] with x hx
  have hemp : ∀ h, Filter.Tendsto (fun n : ℕ => (∑ j ∈ range n, loss h (Y j x)) / n)
      Filter.atTop (nhds (∑ ω, μ ω * loss h ω)) := by
    intro h
    have e : ∀ n : ℕ, (∑ j ∈ range n, loss h (Y j x)) / n =
        ∑ ω, ((∑ j ∈ range n, if Y j x = ω then (1 : ℝ) else 0) / n) * loss h ω := by
      intro n
      have e1 : ∀ j, loss h (Y j x) = ∑ ω, (if Y j x = ω then (1 : ℝ) else 0) * loss h ω := by
        intro j
        simp
      simp_rw [e1]
      rw [Finset.sum_comm, Finset.sum_div]
      refine Finset.sum_congr rfl (fun ω _ => ?_)
      rw [← Finset.sum_mul]
      ring
    simp_rw [e]
    exact tendsto_finset_sum _ (fun ω _ => (hx ω).mul_const _)
  have hev : ∀ h, h ≠ h₀ → ∀ᶠ n : ℕ in Filter.atTop,
      (∑ j ∈ range n, loss h₀ (Y j x)) / n < (∑ j ∈ range n, loss h (Y j x)) / n :=
    fun h hne => (hemp h₀).eventually_lt (hemp h) (hgap h hne)
  have hall : ∀ᶠ n : ℕ in Filter.atTop, ∀ h, h ≠ h₀ →
      (∑ j ∈ range n, loss h₀ (Y j x)) / n < (∑ j ∈ range n, loss h (Y j x)) / n := by
    rw [Filter.eventually_all]
    intro h
    by_cases hne : h = h₀
    · exact Filter.Eventually.of_forall (fun n hh => absurd hne hh)
    · filter_upwards [hev h hne] with n hn using fun _ => hn
  filter_upwards [hall] with n hn h hmin
  by_contra hne
  have h1 := hn h hne
  have h2 := hmin h₀
  linarith

end
end LTIntRelease.LTInt.Ch8
