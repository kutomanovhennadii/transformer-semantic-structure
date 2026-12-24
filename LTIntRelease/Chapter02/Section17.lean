/- Chapter 2, Section 2.17 of the paper: "Probabilistic Witnesses".
Definition 235 and Proposition 236. -/
import LTIntRelease.Chapter02.Section17.Lemmas

namespace LTIntRelease.LTInt.Ch2
open P01R
noncomputable section

/- Definitions 227, 229, 231, 233 and Propositions 228, 230, 232, 234 are numerical examples; they are not formalized. -/

/-! ### Definition 235. Language of the full signature -/

/- Definition 235: `FullSignatureBound` (the bound `M`) and `FullSignatureBound.language` (the texts
`t ?_s y EOS` as a finite probabilistic language of Definition 159) in `Section17/Definitions.lean`;
the alphabet, the terms with their parse trees `P01R.TD`, the values `P01R.TD.val` and the set
`P01R.termFin` of terms of length at most `M` in `Chapter02/Revised/WitnessSig.lean`. The realization of
the algebra by this language is `FullSignatureBound.realization` (Definition 211): the manifestations of an
object are the terms of `𝒯_M` of its type with its value, the use of `f` on `a` and the result are
manifested by the term `useTerm S f a`, and the term graph of a text is `termGraphOf`, the parse tree of
its term restricted to the subterms with a defined value (`Section17/Lemmas/TermGraph.lean`). -/

/-! ### Proposition 236. Language of the full signature -/

/-- Proposition 236. The language of the full signature `Pm.language` of a finite typed partial
algebra `S` with `P(·)` the mass of the cylinder and `cont` the continuation law of Definition 161.
Item 3 spells out the functional completeness of Definition 211 and states it for the realization
`Pm.realization` (`Section17/Lemmas/Realization.lean`) for every choice of the observations `O`: the
manifestations of the arguments and of the use of `f` have positive mass; the class of the result is
determined by the continuation laws; the term of the result is a term of type `q` of `𝒯_M` and the
result term `useTerm S f a` and the name `n_b` of any object `b` of the same type are interchangeable
inside terms at any depth: the string `x n_b y` is a term of type `q'` if and only if `x (useTerm S f a) y`
is, and the latter is in `𝒯_M` if its length is at most `M`. Item 4 states, besides the explicit
continuation laws of two names, that the realization is demanded by the language (Definition 211) for
every choice of the observations `O`. -/
theorem language_of_full_signature {Q : Type} {C : Q → Type} (S : P01.Signature.{0, 0, 0} Q C)
    [Fintype Q] [DecidableEq Q] [∀ q, Fintype (C q)] [∀ q, DecidableEq (C q)]
    [∀ q, Fintype (S.Op q)] [∀ q, DecidableEq (S.Op q)] (Pm : FullSignatureBound S) :
    -- 1. unique decomposition of a text, unique parse tree, the content is determined by the text
    ((∀ ω : Pm.language.Ω, ∃! d : Σ q : Q, List (TSym S) × Option (C q) × Bool,
        Pm.language.str ω =
            d.2.1.map Sum.inl ++ [quesL S d.1 d.2.2.1, ansL S d.2.2.2, eosL S] ∧
          Nonempty (TD S d.1 d.2.1)) ∧
      (∀ (q : Q) (t : List (TSym S)), Subsingleton (TD S q t)) ∧
      (∀ ω ω' : Pm.language.Ω, Pm.language.str ω = Pm.language.str ω' →
        Pm.language.content ω = Pm.language.content ω')) ∧
    -- 2. the continuation law in the contexts `?_s` and the value of a term
    ((∀ (q : Q) (t : List (TSym S)) (d : TD S q t), t.length ≤ Pm.M → ∀ s : Option (C q),
        0 < Pm.language.P (t.map Sum.inl ++ [quesL S q s]) ∧
          Pm.language.cont (t.map Sum.inl ++ [quesL S q s]) [ansL S true] =
            if TD.val S d = s then 3 / 4 else 1 / 4) ∧
      (∀ (q : Q) (t : List (TSym S)) (d : TD S q t), t.length ≤ Pm.M → ∀ s : Option (C q),
        Pm.language.cont (t.map Sum.inl ++ [quesL S q s]) [ansL S true] = 3 / 4 ↔
          TD.val S d = s) ∧
      (∀ (q : Q) (t t' : List (TSym S)) (d : TD S q t) (d' : TD S q t'),
        t.length ≤ Pm.M → t'.length ≤ Pm.M →
        (∀ s : Option (C q),
          Pm.language.cont (t.map Sum.inl ++ [quesL S q s]) [ansL S true] =
            Pm.language.cont (t'.map Sum.inl ++ [quesL S q s]) [ansL S true]) →
        TD.val S d = TD.val S d')) ∧
    -- 3. functional completeness
    ((∀ (q : Q) (f : S.Op q) (a : ∀ i, C (S.arg f i)),
      (∀ i, 0 <Pm.language.P (([Sum.inl ⟨S.arg f i, a i⟩] : List (TSym S)).map Sum.inl)) ∧
      0 < Pm.language.P ((useTerm S f a).map Sum.inl) ∧
      (∀ s : Option (C q),
        Pm.language.cont ((useTerm S f a).map Sum.inl ++ [quesL S q s]) [ansL S true] =
          if S.run f a = s then 3 / 4 else 1 / 4) ∧
      (∀ s : Option (C q),
        Pm.language.cont ((useTerm S f a).map Sum.inl ++ [quesL S q s]) [ansL S true] = 3 / 4 ↔
          S.run f a = s) ∧
      (q, useTerm S f a) ∈ termFin S Pm.M ∧
      (∀ (b : C q) (q' : Q) (x y : List (TSym S)),
        (Nonempty (TD S q' (x ++ [Sum.inl ⟨q, b⟩] ++ y)) ↔
          Nonempty (TD S q' (x ++ useTerm S f a ++ y))) ∧
        (Nonempty (TD S q' (x ++ [Sum.inl ⟨q, b⟩] ++ y)) →
          (x ++ useTerm S f a ++ y).length ≤ Pm.M →
            (q', x ++ useTerm S f a ++ y) ∈ termFin S Pm.M))) ∧
      (∀ {Y : Q → Type} (O : ∀ q, C q → Y q), Pm.realization.FunctionallyComplete O)) ∧
    -- 4. the structure is demanded by the language
    ((∀ (q : Q) (a b : C q), a ≠ b →
      Pm.language.cont (([Sum.inl ⟨q, a⟩] : List (TSym S)).map Sum.inl ++ [quesL S q (some a)])
          [ansL S true] = 3 / 4 ∧
        Pm.language.cont (([Sum.inl ⟨q, b⟩] : List (TSym S)).map Sum.inl ++ [quesL S q (some a)])
          [ansL S true] = 1 / 4 ∧
        Pm.language.cont (([Sum.inl ⟨q, a⟩] : List (TSym S)).map Sum.inl ++ [quesL S q (some a)])
            [ansL S true] ≠
          Pm.language.cont (([Sum.inl ⟨q, b⟩] : List (TSym S)).map Sum.inl ++
            [quesL S q (some a)]) [ansL S true]) ∧
      (∀ {Y : Q → Type} (O : ∀ q, C q → Y q), Pm.realization.DemandedBy O)) := by
  refine ⟨⟨?_, fun q t => inferInstance, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro ω
    refine ⟨⟨ω.1.1.1, ω.1.1.2, ω.2.1, ω.2.2⟩, ⟨rfl, ((mem_termFin S).mp ω.1.2).1⟩, ?_⟩
    rintro ⟨q, t, s, y⟩ ⟨hd, -⟩
    exact decomp_unique S (hd.symm.trans rfl)
  · intro ω ω' h
    have : ω = ω' := textSig_injective S Pm.M h
    subst this
    rfl
  · intro q t d hlen s
    have hp : (q, t) ∈ termFin S Pm.M := (mem_termFin S).mpr ⟨⟨d⟩, hlen⟩
    refine ⟨?_, ?_⟩
    · show 0 < cylP (muSig S Pm.M) (textSig S Pm.M) _
      rw [cylP_ques S hp s]
      have h1 := termFin_card_pos S hp
      have h2 : (0 : ℝ) < Fintype.card (Option (C q)) := by exact_mod_cast Fintype.card_pos
      positivity
    · show contP (muSig S Pm.M) (textSig S Pm.M) _ _ = _
      rw [fullsig_answer S hp s, valP_eq S d]
  · intro q t d hlen s
    have hp : (q, t) ∈ termFin S Pm.M := (mem_termFin S).mpr ⟨⟨d⟩, hlen⟩
    show contP (muSig S Pm.M) (textSig S Pm.M) _ _ = _ ↔ _
    rw [fullsig_answer S hp s, valP_eq S d]
    by_cases h : TD.val S d = s
    · simp [h]
    · simp only [h, if_false, iff_false]
      norm_num
  · intro q t t' d d' hlen hlen' h
    have hp : (q, t) ∈ termFin S Pm.M := (mem_termFin S).mpr ⟨⟨d⟩, hlen⟩
    have hp' : (q, t') ∈ termFin S Pm.M := (mem_termFin S).mpr ⟨⟨d'⟩, hlen'⟩
    have := fullsig_val_determined S hp hp' h
    rwa [valP_eq S d, valP_eq S d'] at this
  · intro q f a
    have hM := Pm.arity_add_one_le f
    obtain ⟨hmem, hpos, hval, hans⟩ := fullsig_functional_complete S f a hM
    refine ⟨?_, hpos, ?_, ?_, hmem, ?_⟩
    · intro i
      have hpn : (S.arg f i, [Sum.inl ⟨S.arg f i, a i⟩]) ∈ termFin S Pm.M :=
        (mem_termFin S).mpr ⟨⟨TD.name _ (a i)⟩, by simpa using Pm.one_le_M⟩
      exact cylP_term_pos S hpn
    · intro s
      exact hans s
    · intro s
      show contP (muSig S Pm.M) (textSig S Pm.M) _ _ = 3 / 4 ↔ _
      rw [hans s]
      by_cases h : S.run f a = s
      · simp [h]
      · simp only [h, if_false, iff_false]
        norm_num
    · intro b q' x y
      refine ⟨name_use_equiv S f a b q' x y, fun hne hlen => ?_⟩
      exact (mem_termFin S).mpr ⟨(name_use_equiv S f a b q' x y).mp hne, hlen⟩
  · intro Y O
    exact realization_functionallyComplete Pm O
  · intro q a b hab
    obtain ⟨h1, h2⟩ := fullsig_demanded S Pm.one_le_M hab
    refine ⟨h1, h2, ?_⟩
    show contP (muSig S Pm.M) (textSig S Pm.M) _ _ ≠ contP (muSig S Pm.M) (textSig S Pm.M) _ _
    rw [h1, h2]
    norm_num
  · intro Y O
    exact realization_demanded Pm O

end

end LTIntRelease.LTInt.Ch2
