/- Chapter 2, Section 2.17: lemmas for Proposition 236 (language of the full signature): the realization
of the algebra by the language of the full signature (Definition 211) and its functional completeness and
demand for every choice of observations. -/
import LTIntRelease.Chapter02.Section17.Lemmas.Terms
import LTIntRelease.Chapter02.Section15.Definitions
import LTIntRelease.Chapter02.Section17.Lemmas.TermGraph

namespace LTIntRelease.LTInt.Ch2
open P01R Finset
noncomputable section

section Realization
variable {Q : Type} {C : Q → Type} {S : P01.Signature.{0, 0, 0} Q C}
  [Fintype Q] [DecidableEq Q] [∀ q, Fintype (C q)] [∀ q, DecidableEq (C q)]
  [∀ q, Fintype (S.Op q)] [∀ q, DecidableEq (S.Op q)]

variable (S) in
/-- The text of a realization is the term, the question, the answer and `EOS`. -/
theorem language_str {Pm : FullSignatureBound S} {q : Q} {t : List (TSym S)}
    (hp : (q, t) ∈ termFin S Pm.M) (s : Option (C q)) (y : Bool) :
    Pm.language.str (⟨⟨(q, t), hp⟩, (s, y)⟩ : Pm.language.Ω) =
      t.map Sum.inl ++ [quesL S q s, ansL S y, eosL S] := rfl

/-- A term of `𝒯_M` is a fragment of a text of the language. -/
theorem term_fragment {Pm : FullSignatureBound S} {q : Q} {t : List (TSym S)}
    (hp : (q, t) ∈ termFin S Pm.M) : Pm.language.IsFragment (t.map Sum.inl) := by
  refine ⟨⟨⟨(q, t), hp⟩, (none, true)⟩, ?_⟩
  rw [language_str S hp]
  exact (List.prefix_append _ _).isInfix

/-- The cylinder of a term followed by a question has positive mass. -/
theorem term_ques_pos {Pm : FullSignatureBound S} {q : Q} {t : List (TSym S)}
    (hp : (q, t) ∈ termFin S Pm.M) (s : Option (C q)) :
    0 < Pm.language.P (t.map Sum.inl ++ [quesL S q s]) := by
  show 0 < cylP (muSig S Pm.M) (textSig S Pm.M) _
  rw [cylP_ques S hp s]
  have h1 := termFin_card_pos S hp
  have h2 : (0 : ℝ) < Fintype.card (Option (C q)) := by exact_mod_cast Fintype.card_pos
  positivity

omit [Fintype Q] [DecidableEq Q] [∀ q, Fintype (C q)] [∀ q, DecidableEq (C q)]
  [∀ q, Fintype (S.Op q)] [∀ q, DecidableEq (S.Op q)] in
/-- The name of an argument stands inside the use term. -/
theorem name_infix_useTerm {q : Q} (f : S.Op q) (a : ∀ i, C (S.arg f i)) (i : Fin (S.arity f)) :
    [Sum.inl ⟨S.arg f i, a i⟩] <:+: useTerm S f a := by
  have hmem : (Sum.inl ⟨S.arg f i, a i⟩ : TSym S) ∈ useTerm S f a := by
    unfold useTerm
    rw [flatten_ofFn_singleton]
    exact List.mem_append_left _ (List.mem_ofFn.mpr ⟨i, rfl⟩)
  obtain ⟨s, t, h⟩ := List.append_of_mem hmem
  exact ⟨s, t, by simp [h]⟩

/-- Definition 211. The realization of the algebra `S` by the language of the full signature: the
manifestations of an object `a` of type `q` are the terms of `𝒯_M` of type `q` with the value `a` (the
name `n_a` among them); a use of `f` on `a` is the term `n_{a_1} ⋯ n_{a_m} σ_f`, and the result is
manifested by the same term; every tuple is declared and the preservation of undefinedness is declared.
The initial family of the term graphs is the whole carrier, and the term graph of a configuration is
`termGraphOf` (the parse tree of its term restricted to the subterms with a defined value). -/
def FullSignatureBound.realization (Pm : FullSignatureBound S) :
    TextRealization S (fun _ => Set.univ) Pm.language where
  man q a := {x | ∃ (t : List (TSym S)) (d : TD S q t), t.length ≤ Pm.M ∧ TD.val S d = some a ∧
    x = t.map Sum.inl}
  man_nonempty := fun q a => ⟨[Sum.inl ⟨q, a⟩].map Sum.inl, [Sum.inl ⟨q, a⟩], TD.name q a,
    by simpa using Pm.one_le_M, rfl, rfl⟩
  man_ne_nil := by
    rintro q a x ⟨t, d, -, -, rfl⟩ h
    exact IsTerm.ne_nil _ (TD.isTerm S d) (List.map_eq_nil_iff.mp h)
  graph := fun c => termGraphOf c
  man_value := by
    rintro q a x ⟨t, d, hlen, hd, rfl⟩
    have hp : (q, t) ∈ termFin S Pm.M := (mem_termFin S).mpr ⟨⟨d⟩, hlen⟩
    have hv : (TD.val S d).isSome := by simp [hd]
    refine ⟨⟨⟨(q, t), hp⟩, (none, true)⟩, ?_, ?_⟩
    · rw [language_str S hp]
      exact (List.prefix_append _ _).isInfix
    · obtain ⟨v, hv'⟩ := termGraphOf_root d none true hv
      refine ⟨v, hv'.trans ?_⟩
      exact Option.some.inj (by rw [Option.some_get, hd])
  declared := fun _ => Set.univ
  use := fun f a => {(useTerm S f a).map Sum.inl}
  use_args := by
    intro q f a u hu i
    have hu' : u = (useTerm S f a).map Sum.inl := hu
    refine ⟨[Sum.inl ⟨S.arg f i, a i⟩].map Sum.inl,
      ⟨[Sum.inl ⟨S.arg f i, a i⟩], TD.name _ _, by simpa using Pm.one_le_M, rfl, rfl⟩, ?_⟩
    rw [hu']
    exact (name_infix_useTerm f a i).map Sum.inl
  use_occurs := by
    intro q f a u hu
    have hu' : u = (useTerm S f a).map Sum.inl := hu
    obtain ⟨hmem, -, -, -⟩ := fullsig_functional_complete S f a (Pm.arity_add_one_le f)
    refine ⟨?_, ?_⟩
    · rw [hu']
      intro h
      have := congrArg List.length (List.map_eq_nil_iff.mp h)
      rw [useTerm_length] at this
      simp at this
    · rw [hu']
      exact term_fragment hmem
  use_formed := by
    intro q f a u hu hs
    have hu' : u = (useTerm S f a).map Sum.inl := hu
    obtain ⟨hmem, -, -, -⟩ := fullsig_functional_complete S f a (Pm.arity_add_one_le f)
    refine ⟨⟨⟨(q, useTerm S f a), hmem⟩, (none, true)⟩, ?_, ?_⟩
    · rw [hu', language_str S hmem]
      exact (List.prefix_append _ _).isInfix
    · exact termGraphOf_use f a hs none true
  result := fun f a => {(useTerm S f a).map Sum.inl}
  result_in_use := by
    intro q f a y hy
    exact ⟨y, hy, List.infix_refl y⟩
  undefinedDeclared := True

/-- Definition 211. The language of the full signature is functionally complete for the algebra, for
every choice of the observations `O`: each use of a constructor is a fragment of positive mass that
contains the names of its arguments; uses of positive mass with the same profile of contextual laws
have the same value, so the class of the result (`⊥` included) is determined; the result is
manifested by a term of the type with the value of the result. -/
theorem realization_functionallyComplete (Pm : FullSignatureBound S) {Y : Q → Type}
    (O : ∀ q, C q → Y q) : Pm.realization.FunctionallyComplete O := by
  intro q f a _
  have hM := Pm.arity_add_one_le f
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨hmem, hpos, -, -⟩ := fullsig_functional_complete S f a hM
    refine ⟨(useTerm S f a).map Sum.inl, rfl, hpos, term_fragment hmem, ?_⟩
    intro i
    refine ⟨[Sum.inl ⟨S.arg f i, a i⟩].map Sum.inl,
      ⟨[Sum.inl ⟨S.arg f i, a i⟩], TD.name _ _, by simpa using Pm.one_le_M, rfl, rfl⟩, ?_⟩
    exact (name_infix_useTerm f a i).map Sum.inl
  · intro _ a' _ _ u hu u' hu' _ _ hprof
    have hu0 : u = (useTerm S f a).map Sum.inl := hu
    have hu0' : u' = (useTerm S f a').map Sum.inl := hu'
    obtain ⟨hmem, -, -, hans⟩ := fullsig_functional_complete S f a hM
    obtain ⟨hmem', -, -, hans'⟩ := fullsig_functional_complete S f a' hM
    have hprof' := congrFun hprof [quesL S q (S.run f a)]
    subst hu0 hu0'
    simp only [FiniteLanguage.ctxProfile, if_pos (term_ques_pos hmem (S.run f a)),
      if_pos (term_ques_pos hmem' (S.run f a))] at hprof'
    have hlaw := Option.some.inj hprof'
    have h1 := congrFun hlaw [ansL S true]
    have h2 : (if S.run f a = S.run f a then (3 / 4 : ℝ) else 1 / 4) =
        (if S.run f a' = S.run f a then 3 / 4 else 1 / 4) := by
      rw [← hans (S.run f a), ← hans' (S.run f a)]
      exact h1
    have key : S.run f a' = S.run f a := by
      by_contra hne
      rw [if_pos rfl, if_neg hne] at h2
      norm_num at h2
    simp only [resultClass, key]
  · intro b hb
    refine ⟨⟨(useTerm S f a).map Sum.inl, rfl⟩, ?_⟩
    intro x hx
    have hx' : x = (useTerm S f a).map Sum.inl := hx
    exact ⟨useTerm S f a, useTD S f a, by rw [useTerm_length]; exact hM,
      by rw [val_useTD, hb], hx'⟩

/-- Definition 211. The structure is demanded by the language of the full signature, for every choice
of the observations `O`: two distinct classes of one type have manifestations, the names of
representatives, with different contextual continuation laws in the text context `?_a`. -/
theorem realization_demanded (Pm : FullSignatureBound S) {Y : Q → Type} (O : ∀ q, C q → Y q) :
    Pm.realization.DemandedBy O := by
  intro q κ κ' hne
  obtain ⟨a, rfl⟩ := Quotient.exists_rep κ
  obtain ⟨b, rfl⟩ := Quotient.exists_rep κ'
  have hab : a ≠ b := fun h => hne (by rw [h])
  have hpa : (q, [Sum.inl ⟨q, a⟩]) ∈ termFin S Pm.M :=
    (mem_termFin S).mpr ⟨⟨TD.name q a⟩, by simpa using Pm.one_le_M⟩
  have hpb : (q, [Sum.inl ⟨q, b⟩]) ∈ termFin S Pm.M :=
    (mem_termFin S).mpr ⟨⟨TD.name q b⟩, by simpa using Pm.one_le_M⟩
  obtain ⟨h1, h2⟩ := fullsig_demanded S Pm.one_le_M hab
  refine ⟨[Sum.inl ⟨q, a⟩].map Sum.inl,
    ⟨a, rfl, [Sum.inl ⟨q, a⟩], TD.name q a, by simpa using Pm.one_le_M, rfl, rfl⟩,
    [Sum.inl ⟨q, b⟩].map Sum.inl,
    ⟨b, rfl, [Sum.inl ⟨q, b⟩], TD.name q b, by simpa using Pm.one_le_M, rfl, rfl⟩,
    [quesL S q (some a)], ?_, ?_⟩
  · intro y hy
    rcases hy with rfl | rfl
    · exact term_ques_pos hpa (some a)
    · exact term_ques_pos hpb (some a)
  · intro h
    have h3 := congrFun h [ansL S true]
    have e1 : Pm.language.ctxLaw ([Sum.inl ⟨q, a⟩].map Sum.inl) [quesL S q (some a)]
        [ansL S true] = 3 / 4 := h1
    have e2 : Pm.language.ctxLaw ([Sum.inl ⟨q, b⟩].map Sum.inl) [quesL S q (some a)]
        [ansL S true] = 1 / 4 := h2
    rw [e1, e2] at h3
    norm_num at h3

end Realization

end

end LTIntRelease.LTInt.Ch2
