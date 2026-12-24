/- Chapter 2, Section 2.16 of the paper: "A Constructive Multilevel Speech Class".
Theorems 217, 218, 219, 221. The definitions are in `Section16/Definitions.lean`, the lemmas in
`Section16/Lemmas/`. -/
import LTIntRelease.Chapter02.Section16.Lemmas

namespace LTIntRelease.LTInt.Ch2
open P01
noncomputable section

/- Definition 213: `SpeechClass` (with the abbreviations `T R P C L S`) in `Section16/Definitions.lean`. -/

/- Definition 214: the denotation `SpeechClass.den` (with `Cat`, `Den`) and the world, the denotation
and the truth `P01.World`, `P01.denObj`, `P01.denRel`, `P01.TrueAtom`, `P01.TrueConj`, `P01.TrueLaw`;
see `Section16/Definitions.lean`. -/

/- Definition 216: `SpeechGrammar`, `RuleTree`, `RuleLabel`, the list of rules `SpeechGrammar.rule`,
the parses `SpeechGrammar.IsParse`, `SpeechGrammar.Admissible`, `SpeechGrammar.rootAttr`, the attribute
function `SpeechGrammar.attr`, `SpeechGrammar.expressionSystem`, `SpeechGrammar.Sem`,
`SpeechGrammar.verb` and the word of the paper `Tok.word` of a terminal in `Section16/Definitions.lean`.
A rule tree is admissible if it is a parse, that is, if every node is an instance of a rule of the list
`SpeechGrammar.rule` with the attributes of its children. The lemmas about the definition are in
`Section16/Lemmas/`: `SpeechGrammar.isParse_iff` (a parse is a tree whose attribute function is
defined), `derives_iff_tree` (a string is derived from `NT[a]` by the list of rules exactly if it is the
string of a parse with the attribute `a`), `rule_rhs_ne_nil` (no right-hand side is empty),
`unary_rules_acyclic` (the unary rules are acyclic: a rank drops along each of them) and
`yield_word_injective` (the string of words of the paper `t.yield.map Tok.word` determines the string of
terminals of `t.yield`). -/

/-- Theorem 217 (Semantic correctness of the grammar).
For the speech grammar `G`: -/
theorem semantic_correctness {U B : Type} [DecidableEq U] [DecidableEq B] (G : SpeechGrammar U B) :
    -- 1. Each admissible rule tree has a unique attribute with which it is a parse, and this
    --    attribute belongs to the corresponding carrier.
    (∀ {q : Cat} (t : RuleTree U B q), G.Admissible t →
      ∃! a : G.Carrier q, G.IsParse t a) ∧
    -- 2. The denotation of this attribute satisfies the local semantic rules: every admissible tree
    --    is the application of a rule `f` to subtrees `ts`, the subtrees are admissible, and the
    --    denotation of the attribute of the root is related by the local rule of `f` to the
    --    denotations of the attributes of the subtrees.
    (∀ (W : World U B) {q : Cat} (t : RuleTree U B q) (h : G.Admissible t),
      ∃ (f : RuleLabel U B q) (ts : ∀ i, RuleTree U B (f.arg i)) (_ : t = RuleLabel.node f ts)
        (hs : ∀ i, G.Admissible (ts i)),
        G.localRule W f (fun i => G.den W _ (G.rootAttr (ts i) (hs i)))
          (G.den W q (G.rootAttr t h))) ∧
    -- 3. For each syntactic constructor the condition of compositional semantics of Definition 128
    --    holds.
    G.expressionSystem.Compositional := by
  refine ⟨?_, ?_, expressionSystem_compositional G⟩
  · intro q t h
    obtain ⟨a, ha⟩ := h
    exact ⟨a, ha, fun a' ha' => isParse_unique G ha' ha⟩
  · intro W q t h
    obtain ⟨f, ts, e, as, hch, hl⟩ := local_rule_of_isParse G W (isParse_rootAttr G t h)
    have hs : ∀ i, G.Admissible (ts i) := fun i => ⟨as i, hch i⟩
    have hr : ∀ i, G.rootAttr (ts i) (hs i) = as i := fun i =>
      isParse_unique G (isParse_rootAttr G _ (hs i)) (hch i)
    refine ⟨f, ts, e, hs, ?_⟩
    have hfun : (fun i => G.den W _ (G.rootAttr (ts i) (hs i))) = fun i => G.den W _ (as i) :=
      funext fun i => by rw [hr i]
    rw [hfun]
    exact hl

/-- Theorem 218 (Finiteness of the semantic class).
For the speech grammar `G`: -/
theorem finiteness {U B : Type} [DecidableEq U] [DecidableEq B] (G : SpeechGrammar U B) :
    -- 1. All semantic carriers are finite; their cardinalities are
    --    |T| = |U| Σ_{j=0}^J (2|B|)^j, |R| = |B| + 1 + Σ_{k=2}^K |B|^k, |P| = |T|^2 |R|,
    --    |C| = Σ_{d=1}^{min(D,|P|)} (|P| choose d), |L| = Σ_{k=2}^K |B|^k.
    (Finite G.T ∧ Finite G.R ∧ Finite G.P ∧ Finite G.C ∧ Finite G.L ∧ Finite G.S ∧
      Nat.card G.T = Nat.card U * ∑ j ∈ Finset.Icc 0 G.J, (2 * Nat.card B) ^ j ∧
      Nat.card G.R = Nat.card B + 1 + ∑ k ∈ Finset.Icc 2 G.K, Nat.card B ^ k ∧
      Nat.card G.P = Nat.card G.T ^ 2 * Nat.card G.R ∧
      Nat.card G.C = ∑ d ∈ Finset.Icc 1 (min G.D (Nat.card G.P)), (Nat.card G.P).choose d ∧
      Nat.card G.L = ∑ k ∈ Finset.Icc 2 G.K, Nat.card B ^ k) ∧
    -- 2. The grammar is finite (the lexicon, the nonterminals with attributes and the rules), and for
    --    a fixed `N` the set of admissible strings (the strings that have a parse of length at most
    --    `N` of some type) is finite.
    (Finite (Tok U B) ∧ Finite (NT U B G.J G.K G.D) ∧
      {r : NT U B G.J G.K G.D × List (Sym U B G.J G.K G.D) | G.rule r.1 r.2}.Finite ∧
      ∀ N : ℕ, {x : List (Tok U B) | ∃ q, (G.Sem (N : ℕ∞) q x).Nonempty}.Finite) ∧
    -- 3. Even without the bound `N`, a particular nonempty string of the paper alphabet admits only
    --    a finite number of parse trees.
    (∀ x : List (Tok U B), x ≠ [] → ∀ q : Cat,
      {t : RuleTree U B q | G.Admissible t ∧ t.yield.map Tok.word = x}.Finite) := by
  haveI := G.finite_U
  haveI := G.finite_B
  have hT : Finite G.T := finite_obj U B G.J
  have hR : Finite G.R := finite_rel B G.K
  have hP : Finite G.P := finite_atom U B G.J G.K
  have hC : Finite G.C := finite_conj U B G.J G.K G.D
  have hL : Finite G.L := finite_long_word B G.K
  refine ⟨⟨hT, hR, hP, hC, hL, finite_semantic_carriers U B G.J G.K G.D, G.card_T, G.card_R,
    G.card_P, G.card_C, G.card_L⟩, ⟨finite_tok U B, finite_nt U B G.J G.K G.D, G.finite_rules,
    G.finite_strings⟩, ?_⟩
  intro x _ q
  exact Set.Finite.subset (finite_trees_of_yield x q) (fun t ht => ht.2)

/-- Theorem 219 (Canonical expressibility).
For the speech grammar `G` and any linear order on the finite set `P` of propositions (the order
used to list the members of a conjunction; the paper fixes one such order): -/
theorem canonical_expressibility {U B : Type} [DecidableEq U] [DecidableEq B]
    (G : SpeechGrammar U B) [LinearOrder G.P] :
    -- 1. For each final type `q` and each content `s` of its carrier there exists a canonical string
    --    `verb_q(s)` of the alphabet of the paper (the canonical terminals under `Tok.word`) for which
    --    `Sem_q(verb_q(s)) = {s}`.
    (∀ (q : FinalType) (s : G.Carrier q.toCat), G.Sem ⊤ q.toCat (G.verb q s) = {s}) ∧
    -- 2. The number of words in the canonical forms is bounded by `M_q`: `M_NP = 1 + 4J`,
    --    `M_REL = 2K + 2`, `M_PROP = 11 + 8J + 2K`, `M_CONJ = D(12 + 8J + 2K) - 1`,
    --    `M_LAW = 2K + 3`.
    (G.bound .np = 1 + 4 * G.J ∧ G.bound .rel = 2 * G.K + 2 ∧
      G.bound .prop = 11 + 8 * G.J + 2 * G.K ∧
      G.bound .conj = G.D * (12 + 8 * G.J + 2 * G.K) - 1 ∧ G.bound .law = 2 * G.K + 3 ∧
      ∀ (q : FinalType) (s : G.Carrier q.toCat), (G.verb q s).length ≤ G.bound q) ∧
    -- 3. For `N ≥ max_q M_q` all these forms belong to the bounded language: they have a parse
    --    of length at most `N` and every such parse has the content `s`.
    (∀ N : ℕ, (∀ q : FinalType, G.bound q ≤ N) →
      ∀ (q : FinalType) (s : G.Carrier q.toCat), G.Sem (N : ℕ∞) q.toCat (G.verb q s) = {s}) := by
  refine ⟨fun q s => sem_verb G q s ⊤ le_top, ⟨rfl, rfl, rfl, rfl, rfl, verb_length_le G⟩, ?_⟩
  intro N hN q s
  refine sem_verb G q s (N : ℕ∞) ?_
  exact_mod_cast (verb_length_le G q s).trans (hN q)

/-- Theorem 221 (Closure and correctness of the semantic operations).
Let the operations be given by Definition 220 (`SpeechClass.appendOperation`, `relCompOperation`,
`propOperation`, `singletonOperation`, `joinOperation`, `pathOperation`, `useLawOperation`,
`lawOperation`, as semantic operations in the sense of Definition 154). For the speech grammar `G`: -/
theorem operations_correct {U B : Type} [DecidableEq U] [DecidableEq B] (G : SpeechGrammar U B)
    [LinearOrder G.P] :
    -- 1. The denotation of the result of `append_{b,±}` is the corresponding image of the
    --    relation `E_b` (`+`: the image, `-`: the preimage).
    (∀ b : B,
      SatisfiesContract (Y := fun _ q => Den U q) G.den G.noPremises (G.appendOperation (b, true))
        (fun _ _ => True) (fun _ _ => True)
        (fun W a d => d = {v | ∃ u ∈ denObj W (a 0 : G.T), W.base b u v}) ∧
      SatisfiesContract (Y := fun _ q => Den U q) G.den G.noPremises (G.appendOperation (b, false))
        (fun _ _ => True) (fun _ _ => True)
        (fun W a d => d = {v | ∃ u ∈ denObj W (a 0 : G.T), W.base b v u})) ∧
    -- 2. The denotation of the result of `rel_comp` equals `E_v ; E_w`.
    SatisfiesContract (Y := fun _ q => Den U q) G.den G.noPremises G.relCompOperation
      (fun _ _ => True) (fun _ _ => True)
      (fun W a d => ∃ v w : Word B G.K, (a 0 : G.R) = relOfWord v ∧ (a 1 : G.R) = relOfWord w ∧
        d = relComp (wordDen W v.val) (wordDen W w.val)) ∧
    -- 3. The triple, the one-element conjunction and the union have the denotational contracts
    --    declared by the truth formulas of Definition 214.
    (SatisfiesContract (Y := fun _ q => Den U q) G.den G.noPremises (G.propOperation false)
        (fun _ _ => True) (fun _ _ => True)
        (fun W a d => d ↔ ∃ u ∈ denObj W (a 0 : G.T), ∃ v ∈ denObj W (a 2 : G.T),
          denRel W (a 1 : G.R) u v) ∧
      SatisfiesContract (Y := fun _ q => Den U q) G.den G.noPremises (G.propOperation true)
        (fun _ _ => True) (fun _ _ => True)
        (fun W a d => d ↔ ∃ u ∈ denObj W (a 0 : G.T), ∃ v ∈ denObj W (a 2 : G.T),
          denRel W (a 1 : G.R) v u) ∧
      SatisfiesContract (Y := fun _ q => Den U q) G.den G.noPremises G.singletonOperation
        (fun _ _ => True) (fun _ _ => True)
        (fun W a d => d ↔ TrueAtom W (a 0 : G.P)) ∧
      SatisfiesContract (Y := fun _ q => Den U q) G.den G.noPremises G.joinOperation
        (fun _ _ => True) (fun _ _ => True)
        (fun W a d => d ↔ TrueConj W (a 0 : G.C) ∧ TrueConj W (a 1 : G.C))) ∧
    -- 4. If both premises of the operation `Path` are true, the result is true.
    CorrectInference G.truthData (Or.inl rfl) G.pathOperation (fun _ _ => True)
      (fun _ _ => True) ∧
    -- 5. If the law and the proposition are true, the result of the operation `UseLaw` is true.
    CorrectInference G.truthData (Or.inl rfl) G.useLawOperation (fun _ _ => True)
      (fun _ _ => True) ∧
    -- 6. The denotational contract of a law description `(r, w)` is the assertion of the equality
    --    of relations `E_r = E_w`, and not the establishment of this equality: for every defined
    --    law description there is a world in which it is true and a world in which it is false.
    (SatisfiesContract (Y := fun _ q => Den U q) G.den G.noPremises G.lawOperation
        (fun _ _ => True) (fun _ _ => True)
        (fun W a d => d ↔ W.unknown = wordDen W (a 0 : Word B G.K).val) ∧
      ∀ (w : Word B G.K) (l : G.L), describeLaw w = some l →
        (∃ W : World U B, TrueLaw W l) ∧ (∃ W : World U B, ¬ TrueLaw W l)) ∧
    -- 7. Each defined result lies in the corresponding carrier and has a unique canonical
    --    expression: it is canonically expressible (Theorem 219) of its type, and different
    --    contents of one final type have different canonical expressions.
    ((∀ (s : B × Bool) a (r : G.T), G.appendOperation s a = some r →
        G.CanonicallyExpressible .np r) ∧
      (∀ a (r : G.R), G.relCompOperation a = some r → G.CanonicallyExpressible .rel r) ∧
      (∀ (inverse : Bool) a (r : G.P), G.propOperation inverse a = some r →
        G.CanonicallyExpressible .prop r) ∧
      (∀ a (r : G.C), G.singletonOperation a = some r → G.CanonicallyExpressible .conj r) ∧
      (∀ a (r : G.C), G.joinOperation a = some r → G.CanonicallyExpressible .conj r) ∧
      (∀ a (r : G.P), G.pathOperation a = some r → G.CanonicallyExpressible .prop r) ∧
      (∀ a (r : G.P), G.useLawOperation a = some r → G.CanonicallyExpressible .prop r) ∧
      (∀ a (r : G.L), G.lawOperation a = some r → G.CanonicallyExpressible .law r) ∧
      ∀ (q : FinalType) (s s' : G.Carrier q.toCat), G.verb q s = G.verb q s' → s = s') ∧
    -- 8. Repeated application of `Path` to a sequence of `m ≥ 1` true named edges with consistent
    --    names `a 0, a 1, ..., a m` and total length at most `K` gives a true proposition with the
    --    relation `rel(b_1 ⋯ b_k)`. The edge `i` carries the relation of the formal word `w i`
    --    (the edges of letters `b_i` are the case of one-letter words `w i`, and then the total
    --    length is the number `k` of letters).
    ∀ (W : World U B) (m : ℕ) (a : ℕ → U) (w : ℕ → Word B G.K), 0 < m →
      ∑ i ∈ Finset.range m, (w i).val.length ≤ G.K →
      (∀ i < m, TrueAtom W (namedAtom (J := G.J) (a i) (relOfWord (w i)) (a (i + 1)))) →
      ∃ v : Word B G.K, v.val = ((List.range m).map fun i => (w i).val).flatten ∧
        G.pathChain ((List.range m).map fun i =>
          (namedAtom (a i) (relOfWord (w i)) (a (i + 1)) : G.P)) =
          some (namedAtom (a 0) (relOfWord v) (a m)) ∧
        TrueAtom W (namedAtom (J := G.J) (a 0) (relOfWord v) (a m)) := by
  have hcan : ∀ (q : FinalType) (s : G.Carrier q.toCat), G.CanonicallyExpressible q s :=
    fun q s => ⟨sem_verb G q s ⊤ le_top, verb_length_le G q s⟩
  refine ⟨?_, ?_, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ⟨?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro b
    refine ⟨?_, ?_⟩
    · intro W a r hr _ _ _
      have hr' : appendObj (a 0) (b, true) = some r := hr
      exact append_denote W (a 0) r (b, true) hr'
    · intro W a r hr _ _ _
      have hr' : appendObj (a 0) (b, false) = some r := hr
      exact append_denote W (a 0) r (b, false) hr'
  · intro W a r hr _ _ _
    have hr' : relCompPartial G.one_le_K (a 0) (a 1) = some r := hr
    obtain ⟨v, w, e1, e2, hz⟩ := relComp_contract G.one_le_K W (a 0) (a 1) r hr'
    exact ⟨v, w, e1, e2, hz⟩
  · intro W a r hr _ _ _
    have hr' : (some (G.propTriple (a 0) (a 1) (a 2)) : Option G.P) = some r := hr
    have e := Option.some.inj hr'
    subst e
    exact Iff.rfl
  · intro W a r hr _ _ _
    have hr' : (some (G.propInverse (a 0) (a 1) (a 2)) : Option G.P) = some r := hr
    have e := Option.some.inj hr'
    subst e
    refine Iff.intro (fun h => ?_) (fun h => ?_)
    · obtain ⟨u, hu, v, hv, huv⟩ := h
      exact ⟨v, hv, u, hu, huv⟩
    · obtain ⟨u, hu, v, hv, huv⟩ := h
      exact ⟨v, hv, u, hu, huv⟩
  · intro W a r hr _ _ _
    have hr' : (some (singletonConj G.one_le_D (a 0)) : Option G.C) = some r := hr
    have e := Option.some.inj hr'
    subst e
    refine Iff.intro (fun h => h (a 0) (by simp [singletonConj])) (fun h p hp => ?_)
    have hp' : p = a 0 := by simpa [singletonConj] using hp
    subst hp'
    exact h
  · intro W a r hr _ _ _
    have hr' : joinConj (a 0) (a 1) = some r := hr
    exact conj_true_iff W (a 0) (a 1) r (joinConj_val G hr')
  · intro W a r hr _ hp _
    have h0 : TrueAtom W (a 0 : G.P) := hp 0 (Or.inl rfl)
    have h1 : TrueAtom W (a 1 : G.P) := hp 1 (Or.inl rfl)
    have hr' : path G.one_le_K (a 0) (a 1) = some r := hr
    exact path_true G.one_le_K W (a 0) (a 1) r hr' h0 h1
  · intro W a r hr _ hp _
    have h0 : TrueLaw W (a 0 : G.L) := hp 0 (Or.inr (Or.inr rfl))
    have h1 : TrueAtom W (a 1 : G.P) := hp 1 (Or.inl rfl)
    have hr' : useLaw (a 0) (a 1) = some r := hr
    exact useLaw_true W (a 0) (a 1) r hr' h0 h1
  · intro W a r hr _ _ _
    have hr' : describeLaw (a 0) = some r := hr
    show W.unknown = wordDen W r.val ↔ W.unknown = wordDen W (a 0 : Word B G.K).val
    rw [describeLaw_typed (a 0) r hr']
  · intro w l hl
    haveI : Nonempty U := (Nat.card_pos_iff.mp (by have := G.four_le_card; omega)).1
    exact law_worlds l
  · intro s a r _
    exact hcan .np r
  · intro a r _
    exact hcan .rel r
  · intro inverse a r _
    exact hcan .prop r
  · intro a r _
    exact hcan .conj r
  · intro a r _
    exact hcan .conj r
  · intro a r _
    exact hcan .prop r
  · intro a r _
    exact hcan .prop r
  · intro a r _
    exact hcan .law r
  · intro q s s' h
    have h1 := sem_verb G q s ⊤ le_top
    have h2 := sem_verb G q s' ⊤ le_top
    rw [h] at h1
    exact Set.singleton_eq_singleton_iff.mp (h1.symm.trans h2)
  · intro W m a w hm hlen ht
    obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
    exact chain_true G W a w n hlen ht

end

end LTIntRelease.LTInt.Ch2
