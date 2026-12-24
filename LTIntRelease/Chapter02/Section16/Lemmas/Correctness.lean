/- Chapter 2, Section 2.16: lemmas for Theorem 217 (semantic correctness of the grammar): the attribute
function `SpeechGrammar.attr` computes the attribute of a parse of the list of rules
(`SpeechGrammar.isParse_iff`), and the local semantic rules hold at every node. -/
import LTIntRelease.Chapter02.Section16.Lemmas.Finiteness

namespace LTIntRelease.LTInt.Ch2
open P01
noncomputable section

section Trees
variable {U B : Type}

/-- Every rule tree is the application of a rule to its subtrees. -/
theorem tree_eq_node {q : Cat} (t : RuleTree U B q) :
    ∃ (f : RuleLabel U B q) (ts : ∀ i, RuleTree U B (f.arg i)), t = RuleLabel.node f ts := by
  cases t with
  | nameCanon a => exact ⟨.nameCanon a, fun i => i.elim0, rfl⟩
  | nameAlias a => exact ⟨.nameAlias a, fun i => i.elim0, rfl⟩
  | nameAmbA => exact ⟨.nameAmbA, fun i => i.elim0, rfl⟩
  | nameAmbD => exact ⟨.nameAmbD, fun i => i.elim0, rfl⟩
  | base b => exact ⟨.base b, fun i => i.elim0, rfl⟩
  | unknown => exact ⟨.unknown, fun i => i.elim0, rfl⟩
  | npName n => exact ⟨.npName, Fin.cons n (fun j => j.elim0), rfl⟩
  | npNext p b t => exact ⟨.npNext p, Fin.cons b (Fin.cons t (fun j => j.elim0)), rfl⟩
  | wordOne b => exact ⟨.wordOne, Fin.cons b (fun j => j.elim0), rfl⟩
  | wordMore b w => exact ⟨.wordMore, Fin.cons b (Fin.cons w (fun j => j.elim0)), rfl⟩
  | relBase b => exact ⟨.relBase, Fin.cons b (fun j => j.elim0), rfl⟩
  | relUnknown u => exact ⟨.relUnknown, Fin.cons u (fun j => j.elim0), rfl⟩
  | relPath w => exact ⟨.relPath, Fin.cons w (fun j => j.elim0), rfl⟩
  | propLong r t ρ t' =>
    exact ⟨.propLong r, Fin.cons t (Fin.cons ρ (Fin.cons t' (fun j => j.elim0))), rfl⟩
  | propShort r a b => exact ⟨.propShort r, Fin.cons a (Fin.cons b (fun j => j.elim0)), rfl⟩
  | conjOne p => exact ⟨.conjOne, Fin.cons p (fun j => j.elim0), rfl⟩
  | conjMore c c' => exact ⟨.conjMore, Fin.cons c (Fin.cons c' (fun j => j.elim0)), rfl⟩
  | law u w => exact ⟨.law, Fin.cons u (Fin.cons w (fun j => j.elim0)), rfl⟩

/-- A subtree of a rule tree has fewer vertices than the tree. -/
theorem size_lt_node {q : Cat} (f : RuleLabel U B q) (ts : ∀ i, RuleTree U B (f.arg i))
    (i : Fin f.arity) : (ts i).size < (RuleLabel.node f ts).size := by
  obtain ⟨i, hi⟩ := i
  cases f with
  | nameCanon x => exact absurd hi (by simp [RuleLabel.arity])
  | nameAlias x => exact absurd hi (by simp [RuleLabel.arity])
  | nameAmbA => exact absurd hi (by simp [RuleLabel.arity])
  | nameAmbD => exact absurd hi (by simp [RuleLabel.arity])
  | base x => exact absurd hi (by simp [RuleLabel.arity])
  | unknown => exact absurd hi (by simp [RuleLabel.arity])
  | npName =>
    interval_cases i
    show (ts 0).size < 1 + (ts 0).size
    omega
  | npNext positive =>
    interval_cases i
    · show (ts 0).size < 1 + (ts 0).size + (ts 1).size
      omega
    · show (ts 1).size < 1 + (ts 0).size + (ts 1).size
      omega
  | wordOne =>
    interval_cases i
    show (ts 0).size < 1 + (ts 0).size
    omega
  | wordMore =>
    interval_cases i
    · show (ts 0).size < 1 + (ts 0).size + (ts 1).size
      omega
    · show (ts 1).size < 1 + (ts 0).size + (ts 1).size
      omega
  | relBase =>
    interval_cases i
    show (ts 0).size < 1 + (ts 0).size
    omega
  | relUnknown =>
    interval_cases i
    show (ts 0).size < 1 + (ts 0).size
    omega
  | relPath =>
    interval_cases i
    show (ts 0).size < 1 + (ts 0).size
    omega
  | propLong reverse =>
    interval_cases i
    · show (ts 0).size < 1 + (ts 0).size + (ts 1).size + (ts 2).size
      omega
    · show (ts 1).size < 1 + (ts 0).size + (ts 1).size + (ts 2).size
      omega
    · show (ts 2).size < 1 + (ts 0).size + (ts 1).size + (ts 2).size
      omega
  | propShort reverse =>
    interval_cases i
    · show (ts 0).size < 1 + (ts 0).size + (ts 1).size
      omega
    · show (ts 1).size < 1 + (ts 0).size + (ts 1).size
      omega
  | conjOne =>
    interval_cases i
    show (ts 0).size < 1 + (ts 0).size
    omega
  | conjMore =>
    interval_cases i
    · show (ts 0).size < 1 + (ts 0).size + (ts 1).size
      omega
    · show (ts 1).size < 1 + (ts 0).size + (ts 1).size
      omega
  | law =>
    interval_cases i
    · show (ts 0).size < 1 + (ts 0).size + (ts 1).size
      omega
    · show (ts 1).size < 1 + (ts 0).size + (ts 1).size
      omega

end Trees

section Correctness
variable {U B : Type} [DecidableEq U] [DecidableEq B] (G : SpeechGrammar U B)

/-- If the attributes of the children of a node are `a i`, then the attribute of the node is
the semantic constructor of the rule applied to `a`. -/
theorem attr_node_eq {q : Cat} (f : RuleLabel U B q) (ts : ∀ i, RuleTree U B (f.arg i))
    (a : ∀ i, G.Carrier (f.arg i)) (h : ∀ i, G.attr (ts i) = some (a i)) :
    G.attr (RuleLabel.node f ts) = RuleLabel.run G f a := by
  cases f <;> simp_all [SpeechGrammar.attr, RuleLabel.node, RuleLabel.run]

omit [DecidableEq U] [DecidableEq B] in
theorem wordCons_val {b : B} {w z : Word B G.K} (h : wordCons b w = some z) :
    z.val = b :: w.val := by
  unfold wordCons at h
  split at h
  next => exact (congrArg Subtype.val (Option.some.inj h)).symm
  next => simp at h

theorem joinConj_val {s t z : Conj U B G.J G.K G.D} (h : joinConj s t = some z) :
    z.val = s.val ∪ t.val := by
  unfold joinConj at h
  split at h
  next => exact (congrArg Subtype.val (Option.some.inj h)).symm
  next => simp at h

omit [DecidableEq U] [DecidableEq B] in
theorem denObj_namedObj (W : World U B) (a : U) : denObj W (namedObj a : ObjExpr U B G.J) = {a} := by
  simp [denObj, namedObj]

/-- The denotation of the result of a semantic constructor satisfies its local semantic rule. -/
theorem localRule_of_run (W : World U B) {q : Cat} (f : RuleLabel U B q)
    (a : ∀ i, G.Carrier (f.arg i)) (r : G.Carrier q) (h : RuleLabel.run G f a = some r) :
    G.localRule W f (fun i => G.den W _ (a i)) (G.den W q r) := by
  cases f with
  | nameCanon x => simp [RuleLabel.run] at h; subst h; rfl
  | nameAlias x => simp [RuleLabel.run] at h; subst h; rfl
  | nameAmbA => simp [RuleLabel.run] at h; subst h; rfl
  | nameAmbD => simp [RuleLabel.run] at h; subst h; rfl
  | base x => simp [RuleLabel.run] at h; subst h; rfl
  | unknown => exact rfl
  | npName =>
    simp [RuleLabel.run] at h; subst h
    exact denObj_namedObj G W (a 0)
  | npNext positive =>
    simp only [RuleLabel.run] at h
    have h1 := append_denote W (a 1) r (a 0, positive) h
    cases positive
    · simp only [SpeechGrammar.localRule, SpeechClass.den] at h1 ⊢
      rw [h1]
      ext v
      simp [applyStep]
      rfl
    · simp only [SpeechGrammar.localRule, SpeechClass.den] at h1 ⊢
      rw [h1]
      ext v
      simp [applyStep]
      rfl
  | wordOne =>
    simp [RuleLabel.run] at h; subst h
    show wordDen W [a 0] = W.base (a 0)
    simp [wordDen, relComp_id_right]
  | wordMore =>
    simp only [RuleLabel.run] at h
    have h1 := wordCons_val G h
    show wordDen W r.val = relComp (W.base (a 0)) (wordDen W (a 1).val)
    rw [h1]
    rfl
  | relBase => simp [RuleLabel.run] at h; subst h; rfl
  | relUnknown => simp [RuleLabel.run] at h; subst h; rfl
  | relPath =>
    simp [RuleLabel.run] at h; subst h
    exact denRel_relOfWord W (a 0)
  | propLong reverse =>
    cases reverse
    · simp [RuleLabel.run] at h; subst h
      refine Iff.intro (fun h => ?_) (fun h => ?_)
      · obtain ⟨u, hu, v, hv, huv⟩ := h
        exact ⟨u, v, hu, hv, huv⟩
      · obtain ⟨u, v, hu, hv, huv⟩ := h
        exact ⟨u, hu, v, hv, huv⟩
    · simp [RuleLabel.run] at h; subst h
      refine Iff.intro (fun h => ?_) (fun h => ?_)
      · obtain ⟨u, hu, v, hv, huv⟩ := h
        exact ⟨v, u, hv, hu, huv⟩
      · obtain ⟨u, v, hu, hv, huv⟩ := h
        exact ⟨v, hv, u, hu, huv⟩
  | propShort reverse =>
    cases reverse
    · simp [RuleLabel.run] at h; subst h
      refine Iff.intro (fun h => ?_) (fun h => ?_)
      · have h' := (trueNamed_iff W (a 0) (a 1) (RelExpr.base G.E)).mp h
        exact ⟨a 0, a 1, Set.mem_singleton _, Set.mem_singleton _, h'⟩
      · obtain ⟨u, v, hu, hv, huv⟩ := h
        have hu' : u = a 0 := hu
        have hv' : v = a 1 := hv
        subst hu' hv'
        exact (trueNamed_iff W (a 0) (a 1) (RelExpr.base G.E)).mpr huv
    · simp [RuleLabel.run] at h; subst h
      refine Iff.intro (fun h => ?_) (fun h => ?_)
      · have h' := (trueNamed_iff W (a 1) (a 0) (RelExpr.base G.E)).mp h
        exact ⟨a 0, a 1, Set.mem_singleton _, Set.mem_singleton _, h'⟩
      · obtain ⟨u, v, hu, hv, huv⟩ := h
        have hu' : u = a 0 := hu
        have hv' : v = a 1 := hv
        subst hu' hv'
        exact (trueNamed_iff W (a 1) (a 0) (RelExpr.base G.E)).mpr huv
  | conjOne =>
    simp [RuleLabel.run] at h; subst h
    refine Iff.intro (fun h => ?_) (fun h => ?_)
    · exact h (a 0) (by simp [singletonConj])
    · intro p hp
      have hp' : p = a 0 := by simpa [singletonConj] using hp
      subst hp'
      exact h
  | conjMore =>
    simp only [RuleLabel.run] at h
    exact conj_true_iff W (a 0) (a 1) r (joinConj_val G h)
  | law =>
    simp only [RuleLabel.run] at h
    have h1 := describeLaw_typed (a 1) r h
    show W.unknown = wordDen W r.val ↔ W.unknown = wordDen W (a 1).val
    rw [h1]

theorem unknown_isSome (t : RuleTree U B .unknown) : (G.attr t).isSome := by
  cases t
  rfl

/-- If the attribute of a node is defined, the attributes of its children are defined. -/
theorem children_isSome {q : Cat} (f : RuleLabel U B q) (ts : ∀ i, RuleTree U B (f.arg i))
    (h : (G.attr (RuleLabel.node f ts)).isSome) (i : Fin f.arity) : (G.attr (ts i)).isSome := by
  obtain ⟨i, hi⟩ := i
  cases f with
  | nameCanon x => exact absurd hi (by simp [RuleLabel.arity])
  | nameAlias x => exact absurd hi (by simp [RuleLabel.arity])
  | nameAmbA => exact absurd hi (by simp [RuleLabel.arity])
  | nameAmbD => exact absurd hi (by simp [RuleLabel.arity])
  | base x => exact absurd hi (by simp [RuleLabel.arity])
  | unknown => exact absurd hi (by simp [RuleLabel.arity])
  | npName =>
    interval_cases i
    show (G.attr (ts 0)).isSome
    simp only [RuleLabel.node, SpeechGrammar.attr] at h
    cases h0 : G.attr (ts 0) <;> simp [h0] at h ⊢
  | npNext positive =>
    interval_cases i
    · show (G.attr (ts 0)).isSome
      simp only [RuleLabel.node, SpeechGrammar.attr] at h
      cases h0 : G.attr (ts 0) <;> simp [h0] at h ⊢
    · show (G.attr (ts 1)).isSome
      simp only [RuleLabel.node, SpeechGrammar.attr] at h
      cases h1 : G.attr (ts 1) <;> simp [h1] at h ⊢
  | wordOne =>
    interval_cases i
    show (G.attr (ts 0)).isSome
    simp only [RuleLabel.node, SpeechGrammar.attr] at h
    cases h0 : G.attr (ts 0) <;> simp [h0] at h ⊢
  | wordMore =>
    interval_cases i
    · show (G.attr (ts 0)).isSome
      simp only [RuleLabel.node, SpeechGrammar.attr] at h
      cases h0 : G.attr (ts 0) <;> simp [h0] at h ⊢
    · show (G.attr (ts 1)).isSome
      simp only [RuleLabel.node, SpeechGrammar.attr] at h
      cases h1 : G.attr (ts 1) <;> simp [h1] at h ⊢
  | relBase =>
    interval_cases i
    show (G.attr (ts 0)).isSome
    simp only [RuleLabel.node, SpeechGrammar.attr] at h
    cases h0 : G.attr (ts 0) <;> simp [h0] at h ⊢
  | relUnknown =>
    interval_cases i
    exact unknown_isSome G _
  | relPath =>
    interval_cases i
    show (G.attr (ts 0)).isSome
    simp only [RuleLabel.node, SpeechGrammar.attr] at h
    cases h0 : G.attr (ts 0) <;> simp [h0] at h ⊢
  | propLong reverse =>
    interval_cases i
    · show (G.attr (ts 0)).isSome
      simp only [RuleLabel.node, SpeechGrammar.attr] at h
      cases h0 : G.attr (ts 0) <;> simp [h0] at h ⊢
    · show (G.attr (ts 1)).isSome
      simp only [RuleLabel.node, SpeechGrammar.attr] at h
      cases h1 : G.attr (ts 1) <;> simp [h1] at h ⊢
    · show (G.attr (ts 2)).isSome
      simp only [RuleLabel.node, SpeechGrammar.attr] at h
      cases h2 : G.attr (ts 2) <;> simp [h2] at h ⊢
  | propShort reverse =>
    interval_cases i
    · show (G.attr (ts 0)).isSome
      simp only [RuleLabel.node, SpeechGrammar.attr] at h
      cases h0 : G.attr (ts 0) <;> simp [h0] at h ⊢
    · show (G.attr (ts 1)).isSome
      simp only [RuleLabel.node, SpeechGrammar.attr] at h
      cases h1 : G.attr (ts 1) <;> simp [h1] at h ⊢
  | conjOne =>
    interval_cases i
    show (G.attr (ts 0)).isSome
    simp only [RuleLabel.node, SpeechGrammar.attr] at h
    cases h0 : G.attr (ts 0) <;> simp [h0] at h ⊢
  | conjMore =>
    interval_cases i
    · show (G.attr (ts 0)).isSome
      simp only [RuleLabel.node, SpeechGrammar.attr] at h
      cases h0 : G.attr (ts 0) <;> simp [h0] at h ⊢
    · show (G.attr (ts 1)).isSome
      simp only [RuleLabel.node, SpeechGrammar.attr] at h
      cases h1 : G.attr (ts 1) <;> simp [h1] at h ⊢
  | law =>
    interval_cases i
    · exact unknown_isSome G _
    · show (G.attr (ts 1)).isSome
      simp only [RuleLabel.node, SpeechGrammar.attr] at h
      cases h1 : G.attr (ts 1) <;> simp [h1] at h ⊢

/-- Definition 216. If the rule `f` computes the attribute `a` from the attributes `as` of the children,
the production of the rule with the attributed nonterminals belongs to the list of rules of the
grammar. -/
theorem rule_of_run {q : Cat} (f : RuleLabel U B q) (as : ∀ i, G.Carrier (f.arg i))
    (a : G.Carrier q) (h : RuleLabel.run G f as = some a) : G.rule (G.nt q a) (f.rhs G as) := by
  cases f with
  | nameCanon x =>
    simp only [RuleLabel.run, Option.some.injEq] at h
    subst h
    exact Rule.nameCanon x
  | nameAlias x =>
    simp only [RuleLabel.run, Option.some.injEq] at h
    subst h
    exact Rule.nameAlias x
  | nameAmbA =>
    simp only [RuleLabel.run, Option.some.injEq] at h
    subst h
    exact Rule.nameAmbA
  | nameAmbD =>
    simp only [RuleLabel.run, Option.some.injEq] at h
    subst h
    exact Rule.nameAmbD
  | base x =>
    simp only [RuleLabel.run, Option.some.injEq] at h
    subst h
    exact Rule.base x
  | unknown => exact Rule.unknown
  | npName =>
    simp only [RuleLabel.run, Option.some.injEq] at h
    subst h
    exact Rule.npName (as 0)
  | npNext positive =>
    simp only [RuleLabel.run] at h
    cases positive
    · exact Rule.npPrev (as 0) (as 1) a h
    · exact Rule.npNext (as 0) (as 1) a h
  | wordOne =>
    simp only [RuleLabel.run, Option.some.injEq] at h
    subst h
    exact Rule.wordOne (as 0)
  | wordMore =>
    simp only [RuleLabel.run] at h
    exact Rule.wordMore (as 0) (as 1) a h
  | relBase =>
    simp only [RuleLabel.run, Option.some.injEq] at h
    subst h
    exact Rule.relBase (as 0)
  | relUnknown =>
    simp only [RuleLabel.run, Option.some.injEq] at h
    subst h
    exact Rule.relUnknown
  | relPath =>
    simp only [RuleLabel.run, Option.some.injEq] at h
    subst h
    exact Rule.relPath (as 0)
  | propLong reverse =>
    cases reverse
    · simp [RuleLabel.run] at h
      subst h
      exact Rule.propDirect (as 0) (as 2) (as 1)
    · simp [RuleLabel.run] at h
      subst h
      exact Rule.propReverse (as 0) (as 2) (as 1)
  | propShort reverse =>
    cases reverse
    · simp [RuleLabel.run] at h
      subst h
      exact Rule.propShort (as 0) (as 1)
    · simp [RuleLabel.run] at h
      subst h
      exact Rule.propShortReverse (as 0) (as 1)
  | conjOne =>
    simp only [RuleLabel.run, Option.some.injEq] at h
    subst h
    exact Rule.conjOne (as 0)
  | conjMore =>
    simp only [RuleLabel.run] at h
    exact Rule.conjMore (as 0) (as 1) a h
  | law =>
    simp only [RuleLabel.run] at h
    have h1 := describeLaw_typed (as 1) a h
    have e : as 1 = longAsWord a := Subtype.ext h1.symm
    simp only [RuleLabel.rhs]
    rw [e]
    exact Rule.law a

/-- If the attribute function of the grammar defines the attribute `a` of a rule tree, the tree is a
parse with the attribute `a`. -/
theorem isParse_of_attr : ∀ (n : ℕ) {q : Cat} (t : RuleTree U B q) (a : G.Carrier q),
    t.size ≤ n → G.attr t = some a → G.IsParse t a := by
  intro n
  induction n with
  | zero =>
    intro q t a h
    have := t.size_pos
    omega
  | succ n ih =>
    intro q t a hsz ha
    obtain ⟨f, ts, rfl⟩ := tree_eq_node t
    have hsome : ∀ i, (G.attr (ts i)).isSome := fun i =>
      children_isSome G f ts (by rw [ha]; rfl) i
    obtain ⟨as, hch⟩ : ∃ as : ∀ i, G.Carrier (f.arg i), ∀ i, G.attr (ts i) = some (as i) :=
      ⟨fun i => (G.attr (ts i)).get (hsome i), fun i => (Option.some_get (hsome i)).symm⟩
    have hrun : RuleLabel.run G f as = some a := by
      rw [← attr_node_eq G f ts as hch]
      exact ha
    refine SpeechGrammar.IsParse.node f ts as a (fun i => ih (ts i) (as i) ?_ (hch i)) hrun
      (rule_of_run G f as a hrun)
    have := size_lt_node f ts i
    omega

/-- Definition 216. A rule tree is a parse with the attribute `a`, a derivation by the list of rules of
the appendix, exactly if the attribute function `SpeechGrammar.attr` of the rule trees gives `a`. -/
theorem isParse_iff {q : Cat} (t : RuleTree U B q) (a : G.Carrier q) :
    G.IsParse t a ↔ G.attr t = some a := by
  constructor
  · intro h
    induction h with
    | node f ts as a hch hrun hrule ih =>
      rw [attr_node_eq G f ts as ih]
      exact hrun
  · intro h
    exact isParse_of_attr G t.size t a le_rfl h

/-- A parse of a rule tree has a unique attribute. -/
theorem isParse_unique {q : Cat} {t : RuleTree U B q} {a a' : G.Carrier q} (h : G.IsParse t a)
    (h' : G.IsParse t a') : a = a' :=
  Option.some.inj (((isParse_iff G t a).mp h).symm.trans ((isParse_iff G t a').mp h'))

/-- The root attribute of an admissible rule tree is a parse attribute. -/
theorem isParse_rootAttr {q : Cat} (t : RuleTree U B q) (h : G.Admissible t) :
    G.IsParse t (G.rootAttr t h) :=
  Classical.choose_spec h

/-- The attribute function gives the root attribute of an admissible rule tree. -/
theorem attr_rootAttr {q : Cat} (t : RuleTree U B q) (h : G.Admissible t) :
    G.attr t = some (G.rootAttr t h) :=
  (isParse_iff G t _).mp (isParse_rootAttr G t h)

/-- The semantic correctness: item 2 of Theorem 217 for a parse. -/
theorem local_rule_of_isParse (W : World U B) {q : Cat} {t : RuleTree U B q} {a : G.Carrier q}
    (h : G.IsParse t a) :
    ∃ (f : RuleLabel U B q) (ts : ∀ i, RuleTree U B (f.arg i)) (_ : t = RuleLabel.node f ts)
      (as : ∀ i, G.Carrier (f.arg i)), (∀ i, G.IsParse (ts i) (as i)) ∧
        G.localRule W f (fun i => G.den W _ (as i)) (G.den W q a) := by
  cases h with
  | node f ts as a hch hrun hrule =>
    exact ⟨f, ts, rfl, as, hch, localRule_of_run G W f as a hrun⟩

/-- Item 3 of Theorem 217: the compositionality of the expression system of the grammar. -/
theorem expressionSystem_compositional : G.expressionSystem.Compositional := by
  intro q g p z hz
  have hz' : z.1 = RuleLabel.node g (fun i => (p i).1) := by
    unfold SpeechGrammar.expressionSystem at hz
    simp only at hz
    split at hz
    next hh => exact (congrArg Subtype.val (Option.some.inj hz)).symm
    next => simp at hz
  have hn : G.attr (RuleLabel.node g (fun i => (p i).1)) =
      RuleLabel.run G g (fun i => G.rootAttr (p i).1 (p i).2) :=
    attr_node_eq G g _ _ (fun i => attr_rootAttr G _ (p i).2)
  show RuleLabel.run G g (fun i => G.rootAttr (p i).1 (p i).2) = some (G.rootAttr z.1 z.2)
  rw [← hn, ← hz']
  exact attr_rootAttr G _ z.2

end Correctness

end

end LTIntRelease.LTInt.Ch2
