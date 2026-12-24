/- Chapter 2, Section 2.16: lemmas for Definition 216: the shape of the list of rules of the grammar and
the correspondence between its derivations and the parses of the rule trees. -/
import LTIntRelease.Chapter02.Section16.Lemmas.Correctness

namespace LTIntRelease.LTInt.Ch2
open P01
noncomputable section

section Shape
variable {U B : Type} [DecidableEq U] [DecidableEq B] (G : SpeechGrammar U B)

/-- Definition 216. No rule of the list has an empty right-hand side. -/
theorem rule_rhs_ne_nil {n : NT U B G.J G.K G.D} {rhs : List (Sym U B G.J G.K G.D)}
    (h : G.rule n rhs) : rhs ≠ [] := by
  intro e
  subst e
  unfold SpeechGrammar.rule at h
  cases h

/-- Definition 216. The unary rules, those with a single nonterminal on the right-hand side, are
acyclic: there is a rank of the attributed nonterminals that drops along each unary rule. -/
theorem unary_rules_acyclic :
    ∃ ρ : NT U B G.J G.K G.D → ℕ, ∀ (n n' : NT U B G.J G.K G.D), G.rule n [Sum.inr n'] →
      ρ n' < ρ n := by
  refine ⟨fun n => match n with
    | .name _ => 0
    | .base _ => 0
    | .unknown => 0
    | .np _ => 1
    | .word _ => 1
    | .rel _ => 1
    | .prop _ => 1
    | .conj _ => 2
    | .law _ => 1, ?_⟩
  intro n n' h
  unfold SpeechGrammar.rule at h
  cases h <;> first | decide | simp

end Shape

section Derivations
variable {U B : Type} [DecidableEq U] [DecidableEq B] (G : SpeechGrammar U B)

theorem derivesSeq_congr {N T : Type} {P : N → List (Sum T N) → Prop} {rhs : List (Sum T N)}
    {xs ys : List T} (h : DerivesSeq P rhs xs) (e : xs = ys) : DerivesSeq P rhs ys :=
  e ▸ h

/-- The rule applied by a node, with the attributes of the children, is a production of the list of
rules, and every production of the list is the rule of a label applied to attributes. -/
theorem rule_inv {q : Cat} {a : G.Carrier q} {rhs : List (Sym U B G.J G.K G.D)}
    (h : G.rule (G.nt q a) rhs) :
    ∃ (f : RuleLabel U B q) (as : ∀ i, G.Carrier (f.arg i)),
      rhs = f.rhs G as ∧ RuleLabel.run G f as = some a := by
  unfold SpeechGrammar.rule at h
  cases q with
  | name =>
    simp only [SpeechGrammar.nt] at h
    cases h with
    | nameCanon => exact ⟨.nameCanon a, fun i => i.elim0, rfl, rfl⟩
    | nameAlias => exact ⟨.nameAlias a, fun i => i.elim0, rfl, rfl⟩
    | nameAmbA => exact ⟨.nameAmbA, fun i => i.elim0, rfl, rfl⟩
    | nameAmbD => exact ⟨.nameAmbD, fun i => i.elim0, rfl, rfl⟩
  | base =>
    simp only [SpeechGrammar.nt] at h
    cases h with
    | base => exact ⟨.base a, fun i => i.elim0, rfl, rfl⟩
  | unknown =>
    simp only [SpeechGrammar.nt] at h
    cases h with
    | unknown => exact ⟨.unknown, fun i => i.elim0, rfl, rfl⟩
  | np =>
    simp only [SpeechGrammar.nt] at h
    cases h with
    | npName x => exact ⟨.npName, Fin.cons x (fun j => j.elim0), rfl, rfl⟩
    | npNext x t z hz =>
      exact ⟨.npNext true, Fin.cons x (Fin.cons t (fun j => j.elim0)), rfl, hz⟩
    | npPrev x t z hz =>
      exact ⟨.npNext false, Fin.cons x (Fin.cons t (fun j => j.elim0)), rfl, hz⟩
  | word =>
    simp only [SpeechGrammar.nt] at h
    cases h with
    | wordOne x => exact ⟨.wordOne, Fin.cons x (fun j => j.elim0), rfl, rfl⟩
    | wordMore x w z hz =>
      exact ⟨.wordMore, Fin.cons x (Fin.cons w (fun j => j.elim0)), rfl, hz⟩
  | rel =>
    simp only [SpeechGrammar.nt] at h
    cases h with
    | relBase x => exact ⟨.relBase, Fin.cons x (fun j => j.elim0), rfl, rfl⟩
    | relUnknown => exact ⟨.relUnknown, Fin.cons PUnit.unit (fun j => j.elim0), rfl, rfl⟩
    | relPath w => exact ⟨.relPath, Fin.cons w (fun j => j.elim0), rfl, rfl⟩
  | prop =>
    simp only [SpeechGrammar.nt] at h
    cases h with
    | propDirect t t' r =>
      exact ⟨.propLong false, Fin.cons t (Fin.cons r (Fin.cons t' (fun j => j.elim0))), rfl, rfl⟩
    | propReverse t t' r =>
      exact ⟨.propLong true, Fin.cons t (Fin.cons r (Fin.cons t' (fun j => j.elim0))), rfl, rfl⟩
    | propShort x y => exact ⟨.propShort false, Fin.cons x (Fin.cons y (fun j => j.elim0)), rfl, rfl⟩
    | propShortReverse x y =>
      exact ⟨.propShort true, Fin.cons x (Fin.cons y (fun j => j.elim0)), rfl, rfl⟩
  | conj =>
    simp only [SpeechGrammar.nt] at h
    cases h with
    | conjOne p => exact ⟨.conjOne, Fin.cons p (fun j => j.elim0), rfl, rfl⟩
    | conjMore s t z hz =>
      exact ⟨.conjMore, Fin.cons s (Fin.cons t (fun j => j.elim0)), rfl, hz⟩
  | law =>
    simp only [SpeechGrammar.nt] at h
    cases h with
    | law =>
      have h2 : 2 ≤ (longAsWord a : Word B G.K).val.length := a.property.1
      have hd : describeLaw (longAsWord a : Word B G.K) = some a := by
        unfold describeLaw
        rw [dif_pos h2]
        congr 1
      exact ⟨.law, Fin.cons PUnit.unit (Fin.cons (longAsWord a) (fun j => j.elim0)), rfl, hd⟩

/-- Definition 216. The derivation of the string of a rule tree from the attributed nonterminals of the
children gives the derivation from the right-hand side of the rule of the node. -/
theorem derivesSeq_of_children {q : Cat} (f : RuleLabel U B q)
    (ts : ∀ i, RuleTree U B (f.arg i)) (as : ∀ i, G.Carrier (f.arg i))
    (ih : ∀ i, Derives G.rule (G.nt (f.arg i) (as i)) (ts i).yield) :
    DerivesSeq G.rule (f.rhs G as) (RuleLabel.node f ts).yield := by
  cases f with
  | nameCanon x => exact derivesSeq_congr (.terminal .nil) (by simp [RuleLabel.node, RuleTree.yield])
  | nameAlias x => exact derivesSeq_congr (.terminal .nil) (by simp [RuleLabel.node, RuleTree.yield])
  | nameAmbA => exact derivesSeq_congr (.terminal .nil) (by simp [RuleLabel.node, RuleTree.yield])
  | nameAmbD => exact derivesSeq_congr (.terminal .nil) (by simp [RuleLabel.node, RuleTree.yield])
  | base x => exact derivesSeq_congr (.terminal .nil) (by simp [RuleLabel.node, RuleTree.yield])
  | unknown => exact derivesSeq_congr (.terminal .nil) (by simp [RuleLabel.node, RuleTree.yield])
  | npName =>
    exact derivesSeq_congr (.nonterminal (ih 0) .nil) (by simp [RuleLabel.node, RuleTree.yield])
  | npNext positive =>
    exact derivesSeq_congr
      (.terminal (.terminal (.nonterminal (ih 0) (.terminal (.nonterminal (ih 1) .nil)))))
      (by simp [RuleLabel.node, RuleTree.yield])
  | wordOne =>
    exact derivesSeq_congr (.nonterminal (ih 0) .nil) (by simp [RuleLabel.node, RuleTree.yield])
  | wordMore =>
    exact derivesSeq_congr (.nonterminal (ih 0) (.terminal (.nonterminal (ih 1) .nil)))
      (by simp [RuleLabel.node, RuleTree.yield])
  | relBase =>
    exact derivesSeq_congr (.nonterminal (ih 0) .nil) (by simp [RuleLabel.node, RuleTree.yield])
  | relUnknown =>
    exact derivesSeq_congr (.nonterminal (ih 0) .nil) (by simp [RuleLabel.node, RuleTree.yield])
  | relPath =>
    exact derivesSeq_congr (.terminal (.terminal (.nonterminal (ih 0) (.terminal .nil))))
      (by simp [RuleLabel.node, RuleTree.yield])
  | propLong reverse =>
    cases reverse
    · exact derivesSeq_congr
        (.terminal (.terminal (.nonterminal (ih 0) (.terminal (.terminal (.nonterminal (ih 1)
          (.terminal (.terminal (.terminal (.nonterminal (ih 2) .nil))))))))))
        (by simp [RuleLabel.node, RuleTree.yield])
    · exact derivesSeq_congr
        (.terminal (.terminal (.nonterminal (ih 0) (.terminal (.terminal (.terminal
          (.nonterminal (ih 1) (.terminal (.terminal (.terminal (.nonterminal (ih 2) .nil)))))))))))
        (by simp [RuleLabel.node, RuleTree.yield])
  | propShort reverse =>
    cases reverse
    · exact derivesSeq_congr
        (.nonterminal (ih 0) (.terminal (.terminal (.nonterminal (ih 1) .nil))))
        (by simp [RuleLabel.node, RuleTree.yield])
    · exact derivesSeq_congr
        (.nonterminal (ih 0) (.terminal (.terminal (.terminal (.nonterminal (ih 1) .nil)))))
        (by simp [RuleLabel.node, RuleTree.yield])
  | conjOne =>
    exact derivesSeq_congr (.nonterminal (ih 0) .nil) (by simp [RuleLabel.node, RuleTree.yield])
  | conjMore =>
    exact derivesSeq_congr (.nonterminal (ih 0) (.terminal (.nonterminal (ih 1) .nil)))
      (by simp [RuleLabel.node, RuleTree.yield])
  | law =>
    exact derivesSeq_congr
      (.nonterminal (ih 0) (.terminal (.terminal (.terminal (.nonterminal (ih 1) .nil)))))
      (by simp [RuleLabel.node, RuleTree.yield])

/-- Definition 216. A parse of a rule tree gives a derivation of the string of the tree from the
attributed nonterminal of its root. -/
theorem derives_of_isParse {q : Cat} {t : RuleTree U B q} {a : G.Carrier q} (h : G.IsParse t a) :
    Derives G.rule (G.nt q a) t.yield := by
  induction h with
  | node f ts as a hch hrun hrule ih =>
    exact Derives.rule hrule (derivesSeq_of_children G f ts as ih)

/-- A string is read by an attributed nonterminal if it is the string of a parse with this attribute,
for every way of writing the nonterminal as the nonterminal of a type with an attribute. -/
def SpeechGrammar.ReadsNT (n : NT U B G.J G.K G.D) (l : List (Tok U B)) : Prop :=
  ∀ (q : Cat) (a : G.Carrier q), n = G.nt q a →
    ∃ t : RuleTree U B q, G.IsParse t a ∧ t.yield = l

/-- A string is read by a symbol: a terminal reads itself, a nonterminal reads the strings of its
parses. -/
def SpeechGrammar.ReadsSym : Sym U B G.J G.K G.D → List (Tok U B) → Prop
  | .inl t, l => l = [t]
  | .inr n, l => G.ReadsNT n l

theorem SpeechGrammar.readsSym_inl {t : Tok U B} {l : List (Tok U B)}
    (h : G.ReadsSym (.inl t) l) : l = [t] := h

theorem SpeechGrammar.readsSym_inr (q : Cat) (a : G.Carrier q) {l : List (Tok U B)}
    (h : G.ReadsSym (.inr (G.nt q a)) l) : ∃ t : RuleTree U B q, G.IsParse t a ∧ t.yield = l :=
  h q a rfl

/-- If the symbols of the right-hand side of a rule read strings, the strings of the children of the
node are the strings of parses of the children, and the concatenation is the string of the node. -/
theorem children_of_reads {q : Cat} (f : RuleLabel U B q) (as : ∀ i, G.Carrier (f.arg i))
    (ys : List (List (Tok U B))) (hF : List.Forall₂ G.ReadsSym (f.rhs G as) ys) :
    ∃ ts : ∀ i, RuleTree U B (f.arg i), (∀ i, G.IsParse (ts i) (as i)) ∧
      ys.flatten = (RuleLabel.node f ts).yield := by
  cases f with
  | nameCanon x =>
    simp only [RuleLabel.rhs] at hF
    rcases hF with _ | ⟨h0, hF⟩
    cases hF
    obtain rfl := G.readsSym_inl h0
    exact ⟨fun i => i.elim0, fun i => i.elim0, by simp [RuleLabel.node, RuleTree.yield]⟩
  | nameAlias x =>
    simp only [RuleLabel.rhs] at hF
    rcases hF with _ | ⟨h0, hF⟩
    cases hF
    obtain rfl := G.readsSym_inl h0
    exact ⟨fun i => i.elim0, fun i => i.elim0, by simp [RuleLabel.node, RuleTree.yield]⟩
  | nameAmbA =>
    simp only [RuleLabel.rhs] at hF
    rcases hF with _ | ⟨h0, hF⟩
    cases hF
    obtain rfl := G.readsSym_inl h0
    exact ⟨fun i => i.elim0, fun i => i.elim0, by simp [RuleLabel.node, RuleTree.yield]⟩
  | nameAmbD =>
    simp only [RuleLabel.rhs] at hF
    rcases hF with _ | ⟨h0, hF⟩
    cases hF
    obtain rfl := G.readsSym_inl h0
    exact ⟨fun i => i.elim0, fun i => i.elim0, by simp [RuleLabel.node, RuleTree.yield]⟩
  | base x =>
    simp only [RuleLabel.rhs] at hF
    rcases hF with _ | ⟨h0, hF⟩
    cases hF
    obtain rfl := G.readsSym_inl h0
    exact ⟨fun i => i.elim0, fun i => i.elim0, by simp [RuleLabel.node, RuleTree.yield]⟩
  | unknown =>
    simp only [RuleLabel.rhs] at hF
    rcases hF with _ | ⟨h0, hF⟩
    cases hF
    obtain rfl := G.readsSym_inl h0
    exact ⟨fun i => i.elim0, fun i => i.elim0, by simp [RuleLabel.node, RuleTree.yield]⟩
  | npName =>
    simp only [RuleLabel.rhs] at hF
    rcases hF with _ | ⟨h0, hF⟩
    cases hF
    obtain ⟨t0, p0, e0⟩ := G.readsSym_inr Cat.name (as 0) h0
    refine ⟨Fin.cons t0 (fun j => j.elim0), ?_, ?_⟩
    · intro i
      fin_cases i
      exact p0
    · show _ = (RuleTree.npName t0).yield
      simp [RuleTree.yield, e0]
  | npNext positive =>
    simp only [RuleLabel.rhs] at hF
    rcases hF with _ | ⟨h0, hF⟩
    rcases hF with _ | ⟨h1, hF⟩
    rcases hF with _ | ⟨h2, hF⟩
    rcases hF with _ | ⟨h3, hF⟩
    rcases hF with _ | ⟨h4, hF⟩
    cases hF
    obtain rfl := G.readsSym_inl h0
    obtain rfl := G.readsSym_inl h1
    obtain rfl := G.readsSym_inl h3
    obtain ⟨t2, p2, e2⟩ := G.readsSym_inr Cat.base (as 0) h2
    obtain ⟨t4, p4, e4⟩ := G.readsSym_inr Cat.np (as 1) h4
    refine ⟨Fin.cons t2 (Fin.cons t4 (fun j => j.elim0)), ?_, ?_⟩
    · intro i
      fin_cases i
      · exact p2
      · exact p4
    · show _ = (RuleTree.npNext positive t2 t4).yield
      simp [RuleTree.yield, e2, e4]
  | wordOne =>
    simp only [RuleLabel.rhs] at hF
    rcases hF with _ | ⟨h0, hF⟩
    cases hF
    obtain ⟨t0, p0, e0⟩ := G.readsSym_inr Cat.base (as 0) h0
    refine ⟨Fin.cons t0 (fun j => j.elim0), ?_, ?_⟩
    · intro i
      fin_cases i
      exact p0
    · show _ = (RuleTree.wordOne t0).yield
      simp [RuleTree.yield, e0]
  | wordMore =>
    simp only [RuleLabel.rhs] at hF
    rcases hF with _ | ⟨h0, hF⟩
    rcases hF with _ | ⟨h1, hF⟩
    rcases hF with _ | ⟨h2, hF⟩
    cases hF
    obtain rfl := G.readsSym_inl h1
    obtain ⟨t0, p0, e0⟩ := G.readsSym_inr Cat.base (as 0) h0
    obtain ⟨t2, p2, e2⟩ := G.readsSym_inr Cat.word (as 1) h2
    refine ⟨Fin.cons t0 (Fin.cons t2 (fun j => j.elim0)), ?_, ?_⟩
    · intro i
      fin_cases i
      · exact p0
      · exact p2
    · show _ = (RuleTree.wordMore t0 t2).yield
      simp [RuleTree.yield, e0, e2]
  | relBase =>
    simp only [RuleLabel.rhs] at hF
    rcases hF with _ | ⟨h0, hF⟩
    cases hF
    obtain ⟨t0, p0, e0⟩ := G.readsSym_inr Cat.base (as 0) h0
    refine ⟨Fin.cons t0 (fun j => j.elim0), ?_, ?_⟩
    · intro i
      fin_cases i
      exact p0
    · show _ = (RuleTree.relBase t0).yield
      simp [RuleTree.yield, e0]
  | relUnknown =>
    simp only [RuleLabel.rhs] at hF
    rcases hF with _ | ⟨h0, hF⟩
    cases hF
    obtain ⟨t0, p0, e0⟩ := G.readsSym_inr Cat.unknown (as 0) h0
    refine ⟨Fin.cons t0 (fun j => j.elim0), ?_, ?_⟩
    · intro i
      fin_cases i
      exact p0
    · show _ = (RuleTree.relUnknown t0).yield
      simp [RuleTree.yield, e0]
  | relPath =>
    simp only [RuleLabel.rhs] at hF
    rcases hF with _ | ⟨h0, hF⟩
    rcases hF with _ | ⟨h1, hF⟩
    rcases hF with _ | ⟨h2, hF⟩
    rcases hF with _ | ⟨h3, hF⟩
    cases hF
    obtain rfl := G.readsSym_inl h0
    obtain rfl := G.readsSym_inl h1
    obtain rfl := G.readsSym_inl h3
    obtain ⟨t2, p2, e2⟩ := G.readsSym_inr Cat.word (as 0) h2
    refine ⟨Fin.cons t2 (fun j => j.elim0), ?_, ?_⟩
    · intro i
      fin_cases i
      exact p2
    · show _ = (RuleTree.relPath t2).yield
      simp [RuleTree.yield, e2]
  | propLong reverse =>
    cases reverse
    · simp only [RuleLabel.rhs] at hF
      rcases hF with _ | ⟨h0, hF⟩
      rcases hF with _ | ⟨h1, hF⟩
      rcases hF with _ | ⟨h2, hF⟩
      rcases hF with _ | ⟨h3, hF⟩
      rcases hF with _ | ⟨h4, hF⟩
      rcases hF with _ | ⟨h5, hF⟩
      rcases hF with _ | ⟨h6, hF⟩
      rcases hF with _ | ⟨h7, hF⟩
      rcases hF with _ | ⟨h8, hF⟩
      rcases hF with _ | ⟨h9, hF⟩
      cases hF
      obtain rfl := G.readsSym_inl h0
      obtain rfl := G.readsSym_inl h1
      obtain rfl := G.readsSym_inl h3
      obtain rfl := G.readsSym_inl h4
      obtain rfl := G.readsSym_inl h6
      obtain rfl := G.readsSym_inl h7
      obtain rfl := G.readsSym_inl h8
      obtain ⟨t2, p2, e2⟩ := G.readsSym_inr Cat.np (as 0) h2
      obtain ⟨t5, p5, e5⟩ := G.readsSym_inr Cat.rel (as 1) h5
      obtain ⟨t9, p9, e9⟩ := G.readsSym_inr Cat.np (as 2) h9
      refine ⟨Fin.cons t2 (Fin.cons t5 (Fin.cons t9 (fun j => j.elim0))), ?_, ?_⟩
      · intro i
        fin_cases i
        · exact p2
        · exact p5
        · exact p9
      · show _ = (RuleTree.propLong false t2 t5 t9).yield
        simp [RuleTree.yield, e2, e5, e9]
    · simp only [RuleLabel.rhs] at hF
      rcases hF with _ | ⟨h0, hF⟩
      rcases hF with _ | ⟨h1, hF⟩
      rcases hF with _ | ⟨h2, hF⟩
      rcases hF with _ | ⟨h3, hF⟩
      rcases hF with _ | ⟨h4, hF⟩
      rcases hF with _ | ⟨h5, hF⟩
      rcases hF with _ | ⟨h6, hF⟩
      rcases hF with _ | ⟨h7, hF⟩
      rcases hF with _ | ⟨h8, hF⟩
      rcases hF with _ | ⟨h9, hF⟩
      rcases hF with _ | ⟨h10, hF⟩
      cases hF
      obtain rfl := G.readsSym_inl h0
      obtain rfl := G.readsSym_inl h1
      obtain rfl := G.readsSym_inl h3
      obtain rfl := G.readsSym_inl h4
      obtain rfl := G.readsSym_inl h5
      obtain rfl := G.readsSym_inl h7
      obtain rfl := G.readsSym_inl h8
      obtain rfl := G.readsSym_inl h9
      obtain ⟨t2, p2, e2⟩ := G.readsSym_inr Cat.np (as 0) h2
      obtain ⟨t6, p6, e6⟩ := G.readsSym_inr Cat.rel (as 1) h6
      obtain ⟨t10, p10, e10⟩ := G.readsSym_inr Cat.np (as 2) h10
      refine ⟨Fin.cons t2 (Fin.cons t6 (Fin.cons t10 (fun j => j.elim0))), ?_, ?_⟩
      · intro i
        fin_cases i
        · exact p2
        · exact p6
        · exact p10
      · show _ = (RuleTree.propLong true t2 t6 t10).yield
        simp [RuleTree.yield, e2, e6, e10]
  | propShort reverse =>
    cases reverse
    · simp only [RuleLabel.rhs] at hF
      rcases hF with _ | ⟨h0, hF⟩
      rcases hF with _ | ⟨h1, hF⟩
      rcases hF with _ | ⟨h2, hF⟩
      rcases hF with _ | ⟨h3, hF⟩
      cases hF
      obtain rfl := G.readsSym_inl h1
      obtain rfl := G.readsSym_inl h2
      obtain ⟨t0, p0, e0⟩ := G.readsSym_inr Cat.name (as 0) h0
      obtain ⟨t3, p3, e3⟩ := G.readsSym_inr Cat.name (as 1) h3
      refine ⟨Fin.cons t0 (Fin.cons t3 (fun j => j.elim0)), ?_, ?_⟩
      · intro i
        fin_cases i
        · exact p0
        · exact p3
      · show _ = (RuleTree.propShort false t0 t3).yield
        simp [RuleTree.yield, e0, e3]
    · simp only [RuleLabel.rhs] at hF
      rcases hF with _ | ⟨h0, hF⟩
      rcases hF with _ | ⟨h1, hF⟩
      rcases hF with _ | ⟨h2, hF⟩
      rcases hF with _ | ⟨h3, hF⟩
      rcases hF with _ | ⟨h4, hF⟩
      cases hF
      obtain rfl := G.readsSym_inl h1
      obtain rfl := G.readsSym_inl h2
      obtain rfl := G.readsSym_inl h3
      obtain ⟨t0, p0, e0⟩ := G.readsSym_inr Cat.name (as 0) h0
      obtain ⟨t4, p4, e4⟩ := G.readsSym_inr Cat.name (as 1) h4
      refine ⟨Fin.cons t0 (Fin.cons t4 (fun j => j.elim0)), ?_, ?_⟩
      · intro i
        fin_cases i
        · exact p0
        · exact p4
      · show _ = (RuleTree.propShort true t0 t4).yield
        simp [RuleTree.yield, e0, e4]
  | conjOne =>
    simp only [RuleLabel.rhs] at hF
    rcases hF with _ | ⟨h0, hF⟩
    cases hF
    obtain ⟨t0, p0, e0⟩ := G.readsSym_inr Cat.prop (as 0) h0
    refine ⟨Fin.cons t0 (fun j => j.elim0), ?_, ?_⟩
    · intro i
      fin_cases i
      exact p0
    · show _ = (RuleTree.conjOne t0).yield
      simp [RuleTree.yield, e0]
  | conjMore =>
    simp only [RuleLabel.rhs] at hF
    rcases hF with _ | ⟨h0, hF⟩
    rcases hF with _ | ⟨h1, hF⟩
    rcases hF with _ | ⟨h2, hF⟩
    cases hF
    obtain rfl := G.readsSym_inl h1
    obtain ⟨t0, p0, e0⟩ := G.readsSym_inr Cat.conj (as 0) h0
    obtain ⟨t2, p2, e2⟩ := G.readsSym_inr Cat.conj (as 1) h2
    refine ⟨Fin.cons t0 (Fin.cons t2 (fun j => j.elim0)), ?_, ?_⟩
    · intro i
      fin_cases i
      · exact p0
      · exact p2
    · show _ = (RuleTree.conjMore t0 t2).yield
      simp [RuleTree.yield, e0, e2]
  | law =>
    simp only [RuleLabel.rhs] at hF
    rcases hF with _ | ⟨h0, hF⟩
    rcases hF with _ | ⟨h1, hF⟩
    rcases hF with _ | ⟨h2, hF⟩
    rcases hF with _ | ⟨h3, hF⟩
    rcases hF with _ | ⟨h4, hF⟩
    cases hF
    obtain rfl := G.readsSym_inl h1
    obtain rfl := G.readsSym_inl h2
    obtain rfl := G.readsSym_inl h3
    obtain ⟨t0, p0, e0⟩ := G.readsSym_inr Cat.unknown (as 0) h0
    obtain ⟨t4, p4, e4⟩ := G.readsSym_inr Cat.word (as 1) h4
    refine ⟨Fin.cons t0 (Fin.cons t4 (fun j => j.elim0)), ?_, ?_⟩
    · intro i
      fin_cases i
      · exact p0
      · exact p4
    · show _ = (RuleTree.law t0 t4).yield
      simp [RuleTree.yield, e0, e4]

/-- A derivation from an attributed nonterminal gives a parse of that attribute with the derived
string. -/
theorem readsNT_of_derives {n : NT U B G.J G.K G.D} {xs : List (Tok U B)}
    (h : Derives G.rule n xs) : G.ReadsNT n xs := by
  refine Derives.rec (motive_1 := fun n xs _ => G.ReadsNT n xs)
    (motive_2 := fun rhs xs _ => ∃ ys, List.Forall₂ G.ReadsSym rhs ys ∧ xs = ys.flatten)
    ?_ ?_ ?_ ?_ h
  · intro n rhs xs hr _ ih q a hn
    subst hn
    obtain ⟨f, as, hrhs, hrun⟩ := rule_inv G hr
    obtain ⟨ys, hF, hx⟩ := ih
    subst hrhs
    obtain ⟨ts, hts, hy⟩ := children_of_reads G f as ys hF
    exact ⟨RuleLabel.node f ts, SpeechGrammar.IsParse.node f ts as a hts hrun hr, by rw [hx, hy]⟩
  · exact ⟨[], List.Forall₂.nil, rfl⟩
  · intro t rhs xs _ ih
    obtain ⟨ys, hF, e⟩ := ih
    exact ⟨[t] :: ys, List.Forall₂.cons rfl hF, by simp [e]⟩
  · intro n rhs xs ys _ _ ih1 ih2
    obtain ⟨zs, hF, e⟩ := ih2
    exact ⟨xs :: zs, List.Forall₂.cons ih1 hF, by simp [e]⟩

/-- Definition 216. A string is derived from the attributed nonterminal `NT[a]` by the list of rules
exactly if it is the string of a parse of the type `q` with the attribute `a`. -/
theorem derives_iff_tree (q : Cat) (a : G.Carrier q) (x : List (Tok U B)) :
    Derives G.rule (G.nt q a) x ↔ ∃ t : RuleTree U B q, G.IsParse t a ∧ t.yield = x := by
  constructor
  · intro h
    exact readsNT_of_derives G h q a rfl
  · rintro ⟨t, ht, rfl⟩
    exact derives_of_isParse G ht

end Derivations

end

end LTIntRelease.LTInt.Ch2
