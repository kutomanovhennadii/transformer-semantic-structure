/- Chapter 2, Section 2.16: the rule trees of the canonical strings (Theorem 219). -/
import LTIntRelease.Chapter02.Section16.Lemmas.Canonical
import LTIntRelease.Chapter02.Section16.Lemmas.Alphabet

namespace LTIntRelease.LTInt.Ch2
open P01
noncomputable section

section Trees
variable {U B : Type}

/-! ### Trees of the canonical strings -/

/-- The tree of an object description for the list of operators, the outermost operator first. -/
def treeOps (a : U) : List (B × Bool) → RuleTree U B .np
  | [] => .npName (.nameCanon a)
  | st :: rest => .npNext st.2 (.base st.1) (treeOps a rest)

theorem yield_treeOps (a : U) : ∀ ops : List (B × Bool),
    (treeOps a ops : RuleTree U B .np).yield = canonOps a ops.reverse
  | [] => by simp [treeOps, RuleTree.yield, canonOps]
  | st :: rest => by
    rw [List.reverse_cons, canonOps_append, ← yield_treeOps a rest]
    simp [treeOps, RuleTree.yield]

theorem attr_treeOps [DecidableEq U] [DecidableEq B] (G : SpeechGrammar U B) (a : U) :
    ∀ (ops : List (B × Bool)) (h : ops.length ≤ G.J),
      G.attr (treeOps a ops) = some (⟨a, ⟨ops.reverse, by simpa using h⟩⟩ : ObjExpr U B G.J)
  | [], h => by simp [treeOps, SpeechGrammar.attr, namedObj]
  | st :: rest, h => by
    have h' : rest.length ≤ G.J := by simp at h; omega
    have ih := attr_treeOps G a rest h'
    have h2 : (rest.reverse ++ [(st.1, st.2)]).length ≤ G.J := by simp at h ⊢; omega
    have h3 : rest.length + 1 ≤ G.J := by simpa using h
    simp [treeOps, SpeechGrammar.attr, ih, appendObj, h2, h3]

/-- The tree of an object description. -/
def treeNP {J : ℕ} (t : ObjExpr U B J) : RuleTree U B .np := treeOps t.1 t.2.val.reverse

theorem yield_treeNP {J : ℕ} (t : ObjExpr U B J) : (treeNP t).yield = canonNP t := by
  simp [treeNP, yield_treeOps, canonNP_eq]

theorem attr_treeNP [DecidableEq U] [DecidableEq B] (G : SpeechGrammar U B)
    (t : ObjExpr U B G.J) : G.attr (treeNP t) = some t := by
  have := attr_treeOps G t.1 t.2.val.reverse (by simpa using t.2.property)
  simpa [treeNP] using this

/-- The tree of a nonempty word: the first letter and the rest. -/
def treeWordCons (b : B) : List B → RuleTree U B .word
  | [] => .wordOne (.base b)
  | c :: cs => .wordMore (.base b) (treeWordCons c cs)

theorem yield_treeWordCons : ∀ (bs : List B) (b : B),
    (treeWordCons (U := U) b bs).yield = canonWordList (b :: bs)
  | [], b => by simp [treeWordCons, RuleTree.yield, canonWordList]
  | c :: cs, b => by
    rw [canonWordList_cons_cons, ← yield_treeWordCons cs c]
    simp [treeWordCons, RuleTree.yield]

theorem attr_treeWordCons [DecidableEq U] [DecidableEq B] (G : SpeechGrammar U B) :
    ∀ (bs : List B) (b : B) (h : (b :: bs).length ≤ G.K),
      G.attr (treeWordCons b bs) = some (⟨b :: bs, by simp, h⟩ : Word B G.K)
  | [], b, h => by simp [treeWordCons, SpeechGrammar.attr, oneWord]
  | c :: cs, b, h => by
    have h' : (c :: cs).length ≤ G.K := by simp at h ⊢; omega
    have ih := attr_treeWordCons G cs c h'
    have h3 : cs.length + 1 + 1 ≤ G.K := by simpa using h
    simp [treeWordCons, SpeechGrammar.attr, ih, wordCons, h, h3]

/-- The tree of a nonempty list of letters. -/
def treeWordOf (l : List B) (h : l ≠ []) : RuleTree U B .word :=
  match l, h with
  | [], h => absurd rfl h
  | b :: bs, _ => treeWordCons b bs

theorem yield_treeWordOf (l : List B) (h : l ≠ []) :
    (treeWordOf (U := U) l h).yield = canonWordList l := by
  cases l with
  | nil => exact absurd rfl h
  | cons b bs => exact yield_treeWordCons bs b

theorem attr_treeWordOf [DecidableEq U] [DecidableEq B] (G : SpeechGrammar U B) (l : List B)
    (h : l ≠ []) (hl : l.length ≤ G.K) :
    ∃ w : Word B G.K, w.val = l ∧ G.attr (treeWordOf (U := U) l h) = some w := by
  cases l with
  | nil => exact absurd rfl h
  | cons b bs => exact ⟨⟨b :: bs, by simp, hl⟩, rfl, attr_treeWordCons G bs b hl⟩

theorem longword_ne_nil {K : ℕ} (w : LongWord B K) : w.val ≠ [] := by
  intro h
  have := w.property.1
  rw [h] at this
  simp at this

/-- The tree of a relation. -/
def treeRel {K : ℕ} : RelExpr B K → RuleTree U B .rel
  | .base b => .relBase (.base b)
  | .unknown => .relUnknown .unknown
  | .composite w => .relPath (treeWordOf w.val (longword_ne_nil w))

theorem yield_treeRel {K : ℕ} (r : RelExpr B K) : (treeRel (U := U) r).yield = canonRel r := by
  cases r with
  | base b => simp [treeRel, RuleTree.yield, canonRel]
  | unknown => simp [treeRel, RuleTree.yield, canonRel]
  | composite w => simp [treeRel, RuleTree.yield, canonRel, yield_treeWordOf]

theorem attr_treeRel [DecidableEq U] [DecidableEq B] (G : SpeechGrammar U B) (r : RelExpr B G.K) :
    G.attr (treeRel (U := U) r) = some r := by
  cases r with
  | base b => simp [treeRel, SpeechGrammar.attr]
  | unknown => simp [treeRel, SpeechGrammar.attr]
  | composite w =>
    obtain ⟨w', hw', hat⟩ := attr_treeWordOf G w.val (longword_ne_nil w) w.property.2
    have h1 : G.attr (treeRel (U := U) (RelExpr.composite w)) =
        (G.attr (treeWordOf (U := U) w.val (longword_ne_nil w))).map relOfWord := by
      simp [treeRel, SpeechGrammar.attr]
    rw [h1, hat]
    show some (relOfWord w') = some (RelExpr.composite w)
    rw [relOfWord_composite w' w hw']

/-- The tree of a proposition. -/
def treeProp {J K : ℕ} (p : Atom U B J K) : RuleTree U B .prop :=
  .propLong false (treeNP p.src) (treeRel p.rel) (treeNP p.dst)

theorem yield_treeProp {J K : ℕ} (p : Atom U B J K) : (treeProp p).yield = canonProp p := by
  simp [treeProp, RuleTree.yield, canonProp, yield_treeNP, yield_treeRel]

theorem attr_treeProp [DecidableEq U] [DecidableEq B] (G : SpeechGrammar U B)
    (p : Atom U B G.J G.K) : G.attr (treeProp p) = some p := by
  simp [treeProp, SpeechGrammar.attr, attr_treeNP, attr_treeRel]

/-- The tree of a conjunction of a nonempty list of propositions. -/
def treeConjCons {J K : ℕ} (p : Atom U B J K) : List (Atom U B J K) → RuleTree U B .conj
  | [] => .conjOne (treeProp p)
  | q :: qs => .conjMore (.conjOne (treeProp p)) (treeConjCons q qs)

theorem yield_treeConjCons {J K : ℕ} : ∀ (qs : List (Atom U B J K)) (p : Atom U B J K),
    (treeConjCons p qs).yield = canonConjList (p :: qs)
  | [], p => by simp [treeConjCons, RuleTree.yield, canonConjList, yield_treeProp]
  | q :: qs, p => by
    rw [canonConjList, ← yield_treeConjCons qs q]
    simp [treeConjCons, RuleTree.yield, yield_treeProp]

theorem attr_treeConjCons [DecidableEq U] [DecidableEq B] (G : SpeechGrammar U B) :
    ∀ (qs : List (Atom U B G.J G.K)) (p : Atom U B G.J G.K),
      (p :: qs).toFinset.card ≤ G.D →
        ∃ z : G.C, G.attr (treeConjCons p qs) = some z ∧ z.val = (p :: qs).toFinset
  | [], p, h => ⟨singletonConj G.one_le_D p,
      by simp [treeConjCons, SpeechGrammar.attr, attr_treeProp], by simp [singletonConj]⟩
  | q :: qs, p, h => by
    have h' : (q :: qs).toFinset.card ≤ G.D := by
      refine le_trans (Finset.card_le_card ?_) h
      intro x hx
      simp only [List.toFinset_cons, Finset.mem_insert] at hx ⊢
      exact Or.inr hx
    obtain ⟨z2, hz2, ez2⟩ := attr_treeConjCons G qs q h'
    have hset : ({p} ∪ z2.val : Finset (Atom U B G.J G.K)) = (p :: q :: qs).toFinset := by
      rw [ez2, List.toFinset_cons (a := p), Finset.insert_eq]
    have hu : (({p} : Finset (Atom U B G.J G.K)) ∪ z2.val).card ≤ G.D := by
      rw [hset]
      exact h
    have hj : joinConj (singletonConj G.one_le_D p) z2 =
        some ⟨{p} ∪ z2.val, ⟨⟨p, by simp⟩, hu⟩⟩ := by
      simp [joinConj, singletonConj, hu]
    refine ⟨⟨{p} ∪ z2.val, ⟨⟨p, by simp⟩, hu⟩⟩, ?_, hset⟩
    simp [treeConjCons, SpeechGrammar.attr, attr_treeProp, hz2, hj]

/-- The tree of a conjunction of a nonempty list of propositions. -/
def treeConjOf {J K : ℕ} (ps : List (Atom U B J K)) (h : ps ≠ []) : RuleTree U B .conj :=
  match ps, h with
  | [], h => absurd rfl h
  | p :: qs, _ => treeConjCons p qs

theorem yield_treeConjOf {J K : ℕ} (ps : List (Atom U B J K)) (h : ps ≠ []) :
    (treeConjOf ps h).yield = canonConjList ps := by
  cases ps with
  | nil => exact absurd rfl h
  | cons p qs => exact yield_treeConjCons qs p

theorem attr_treeConjOf [DecidableEq U] [DecidableEq B] (G : SpeechGrammar U B)
    (ps : List (Atom U B G.J G.K)) (h : ps ≠ []) (hc : ps.toFinset.card ≤ G.D) :
    ∃ z : G.C, G.attr (treeConjOf ps h) = some z ∧ z.val = ps.toFinset := by
  cases ps with
  | nil => exact absurd rfl h
  | cons p qs => exact attr_treeConjCons G qs p hc

/-- The tree of a law description. -/
def treeLaw {K : ℕ} (l : Law B K) : RuleTree U B .law :=
  .law .unknown (treeWordOf l.val (longword_ne_nil l))

theorem yield_treeLaw {K : ℕ} (l : Law B K) : (treeLaw (U := U) l).yield = canonLaw l := by
  simp [treeLaw, RuleTree.yield, canonLaw, yield_treeWordOf]

theorem attr_treeLaw [DecidableEq U] [DecidableEq B] (G : SpeechGrammar U B) (l : Law B G.K) :
    G.attr (treeLaw (U := U) l) = some l := by
  obtain ⟨w', hw', hat⟩ := attr_treeWordOf G l.val (longword_ne_nil l) l.property.2
  have h2 : 2 ≤ w'.val.length := by
    rw [hw']
    exact l.property.1
  have hd : describeLaw w' = some l := by
    unfold describeLaw
    rw [dif_pos h2]
    congr 1
    exact Subtype.ext hw'
  have h1 : G.attr (treeLaw (U := U) l) =
      (G.attr (treeWordOf (U := U) l.val (longword_ne_nil l))).bind
        (fun w => (describeLaw w : Option (Law B G.K))) := by
    simp [treeLaw, SpeechGrammar.attr]
  rw [h1, hat, Option.some_bind, hd]

end Trees

/-! ### The meaning of a canonical string -/

section Meaning
variable {U B : Type} [DecidableEq U] [DecidableEq B] (G : SpeechGrammar U B)

/-- If a string `x` of the paper alphabet has an admissible parse with the content `s` and every
admissible parse of it has the content `s`, then `Sem_{q,k}(x) = {s}` as soon as the length of `x` is
at most `k`. -/
theorem sem_eq_singleton (q : Cat) (x : List (Tok U B)) (s : G.Carrier q) (t : RuleTree U B q)
    (ht : G.attr t = some s) (hy : t.yield.map Tok.word = x)
    (huniq : ∀ (t' : RuleTree U B q) (s' : G.Carrier q), t'.yield.map Tok.word = x →
      G.attr t' = some s' → s' = s)
    (k : ℕ∞) (hk : ((x.length : ℕ) : ℕ∞) ≤ k) : G.Sem k q x = {s} := by
  ext s'
  constructor
  · rintro ⟨c, hc, hyc, hdc⟩
    have hyc' : c.1.yield.map Tok.word = x := hyc
    have hdc' : G.rootAttr c.1 c.2 = s' := hdc
    exact huniq c.1 s' hyc' (by rw [← hdc']; exact attr_rootAttr G c.1 c.2)
  · intro hs
    have hs' : s' = s := hs
    subst hs'
    have hadm : G.Admissible t := ⟨s', (isParse_iff G t s').mpr ht⟩
    refine Exists.intro (⟨t, hadm⟩ : G.expressionSystem.X q) (And.intro ?_ (And.intro hy ?_))
    · show ((t.yield.length : ℕ) : ℕ∞) ≤ k
      have hl : t.yield.length = x.length := by
        rw [← hy, List.length_map]
      rw [hl]
      exact hk
    · show G.rootAttr t hadm = s'
      exact Option.some.inj ((attr_rootAttr G t hadm).symm.trans ht)

/-- The canonical string of a content `s` of a final type has exactly the meaning `s` in every
context of use that allows its length. -/
theorem sem_verb [LinearOrder G.P] (q : FinalType) (s : G.Carrier q.toCat) (k : ℕ∞)
    (hk : (((G.verb q s).length : ℕ) : ℕ∞) ≤ k) : G.Sem k q.toCat (G.verb q s) = {s} := by
  cases q with
  | np =>
    exact sem_eq_singleton G Cat.np ((canonNP s).map Tok.word) s (treeNP s) (attr_treeNP G s)
      (by rw [yield_treeNP s])
      (fun t' s' h ha => np_unique' G s t'
        (yield_eq_of_map_word t' (treeNP s) (yield_treeNP s) h) s' ha) k hk
  | rel =>
    exact sem_eq_singleton G Cat.rel ((canonRel s).map Tok.word) s (treeRel s) (attr_treeRel G s)
      (by rw [yield_treeRel s])
      (fun t' s' h ha => rel_unique G s t'
        (yield_eq_of_map_word t' (treeRel s) (yield_treeRel s) h) s' ha) k hk
  | prop =>
    exact sem_eq_singleton G Cat.prop ((canonProp s).map Tok.word) s (treeProp s)
      (attr_treeProp G s) (by rw [yield_treeProp s])
      (fun t' s' h ha => prop_unique G s t'
        (yield_eq_of_map_word t' (treeProp s) (yield_treeProp s) h) s' ha) k hk
  | law =>
    exact sem_eq_singleton G Cat.law ((canonLaw s).map Tok.word) s (treeLaw s) (attr_treeLaw G s)
      (by rw [yield_treeLaw s])
      (fun t' s' h ha => law_unique G s t'
        (yield_eq_of_map_word t' (treeLaw s) (yield_treeLaw s) h) s' ha) k hk
  | conj =>
    have hlen : (s.val.sort (· ≤ ·)).length = s.val.card := Finset.length_sort _
    have hne : s.val.sort (· ≤ ·) ≠ [] := by
      apply List.ne_nil_of_length_pos
      rw [hlen]
      exact Finset.card_pos.mpr s.property.1
    have hfin : (s.val.sort (· ≤ ·)).toFinset = s.val := Finset.sort_toFinset _ _
    obtain ⟨z, hz, ez⟩ := attr_treeConjOf G (s.val.sort (· ≤ ·)) hne
      (by rw [hfin]; exact s.property.2)
    have hzs : z = s := Subtype.ext (by rw [ez, hfin])
    subst hzs
    exact sem_eq_singleton G Cat.conj ((canonConj z).map Tok.word) z (treeConjOf _ hne) hz
      (congrArg (List.map Tok.word) (yield_treeConjOf _ hne))
      (fun t' s' h ha => Subtype.ext (by
        rw [conj_unique G _ hne t' (yield_eq_of_map_word t' (treeConjOf _ hne)
          (yield_treeConjOf _ hne) h) s' ha, hfin])) k hk

/-- The canonical string has at most `M_q` words. -/
theorem verb_length_le [LinearOrder G.P] (q : FinalType) (s : G.Carrier q.toCat) :
    (G.verb q s).length ≤ G.bound q := by
  cases q with
  | np =>
    show (List.map Tok.word (canonNP s)).length ≤ G.bound FinalType.np
    rw [List.length_map]
    exact canonNP_bound s
  | rel =>
    show (List.map Tok.word (canonRel s)).length ≤ G.bound FinalType.rel
    rw [List.length_map]
    exact canonRel_bound s
  | prop =>
    show (List.map Tok.word (canonProp s)).length ≤ G.bound FinalType.prop
    rw [List.length_map]
    exact canonProp_bound s
  | law =>
    show (List.map Tok.word (canonLaw s)).length ≤ G.bound FinalType.law
    rw [List.length_map]
    exact canonLaw_bound s
  | conj =>
    have hlen : (s.val.sort (· ≤ ·)).length = s.val.card := Finset.length_sort _
    have hne : s.val.sort (· ≤ ·) ≠ [] := by
      apply List.ne_nil_of_length_pos
      rw [hlen]
      exact Finset.card_pos.mpr s.property.1
    have h1 := canonConjList_bound (s.val.sort (· ≤ ·)) hne
    rw [hlen] at h1
    have h2 : s.val.card ≤ G.D := s.property.2
    show (List.map Tok.word (canonConjList (s.val.sort (· ≤ ·)))).length ≤
      G.D * (12 + 8 * G.J + 2 * G.K) - 1
    rw [List.length_map]
    exact le_trans h1 (Nat.sub_le_sub_right (Nat.mul_le_mul_right _ h2) 1)

end Meaning

end

end LTIntRelease.LTInt.Ch2
