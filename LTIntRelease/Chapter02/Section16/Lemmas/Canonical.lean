/- Chapter 2, Section 2.16: lemmas for Theorem 219 (canonical expressibility). -/
import LTIntRelease.Chapter02.Section16.Lemmas.Correctness

namespace LTIntRelease.LTInt.Ch2
open P01
noncomputable section

/-! ### Splitting of strings -/

theorem split_first {α : Type} (a : α) : ∀ (x x' y y' : List α), a ∉ x → a ∉ x' →
    x ++ a :: y = x' ++ a :: y' → x = x' ∧ y = y'
  | [], [], y, y', _, _, h => by simpa using h
  | [], c :: cs, y, y', _, hx', h => by
    simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
    exact absurd (List.mem_cons.mpr (Or.inl h.1)) hx'
  | c :: cs, [], y, y', hx, _, h => by
    simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
    exact absurd (List.mem_cons.mpr (Or.inl h.1.symm)) hx
  | c :: cs, c' :: cs', y, y', hx, hx', h => by
    simp only [List.cons_append, List.cons.injEq] at h
    obtain ⟨rfl, h2⟩ := h
    have := split_first a cs cs' y y' (fun hm => hx (List.mem_cons_of_mem _ hm))
      (fun hm => hx' (List.mem_cons_of_mem _ hm)) h2
    exact ⟨by rw [this.1], this.2⟩

section Strings
variable {U B : Type}

/-- Strings joined by the word "and". -/
def joinAnd : List (List (Tok U B)) → List (Tok U B)
  | [] => []
  | [x] => x
  | x :: y :: l => x ++ Tok.andWord :: joinAnd (y :: l)

theorem joinAnd_append : ∀ (L1 L2 : List (List (Tok U B))), L1 ≠ [] → L2 ≠ [] →
    joinAnd (L1 ++ L2) = joinAnd L1 ++ Tok.andWord :: joinAnd L2
  | [], _, h, _ => absurd rfl h
  | [x], [], _, h2 => absurd rfl h2
  | [x], y :: ys, _, _ => by simp [joinAnd]
  | x :: y :: l, L2, _, h2 => by
    have ih := joinAnd_append (y :: l) L2 (by simp) h2
    simp only [List.cons_append] at ih
    simp [joinAnd, ih]

theorem joinAnd_inj : ∀ (L L' : List (List (Tok U B))), (∀ x ∈ L, Tok.andWord ∉ x) →
    (∀ x ∈ L', Tok.andWord ∉ x) → L ≠ [] → L' ≠ [] → joinAnd L = joinAnd L' → L = L'
  | [], _, _, _, h, _, _ => absurd rfl h
  | _, [], _, _, _, h, _ => absurd rfl h
  | [x], [x'], _, _, _, _, h => by simpa [joinAnd] using h
  | [x], x' :: y' :: l', hL, hL', _, _, h => by
    exfalso
    simp only [joinAnd] at h
    apply hL x (by simp)
    rw [h]
    simp
  | x :: y :: l, [x'], hL, hL', _, _, h => by
    exfalso
    simp only [joinAnd] at h
    apply hL' x' (by simp)
    rw [← h]
    simp
  | x :: y :: l, x' :: y' :: l', hL, hL', _, _, h => by
    simp only [joinAnd] at h
    obtain ⟨e1, e2⟩ := split_first Tok.andWord x x' _ _ (hL x (by simp)) (hL' x' (by simp)) h
    have := joinAnd_inj (y :: l) (y' :: l')
      (fun z hz => hL z (List.mem_cons_of_mem _ hz))
      (fun z hz => hL' z (List.mem_cons_of_mem _ hz)) (by simp) (by simp) e2
    rw [e1, this]

theorem map_eq_forall₂ {α β γ : Type} (f : α → γ) (g : β → γ) :
    ∀ (l : List α) (l' : List β), l.map f = l'.map g → List.Forall₂ (fun a b => f a = g b) l l'
  | [], [], _ => List.Forall₂.nil
  | a :: l, b :: l', h => by
    simp only [List.map_cons, List.cons.injEq] at h
    exact List.Forall₂.cons h.1 (map_eq_forall₂ f g l l' h.2)
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

/-! ### Words that do not occur in the strings of a type -/

theorem no_linked : ∀ {q : Cat} (t : RuleTree U B q), q ≠ Cat.prop → q ≠ Cat.conj →
    Tok.linked ∉ t.yield := by
  intro q t
  induction t with
  | npNext p b t ihb iht => cases p <;> simp_all [RuleTree.yield]
  | propLong r t r' t' iht ihr iht' => cases r <;> simp_all [RuleTree.yield]
  | propShort r a b iha ihb => cases r <;> simp_all [RuleTree.yield]
  | _ => simp_all [RuleTree.yield]

theorem no_sWord : ∀ {q : Cat} (t : RuleTree U B q), q ≠ Cat.prop → q ≠ Cat.conj →
    Tok.sWord ∉ t.yield := by
  intro q t
  induction t with
  | npNext p b t ihb iht => cases p <;> simp_all [RuleTree.yield]
  | propLong r t r' t' iht ihr iht' => cases r <;> simp_all [RuleTree.yield]
  | propShort r a b iha ihb => cases r <;> simp_all [RuleTree.yield]
  | _ => simp_all [RuleTree.yield]

theorem no_andWord : ∀ {q : Cat} (t : RuleTree U B q), q ≠ Cat.conj →
    Tok.andWord ∉ t.yield := by
  intro q t
  induction t with
  | npNext p b t ihb iht => cases p <;> simp_all [RuleTree.yield]
  | propLong r t r' t' iht ihr iht' => cases r <;> simp_all [RuleTree.yield]
  | propShort r a b iha ihb => cases r <;> simp_all [RuleTree.yield]
  | _ => simp_all [RuleTree.yield]

/-! ### Canonical strings -/

/-- The canonical string of an object description, with the object and the list of operators. -/
def canonOps (a : U) (w : List (B × Bool)) : List (Tok U B) :=
  w.foldl (fun xs st => [if st.2 then .successors else .predecessors, .po, .base st.1, .ot] ++ xs)
    [.name a]

theorem canonOps_append (a : U) (w : List (B × Bool)) (st : B × Bool) :
    canonOps a (w ++ [st]) =
      [if st.2 then Tok.successors else Tok.predecessors, Tok.po, Tok.base st.1, Tok.ot] ++
        canonOps (B := B) a w := by
  simp [canonOps, List.foldl_append]

theorem canonNP_eq {J : ℕ} (t : ObjExpr U B J) : canonNP t = canonOps t.1 t.2.val := rfl

theorem canonOps_no (x : Tok U B) (h1 : x ≠ Tok.successors) (h2 : x ≠ Tok.predecessors)
    (h3 : x ≠ Tok.po) (h4 : x ≠ Tok.ot) (h5 : ∀ b, x ≠ Tok.base b) (h6 : ∀ a, x ≠ Tok.name a)
    (a : U) (w : List (B × Bool)) : x ∉ canonOps a w := by
  have aux : ∀ (w : List (B × Bool)) (init : List (Tok U B)), x ∉ init → x ∉
      w.foldl (fun xs st => [if st.2 then Tok.successors else Tok.predecessors, Tok.po,
        Tok.base st.1, Tok.ot] ++ xs) init := by
    intro w
    induction w with
    | nil => intro init hi; simpa using hi
    | cons st w ih =>
      intro init hi
      apply ih
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, not_or]
      refine ⟨⟨?_, h3, h5 _, h4⟩, hi⟩
      split <;> assumption
  exact aux w [Tok.name a] (by simpa using h6 a)

theorem canonWordList_no (x : Tok U B) (h1 : ∀ b, x ≠ Tok.base b) (h2 : x ≠ Tok.thenWord) :
    ∀ l : List B, x ∉ canonWordList (U := U) l
  | [] => by simp [canonWordList]
  | b :: bs => by
    have ih := canonWordList_no x h1 h2 bs
    simp only [canonWordList]
    split_ifs
    · simpa using h1 b
    · simp only [List.mem_append, List.mem_cons, not_or]
      exact ⟨by simpa using h1 b, h2, ih⟩

theorem canonRel_no (x : Tok U B) (h1 : ∀ b, x ≠ Tok.base b) (h2 : x ≠ Tok.thenWord)
    (h3 : x ≠ Tok.unknown) (h4 : x ≠ Tok.pathWord) (h5 : x ≠ Tok.po) (h6 : x ≠ Tok.kWord)
    {K : ℕ} (r : RelExpr B K) : x ∉ canonRel (U := U) r := by
  cases r with
  | base b => simpa [canonRel] using h1 b
  | unknown => simpa [canonRel] using h3
  | composite w =>
    simp only [canonRel, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, not_or]
    exact ⟨⟨⟨h4, h5⟩, canonWordList_no x h1 h2 _⟩, h6⟩

theorem canonConjList_eq {J K : ℕ} : ∀ ps : List (Atom U B J K),
    canonConjList ps = joinAnd (ps.map canonProp)
  | [] => rfl
  | [p] => by simp [canonConjList, joinAnd]
  | p :: q :: qs => by
    have ih := canonConjList_eq (q :: qs)
    rw [canonConjList, ih]
    simp [joinAnd]

theorem canonProp_no_andWord {J K : ℕ} (p : Atom U B J K) : Tok.andWord ∉ canonProp p := by
  have h1 := canonOps_no (U := U) (B := B) Tok.andWord (by simp) (by simp) (by simp) (by simp)
    (by simp) (by simp)
  have h2 := canonRel_no (U := U) Tok.andWord (by simp) (by simp) (by simp) (by simp) (by simp)
    (by simp) p.rel
  have h3 := h1 p.src.1 p.src.2.val
  have h4 := h1 p.dst.1 p.dst.2.val
  simp [canonProp, canonNP_eq, h2, h3, h4]

theorem canonWordList_single (b : B) : canonWordList (U := U) [b] = [Tok.base b] := by
  simp [canonWordList]

theorem canonWordList_cons_cons (b c : B) (cs : List B) :
    canonWordList (U := U) (b :: c :: cs) =
      Tok.base b :: Tok.thenWord :: canonWordList (c :: cs) := by
  simp [canonWordList]

/-! ### Uniqueness of the content of a canonical string -/

variable [DecidableEq U] [DecidableEq B] (G : SpeechGrammar U B)

theorem name_unique (a : U) (n : RuleTree U B .name) (h : n.yield = [Tok.name a]) {a' : U}
    (ha : G.attr n = some a') : a' = a := by
  cases n <;> simp_all [RuleTree.yield, SpeechGrammar.attr]

theorem np_unique (a : U) : ∀ (w : List (B × Bool)) (hw : w.length ≤ G.J)
    (t : RuleTree U B .np) (s' : ObjExpr U B G.J), t.yield = canonOps a w → G.attr t = some s' →
      s' = ⟨a, ⟨w, hw⟩⟩ := by
  intro w
  induction w using List.reverseRecOn with
  | nil =>
    intro hw t s' h ha
    cases t with
    | npName n =>
      have h' : n.yield = [Tok.name a] := by simpa [RuleTree.yield, canonOps] using h
      cases hn : G.attr n with
      | none => simp [SpeechGrammar.attr, hn] at ha
      | some a' =>
        have e := name_unique G a n h' hn
        simp [SpeechGrammar.attr, hn] at ha
        subst ha
        subst e
        rfl
    | npNext p b t' =>
      cases b with
      | base c =>
        simp [RuleTree.yield, canonOps] at h
  | append_singleton w st ih =>
    intro hw t s' h ha
    have hw' : w.length ≤ G.J := by simp at hw; omega
    rw [canonOps_append] at h
    obtain ⟨b0, s0⟩ := st
    cases t with
    | npName n =>
      cases n <;> simp [RuleTree.yield] at h
    | npNext p b t' =>
      cases b with
      | base c =>
        cases hn : G.attr t' with
        | none => simp [SpeechGrammar.attr, hn] at ha
        | some t'' =>
          have hw2 : (w ++ [(b0, s0)]).length ≤ G.J := hw
          cases p <;> cases s0 <;> simp [RuleTree.yield] at h <;>
          (obtain ⟨rfl, h2⟩ := h
           have e := ih hw' t' t'' h2 hn
           subst e
           simp [SpeechGrammar.attr, hn, appendObj, hw2] at ha
           first | exact ha.symm | (obtain ⟨_, ha⟩ := ha; subst ha; rfl))

theorem np_unique' (s : ObjExpr U B G.J) (t : RuleTree U B .np) (h : t.yield = canonNP s)
    (s' : ObjExpr U B G.J) (ha : G.attr t = some s') : s' = s :=
  np_unique G s.1 s.2.val s.2.property t s' h ha

theorem word_unique : ∀ (l : List B) (t : RuleTree U B .word) (w' : Word B G.K),
    t.yield = canonWordList l → G.attr t = some w' → w'.val = l := by
  intro l
  induction l with
  | nil =>
    intro t w' h ha
    cases t with
    | wordOne b => cases b; simp [RuleTree.yield, canonWordList] at h
    | wordMore b w => cases b; simp [RuleTree.yield, canonWordList] at h
  | cons b bs ih =>
    intro t w' h ha
    cases bs with
    | nil =>
      rw [canonWordList_single] at h
      cases t with
      | wordOne b' =>
        cases b' with
        | base x =>
          simp [RuleTree.yield] at h
          subst h
          simp [SpeechGrammar.attr] at ha
          subst ha
          rfl
      | wordMore b' w =>
        cases b' with
        | base x => simp [RuleTree.yield] at h
    | cons c cs =>
      rw [canonWordList_cons_cons] at h
      cases t with
      | wordOne b' =>
        cases b' with
        | base x => simp [RuleTree.yield] at h
      | wordMore b' w =>
        cases b' with
        | base x =>
          simp [RuleTree.yield] at h
          obtain ⟨rfl, h2⟩ := h
          cases hn : G.attr w with
          | none => simp [SpeechGrammar.attr, hn] at ha
          | some w'' =>
            have e := ih w w'' h2 hn
            simp [SpeechGrammar.attr, hn] at ha
            have := wordCons_val G ha
            rw [this, e]

omit [DecidableEq B] in
theorem relOfWord_composite {K : ℕ} (w' : Word B K) (w : LongWord B K) (h : w'.val = w.val) :
    relOfWord w' = RelExpr.composite w := by
  obtain ⟨l, hl⟩ := w'
  obtain ⟨m, hm⟩ := w
  simp only at h
  subst h
  match l, hl, hm with
  | [], hl, _ => simp at hl
  | [b], _, hm => simp at hm
  | b :: c :: rest, _, _ => rfl

theorem rel_unique (r : RelExpr B G.K) (t : RuleTree U B .rel) (h : t.yield = canonRel r)
    (r' : RelExpr B G.K) (ha : G.attr t = some r') : r' = r := by
  cases r with
  | base b =>
    cases t with
    | relBase b' =>
      cases b' with
      | base c =>
        simp [RuleTree.yield, canonRel] at h
        subst h
        simp [SpeechGrammar.attr] at ha
        exact ha.symm
    | relUnknown u => cases u; simp [RuleTree.yield, canonRel] at h
    | relPath w => simp [RuleTree.yield, canonRel] at h
  | unknown =>
    cases t with
    | relBase b' => cases b'; simp [RuleTree.yield, canonRel] at h
    | relUnknown u =>
      cases u
      simp [SpeechGrammar.attr] at ha
      exact ha.symm
    | relPath w => simp [RuleTree.yield, canonRel] at h
  | composite w =>
    cases t with
    | relBase b' => cases b'; simp [RuleTree.yield, canonRel] at h
    | relUnknown u => cases u; simp [RuleTree.yield, canonRel] at h
    | relPath w' =>
      simp [RuleTree.yield, canonRel] at h
      cases hn : G.attr w' with
      | none => simp [SpeechGrammar.attr, hn] at ha
      | some w'' =>
        have e := word_unique G w.val w' w'' h hn
        simp [SpeechGrammar.attr, hn] at ha
        rw [← ha]
        exact relOfWord_composite w'' w e

theorem prop_unique (p : Atom U B G.J G.K) (t : RuleTree U B .prop) (h : t.yield = canonProp p)
    (p' : Atom U B G.J G.K) (ha : G.attr t = some p') : p' = p := by
  cases t with
  | propShort rev a b =>
    cases rev <;> cases a <;> simp [RuleTree.yield, canonProp] at h
  | propLong rev t1 r t2 =>
    have hnl1 : Tok.linked ∉ t1.yield := no_linked t1 (by decide) (by decide)
    have hnl2 : Tok.linked ∉ canonNP p.src := by
      rw [canonNP_eq]
      exact canonOps_no _ (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) _ _
    have hns1 : Tok.sWord ∉ r.yield := no_sWord r (by decide) (by decide)
    have hns2 : Tok.sWord ∉ canonRel (U := U) p.rel :=
      canonRel_no _ (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) _
    cases rev with
    | false =>
      simp only [RuleTree.yield, canonProp, List.append_assoc, List.cons_append,
        List.nil_append, List.cons.injEq, eq_self_iff_true, true_and] at h
      obtain ⟨e1, e2⟩ := split_first Tok.linked _ _ _ _ hnl1 hnl2 h
      have e2' := (List.cons.inj e2).2
      obtain ⟨e3, e4⟩ := split_first Tok.sWord _ _ _ _ hns1 hns2 e2'
      have e5 : t2.yield = canonNP p.dst := (List.cons.inj (List.cons.inj e4).2).2
      cases h1 : G.attr t1 with
      | none => simp [SpeechGrammar.attr, h1] at ha
      | some x =>
        cases h2 : G.attr r with
        | none => simp [SpeechGrammar.attr, h1, h2] at ha
        | some ρ =>
          cases h3 : G.attr t2 with
          | none => simp [SpeechGrammar.attr, h1, h2, h3] at ha
          | some y =>
            simp [SpeechGrammar.attr, h1, h2, h3] at ha
            have hx := np_unique' G p.src t1 e1 x h1
            have hρ := rel_unique G p.rel r e3 ρ h2
            have hy := np_unique' G p.dst t2 e5 y h3
            subst ha hx hρ hy
            rfl
    | true =>
      simp only [RuleTree.yield, canonProp, List.append_assoc, List.cons_append,
        List.nil_append, List.cons.injEq, eq_self_iff_true, true_and] at h
      obtain ⟨e1, e2⟩ := split_first Tok.linked _ _ _ _ hnl1 hnl2 h
      exact absurd (List.cons.inj e2).1 (by simp)

theorem law_unique (l : Law B G.K) (t : RuleTree U B .law) (h : t.yield = canonLaw l)
    (l' : Law B G.K) (ha : G.attr t = some l') : l' = l := by
  cases t with
  | law u w =>
    cases u
    simp [RuleTree.yield, canonLaw] at h
    cases hn : G.attr w with
    | none => simp [SpeechGrammar.attr, hn] at ha
    | some w' =>
      have e := word_unique G l.val w w' h hn
      simp [SpeechGrammar.attr, hn] at ha
      exact Subtype.ext ((describeLaw_typed w' l' ha).trans e)

/-- The leaves of a conjunction tree: the propositions that it joins. -/
def leaves : RuleTree U B .conj → List (RuleTree U B .prop)
  | .conjOne p => [p]
  | .conjMore c c' => leaves c ++ leaves c'

omit [DecidableEq U] [DecidableEq B] in
theorem leaves_ne_nil : ∀ c : RuleTree U B .conj, leaves c ≠ []
  | .conjOne p => by simp [leaves]
  | .conjMore c c' => by simp [leaves, leaves_ne_nil c]

omit [DecidableEq U] [DecidableEq B] in
theorem yield_leaves : ∀ c : RuleTree U B .conj,
    c.yield = joinAnd ((leaves c).map RuleTree.yield)
  | .conjOne p => by simp [RuleTree.yield, leaves, joinAnd]
  | .conjMore c c' => by
    have h := joinAnd_append ((leaves c).map RuleTree.yield) ((leaves c').map RuleTree.yield)
      (by simpa using leaves_ne_nil c) (by simpa using leaves_ne_nil c')
    simp only [RuleTree.yield, leaves, List.map_append, h]
    rw [← yield_leaves c, ← yield_leaves c']
    simp

theorem leaves_attr : ∀ (c : RuleTree U B .conj) (z : G.C), G.attr c = some z →
    ∃ qs : List (Atom U B G.J G.K),
      List.Forall₂ (fun t q => G.attr t = some q) (leaves c) qs ∧ z.val = qs.toFinset
  | .conjOne p, z, h => by
    cases hp : G.attr p with
    | none => simp [SpeechGrammar.attr, hp] at h
    | some q =>
      simp [SpeechGrammar.attr, hp] at h
      refine ⟨[q], ?_, ?_⟩
      · simp [leaves, hp]
      · rw [← h]
        simp [singletonConj]
  | .conjMore c c', z, h => by
    cases h1 : G.attr c with
    | none => simp [SpeechGrammar.attr, h1] at h
    | some z1 =>
      cases h2 : G.attr c' with
      | none => simp [SpeechGrammar.attr, h1, h2] at h
      | some z2 =>
        simp [SpeechGrammar.attr, h1, h2] at h
        obtain ⟨qs1, F1, e1⟩ := leaves_attr c z1 h1
        obtain ⟨qs2, F2, e2⟩ := leaves_attr c' z2 h2
        refine ⟨qs1 ++ qs2, ?_, ?_⟩
        · simpa [leaves] using List.rel_append F1 F2
        · rw [List.toFinset_append, ← e1, ← e2]
          exact joinConj_val G h

omit [DecidableEq U] [DecidableEq B] in
theorem forall₂_eq {J K : ℕ} (ts : List (RuleTree U B .prop))
    (R : RuleTree U B .prop → Atom U B J K → Prop) (R' : RuleTree U B .prop → Atom U B J K → Prop)
    (hR : ∀ t p q, R t p → R' t q → q = p) :
    ∀ (ps qs : List (Atom U B J K)), List.Forall₂ R ts ps → List.Forall₂ R' ts qs → qs = ps := by
  intro ps qs h1 h2
  induction h1 generalizing qs with
  | nil => cases h2; rfl
  | cons hab hl ih =>
    cases h2 with
    | cons hq hl2 => rw [hR _ _ _ hab hq, ih _ hl2]

theorem conj_unique (ps : List (Atom U B G.J G.K)) (hps : ps ≠ []) (c : RuleTree U B .conj)
    (h : c.yield = canonConjList ps) (z : G.C) (hz : G.attr c = some z) :
    z.val = ps.toFinset := by
  rw [canonConjList_eq, yield_leaves c] at h
  have hinj := joinAnd_inj _ _
    (by
      intro x hx
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hx
      exact no_andWord t (by decide))
    (by
      intro x hx
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
      exact canonProp_no_andWord p)
    (by simpa using leaves_ne_nil c) (by simpa using hps) h
  have F := map_eq_forall₂ _ _ _ _ hinj
  obtain ⟨qs, F2, e⟩ := leaves_attr G c z hz
  have := forall₂_eq (leaves c) (fun t p => t.yield = canonProp p)
    (fun t q => G.attr t = some q) (fun t p q hp hq => prop_unique G p t hp q hq) ps qs F F2
  rw [e, this]

end Strings

end

end LTIntRelease.LTInt.Ch2
