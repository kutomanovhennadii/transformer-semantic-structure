/- Chapter 2, Section 2.16: lemmas for Theorem 221 (closure and correctness of the semantic
operations). -/
import LTIntRelease.Chapter02.Section16.Lemmas.Trees

namespace LTIntRelease.LTInt.Ch2
open P01
noncomputable section

section Operations
variable {U B : Type}

theorem denObj_nil {J : ℕ} (W : World U B) (t : ObjExpr U B J) (h : t.2.val.length = 0) :
    denObj W t = {t.1} := by
  have : t.2.val = [] := List.eq_nil_of_length_eq_zero h
  simp [denObj, this]

theorem eq_namedAtom {J K : ℕ} (p : Atom U B J K) (h1 : p.src.2.val.length = 0)
    (h2 : p.dst.2.val.length = 0) : p = namedAtom p.src.1 p.rel p.dst.1 := by
  obtain ⟨⟨a, ⟨wa, ha⟩⟩, r, ⟨b, ⟨wb, hb⟩⟩⟩ := p
  have e1 : wa = [] := List.eq_nil_of_length_eq_zero h1
  have e2 : wb = [] := List.eq_nil_of_length_eq_zero h2
  subst e1 e2
  rfl

theorem relOfWord_of_relWord {K : ℕ} (hK : 1 ≤ K) (r : RelExpr B K) (v : Word B K)
    (h : relWord hK r = some v) : relOfWord v = r := by
  cases r with
  | base b =>
    simp only [relWord, Option.some.injEq] at h
    subst h
    rfl
  | unknown => simp [relWord] at h
  | composite w =>
    simp only [relWord, Option.some.injEq] at h
    subst h
    exact relOfWord_composite _ w rfl

theorem wordCat_val {K : ℕ} {v w z : Word B K} (h : wordCat v w = some z) :
    z.val = v.val ++ w.val := by
  unfold wordCat at h
  split at h
  next => exact (congrArg Subtype.val (Option.some.inj h)).symm
  next => simp at h

theorem relWord_relOfWord {K : ℕ} (hK : 1 ≤ K) (v : Word B K) :
    relWord hK (relOfWord v) = some v := by
  obtain ⟨l, hl⟩ := v
  match l, hl with
  | [], hl => simp at hl
  | [b], hl => rfl
  | b :: c :: rest, hl => rfl

/-- The denotation of the result of `rel_comp` (item 2 of Theorem 221). -/
theorem relComp_contract {K : ℕ} (hK : 1 ≤ K) (W : World U B) (r s z : RelExpr B K)
    (h : relCompPartial hK r s = some z) :
    ∃ v w : Word B K, r = relOfWord v ∧ s = relOfWord w ∧
      denRel W z = relComp (wordDen W v.val) (wordDen W w.val) := by
  unfold relCompPartial at h
  cases hv : relWord hK r with
  | none => simp [hv] at h
  | some v =>
    cases hw : relWord hK s with
    | none => simp [hv, hw] at h
    | some w =>
      cases hz : wordCat v w with
      | none => simp [hv, hw, hz] at h
      | some zz =>
        simp [hv, hw, hz] at h
        subst h
        refine ⟨v, w, (relOfWord_of_relWord hK r v hv).symm,
          (relOfWord_of_relWord hK s w hw).symm, ?_⟩
        rw [denRel_relOfWord, wordCat_val hz, wordDen_append]

/-- The result of `Path` is true if both premises are true (item 4 of Theorem 221). -/
theorem path_true [DecidableEq U] {J K : ℕ} (hK : 1 ≤ K) (W : World U B) (p q r : Atom U B J K)
    (h : path hK p q = some r) (hp : TrueAtom W p) (hq : TrueAtom W q) : TrueAtom W r := by
  unfold path at h
  split at h
  next hc =>
    obtain ⟨h1, h2, h3, h4, h5⟩ := hc
    cases hrc : relCompPartial hK p.rel q.rel with
    | none => simp [hrc] at h
    | some r' =>
      simp only [hrc, Option.some.injEq] at h
      subst h
      obtain ⟨u, hu, v, hv, huv⟩ := hp
      obtain ⟨u', hu', v', hv', huv'⟩ := hq
      rw [denObj_nil W p.src h1] at hu
      rw [denObj_nil W p.dst h2] at hv
      rw [denObj_nil W q.src h3] at hu'
      rw [denObj_nil W q.dst h4] at hv'
      have eu : u = p.src.1 := hu
      have ev : v = p.dst.1 := hv
      have eu' : u' = q.src.1 := hu'
      have ev' : v' = q.dst.1 := hv'
      subst eu ev eu' ev'
      rw [← h5] at huv'
      obtain ⟨vv, ww, e1, e2, hz⟩ := relComp_contract hK W p.rel q.rel r' hrc
      have hd : denRel W r' = relComp (denRel W p.rel) (denRel W q.rel) := by
        rw [hz]
        rw [e1, e2, denRel_relOfWord, denRel_relOfWord]
      refine (trueNamed_iff W p.src.1 q.dst.1 r').mpr ?_
      rw [hd]
      exact relComp_intro huv huv'
  next => simp at h

/-- The result of `UseLaw` is true if the law and the proposition are true (item 5 of
Theorem 221). -/
theorem useLaw_true [DecidableEq B] {J K : ℕ} (W : World U B) (l : Law B K) (p r : Atom U B J K)
    (h : useLaw l p = some r) (hl : TrueLaw W l) (hp : TrueAtom W p) : TrueAtom W r := by
  unfold useLaw at h
  split at h
  next hc =>
    obtain ⟨h1, h2⟩ := hc
    have hp' : p = namedAtom p.src.1 p.rel p.dst.1 := eq_namedAtom p h1 h2
    split at h
    next hr =>
      have e := Option.some.inj h
      subst e
      rw [hp', hr] at hp
      exact (useLaw_sound W l p.src.1 p.dst.1 hl).mp hp
    next hr =>
      split at h
      next hr2 =>
        have e := Option.some.inj h
        subst e
        rw [hp', hr2] at hp
        exact (useLaw_sound W l p.src.1 p.dst.1 hl).mpr hp
      next => simp at h
  next => simp at h

theorem wordDen_full (W : World U B) (hW : ∀ b u v, W.base b u v) :
    ∀ (l : List B), l ≠ [] → ∀ u v : U, wordDen W l u v
  | [], h, _, _ => absurd rfl h
  | [b], _, u, v => ⟨v, hW b u v, rfl⟩
  | b :: c :: rest, _, u, v => ⟨u, hW b u u, wordDen_full W hW (c :: rest) (by simp) u v⟩

/-- A law description is true in some world and false in some other world, if there are objects. -/
theorem law_worlds [Nonempty U] {K : ℕ} (l : Law B K) :
    (∃ W : World U B, TrueLaw W l) ∧ (∃ W : World U B, ¬ TrueLaw W l) := by
  have hne : l.val ≠ [] := longword_ne_nil l
  constructor
  · refine ⟨⟨fun _ _ _ => True, fun _ _ => True⟩, ?_⟩
    funext u v
    apply propext
    exact ⟨fun _ => wordDen_full ⟨fun _ _ _ => True, fun _ _ => True⟩ (fun _ _ _ => trivial)
      l.val hne u v, fun _ => trivial⟩
  · refine ⟨⟨fun _ _ _ => True, fun _ _ => False⟩, ?_⟩
    intro h
    obtain ⟨u⟩ := (inferInstance : Nonempty U)
    have h1 : (fun _ _ => False : U → U → Prop) u u = wordDen
      (⟨fun _ _ _ => True, fun _ _ => False⟩ : World U B) l.val u u := congrFun (congrFun h u) u
    have h2 := wordDen_full (⟨fun _ _ _ => True, fun _ _ => False⟩ : World U B)
      (fun _ _ _ => trivial) l.val hne u u
    rw [← h1] at h2
    exact h2

end Operations

section Chain
variable {U B : Type} [DecidableEq U]

theorem pathChain_snoc (Cl : SpeechClass U B) (L : List Cl.P) (hL : L ≠ []) (e : Cl.P) :
    Cl.pathChain (L ++ [e]) = (Cl.pathChain L).bind (fun a => path Cl.one_le_K a e) := by
  cases L with
  | nil => exact absurd rfl hL
  | cons p ps => simp [SpeechClass.pathChain, List.foldl_append]

theorem path_named {J K : ℕ} (hK : 1 ≤ K) (a b c : U) (v w z : Word B K)
    (hz : wordCat v w = some z) :
    path hK (namedAtom (J := J) a (relOfWord v) b) (namedAtom b (relOfWord w) c) =
      some (namedAtom a (relOfWord z) c) := by
  have hr : relCompPartial hK (relOfWord v) (relOfWord w) = some (relOfWord z) := by
    simp [relCompPartial, relWord_relOfWord, hz]
  simp [path, namedAtom, namedObj, hr]

theorem length_flatten_range {K : ℕ} (w : ℕ → Word B K) : ∀ n : ℕ,
    (((List.range n).map fun i => (w i).val).flatten).length =
      ∑ i ∈ Finset.range n, (w i).val.length
  | 0 => by simp
  | n + 1 => by
    rw [List.range_succ, List.map_append, List.flatten_append, List.length_append,
      length_flatten_range w n, Finset.sum_range_succ]
    simp

/-- Repeated application of `Path` along true named edges (item 8 of Theorem 221). -/
theorem chain_true (G : SpeechGrammar U B) (W : World U B) (a : ℕ → U) (w : ℕ → Word B G.K) :
    ∀ (n : ℕ), ∑ i ∈ Finset.range (n + 1), (w i).val.length ≤ G.K →
      (∀ i < n + 1, TrueAtom W (namedAtom (J := G.J) (a i) (relOfWord (w i)) (a (i + 1)))) →
      ∃ v : Word B G.K, v.val = ((List.range (n + 1)).map fun i => (w i).val).flatten ∧
        G.pathChain ((List.range (n + 1)).map fun i =>
          (namedAtom (a i) (relOfWord (w i)) (a (i + 1)) : G.P)) =
          some (namedAtom (a 0) (relOfWord v) (a (n + 1))) ∧
        TrueAtom W (namedAtom (J := G.J) (a 0) (relOfWord v) (a (n + 1)))
  | 0, hlen, ht => ⟨w 0, by simp [List.range_succ], by simp [SpeechClass.pathChain, List.range_succ], ht 0 (by omega)⟩
  | n + 1, hlen, ht => by
    have hlen' : ∑ i ∈ Finset.range (n + 1), (w i).val.length ≤ G.K := by
      rw [Finset.sum_range_succ] at hlen
      omega
    obtain ⟨v, hv, hc, htrue⟩ := chain_true G W a w n hlen' (fun i hi => ht i (by omega))
    have hvl : v.val.length = ∑ i ∈ Finset.range (n + 1), (w i).val.length := by
      rw [hv, length_flatten_range]
    have hcat : (v.val ++ (w (n + 1)).val).length ≤ G.K := by
      rw [List.length_append, hvl]
      rw [Finset.sum_range_succ] at hlen
      exact hlen
    obtain ⟨z, hz⟩ : ∃ z, wordCat v (w (n + 1)) = some z := by
      unfold wordCat
      rw [dif_pos hcat]
      exact ⟨_, rfl⟩
    refine ⟨z, ?_, ?_, ?_⟩
    · rw [wordCat_val hz, hv, @List.range_succ (n + 1), List.map_append, List.flatten_append]
      simp
    · have hne : ((List.range (n + 1)).map fun i =>
          (namedAtom (a i) (relOfWord (w i)) (a (i + 1)) : G.P)) ≠ [] := by simp
      rw [@List.range_succ (n + 1), List.map_append, List.map_cons, List.map_nil,
        pathChain_snoc G.toSpeechClass _ hne, hc]
      exact path_named G.one_le_K (a 0) (a (n + 1)) (a (n + 1 + 1)) v (w (n + 1)) z hz
    · exact path_sound W (a 0) (a (n + 1)) (a (n + 1 + 1)) v (w (n + 1)) z (wordCat_val hz)
        htrue (ht (n + 1) (by omega))

end Chain

end

end LTIntRelease.LTInt.Ch2
