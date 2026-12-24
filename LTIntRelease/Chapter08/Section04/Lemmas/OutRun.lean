/- Chapter 8, Section 8.4 of the paper: "A Single Learnable Witness". The output layer of the exact
program on a text: the conditional law depends only on the prefix and on the value of the term. -/
import LTIntRelease.Chapter08.Section04.Lemmas.TextValues

namespace LTIntRelease.LTInt.Ch8
open Finset P01 P01R LTIntRelease.LTabs.A11 WitnessProfile
noncomputable section
set_option linter.unusedSectionVars false

/-- Two lists that split at their first element outside a class are equal in the parts. -/
theorem ex_split_unique {α : Type} {P : α → Prop} {A A' r r' : List α} {x x' : α}
    (hA : ∀ a ∈ A, P a) (hA' : ∀ a ∈ A', P a) (hx : ¬ P x) (hx' : ¬ P x')
    (h : A ++ x :: r = A' ++ x' :: r') : A = A' ∧ x = x' ∧ r = r' := by
  induction A generalizing A' with
  | nil =>
    cases A' with
    | nil =>
      simp at h
      exact ⟨rfl, h.1, h.2⟩
    | cons a A' =>
      simp at h
      exact absurd (h.1 ▸ hA' a (by simp)) hx
  | cons a A ih =>
    cases A' with
    | nil =>
      simp at h
      exact absurd (h.1 ▸ hA a (by simp)) hx'
    | cons a' A' =>
      simp at h
      obtain ⟨rfl, h2⟩ := h
      obtain ⟨e1, e2, e3⟩ := ih (fun b hb => hA b (by simp [hb])) (fun b hb => hA' b (by simp [hb]))
        h2
      exact ⟨by rw [e1], e2, e3⟩

section OutRun
variable {Q : Type} {C : Q → Type} {S : P01.Signature.{0, 0, 0} Q C}
  [Fintype Q] [DecidableEq Q] [∀ q, Fintype (C q)] [∀ q, DecidableEq (C q)]
  [∀ q, Fintype (S.Op q)] [∀ q, DecidableEq (S.Op q)]
variable (K : MassCatalog S) (M : ℕ) (lam : ℝ) (G : Background S) (B : ℝ)
variable (h : OperationTable S) (D : ℕ → Option (TypedValue C)) (ω : WitnessText S M)

theorem ws_split : ∃ rest : List (LSym S), witnessString ω =
    ω.1.1.2.map Sum.inl ++ quesL S ω.1.1.1 ω.2.1 :: rest := ⟨_, rfl⟩

/-- A prefix that contains the question determines the term and the question. -/
theorem ques_prefix (ω' : WitnessText S M) {i : ℕ} (hi : i = ω.1.1.2.length + 1)
    (hpre : (witnessString ω).take i = (witnessString ω').take i) :
    ω.1.1 = ω'.1.1 ∧ (⟨ω.1.1.1, ω.2.1⟩ : TypedValue C) = ⟨ω'.1.1.1, ω'.2.1⟩ := by
  obtain ⟨r, hr⟩ := ws_split M ω
  obtain ⟨r', hr'⟩ := ws_split M ω'
  have h1 : (witnessString ω).take i = ω.1.1.2.map Sum.inl ++ [quesL S ω.1.1.1 ω.2.1] := by
    rw [hr, hi, List.take_append_eq_append_take, List.take_of_length_le (by simp)]
    simp
  have h2 : ω.1.1.2.map Sum.inl ++ [quesL S ω.1.1.1 ω.2.1] <+: witnessString ω' := by
    rw [← h1, hpre]
    exact List.take_prefix _ _
  obtain ⟨u, hu⟩ := h2
  rw [hr'] at hu
  simp only [List.append_assoc, List.singleton_append] at hu
  obtain ⟨e1, e2, -⟩ := ex_split_unique (P := fun a : LSym S => ∃ x, a = Sum.inl x)
    (fun a ha => by
      obtain ⟨x, _, rfl⟩ := List.mem_map.mp ha
      exact ⟨x, rfl⟩)
    (fun a ha => by
      obtain ⟨x, _, rfl⟩ := List.mem_map.mp ha
      exact ⟨x, rfl⟩)
    (by rintro ⟨x, hx⟩; exact Sum.inr_ne_inl hx) (by rintro ⟨x, hx⟩; exact Sum.inr_ne_inl hx) hu
  have ht : ω.1.1.2 = ω'.1.1.2 := (List.map_injective_iff.mpr Sum.inl_injective) e1
  have hq : (⟨ω.1.1.1, ω.2.1⟩ : TypedValue C) = ⟨ω'.1.1.1, ω'.2.1⟩ :=
    Sum.inl.inj (Sum.inr.inj e2)
  exact ⟨Prod.ext (congrArg Sigma.fst hq) ht, hq⟩

theorem conditionalLaw_irrel (ω : WitnessText S M) {i : ℕ} (hne : i ≠ ω.1.1.2.length + 1)
    (c c' : TypedValue C) (y : LSym S) :
    conditionalLaw lam G ω c i y = conditionalLaw lam G ω c' i y := by
  unfold conditionalLaw
  rw [if_neg hne, if_neg hne]

/-- The conditional law is a function of the prefix and of the value. -/
theorem cl_prefix (ω ω' : WitnessText S M) {i : ℕ} (c : TypedValue C) (y : LSym S)
    (hpre : (witnessString ω).take i = (witnessString ω').take i) :
    conditionalLaw lam G ω c i y = conditionalLaw lam G ω' c i y := by
  by_cases hA : i = ω.1.1.2.length + 1
  · obtain ⟨h1, h2⟩ := ques_prefix M ω ω' hA hpre
    have ht : ω.1.1.2 = ω'.1.1.2 := congrArg Prod.snd h1
    have hA' : i = ω'.1.1.2.length + 1 := by rw [← ht]; exact hA
    unfold conditionalLaw
    rw [if_pos hA, if_pos hA', h2, h1]
  · have hA' : i ≠ ω'.1.1.2.length + 1 := by
      intro hh
      obtain ⟨h1, _⟩ := ques_prefix M ω' ω hh hpre.symm
      apply hA
      rw [hh, ← congrArg Prod.snd h1]
    unfold conditionalLaw
    rw [if_neg hA, if_neg hA', hpre]

theorem condPre_eq (ω : WitnessText S M) {p : ℕ} (hp : p < (witnessString ω).length)
    (c : TypedValue C) (y : LSym S) :
    condPre M lam G ((witnessString ω).take p) c y = conditionalLaw lam G ω c p y := by
  have hl : ((witnessString ω).take p).length = p := by
    rw [List.length_take]; exact min_eq_left hp.le
  have hex : ∃ ω' : WitnessText S M, ((witnessString ω).take p).length < (witnessString ω').length ∧
      (witnessString ω).take p = (witnessString ω').take ((witnessString ω).take p).length := by
    refine ⟨ω, by rw [hl]; exact hp, ?_⟩
    rw [hl]
  unfold condPre
  rw [dif_pos hex]
  have hspec := hex.choose_spec
  generalize hex.choose = ω' at hspec ⊢
  obtain ⟨h1, h2⟩ := hspec
  rw [hl] at h2
  have e := cl_prefix M lam G ω' ω c y (i := ((witnessString ω).take p).length)
    (by rw [hl]; exact h2.symm)
  rw [e, hl]

theorem toL_take {p : ℕ} : toL K ((toks K M ω).take p) = (witnessString ω).take p := by
  simp [toL, toks, ← List.map_take, List.filterMap_map, Function.comp_def, List.filterMap_some]

theorem outC_eq {p : ℕ} (hp : p ≤ (witnessString ω).length) (g : ExAsg K M) :
    outC K M ((toks K M ω).take p) g =
      if h : 0 < min p ω.1.1.2.length ∧ min p ω.1.1.2.length - 1 < M then
        g ⟨min p ω.1.1.2.length - 1, h.2⟩ else none := by
  simp only [outC, termLen_take K M ω hp]

/-- The output value at a position of a text. -/
theorem outVal_real {p : ℕ} (hp : p < (witnessString ω).length) (g : ExAsg K M)
    (hg : g = fun k : Fin M => if (k : ℕ) < M ∧ (k : ℕ) + 1 ≤ p then aval M h D ω k else none)
    {c : TypedValue C} (hc : (textValues h D ω).getLast? = some c) (y : LSym S) :
    outVal K M lam G B ((toks K M ω).take p) g y =
      truncLog B (conditionalLaw lam G ω c p y) := by
  subst hg
  have hlen : (textValues h D ω).length = ω.1.1.2.length :=
    historyValues_length h D ω.1.1.2 le_rfl
  rw [List.getLast?_eq_getElem?, hlen] at hc
  have hpos : 1 ≤ ω.1.1.2.length := by
    by_contra hcon
    rw [List.getElem?_eq_none (by omega)] at hc
    exact absurd hc (by simp)
  have htM : ω.1.1.2.length ≤ M := ((mem_termFin S).mp ω.1.2).2
  by_cases hm : 0 < p
  · have hmin : min p ω.1.1.2.length - 1 < ω.1.1.2.length := by omega
    obtain ⟨c'', hc''⟩ : ∃ c'', (textValues h D ω)[min p ω.1.1.2.length - 1]? = some c'' :=
      ⟨_, List.getElem?_eq_getElem (by omega)⟩
    have hoc : outC K M ((toks K M ω).take p) (fun k : Fin M =>
        if (k : ℕ) < M ∧ (k : ℕ) + 1 ≤ p then aval M h D ω k else none) = some c'' := by
      rw [outC_eq K M ω hp.le, dif_pos ⟨by omega, by omega⟩]
      dsimp only
      rw [if_pos ⟨by omega, by omega⟩]
      unfold aval
      rw [if_pos hmin]
      exact hc''
    simp only [outVal, hoc]
    rw [toL_take, condPre_eq M lam G ω hp]
    have hcc : conditionalLaw lam G ω c'' p y = conditionalLaw lam G ω c p y := by
      by_cases hpe : p = ω.1.1.2.length + 1
      · have e : min p ω.1.1.2.length - 1 = ω.1.1.2.length - 1 := by omega
        rw [e] at hc''
        have : c'' = c := Option.some.inj (hc''.symm.trans hc)
        rw [this]
      · exact conditionalLaw_irrel M lam G ω hpe c'' c y
    rw [hcc]
  · have hp0 : p = 0 := by omega
    subst hp0
    have hoc : outC K M ((toks K M ω).take 0) (fun k : Fin M =>
        if (k : ℕ) < M ∧ (k : ℕ) + 1 ≤ 0 then aval M h D ω k else none) = none := by
      rw [outC_eq K M ω hp.le, dif_neg (by simp)]
    have hne : Nonempty (TypedValue C) := ⟨c⟩
    simp only [outVal, hoc]
    rw [dif_pos hne, toL_take, condPre_eq M lam G ω hp]
    rw [conditionalLaw_irrel M lam G ω (by omega) hne.some c y]

/-- The output of the program on a text. -/
theorem TR_out {p : ℕ} (hp : p < (witnessString ω).length) {c : TypedValue C}
    (hc : (textValues h D ω).getLast? = some c) (y : LSym S) :
    TR K M lam G B h D ω (exDepth K M) p (.out y) =
      truncLog B (conditionalLaw lam G ω c p y) := by
  have hlen := ws_length_le M ω
  have hpl : ((toks K M ω).take p).length = p := by
    rw [List.length_take, toks_length]; exact min_eq_left hp.le
  have hmem : (toks K M ω).take p ∈ {l : List (ExTok K) | l.length ≤ M + 3} := by
    show ((toks K M ω).take p).length ≤ M + 3
    omega
  obtain ⟨g, hgdef⟩ : ∃ g : ExAsg K M, g = fun k : Fin M =>
      if (k : ℕ) < M ∧ (k : ℕ) + 1 ≤ p then aval M h D ω k else none := ⟨_, rfl⟩
  obtain ⟨x, hx⟩ : ∃ x : ActDesc K M, x = (⟨(toks K M ω).take p, hmem⟩, g) := ⟨_, rfl⟩
  have hP := ValueInv_all K M lam G B h D ω M le_rfl
  have hu : ∀ j, replacedRun ((exProfile K M lam G B).program h) (repT K M lam G B D)
      (fun i => exEmb K M (textInput K ω i)) (4 + 2 * M + exLm K) p
      (actSel K M (Fin.last M) j) = actCode K M x j := by
    intro j
    cases j with
    | inl _ =>
      have := TR_pos K M lam G B h D ω hp.le (l := 4 + 2 * M + exLm K) (by unfold exDepth; omega)
      unfold TR at this
      rw [if_neg (by omega)] at this
      simp only [actCode, hx, hpl]
      exact this
    | inr j' =>
      cases j' with
      | inl ja =>
        obtain ⟨j, a⟩ := ja
        have := TR_pre K M lam G B h D ω hp.le j a (l := 4 + 2 * M + exLm K)
          (by unfold exDepth; omega)
        unfold TR at this
        rw [if_neg (by omega)] at this
        change exRun K M lam G B h (repT K M lam G B D) (textInput K ω) (4 + 2 * M + exLm K) p
          (.pre j a) = _
        rw [this]
        simp only [actCode, hx, hpl, List.getElem?_take]
        by_cases hj : (j : ℕ) < p
        · have e : (j : ℕ) + 1 ≤ p := hj
          simp [hj, e]
        · have e : ¬ (j : ℕ) + 1 ≤ p := by omega
          simp [hj, e]
      | inr kc =>
        obtain ⟨k, c0⟩ := kc
        have := TR_reading K M lam G B h D ω (Fin.last M) hP (l := 4 + 2 * M + exLm K)
          (by rw [Fin.val_last]; omega) (by unfold exDepth; omega) hp.le k c0
        unfold TR at this
        change exRun K M lam G B h (repT K M lam G B D) (textInput K ω) (4 + 2 * M + exLm K) p
          (.role (.reading (Fin.last M) k c0)) = _
        rw [this]
        simp only [actCode, hx, hpl, hgdef, Fin.val_last]
        by_cases hk1 : (k : ℕ) < M <;> by_cases hk2 : (k : ℕ) + 1 ≤ p <;> simp [hk1, hk2]
  unfold TR
  rw [exRun_local' K M lam G B h _ _ (m := 4 + 2 * M + exLm K) (by unfold exDepth; omega)
    (by unfold exDepth; omega) (exAttn_late K M (by omega)) p, exLocal_out K M lam G B h]
  obtain ⟨hspec, _⟩ := outSpec_spec K M lam G B
  rw [hspec x _ hu (exEq K M (.out y))]
  have e0 : exRun K M lam G B h (repT K M lam G B D) (textInput K ω) (4 + 2 * M + exLm K) p
      (.out y) = 0 := by
    have := TR_const K M lam G B h D ω (.out y) (Nat.zero_le (4 + 2 * M + exLm K))
      (by unfold exDepth; omega) (fun m _ hm => by simp only [writesAt]; omega)
      (fun m _ _ i => repT_none K M lam G B D _ (by simp) m i) p
    rw [TR_zero K M lam G B h D ω _ (by simp) p, exEmb_out] at this
    exact this
  rw [e0, repT_none K M lam G B D _ (by simp)]
  have eY : outY K M lam G B x (exEq K M (.out y)) = outVal K M lam G B ((toks K M ω).take p) g y := by
    subst hx
    unfold outY
    rw [ofReg_apply]
  rw [eY, outVal_real K M lam G B h D ω hp g hgdef hc y]
  simp

end OutRun

end
end LTIntRelease.LTInt.Ch8
