/- Chapter 8, Section 8.4 of the paper: "A Single Learnable Witness". The runs of the exact program
on a text: the registers of the position, the marks and the prefix. -/
import LTIntRelease.Chapter08.Section04.Lemmas.Semantics

namespace LTIntRelease.LTInt.Ch8
open Finset P01 P01R LTIntRelease.LTabs.A11 WitnessProfile
noncomputable section
set_option linter.unusedSectionVars false

/-- A sum of an indicator over an initial segment. -/
theorem ex_sum_range_ind (p q : ℕ) (f : ℕ → ℝ) (hf : ∀ t, t ≠ q → f t = 0) :
    ∑ t ∈ Finset.range (p + 1), f t = if q ≤ p then f q else 0 := by
  by_cases hq : q ≤ p
  · rw [Finset.sum_eq_single q]
    · simp [hq]
    · intro t _ ht
      exact hf t ht
    · intro hq'
      exact absurd (Finset.mem_range.mpr (by omega)) hq'
  · rw [if_neg hq]
    apply Finset.sum_eq_zero
    intro t ht
    apply hf
    intro e
    subst e
    exact hq (by simpa [Nat.lt_succ_iff] using ht)

section TextStatic
variable {Q : Type} {C : Q → Type} {S : P01.Signature.{0, 0, 0} Q C}
  [Fintype Q] [DecidableEq Q] [∀ q, Fintype (C q)] [∀ q, DecidableEq (C q)]
  [∀ q, Fintype (S.Op q)] [∀ q, DecidableEq (S.Op q)]
variable (K : MassCatalog S) (M : ℕ) (lam : ℝ) (G : Background S) (B : ℝ)

/-! ### The embedding -/

theorem exEmb_bos (x : InputSymbol K) :
    exEmb K M x (exEq K M .bos) = if x = none then 1 else 0 := by
  cases x <;> simp [exEmb, ofReg_apply]

theorem exEmb_tok (x : InputSymbol K) (b : ExTok K) :
    exEmb K M x (exEq K M (.tok b)) = if x = some b then 1 else 0 := by
  cases x with
  | none => simp [exEmb, ofReg_apply]
  | some a =>
    simp only [exEmb, ofReg_apply, Option.some.injEq]
    simp [eq_comm]

theorem exEmb_pos (x : InputSymbol K) : exEmb K M x (exEq K M .pos) = 0 := by
  cases x <;> simp [exEmb, ofReg_apply]

theorem exEmb_mark (x : InputSymbol K) (j : Fin (M + 3)) (a : ExTok K) :
    exEmb K M x (exEq K M (.mark j a)) = 0 := by
  cases x <;> simp [exEmb, ofReg_apply]

theorem exEmb_pre (x : InputSymbol K) (j : Fin (M + 3)) (a : ExTok K) :
    exEmb K M x (exEq K M (.pre j a)) = 0 := by
  cases x <;> simp [exEmb, ofReg_apply]

theorem exEmb_out (x : InputSymbol K) (y : LSym S) : exEmb K M x (exEq K M (.out y)) = 0 := by
  cases x <;> simp [exEmb, ofReg_apply]

theorem exEmb_reading (x : InputSymbol K) (n : Fin (M + 1)) (k : Fin M) (c : TypedValue C) :
    exEmb K M x (exEq K M (.role (.reading n k c))) = 0 := by
  cases x <;> simp [exEmb, ofReg_apply]

theorem exEmb_value (x : InputSymbol K) (k : Fin M) (c : TypedValue C) :
    exEmb K M x (exEq K M (.role (.value k c))) = 0 := by
  cases x <;> simp [exEmb, ofReg_apply]

theorem exEmb_mass_sign (z : K.Sign) (κ : K.Kind) (j : Fin ((K.history κ).length + 1))
    (x : K.State κ j) :
    exEmb K M (some (.inr z)) (exEq K M (.role (.mass κ j x))) = massAt K z κ j x := by
  simp [exEmb, ofReg_apply]

/-! ### The replacement of a text run -/

/-- The replacement of the text runs with the donors `D`. -/
def repT (D : ℕ → Option (TypedValue C)) : Replacement (exWidth K M) :=
  (exProfile K M lam G B).replacement D (fun _ _ => none)

theorem repT_apply (D : ℕ → Option (TypedValue C)) (l i : ℕ) (r : ExReg K M) :
    repT K M lam G B D l i (exEq K M r) =
      match r with
      | .role (.value k v) =>
          if l = 5 + 2 * (k : ℕ) ∧ i = k + 1 then (D k).map (fun c' => unitCode c' v) else none
      | _ => none := by
  unfold repT WitnessProfile.replacement
  have hr : (exProfile K M lam G B).role (exEq K M r) = match r with
      | .role ρ => some ρ
      | _ => none := exRole_exEq K M r
  simp only [hr]
  cases r with
  | role ρ => cases ρ <;> simp [exProfile]
  | _ => rfl

theorem repT_none (D : ℕ → Option (TypedValue C)) (r : ExReg K M)
    (hr : ∀ k v, r ≠ .role (.value k v)) (l i : ℕ) : repT K M lam G B D l i (exEq K M r) = none := by
  rw [repT_apply]
  cases r with
  | role ρ =>
    cases ρ with
    | value k v => exact absurd rfl (hr k v)
    | _ => rfl
  | _ => rfl

variable (h : OperationTable S) (D : ℕ → Option (TypedValue C)) (ω : WitnessText S M)

/-- The value of the register `r` at the position `p` after `l` layers of the run on the text. -/
def TR (l p : ℕ) (r : ExReg K M) : ℝ :=
  exRun K M lam G B h (repT K M lam G B D) (textInput K ω) l p r

theorem TR_zero (r : ExReg K M) (hr : ∀ k v, r ≠ .role (.value k v)) (p : ℕ) :
    TR K M lam G B h D ω 0 p r = exEmb K M (textInput K ω p) (exEq K M r) := by
  unfold TR
  rw [exRun_zero, repT_none K M lam G B D r hr]
  rfl

theorem TR_const (r : ExReg K M) {l l' : ℕ} (hll : l ≤ l') (hl' : l' ≤ exDepth K M)
    (hw : ∀ m, l ≤ m → m < l' → ¬ writesAt K M r m)
    (hrep : ∀ m, l < m → m ≤ l' → ∀ i, repT K M lam G B D m i (exEq K M r) = none) (p : ℕ) :
    TR K M lam G B h D ω l' p r = TR K M lam G B h D ω l p r := by
  induction l', hll using Nat.le_induction with
  | base => rfl
  | succ l' hl ih =>
    have := ih (by omega) (fun m h1 h2 => hw m h1 (by omega))
      (fun m h1 h2 i => hrep m h1 (by omega) i)
    rw [← this]
    exact exRun_frame K M lam G B h _ _ (by omega) r (hw l' hl (by omega)) p
      (hrep (l' + 1) (by omega) le_rfl p)

/-- The string of tokens of a text. -/
def toks : List (ExTok K) := (witnessString ω).map Sum.inl

theorem textInput_zero : textInput K ω 0 = none := rfl

theorem textInput_succ (t : ℕ) : textInput K ω (t + 1) = (toks K M ω)[t]? := rfl

theorem ws_length_le : (witnessString ω).length ≤ M + 3 := by
  have h1 := ((mem_termFin S).mp ω.1.2).2
  unfold witnessString
  simp only [List.length_append, List.length_map, List.length_cons]
  split_ifs <;> simp <;> omega

theorem toks_length : (toks K M ω).length = (witnessString ω).length := by
  simp [toks]

theorem TR_tok {p : ℕ} (b : ExTok K) (l : ℕ) (hl : l ≤ exDepth K M) :
    TR K M lam G B h D ω l p (.tok b) = if textInput K ω p = some b then 1 else 0 := by
  rw [TR_const K M lam G B h D ω (.tok b) (Nat.zero_le l) hl (fun m _ _ => by simp [writesAt])
    (fun m _ _ i => repT_none K M lam G B D _ (by simp) m i)]
  rw [TR_zero K M lam G B h D ω _ (by simp) p, exEmb_tok]

theorem bos_sum {p : ℕ} (hp : p ≤ (witnessString ω).length) :
    ∑ t ∈ Finset.range (p + 1), exEmb K M (textInput K ω t) (exEq K M .bos) = 1 := by
  rw [Finset.sum_range_succ']
  have h0 : ∀ t ∈ Finset.range p, exEmb K M (textInput K ω (t + 1)) (exEq K M .bos) = 0 := by
    intro t ht
    have ht' : t < (witnessString ω).length := by
      have := Finset.mem_range.mp ht
      omega
    rw [textInput_succ, exEmb_bos]
    have : (toks K M ω)[t]? = some ((toks K M ω)[t]'(by rw [toks_length]; exact ht')) :=
      List.getElem?_eq_getElem _
    rw [this]
    simp
  rw [Finset.sum_eq_zero h0, textInput_zero, exEmb_bos]
  simp

/-- The register `pos` holds `1 / (p + 1)` from the first layer on. -/
theorem TR_pos {p : ℕ} (hp : p ≤ (witnessString ω).length) {l : ℕ} (hl : l ≤ exDepth K M) :
    TR K M lam G B h D ω l p .pos = if l = 0 then 0 else 1 / ((p : ℝ) + 1) := by
  rcases l with _ | l
  · simp only [if_true]
    rw [TR_zero K M lam G B h D ω _ (by simp) p, exEmb_pos]
  · have h1 : TR K M lam G B h D ω 1 p .pos = 1 / ((p : ℝ) + 1) := by
      unfold TR
      rw [exRun_mean' K M lam G B h (repT K M lam G B D) (textInput K ω) (m := 0) rfl
        (by unfold exDepth; omega) (exAttn_zero K M)]
      have e0 : exRun K M lam G B h (repT K M lam G B D) (textInput K ω) 0 p .pos = 0 := by
        have := TR_zero K M lam G B h D ω .pos (by simp) p
        unfold TR at this
        rw [this, exEmb_pos]
      rw [repT_none K M lam G B D _ (by simp), e0]
      simp only [fPos, Option.getD_none, zero_add]
      unfold mean
      have : ∀ t, exRun K M lam G B h (repT K M lam G B D) (textInput K ω) 0 t .bos =
          exEmb K M (textInput K ω t) (exEq K M .bos) := by
        intro t
        have := TR_zero K M lam G B h D ω .bos (by simp) t
        unfold TR at this
        exact this
      simp only [this]
      rw [bos_sum K M ω hp]
    rw [TR_const K M lam G B h D ω .pos (l := 1) (l' := l + 1) (by omega) hl
      (fun m h1 _ => by simp [writesAt]; omega)
      (fun m _ _ i => repT_none K M lam G B D _ (by simp) m i)]
    simp [h1]

/-- The marks: the token `a` at the position `j + 1` is marked by the layer `1`. -/
theorem TR_mark {p : ℕ} (hp : p ≤ (witnessString ω).length) (j : Fin (M + 3)) (a : ExTok K)
    {l : ℕ} (hl : l ≤ exDepth K M) :
    TR K M lam G B h D ω l p (.mark j a) =
      if l ≤ 1 then 0 else if textInput K ω p = some a ∧ (j : ℕ) + 1 = p then 1 else 0 := by
  have hle1 : ∀ l ≤ 1, TR K M lam G B h D ω l p (.mark j a) = 0 := by
    intro l hl1
    rw [TR_const K M lam G B h D ω (.mark j a) (Nat.zero_le l) (by unfold exDepth; omega)
      (fun m _ hm => by simp only [writesAt]; omega)
      (fun m _ _ i => repT_none K M lam G B D _ (by simp) m i)]
    rw [TR_zero K M lam G B h D ω _ (by simp) p, exEmb_mark]
  have hp3 : p < M + 4 := by have := ws_length_le M ω; omega
  have h2 : TR K M lam G B h D ω 2 p (.mark j a) =
      if textInput K ω p = some a ∧ (j : ℕ) + 1 = p then 1 else 0 := by
    unfold TR
    rw [exRun_local' K M lam G B h _ _ (m := 1) rfl (by unfold exDepth; omega) (exAttn_one K M) p,
      exLocal_one]
    obtain ⟨hspec, _⟩ := markSpec_spec K M
    rw [hspec (⟨p, hp3⟩, textInput K ω p)
      (replacedRun ((exProfile K M lam G B).program h) (repT K M lam G B D)
        (fun i => exEmb K M (textInput K ω i)) 1 p) ?_ (exEq K M (.mark j a))]
    · rw [repT_none K M lam G B D _ (by simp)]
      have := hle1 1 le_rfl
      unfold TR at this
      rw [this]
      unfold markY
      rw [ofReg_apply]
      simp
    · intro j'
      cases j' with
      | inl _ =>
        have := TR_pos K M lam G B h D ω hp (l := 1) (by unfold exDepth; omega)
        unfold TR at this
        rw [if_neg one_ne_zero] at this
        exact this
      | inr b =>
        have := TR_tok K M lam G B h D ω (p := p) b 1 (by unfold exDepth; omega)
        unfold TR at this
        exact this
  by_cases hl1 : l ≤ 1
  · rw [if_pos hl1]; exact hle1 l hl1
  · rw [if_neg hl1, ← h2]
    exact TR_const K M lam G B h D ω (.mark j a) (by omega) hl
      (fun m h1 _ => by simp only [writesAt]; omega)
      (fun m _ _ i => repT_none K M lam G B D _ (by simp) m i) p

/-- The prefix registers: the mean of the marks. -/
theorem TR_pre {p : ℕ} (hp : p ≤ (witnessString ω).length) (j : Fin (M + 3)) (a : ExTok K)
    {l : ℕ} (hl : l ≤ exDepth K M) :
    TR K M lam G B h D ω l p (.pre j a) =
      if l ≤ 2 then 0 else
        if (toks K M ω)[(j : ℕ)]? = some a ∧ (j : ℕ) + 1 ≤ p then 1 / ((p : ℝ) + 1) else 0 := by
  have hle2 : ∀ l ≤ 2, TR K M lam G B h D ω l p (.pre j a) = 0 := by
    intro l hl2
    rw [TR_const K M lam G B h D ω (.pre j a) (Nat.zero_le l) (by unfold exDepth; omega)
      (fun m _ hm => by simp only [writesAt]; omega)
      (fun m _ _ i => repT_none K M lam G B D _ (by simp) m i)]
    rw [TR_zero K M lam G B h D ω _ (by simp) p, exEmb_pre]
  have h3 : TR K M lam G B h D ω 3 p (.pre j a) =
      if (toks K M ω)[(j : ℕ)]? = some a ∧ (j : ℕ) + 1 ≤ p then 1 / ((p : ℝ) + 1) else 0 := by
    unfold TR
    rw [exRun_mean' K M lam G B h _ _ (m := 2) rfl (by unfold exDepth; omega) (exAttn_two K M)]
    rw [repT_none K M lam G B D _ (by simp)]
    have e2 := hle2 2 le_rfl
    unfold TR at e2
    rw [e2]
    simp only [fPre, Option.getD_none, zero_add]
    unfold mean
    have hs : ∀ t ∈ Finset.range (p + 1),
        exRun K M lam G B h (repT K M lam G B D) (textInput K ω) 2 t (.mark j a) =
          if textInput K ω t = some a ∧ (j : ℕ) + 1 = t then 1 else 0 := by
      intro t ht
      have ht' : t ≤ (witnessString ω).length := by
        have := Finset.mem_range.mp ht
        omega
      have := TR_mark K M lam G B h D ω ht' j a (l := 2) (by unfold exDepth; omega)
      unfold TR at this
      rw [this]
      simp
    rw [Finset.sum_congr rfl hs, ex_sum_range_ind p ((j : ℕ) + 1)
      (fun t => if textInput K ω t = some a ∧ (j : ℕ) + 1 = t then (1 : ℝ) else 0)
      (fun t ht => by simp [Ne.symm ht])]
    simp only [textInput_succ]
    split_ifs <;> simp_all
  by_cases hl2 : l ≤ 2
  · rw [if_pos hl2]; exact hle2 l hl2
  · rw [if_neg hl2, ← h3]
    exact TR_const K M lam G B h D ω (.pre j a) (by omega) hl
      (fun m h1 _ => by simp only [writesAt]; omega)
      (fun m _ _ i => repT_none K M lam G B D _ (by simp) m i) p

end TextStatic

end
end LTIntRelease.LTInt.Ch8
