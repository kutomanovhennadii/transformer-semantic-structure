/- Chapter 8, Section 8.4 of the paper: "A Single Learnable Witness". The acts of the exact program
on a text: the readings and the values of the subterms. -/
import LTIntRelease.Chapter08.Section04.Lemmas.TextStatic

namespace LTIntRelease.LTInt.Ch8
open Finset P01 P01R LTIntRelease.LTabs.A11 WitnessProfile
noncomputable section
set_option linter.unusedSectionVars false

section Histories
variable {Q : Type} {C : Q → Type} {S : P01.Signature.{0, 0, 0} Q C}

/-- The operands of the symbol number `n` depend only on the first `n + 1` symbols. -/
theorem operands_take (w : List (TSym S)) (n : ℕ) :
    operands S (w.take (n + 1)) n = operands S w n := by
  unfold operands
  have h1 : (w.take (n + 1))[n]? = w[n]? := by simp [List.getElem?_take]
  have h2 : (w.take (n + 1)).take n = w.take n := by simp [List.take_take]
  rw [h1, h2]

/-- One step of the history. -/
theorem hist_succ (h : OperationTable S) (D : ℕ → Option (TypedValue C)) (w : List (TSym S))
    {n : ℕ} {x : TSym S} (hx : w[n]? = some x) :
    historyValues h D w (n + 1) = historyValues h D w n ++
      [(D n).getD (applyTable h x ((operands S w n).filterMap ((historyValues h D w n)[·]?)))] := by
  simp [historyValues, hx]

/-- The entries of an early history are those of the whole history. -/
theorem hist_get_lt (h : OperationTable S) (D : ℕ → Option (TypedValue C)) (w : List (TSym S))
    {a n : ℕ} (hn : n ≤ w.length) (ha : a < n) :
    (historyValues h D w n)[a]? = (historyValues h D w w.length)[a]? := by
  obtain ⟨u, hu⟩ := historyValues_prefix h D w hn
  rw [← hu]
  exact (List.getElem?_append_left (by rw [historyValues_length h D w hn]; exact ha)).symm

/-- The value of the subterm number `n` in the whole history. -/
theorem hist_get_self (h : OperationTable S) (D : ℕ → Option (TypedValue C)) (w : List (TSym S))
    {n : ℕ} {x : TSym S} (hx : w[n]? = some x) :
    (historyValues h D w w.length)[n]? = some ((D n).getD (applyTable h x
      ((operands S w n).filterMap ((historyValues h D w n)[·]?)))) := by
  have hn : n < w.length := by
    by_contra hc
    rw [List.getElem?_eq_none (by omega)] at hx
    exact absurd hx (by simp)
  obtain ⟨u, hu⟩ := historyValues_prefix h D w (show n + 1 ≤ w.length by omega)
  rw [← hu, hist_succ h D w hx]
  have hl := historyValues_length h D w (show n ≤ w.length by omega)
  rw [List.getElem?_append_left (by simp [hl])]
  rw [List.getElem?_append_right (by omega)]
  simp [hl]

end Histories

section TextActs
variable {Q : Type} {C : Q → Type} {S : P01.Signature.{0, 0, 0} Q C}
  [Fintype Q] [DecidableEq Q] [∀ q, Fintype (C q)] [∀ q, DecidableEq (C q)]
  [∀ q, Fintype (S.Op q)] [∀ q, DecidableEq (S.Op q)]
variable (K : MassCatalog S) (M : ℕ) (lam : ℝ) (G : Background S) (B : ℝ)
variable (h : OperationTable S) (D : ℕ → Option (TypedValue C)) (ω : WitnessText S M)

/-! ### The structure of the string of tokens -/

theorem toks_split : ∃ rest : List (ExTok K), toks K M ω =
    ω.1.1.2.map (fun x => (Sum.inl (Sum.inl x) : ExTok K)) ++
      Sum.inl (quesL S ω.1.1.1 ω.2.1) :: rest := by
  refine ⟨Sum.inl ω.2.2 :: ((if ω.2.2 = eosL S then [] else [eosL S]).map Sum.inl), ?_⟩
  simp [toks, witnessString, List.map_map, Function.comp_def]

theorem termOf_append (A : List (TSym S)) (r : List (ExTok K)) :
    termOf K (A.map (fun x => (Sum.inl (Sum.inl x) : ExTok K)) ++ r) =
      (termOf K r).map (A ++ ·) := by
  induction A with
  | nil => simp
  | cons x A ih => simp [termOf, ih, Option.map_map, Function.comp_def]

theorem termLen_append (A : List (TSym S)) (r : List (ExTok K)) :
    termLen K (A.map (fun x => (Sum.inl (Sum.inl x) : ExTok K)) ++ r) = A.length + termLen K r := by
  induction A with
  | nil => simp
  | cons x A ih => simp [termLen, ih]; omega

theorem termOf_map (A : List (TSym S)) :
    termOf K (A.map (fun x => (Sum.inl (Sum.inl x) : ExTok K))) = some A := by
  simpa [termOf] using termOf_append K A []

theorem termLen_map (A : List (TSym S)) :
    termLen K (A.map (fun x => (Sum.inl (Sum.inl x) : ExTok K))) = A.length := by
  simpa using termLen_append K A []

theorem termOf_take {p : ℕ} (hp : p ≤ (witnessString ω).length) :
    termOf K ((toks K M ω).take p) =
      if p ≤ ω.1.1.2.length then some (ω.1.1.2.take p) else none := by
  obtain ⟨rest, hr⟩ := toks_split K M ω
  rw [hr]
  by_cases hpt : p ≤ ω.1.1.2.length
  · rw [if_pos hpt, List.take_append_of_le_length (by simpa using hpt), ← List.map_take,
      termOf_map]
  · rw [if_neg hpt]
    have e : p - (ω.1.1.2.map (fun x => (Sum.inl (Sum.inl x) : ExTok K))).length =
        (p - ω.1.1.2.length - 1) + 1 := by simp; omega
    rw [List.take_append_eq_append_take, List.take_of_length_le (by simp; omega), e,
      List.take_succ_cons, termOf_append]
    simp [termOf]

theorem termLen_take {p : ℕ} (hp : p ≤ (witnessString ω).length) :
    termLen K ((toks K M ω).take p) = min p ω.1.1.2.length := by
  obtain ⟨rest, hr⟩ := toks_split K M ω
  rw [hr]
  by_cases hpt : p ≤ ω.1.1.2.length
  · rw [List.take_append_of_le_length (by simpa using hpt), ← List.map_take, termLen_map]
    simp
    try omega
  · have e : p - (ω.1.1.2.map (fun x => (Sum.inl (Sum.inl x) : ExTok K))).length =
        (p - ω.1.1.2.length - 1) + 1 := by simp; omega
    rw [List.take_append_eq_append_take, List.take_of_length_le (by simp; omega), e,
      List.take_succ_cons, termLen_append]
    simp [termLen]
    try omega

/-! ### The values of the subterms -/

/-- The value assigned to the subterm number `k`: the value in the history, or the donor beyond
the term. -/
def aval (k : ℕ) : Option (TypedValue C) :=
  if k < ω.1.1.2.length then (textValues h D ω)[k]? else D k

/-- The content of the block of the subterm number `k` at the position `p`. -/
def valForm (k : ℕ) (v : TypedValue C) (p : ℕ) : ℝ :=
  if p = k + 1 then ((aval M h D ω k).map (fun c' => unitCode c' v)).getD 0 else 0

/-- The values of the first `N` subterms are formed and kept. -/
def ValueInv (N : ℕ) : Prop :=
  ∀ k : Fin M, (k : ℕ) < N → ∀ l, 5 + 2 * (k : ℕ) ≤ l → l ≤ exDepth K M →
    ∀ p, p ≤ (witnessString ω).length → ∀ v,
      TR K M lam G B h D ω l p (.role (.value k v)) = valForm M h D ω k v p

theorem repT_value_none (k : Fin M) (v : TypedValue C) {m : ℕ} (hm : m ≠ 5 + 2 * (k : ℕ))
    (i : ℕ) : repT K M lam G B D m i (exEq K M (.role (.value k v))) = none := by
  rw [repT_apply]
  simp [hm]

theorem TR_value_early (k : Fin M) (v : TypedValue C) {l : ℕ} (hl : l ≤ 4 + 2 * (k : ℕ))
    (p : ℕ) : TR K M lam G B h D ω l p (.role (.value k v)) = 0 := by
  have hk := k.isLt
  rw [TR_const K M lam G B h D ω _ (Nat.zero_le l) (by unfold exDepth; omega)
    (fun m _ hm => by simp only [writesAt]; omega)
    (fun m _ hm i => repT_value_none K M lam G B D k v (by omega) i)]
  unfold TR
  rw [exRun_zero, repT_value_none K M lam G B D k v (by omega), exEmb_value]
  rfl

theorem TR_reading_early (n : Fin (M + 1)) (k : Fin M) (c : TypedValue C) {l : ℕ}
    (hl : l ≤ 3 + 2 * (n : ℕ)) (p : ℕ) :
    TR K M lam G B h D ω l p (.role (.reading n k c)) = 0 := by
  have hn := n.isLt
  rw [TR_const K M lam G B h D ω _ (Nat.zero_le l) (by unfold exDepth; omega)
    (fun m _ hm => by simp only [writesAt]; omega)
    (fun m _ _ i => repT_none K M lam G B D _ (by simp) m i)]
  rw [TR_zero K M lam G B h D ω _ (by simp) p, exEmb_reading]

/-- The reading of the act `n`: the mean of the blocks of the earlier subterms. -/
theorem TR_reading (n : Fin (M + 1))
    (hP : ValueInv K M lam G B h D ω n) {l : ℕ} (hl1 : 4 + 2 * (n : ℕ) ≤ l)
    (hl2 : l ≤ exDepth K M) {p : ℕ} (hp : p ≤ (witnessString ω).length) (k : Fin M)
    (c : TypedValue C) :
    TR K M lam G B h D ω l p (.role (.reading n k c)) =
      if (k : ℕ) < n ∧ (k : ℕ) + 1 ≤ p ∧ aval M h D ω k = some c then 1 / ((p : ℝ) + 1)
      else 0 := by
  have hn := n.isLt
  have h4 : TR K M lam G B h D ω (4 + 2 * (n : ℕ)) p (.role (.reading n k c)) =
      if (k : ℕ) < n ∧ (k : ℕ) + 1 ≤ p ∧ aval M h D ω k = some c then 1 / ((p : ℝ) + 1)
      else 0 := by
    unfold TR
    rw [exRun_mean' K M lam G B h _ _ (m := 3 + 2 * (n : ℕ)) (by omega)
      (by unfold exDepth; omega) (exAttn_read K M (n := n) (by omega)) p,
      repT_none K M lam G B D _ (by simp)]
    have e0 : exRun K M lam G B h (repT K M lam G B D) (textInput K ω) (3 + 2 * (n : ℕ)) p
        (.role (.reading n k c)) = 0 := by
      have := TR_reading_early K M lam G B h D ω n k c (l := 3 + 2 * (n : ℕ)) le_rfl p
      unfold TR at this
      exact this
    rw [e0]
    simp only [fRead, if_true, Option.getD_none, zero_add]
    unfold mean
    have hs : ∀ t ∈ Finset.range (p + 1),
        exRun K M lam G B h (repT K M lam G B D) (textInput K ω) (3 + 2 * (n : ℕ)) t
          (.role (.value k c)) =
        if (k : ℕ) < n then (if (k : ℕ) + 1 = t then
          ((aval M h D ω k).map (fun c' => unitCode c' c)).getD 0 else 0) else 0 := by
      intro t ht
      have ht' : t ≤ (witnessString ω).length := by
        have := Finset.mem_range.mp ht
        omega
      by_cases hk : (k : ℕ) < n
      · rw [if_pos hk]
        have := hP k hk (3 + 2 * (n : ℕ)) (by omega) (by unfold exDepth; omega) t ht' c
        unfold TR at this
        rw [this]
        unfold valForm
        by_cases htk : t = (k : ℕ) + 1
        · simp [htk]
        · simp [htk, Ne.symm htk]
      · rw [if_neg hk]
        have := TR_value_early K M lam G B h D ω k c (l := 3 + 2 * (n : ℕ)) (by omega) t
        unfold TR at this
        exact this
    rw [Finset.sum_congr rfl hs]
    by_cases hk : (k : ℕ) < n
    · simp only [if_pos hk]
      rw [ex_sum_range_ind p ((k : ℕ) + 1)
        (fun t => if (k : ℕ) + 1 = t then
          ((aval M h D ω k).map (fun c' => unitCode c' c)).getD 0 else 0)
        (fun t ht => by simp [Ne.symm ht])]
      cases hv : aval M h D ω k with
      | none => simp [hv]
      | some c' =>
        by_cases hkp : (k : ℕ) + 1 ≤ p
        · by_cases hc : c = c'
          · subst hc
            simp [hv, hk, hkp, unitCode]
          · simp [hv, hk, hkp, unitCode, hc, Ne.symm hc]
        · simp [hv, hkp]
    · simp [hk]
  by_cases hl : l = 4 + 2 * (n : ℕ)
  · rw [hl]; exact h4
  · rw [← h4]
    exact TR_const K M lam G B h D ω _ (by omega) hl2
      (fun m h1 _ => by simp only [writesAt]; omega)
      (fun m _ _ i => repT_none K M lam G B D _ (by simp) m i) p

end TextActs

end
end LTIntRelease.LTInt.Ch8
