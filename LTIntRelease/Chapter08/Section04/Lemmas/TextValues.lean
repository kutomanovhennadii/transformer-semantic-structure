/- Chapter 8, Section 8.4 of the paper: "A Single Learnable Witness". The induction over the acts of
the exact program on a text, and items 1 (values and readings) of Theorem 758 for texts. -/
import LTIntRelease.Chapter08.Section04.Lemmas.TextActs

namespace LTIntRelease.LTInt.Ch8
open Finset P01 P01R LTIntRelease.LTabs.A11 WitnessProfile
noncomputable section
set_option linter.unusedSectionVars false

section TextValues
variable {Q : Type} {C : Q → Type} {S : P01.Signature.{0, 0, 0} Q C}
  [Fintype Q] [DecidableEq Q] [∀ q, Fintype (C q)] [∀ q, DecidableEq (C q)]
  [∀ q, Fintype (S.Op q)] [∀ q, DecidableEq (S.Op q)]
variable (K : MassCatalog S) (M : ℕ) (lam : ℝ) (G : Background S) (B : ℝ)
variable (h : OperationTable S) (D : ℕ → Option (TypedValue C)) (ω : WitnessText S M)

theorem len_ge : ω.1.1.2.length + 2 ≤ (witnessString ω).length := by
  unfold witnessString
  simp only [List.length_append, List.length_map, List.length_cons]
  split_ifs <;> simp

/-- The arguments of the act `n` read from the registers are those of the history. -/
theorem act_args {n p : ℕ} (hnt : n < ω.1.1.2.length) (hnM : n < M) (hpn : p = n + 1)
    (g : ExAsg K M)
    (hg : g = fun k : Fin M => if (k : ℕ) < n ∧ (k : ℕ) + 1 ≤ p then aval M h D ω k else none) :
    ∀ a, (if ha : a < M then g ⟨a, ha⟩ else none) =
      (historyValues h D ω.1.1.2 n)[a]? := by
  intro a
  by_cases ha : a < M
  · rw [dif_pos ha, hg]
    by_cases han : a < n
    · simp only [han, true_and, if_pos (show a + 1 ≤ p by omega)]
      unfold aval
      rw [if_pos (by omega)]
      unfold textValues
      exact (hist_get_lt h D ω.1.1.2 (by omega) han).symm
    · simp only [han, false_and, if_false]
      rw [List.getElem?_eq_none]
      rw [historyValues_length h D ω.1.1.2 (by omega)]
      omega
  · rw [dif_neg ha, List.getElem?_eq_none]
    rw [historyValues_length h D ω.1.1.2 (by omega)]
    omega

theorem actVal_ne {n p : ℕ} (g : ExAsg K M) (hne : p ≠ n + 1)
    (hp : p ≤ (witnessString ω).length) :
    actVal K M h n ((toks K M ω).take p) g = none := by
  unfold actVal
  rw [termOf_take K M ω hp]
  by_cases h1 : p ≤ ω.1.1.2.length
  · rw [if_pos h1]
    simp [min_eq_left h1, hne]
  · rw [if_neg h1]

theorem actVal_big {n p : ℕ} (g : ExAsg K M) (hpn : p = n + 1) (hn : ¬ n < ω.1.1.2.length)
    (hp : p ≤ (witnessString ω).length) :
    actVal K M h n ((toks K M ω).take p) g = none := by
  unfold actVal
  rw [termOf_take K M ω hp, if_neg (by omega)]

theorem actVal_some {n : ℕ} (hnt : n < ω.1.1.2.length) (g : ExAsg K M)
    (hg : ∀ a, (if ha : a < M then g ⟨a, ha⟩ else none) = (historyValues h D ω.1.1.2 n)[a]?)
    {x : TSym S} (hx : ω.1.1.2[n]? = some x) (hp : n + 1 ≤ (witnessString ω).length) :
    actVal K M h n ((toks K M ω).take (n + 1)) g =
      some (applyTable h x ((operands S ω.1.1.2 n).filterMap
        ((historyValues h D ω.1.1.2 n)[·]?))) := by
  unfold actVal
  rw [termOf_take K M ω hp, if_pos (by omega)]
  have hl : (ω.1.1.2.take (n + 1)).length = n + 1 := by simp; omega
  have hx' : (ω.1.1.2.take (n + 1))[n]? = some x := by simp [List.getElem?_take, hx]
  simp only [hl, if_true, hx', operands_take]
  have : (fun a => if ha : a < M then g ⟨a, ha⟩ else none) =
      (fun a => (historyValues h D ω.1.1.2 n)[a]?) := funext hg
  rw [this]

/-- The block of the subterm `n` after its act. -/
theorem TR_value (n : Fin M) (hP : ValueInv K M lam G B h D ω n) {l : ℕ}
    (hl1 : 5 + 2 * (n : ℕ) ≤ l) (hl2 : l ≤ exDepth K M) {p : ℕ}
    (hp : p ≤ (witnessString ω).length) (v : TypedValue C) :
    TR K M lam G B h D ω l p (.role (.value n v)) = valForm M h D ω n v p := by
  have hnM := n.isLt
  have hlen := ws_length_le M ω
  have hpl : ((toks K M ω).take p).length = p := by
    rw [List.length_take, toks_length]; exact min_eq_left hp
  have hmem : (toks K M ω).take p ∈ {l : List (ExTok K) | l.length ≤ M + 3} := by
    show ((toks K M ω).take p).length ≤ M + 3
    omega
  obtain ⟨g, hgdef⟩ : ∃ g : ExAsg K M, g = fun k : Fin M =>
      if (k : ℕ) < n ∧ (k : ℕ) + 1 ≤ p then aval M h D ω k else none := ⟨_, rfl⟩
  obtain ⟨x, hx⟩ : ∃ x : ActDesc K M, x = (⟨(toks K M ω).take p, hmem⟩, g) := ⟨_, rfl⟩
  have h5 : TR K M lam G B h D ω (5 + 2 * (n : ℕ)) p (.role (.value n v)) =
      valForm M h D ω n v p := by
    have hu : ∀ j, replacedRun ((exProfile K M lam G B).program h) (repT K M lam G B D)
        (fun i => exEmb K M (textInput K ω i)) (4 + 2 * (n : ℕ)) p
        (actSel K M ⟨(n : ℕ), by omega⟩ j) = actCode K M x j := by
      intro j
      cases j with
      | inl _ =>
        have := TR_pos K M lam G B h D ω hp (l := 4 + 2 * (n : ℕ)) (by unfold exDepth; omega)
        unfold TR at this
        rw [if_neg (by omega)] at this
        simp only [actCode, hx, hpl]
        exact this
      | inr j' =>
        cases j' with
        | inl ja =>
          obtain ⟨j, a⟩ := ja
          have := TR_pre K M lam G B h D ω hp j a (l := 4 + 2 * (n : ℕ)) (by unfold exDepth; omega)
          unfold TR at this
          rw [if_neg (by omega)] at this
          change exRun K M lam G B h (repT K M lam G B D) (textInput K ω) (4 + 2 * (n : ℕ)) p
            (.pre j a) = _
          rw [this]
          simp only [actCode, hx, hpl, List.getElem?_take]
          by_cases hj : (j : ℕ) < p
          · have e : (j : ℕ) + 1 ≤ p := hj
            simp [hj, e]
          · have e : ¬ (j : ℕ) + 1 ≤ p := by omega
            simp [hj, e]
        | inr kc =>
          obtain ⟨k, c⟩ := kc
          have := TR_reading K M lam G B h D ω ⟨(n : ℕ), by omega⟩ hP (l := 4 + 2 * (n : ℕ))
            le_rfl (by unfold exDepth; omega) hp k c
          unfold TR at this
          change exRun K M lam G B h (repT K M lam G B D) (textInput K ω) (4 + 2 * (n : ℕ)) p
            (.role (.reading ⟨(n : ℕ), by omega⟩ k c)) = _
          rw [this]
          simp only [actCode, hx, hpl, hgdef]
          by_cases hk1 : (k : ℕ) < n <;> by_cases hk2 : (k : ℕ) + 1 ≤ p <;> simp [hk1, hk2]
    unfold TR
    rw [exRun_local' K M lam G B h _ _ (m := 4 + 2 * (n : ℕ)) (by omega)
      (by unfold exDepth; omega) (exAttn_act K M hnM) p, exLocal_act K M lam G B h hnM]
    obtain ⟨hspec, _⟩ := actSpec_spec K M h ⟨(n : ℕ), by omega⟩
    rw [hspec x _ hu (exEq K M (.role (.value n v)))]
    have e0 : exRun K M lam G B h (repT K M lam G B D) (textInput K ω) (4 + 2 * (n : ℕ)) p
        (.role (.value n v)) = 0 := by
      have := TR_value_early K M lam G B h D ω n v (l := 4 + 2 * (n : ℕ)) le_rfl p
      unfold TR at this
      exact this
    have eY : actY K M h (n : ℕ) x (exEq K M (.role (.value n v))) =
        (match actVal K M h n ((toks K M ω).take p) g with
          | some c => unitCode c v
          | none => 0) := by
      subst hx
      unfold actY
      rw [ofReg_apply]
      simp
      rfl
    simp only [Fin.val_mk]
    rw [e0, eY, repT_apply]
    dsimp only
    by_cases hpn : p = (n : ℕ) + 1
    · rw [if_pos ⟨rfl, hpn⟩]
      unfold valForm
      rw [if_pos hpn]
      subst hpn
      by_cases hnt : (n : ℕ) < ω.1.1.2.length
      · obtain ⟨x0, hx0⟩ : ∃ x0, ω.1.1.2[(n : ℕ)]? = some x0 :=
          ⟨_, List.getElem?_eq_getElem hnt⟩
        have hg := act_args K M h D ω hnt hnM rfl g hgdef
        rw [actVal_some K M h D ω hnt g hg hx0 hp]
        have hav : aval M h D ω n = some ((D n).getD (applyTable h x0
            ((operands S ω.1.1.2 n).filterMap ((historyValues h D ω.1.1.2 n)[·]?)))) := by
          unfold aval
          rw [if_pos hnt]
          exact hist_get_self h D ω.1.1.2 hx0
        rw [hav]
        cases hD : D n with
        | none => simp
        | some c0 => simp
      · rw [actVal_big K M h ω g rfl hnt hp]
        have hav : aval M h D ω n = D n := by
          unfold aval
          rw [if_neg hnt]
        rw [hav]
        simp
    · rw [if_neg (fun hh => hpn hh.2), actVal_ne K M h ω g hpn hp]
      unfold valForm
      rw [if_neg hpn]
      simp
  by_cases hl : l = 5 + 2 * (n : ℕ)
  · rw [hl]; exact h5
  · rw [← h5]
    exact TR_const K M lam G B h D ω _ (by omega) hl2
      (fun m h1 _ => by simp only [writesAt]; omega)
      (fun m h1 _ i => repT_value_none K M lam G B D n v (by omega) i) p

/-- The values of the first `N` subterms are formed and kept. -/
theorem ValueInv_all : ∀ N, N ≤ M → ValueInv K M lam G B h D ω N
  | 0, _ => fun k hk => absurd hk (Nat.not_lt_zero _)
  | N + 1, hN => by
    have ih := ValueInv_all N (by omega)
    intro k hk l hl1 hl2 p hp v
    by_cases hkN : (k : ℕ) < N
    · exact ih k hkN l hl1 hl2 p hp v
    · have e : (k : ℕ) = N := by omega
      have ih' : ValueInv K M lam G B h D ω (k : ℕ) := by rw [e]; exact ih
      exact TR_value K M lam G B h D ω k ih' hl1 hl2 hp v

theorem aval_of_getElem {k : ℕ} {c : TypedValue C} (hk : (textValues h D ω)[k]? = some c) :
    k < ω.1.1.2.length ∧ aval M h D ω k = some c := by
  have hl : (textValues h D ω).length = ω.1.1.2.length :=
    historyValues_length h D ω.1.1.2 le_rfl
  have hk' : k < ω.1.1.2.length := by
    by_contra hc
    rw [List.getElem?_eq_none (by omega)] at hk
    exact absurd hk (by simp)
  refine ⟨hk', ?_⟩
  unfold aval
  rw [if_pos hk', hk]

end TextValues

end
end LTIntRelease.LTInt.Ch8
