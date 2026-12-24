/- Chapter 8, Section 8.4 of the paper: "A Single Learnable Witness". Items 1 (values and readings)
of Theorem 758 for the exact program, stated for the profile `exProfile`. -/
import LTIntRelease.Chapter08.Section04.Lemmas.OutRun

namespace LTIntRelease.LTInt.Ch8
open Finset P01 P01R LTIntRelease.LTabs.A11 WitnessProfile
noncomputable section
set_option linter.unusedSectionVars false

section TextExact
variable {Q : Type} {C : Q → Type} {S : P01.Signature.{0, 0, 0} Q C}
  [Fintype Q] [DecidableEq Q] [∀ q, Fintype (C q)] [∀ q, DecidableEq (C q)]
  [∀ q, Fintype (S.Op q)] [∀ q, DecidableEq (S.Op q)]
variable (K : MassCatalog S) (M : ℕ) (lam : ℝ) (G : Background S) (B : ℝ)
variable (h : OperationTable S) (D : ℕ → Option (TypedValue C)) (ω : WitnessText S M)

theorem exact_values (k : Fin M) {c : TypedValue C}
    (hk : (textValues h D ω)[(k : ℕ)]? = some c) {l : ℕ} (hl1 : 5 + 2 * (k : ℕ) ≤ l)
    (hl2 : l ≤ exDepth K M) (v : TypedValue C) :
    TR K M lam G B h D ω l (k + 1) (.role (.value k v)) = unitCode c v := by
  obtain ⟨hlt, ha⟩ := aval_of_getElem M h D ω hk
  have hP := ValueInv_all K M lam G B h D ω M le_rfl
  have hge := len_ge M ω
  rw [hP k k.isLt l hl1 hl2 (k + 1) (by omega) v]
  unfold valForm
  rw [if_pos rfl, ha]
  rfl

theorem exact_reading (n : Fin (M + 1)) (k : Fin M) {c : TypedValue C}
    (hk : (textValues h D ω)[(k : ℕ)]? = some c) (hkn : k.castSucc < n) {i : ℕ}
    (hi1 : (k : ℕ) + 1 ≤ i) (hi2 : i ≤ (witnessString ω).length) (v : TypedValue C) :
    ((i : ℝ) + 1) * TR K M lam G B h D ω (4 + 2 * (n : ℕ)) i (.role (.reading n k v)) =
      unitCode c v := by
  obtain ⟨hlt, ha⟩ := aval_of_getElem M h D ω hk
  have hP := ValueInv_all K M lam G B h D ω n (by have := n.isLt; omega)
  have hn := n.isLt
  have hkn' : (k : ℕ) < n := hkn
  rw [TR_reading K M lam G B h D ω n hP le_rfl (by unfold exDepth; omega) hi2 k v]
  by_cases hv : v = c
  · subst hv
    have hpos : ((i : ℝ) + 1) ≠ 0 := by positivity
    rw [if_pos ⟨hkn', hi1, ha⟩]
    simp only [unitCode, if_true]
    field_simp
  · rw [if_neg (fun hh => hv (Option.some.inj (hh.2.2.symm.trans ha)))]
    simp only [unitCode, if_neg hv]
    simp

end TextExact

end
end LTIntRelease.LTInt.Ch8
