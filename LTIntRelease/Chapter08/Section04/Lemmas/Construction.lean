/- Chapter 8, Section 8.4 of the paper: "A Single Learnable Witness". The construction of the
profile of Theorem 758: the exact program has the properties of item 1. -/
import LTIntRelease.Chapter08.Section04.Lemmas.Masses

namespace LTIntRelease.LTInt.Ch8
open Finset P01 P01R LTIntRelease.LTabs.A11
noncomputable section

/-! ### The exact program -/

section Construction
variable {Q : Type} {C : Q → Type} {S : P01.Signature.{0, 0, 0} Q C}
  [Fintype Q] [DecidableEq Q] [∀ q, Fintype (C q)] [∀ q, DecidableEq (C q)]
  [∀ q, Fintype (S.Op q)] [∀ q, DecidableEq (S.Op q)]

/-- The exact profile: items 1 and the output law, for every level `B` of truncation. -/
theorem exists_exact_profile (K : MassCatalog S) (hK : K.IsNonneg) (M : ℕ) (lam : ℝ)
    (G : Background S) (B : ℝ) :
    ∃ W : WitnessProfile K M, W.IsExact ∧ W.OutputsLogs lam G B := by
  refine ⟨exProfile K M lam G B, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro h D ω _ k c hk l hl1 hl2 v
    exact exact_values K M lam G B h D ω k hk hl1 hl2 v
  · intro h D ω _ k c hk n hkn i hi1 hi2 v
    exact exact_reading K M lam G B h D ω n k hk hkn hi1 hi2 v
  · intro h E hE z i l hl1 hl2 x
    exact exact_masses K M lam G B h E z (hK z)
      (hE _) i x hl1 hl2
  · intro h D ω _ c hc i hi y
    exact TR_out K M lam G B h D ω hi hc y

end Construction

end
end LTIntRelease.LTInt.Ch8
