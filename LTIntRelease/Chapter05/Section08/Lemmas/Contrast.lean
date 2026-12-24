/- Auxiliary lemmas for the proofs of Section 5.8 of the paper. They are not statements of the paper;
the statements are in `Section08.lean`. -/
import LTIntRelease.Chapter05.Section08.Lemmas

namespace LTIntRelease.LTInt.Ch5
open scoped InnerProductSpace
open Finset P04
open LTIntRelease.LTabs.A11.ParameterProfile (Theta)
noncomputable section

/-- The contrast of a table of changed logits that is `β τ` on the response `a` and zero on the others. -/
theorem tauMean_gap {O : Type} [DecidableEq O] {a b : O} (hab : a ≠ b) {c : ℝ} (hc : 0 < c) (β : ℝ) :
    (tauMean fun s => gap a b c fun o => if o = a then β * tau s * c else 0) = β := by
  have h : ∀ s, (gap a b c fun o => if o = a then β * tau s * c else 0) = β * tau s := fun s => by
    show ((if a = a then β * tau s * c else 0) - (if b = a then β * tau s * c else 0)) / c = _
    rw [if_pos rfl, if_neg (Ne.symm hab), sub_zero, mul_div_cancel_right₀ _ hc.ne']
  simp only [h]
  exact tauMean_const_mul β

theorem tauMean_zero {O : Type} (a b : O) (c : ℝ) :
    (tauMean fun _ => gap a b c fun _ => 0) = 0 := by
  simp [tauMean, gap]

end
end LTIntRelease.LTInt.Ch5
