/- Chapter 8, Section 8.7 of the paper: "Cost of Execution and Cost of Acquisition".
Definition 771, Lemma 772. -/
import LTIntRelease.Chapter08.Section07.Definitions

namespace LTIntRelease.LTInt.Ch8
noncomputable section
universe u v

/-! ### Definition 771. Saving at execution -/

namespace ExecutionWays
variable (W : ExecutionWays.{u})

/- Definition 771: `saving` in `Section07/Definitions.lean`. -/

end ExecutionWays

/-! ### Lemma 772. Comparison of two contributions along a common direction -/

/-- Lemma 772. `a` and `b` are the projections of the gradients of the contributions `f` and `g`
onto the space `T` of admissible changes; the difference of the derivatives of `f` and `g` in
the direction `a + b` equals `‖a‖² - ‖b‖²`. -/
theorem contrast_of_contributions {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (T : Submodule ℝ E) [T.HasOrthogonalProjection] (f g : E → ℝ) (θ gf gg : E)
    (hf : HasGradientAt f gf θ) (hg : HasGradientAt g gg θ) (a b : E)
    (ha : a = T.orthogonalProjection gf) (hb : b = T.orthogonalProjection gg) :
    fderiv ℝ f θ (a + b) - fderiv ℝ g θ (a + b) = ‖a‖ ^ 2 - ‖b‖ ^ 2 := by
  have ma : a ∈ T := ha ▸ (T.orthogonalProjection gf).2
  have mb : b ∈ T := hb ▸ (T.orthogonalProjection gg).2
  have key : ∀ (z p : E), p = T.orthogonalProjection z → ∀ w ∈ T,
      (inner z w : ℝ) = inner p w := by
    intro z p hp w hw
    have h := T.orthogonalProjection_inner_eq_zero z w hw
    rw [inner_sub_left, sub_eq_zero] at h
    rw [h, hp]
  rw [hf.hasFDerivAt.fderiv, hg.hasFDerivAt.fderiv, InnerProductSpace.toDual_apply,
    InnerProductSpace.toDual_apply, key gf a ha _ (T.add_mem ma mb),
    key gg b hb _ (T.add_mem ma mb), inner_add_right, inner_add_right,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_comm b a]
  ring

end
end LTIntRelease.LTInt.Ch8
