/- Formation and reuse of semantic structures.
Related numbered paper statements: 352, 356, 391, 477. -/
import LTIntRelease.Chapter06.Core.ActualLiveBudget

namespace LTIntRelease.LTInt.P05

open Finset Set

open scoped BigOperators RealInnerProductSpace InnerProductSpace

noncomputable section

section ConditionalUse

variable {E H : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/- Paper statements 352 (partial), 391 (partial). -/
def directedUse (y deleted : H) : ℝ :=
  ‖y‖-⟪‖y‖⁻¹ • y,deleted⟫_ℝ

/- Paper statement 477 (partial). -/
theorem directed_use_positive_of_budget (y deleted : H) (beta : ℝ)
    (hb : ‖deleted‖≤beta) (hg : beta<‖y‖) :
    0<‖y‖ ∧ ‖y‖-beta≤directedUse y deleted ∧ 0<directedUse y deleted := by
  have hy : 0<‖y‖ := ((norm_nonneg deleted).trans hb).trans_lt hg
  have hd := deletion_score_lower y deleted hy
  exact ⟨hy,by unfold directedUse; linarith,by unfold directedUse; linarith⟩

/- Paper statements 352 (partial), 477 (partial). -/
theorem directed_use_half_gap (y deleted : H) (beta : ℝ)
    (hb : ‖deleted‖≤beta) (hg : 2*beta<‖y‖) :
    ‖y‖/2<directedUse y deleted := by
  have hy : 0<‖y‖ := by linarith [norm_nonneg deleted]
  have hd := deletion_score_lower y deleted hy
  unfold directedUse
  linarith

/- Paper statement 356 (partial). -/
theorem two_boundary_certificate (b bminus : E) (y lb rem target : H)
    (e beta D ell : ℝ) (hdecomp : y=lb+rem)
    (he : ‖y-target‖≤e) (hbeta : ‖bminus‖≤beta)
    (hD : ‖rem‖≤D) (hell : 0≤ell) (hlin : ‖lb‖≤ell*‖b‖)
    (hgap : D+ell*beta<‖target‖-e) :
    0<ell ∧ 0<‖b‖ ∧
    (‖target‖-e-D)/ell≤‖b‖ ∧
    beta<(‖target‖-e-D)/ell ∧
    (‖target‖-e-D)/ell-beta≤directedUse b bminus ∧
    0<directedUse b bminus ∧ ‖lb-target‖≤e+D := by
  have hbeta0 : 0≤beta := (norm_nonneg _).trans hbeta
  have ht := value_norm_lower target y
  rw [norm_sub_rev] at ht
  have htri := norm_add_le lb rem
  rw [← hdecomp] at htri
  have hp : 0<ell*‖b‖ := by linarith [mul_nonneg hell hbeta0]
  have hep : 0<ell := by
    by_contra hn
    exact (not_lt_of_ge
      (mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hn) (norm_nonneg _))) hp
  have hb : 0<‖b‖ := by
    by_contra hn
    exact (not_lt_of_ge
      (mul_nonpos_of_nonneg_of_nonpos hell (le_of_not_gt hn))) hp
  have hlow : (‖target‖-e-D)/ell≤‖b‖ := by
    apply (div_le_iff₀ hep).mpr
    rw [mul_comm]
    linarith
  have hstrict : beta<(‖target‖-e-D)/ell := by
    apply (lt_div_iff₀ hep).mpr
    rw [mul_comm]
    linarith
  have hu := deletion_score_lower b bminus hb
  have hmatch : ‖lb-target‖≤e+D := by
    have hx : lb-target=(y-target)+(-rem) := by rw [hdecomp]; abel
    rw [hx]
    exact (norm_add_le _ _).trans (by rw [norm_neg]; linarith)
  exact ⟨hep,hb,hlow,hstrict,by unfold directedUse; linarith,
    by unfold directedUse; linarith,hmatch⟩

def actualSecant (v : E) (y r : H) : ℝ := ‖y-r‖/‖v‖

/- Paper statement 356 (partial). -/
theorem actual_secant_product (v : E) (y r : H)
    (hzero : v=0→y=r) :
    actualSecant v y r*‖v‖=‖y-r‖ := by
  by_cases hv : v=0
  · simp [actualSecant,hv,hzero hv]
  · unfold actualSecant
    exact div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hv)

theorem actual_secant_nonneg (v : E) (y r : H) :
    0≤actualSecant v y r := div_nonneg (norm_nonneg _) (norm_nonneg _)

theorem nonlinear_suffix_zero_case (v : E) (y r : H)
    (hzero : v=0→y=r) (hl : actualSecant v y r=0) :
    y=r := by
  have he := actual_secant_product v y r hzero
  rw [hl,zero_mul] at he
  exact sub_eq_zero.mp (norm_eq_zero.mp he.symm)

theorem nonlinear_suffix_lower (v : E) (y r target : H)
    (e : ℝ) (hzero : v=0→y=r)
    (he : ‖y-target‖≤e) (hl : 0<actualSecant v y r) :
    (‖y‖-‖r‖)/actualSecant v y r≤‖v‖ ∧
    (‖target‖-e-‖r‖)/actualSecant v y r≤‖v‖ := by
  have ht := norm_add_le (y-r) r
  rw [sub_add_cancel] at ht
  have heq := actual_secant_product v y r hzero
  have htarget := value_norm_lower target y
  rw [norm_sub_rev] at htarget
  constructor <;> apply (div_le_iff₀ hl).mpr <;> rw [mul_comm] <;> linarith

/- Paper statement 356 (partial). -/
theorem nonlinear_suffix_use (v vminus : E) (y r target : H)
    (e beta : ℝ) (hzero : v=0→y=r)
    (he : ‖y-target‖≤e) (hb : ‖vminus‖≤beta)
    (hgap : actualSecant v y r*beta+‖r‖<‖target‖-e) :
    0<actualSecant v y r ∧ 0<‖v‖ ∧
    (‖target‖-e-‖r‖)/actualSecant v y r≤‖v‖ ∧
    (‖target‖-e-‖r‖)/actualSecant v y r-beta≤directedUse v vminus ∧
    0<directedUse v vminus ∧
    ‖target‖-e-‖r‖≤directedUse y r ∧ 0<directedUse y r ∧
    ‖y-r-target‖≤e+‖r‖ := by
  have hb0 := (norm_nonneg vminus).trans hb
  have hl0 := actual_secant_nonneg v y r
  have hpositive : ‖r‖<‖target‖-e := by linarith [mul_nonneg hl0 hb0]
  have ht := value_norm_lower target y
  rw [norm_sub_rev] at ht
  have hy : 0<‖y‖ := by linarith [norm_nonneg r]
  have hl : 0<actualSecant v y r := by
    by_contra hn
    have h0 := le_antisymm (le_of_not_gt hn) hl0
    have heq := nonlinear_suffix_zero_case v y r hzero h0
    rw [heq] at ht he
    linarith
  have hv := (nonlinear_suffix_lower v y r target e hzero he hl).2
  have hs : beta<(‖target‖-e-‖r‖)/actualSecant v y r := by
    apply (lt_div_iff₀ hl).mpr
    rw [mul_comm]
    linarith
  have hu := directed_use_positive_of_budget v vminus beta hb (hs.trans_le hv)
  have hj := regeneration_gap y r target hy e ‖r‖ he le_rfl
  have hm : ‖y-r-target‖≤e+‖r‖ := by
    have h : y-r-target=(y-target)+(-r) := by abel
    rw [h]
    exact (norm_add_le _ _).trans (by rw [norm_neg]; linarith)
  exact ⟨hl,hu.1,hv,by linarith [hu.2.1],hu.2.2,hj,by unfold directedUse; linarith,hm⟩

/- Paper statement 356 (partial). -/
theorem nonlinear_suffix_half_gap (v vminus : E) (y r target : H)
    (e beta : ℝ) (hzero : v=0→y=r)
    (he : ‖y-target‖≤e) (hb : ‖vminus‖≤beta)
    (hgap : actualSecant v y r*(2*beta)+‖r‖<‖target‖-e) :
    ‖v‖/2<directedUse v vminus := by
  have h := nonlinear_suffix_use v vminus y r target e beta hzero he hb
    (by nlinarith [mul_nonneg (actual_secant_nonneg v y r) ((norm_nonneg vminus).trans hb)])
  have hs : 2*beta<(‖target‖-e-‖r‖)/actualSecant v y r := by
    apply (lt_div_iff₀ h.1).mpr
    nlinarith
  exact directed_use_half_gap v vminus beta hb (hs.trans_le h.2.2.1)

end ConditionalUse

section AdditiveWrites

variable {I H : Type*} [Fintype I]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

-- The positive write need not itself be the first
-- non-affine formation event.

end AdditiveWrites

end

end LTIntRelease.LTInt.P05

