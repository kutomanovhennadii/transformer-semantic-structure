/- Training risk and causal use.
In the paper: Sections 5.2, 5.3, 5.4, 5.5, 8.2, 8.4, 8.5, 8.10; Appendix G.4.
Related paper statements: Theorem 456, Theorem 462, Proposition 464, Theorem 470, Theorem 480,
  Theorem 499, Theorem 747, Corollary 748, Theorem 758, Theorem 760, Theorem 783, Remark 832. -/
import LTIntRelease.Chapter02.Revised.Ladder
import Mathlib.InformationTheory.KullbackLeibler.KLFun

/-! Finite information estimates for chapter 5 of the paper.
No assumed Pinsker inequality: use the scalar KL function and weighted Cauchy–Schwarz. -/
namespace LTIntRelease.LTInt.P04
noncomputable section
open Finset Set
open InformationTheory

private def gap (x : ℝ) : ℝ :=
  klFun x - (3/2) * (x - 4 + 9 * (x+2)⁻¹)
private def gap1 (x : ℝ) : ℝ :=
  Real.log x - (3/2) * (1 - 9 * ((x+2)⁻¹)^2)
private def gap2 (x : ℝ) : ℝ := 1/x - 27/(x+2)^3

private theorem gap_cont : ContinuousOn gap (Ici 0) := by
  have hi : ContinuousOn (fun x : ℝ => (x+2)⁻¹) (Ici 0) :=
    (continuous_id.add continuous_const).continuousOn.inv₀
      (fun x hx => by have : 0 ≤ x := hx; change x + 2 ≠ 0; linarith)
  unfold gap
  exact continuous_klFun.continuousOn.sub
    (continuousOn_const.mul
      ((continuous_id.continuousOn.sub continuousOn_const).add
        (continuousOn_const.mul hi)))

private theorem gap_deriv {x : ℝ} (hx : 0 < x) : HasDerivAt gap (gap1 x) x := by
  have h2 : x+2 ≠ 0 := by linarith
  have hI : HasDerivAt (fun t : ℝ => t) 1 x := hasDerivAt_id x
  have hi : HasDerivAt (fun t : ℝ => (t+2)⁻¹) (-1/(x+2)^2) x :=
    (hI.add_const (2:ℝ)).inv h2
  have hd := (hasDerivAt_klFun hx.ne').sub
    (((hI.sub_const (4:ℝ)).add (hi.const_mul (9:ℝ))).const_mul (3/2:ℝ))
  have he : gap1 x = Real.log x - (3/2) * (1 + 9 * (-1/(x+2)^2)) := by
    unfold gap1
    field_simp [h2] <;> ring
  rw [he]
  exact hd

private theorem gap1_deriv {x : ℝ} (hx : 0 < x) : HasDerivAt gap1 (gap2 x) x := by
  have h2 : x+2 ≠ 0 := by linarith
  have hI : HasDerivAt (fun t : ℝ => t) 1 x := hasDerivAt_id x
  have hi : HasDerivAt (fun t : ℝ => (t+2)⁻¹) (-1/(x+2)^2) x :=
    (hI.add_const (2:ℝ)).inv h2
  have hd := (Real.hasDerivAt_log hx.ne').sub
    (((hasDerivAt_const x (1:ℝ)).sub ((hi.pow 2).const_mul (9:ℝ))).const_mul
      (3/2:ℝ))
  have he : gap2 x = x⁻¹ - (3/2) * (0 - 9 * ((2:ℝ) * (x+2)⁻¹ ^ (2-1) * (-1/(x+2)^2))) := by
    unfold gap2
    norm_num
    field_simp [hx.ne', h2] <;> ring
  rw [he]
  exact hd

private theorem gap2_nonneg {x : ℝ} (hx : 0 < x) : 0 ≤ gap2 x := by
  have h2 : 0 < x+2 := by linarith
  have hpoly : 0 ≤ (x+2)^3 - 27*x := by
    have h := mul_nonneg (sq_nonneg (x-1)) (show 0 ≤ x+8 by linarith)
    nlinarith
  unfold gap2
  have heq : 1/x - 27/(x+2)^3 = ((x+2)^3-27*x)/(x*(x+2)^3) := by
    field_simp [hx.ne', h2.ne'] <;> ring
  rw [heq]
  exact div_nonneg hpoly (by positivity)

private theorem gap_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ gap x := by
  have hc : ConvexOn ℝ (Ici 0) gap := by
    apply convexOn_of_hasDerivWithinAt2_nonneg (f' := gap1) (f'' := gap2)
      (convex_Ici 0) gap_cont
    · intro y hy
      have hy' : 0 < y := by simpa using hy
      exact (gap_deriv hy').hasDerivWithinAt
    · intro y hy
      have hy' : 0 < y := by simpa using hy
      exact (gap1_deriv hy').hasDerivWithinAt
    · intro y hy
      exact gap2_nonneg (by simpa using hy)
  have hd : HasDerivAt gap 0 1 := by
    have h := gap_deriv (x := 1) (by norm_num)
    have hh : gap1 1 = 0 := by norm_num [gap1]
    rwa [hh] at h
  have hm := hc.isMinOn_of_rightDeriv_eq_zero (x := 1) (by simp)
    (hd.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ioi 1))
  have hzero : gap 1 = 0 := by norm_num [gap, klFun]
  rw [← hzero]
  exact hm hx

/-- A standard rational scalar lower bound, sufficient for sharp finite Pinsker. -/
theorem klFun_rational_lower {x : ℝ} (hx : 0 ≤ x) :
    3*(x-1)^2/(2*(x+2)) ≤ klFun x := by
  have h2 : x+2 ≠ 0 := by linarith
  have h := gap_nonneg hx
  unfold gap at h
  have he : (3/2)*(x-4+9*(x+2)⁻¹) = 3*(x-1)^2/(2*(x+2)) := by
    field_simp [h2] <;> ring
  linarith

section Finite
variable {W S : Type*} [Fintype W] [Fintype S]

/- Paper: Theorem 456 "Recognition hierarchy" (Section 5.2);
   Theorem 462 "Two components of the error" (Section 5.3). -/
/-- With positive q, this equals ordinary KL for normalized laws, including p=0. -/
def finiteKL (p q : W → ℝ) : ℝ := ∑ w, q w * klFun (p w / q w)

def totalVariation (p q : W → ℝ) : ℝ := (∑ w, |p w-q w|)/2

theorem totalVariation_nonneg (p q : W → ℝ) : 0 ≤ totalVariation p q := by
  unfold totalVariation
  positivity

/- Paper: Theorem 747 "Correspondence of observable responses" (Section 8.2);
   Theorem 758 "Existence and learning of the operations of the full signature" (Section 8.4). -/
theorem finiteKL_eq_log (p q : W → ℝ) (hq : ∀ w, 0 < q w)
    (hm : ∑ w, p w = ∑ w, q w) :
    finiteKL p q = ∑ w, p w * (Real.log (p w) - Real.log (q w)) := by
  unfold finiteKL
  calc
    _ = ∑ w, (p w * (Real.log (p w) - Real.log (q w)) + q w - p w) := by
      apply Finset.sum_congr rfl
      intro w _
      by_cases h0 : p w = 0
      · simp [h0, klFun]
      · rw [klFun_apply, Real.log_div h0 (hq w).ne']
        field_simp [(hq w).ne'] <;> ring
    _ = _ := by rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, hm]; ring

private theorem perspective_lower {p q : ℝ} (hp : 0 ≤ p) (hq : 0 < q) :
    (p-q)^2/(2*((p+2*q)/3)) ≤ q*klFun (p/q) := by
  have h := mul_le_mul_of_nonneg_left (klFun_rational_lower (div_nonneg hp hq.le)) hq.le
  have h2 : p/q+2 ≠ 0 := ne_of_gt (by positivity)
  have h3 : p+2*q ≠ 0 := ne_of_gt (by positivity)
  have he : q * (3*(p/q-1)^2/(2*(p/q+2))) = (p-q)^2/(2*((p+2*q)/3)) := by
    field_simp [hq.ne', h2, h3] <;> ring
  rwa [he] at h

/- Paper: Theorem 456 "Recognition hierarchy" (Section 5.2);
   Proposition 464 "Sufficient boundary" (Section 5.3);
   Theorem 470 "Expected risk and consistency of functional responses" (Section 5.3);
   Theorem 480 "Distinguishing sets of ports" (Section 5.4);
   Theorem 499 "Natural joint contrast" (Section 5.5);
   Theorem 747 "Correspondence of observable responses" (Section 8.2);
   Corollary 748 "Distinguishability at nonzero risk" (Section 8.2);
   Theorem 760 "Autoregressive correspondence" (Section 8.5);
   Theorem 783 "General quantitative bound of the functional error" (Section 8.10);
   Remark 832 "Passing from the error of the law to the logits" (Appendix G.4). -/
/-- Pinsker, exact convention TV=L1/2, for finite probability laws and q>0. -/
theorem finite_pinsker (p q : W → ℝ)
    (hp : ∀ w, 0 ≤ p w) (hq : ∀ w, 0 < q w)
    (hp1 : ∑ w, p w = 1) (hq1 : ∑ w, q w = 1) :
    2 * (totalVariation p q)^2 ≤ finiteKL p q := by
  let g : W → ℝ := fun w => (p w+2*q w)/3
  have hg : ∀ w, 0 < g w := fun w => by dsimp [g]; have := hp w; have := hq w; positivity
  have hg1 : ∑ w, g w = 1 := by
    dsimp [g]
    rw [← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum, hp1, hq1]
    norm_num
  have hc := Finset.sq_sum_div_le_sum_sq_div univ (fun w : W => |p w-q w|)
    (g := g) (fun w _ => hg w)
  rw [hg1, div_one] at hc
  simp_rw [sq_abs] at hc
  have hlow : (∑ w, (p w-q w)^2/(2*g w)) ≤ finiteKL p q :=
    Finset.sum_le_sum (fun w _ => perspective_lower (hp w) (hq w))
  have hhalf : (∑ w, (p w-q w)^2/(2*g w)) =
      (∑ w, (p w-q w)^2/g w)/2 := by
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro w _
    ring
  rw [hhalf] at hlow
  unfold totalVariation
  nlinarith

/- Paper: Theorem 758 "Existence and learning of the operations of the full signature" (Section 8.4);
   Theorem 760 "Autoregressive correspondence" (Section 8.5). -/
/-- Stochastic interpretation contracts TV; it need not be deterministic. -/
theorem interpreted_tv_contract (κ : W → S → ℝ) (p q : W → ℝ)
    (hn : ∀ w s, 0 ≤ κ w s) (h1 : ∀ w, ∑ s, κ w s = 1) :
    totalVariation (P01R.interpreted κ p) (P01R.interpreted κ q) ≤
      totalVariation p q := by
  unfold totalVariation P01R.interpreted
  apply div_le_div_of_nonneg_right _ (by norm_num)
  calc
    (∑ s, |(∑ w, p w*κ w s)-(∑ w, q w*κ w s)|)
        ≤ ∑ s, ∑ w, |p w-q w| *κ w s := by
      apply Finset.sum_le_sum
      intro s _
      rw [← Finset.sum_sub_distrib]
      simp_rw [← sub_mul]
      calc
        |∑ w, (p w-q w)*κ w s| ≤ ∑ w, |(p w-q w)*κ w s| :=
          Finset.abs_sum_le_sum_abs _ _
        _ = _ := by
          apply Finset.sum_congr rfl
          intro w _
          rw [abs_mul, abs_of_nonneg (hn w s)]
    _ = _ := by
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum, h1, mul_one]

/-- The difference of probabilities of any event is bounded by TV. -/
theorem event_diff_le_tv (p q : W → ℝ) (s : Finset W)
    (hm : ∑ w, p w = ∑ w, q w) :
    |∑ w ∈ s, (p w-q w)| ≤ totalVariation p q := by
  classical
  let d : W → ℝ := fun w => p w-q w
  have hz : ∑ w, d w = 0 := by dsimp [d]; rw [Finset.sum_sub_distrib, hm, sub_self]
  have hsplit : (∑ w ∈ univ \ s, d w) + (∑ w ∈ s, d w) = 0 := by
    rw [Finset.sum_sdiff (subset_univ s), hz]
  have hcomp : (∑ w ∈ univ \ s, d w) = -(∑ w ∈ s, d w) := by linarith
  have hA := Finset.abs_sum_le_sum_abs d s
  have hB := Finset.abs_sum_le_sum_abs d (univ \ s)
  rw [hcomp, abs_neg] at hB
  have hsplitAbs : (∑ w ∈ univ \ s, |d w|) + (∑ w ∈ s, |d w|) =
      ∑ w, |d w| := Finset.sum_sdiff (subset_univ s)
  change |∑ w ∈ s, d w| ≤ (∑ w, |d w|)/2
  linarith

/-- The quantitative part of L; chain rule is provided separately by the tree theorem.
The equality hDelta is the explicit proved bridge, not a new learning assumption. -/
theorem ladder_price (p q : W → ℝ) (κ : W → S → ℝ)
    (hp : ∀ w, 0 ≤ p w) (hq : ∀ w, 0 < q w)
    (hp1 : ∑ w, p w = 1) (hq1 : ∑ w, q w = 1)
    (hn : ∀ w s, 0 ≤ κ w s) (h1 : ∀ w, ∑ s, κ w s = 1)
    {mass Δ : ℝ} (hm : 0 < mass) (hDelta : Δ = mass * finiteKL p q) :
    2*mass*(totalVariation (P01R.interpreted κ p) (P01R.interpreted κ q))^2 ≤ Δ := by
  have hc := interpreted_tv_contract κ p q hn h1
  have hnn := totalVariation_nonneg (P01R.interpreted κ p) (P01R.interpreted κ q)
  have hpins := finite_pinsker p q hp hq hp1 hq1
  have hsq : (totalVariation (P01R.interpreted κ p) (P01R.interpreted κ q))^2 ≤
      (totalVariation p q)^2 := by nlinarith [totalVariation_nonneg p q]
  rw [hDelta]
  calc
    _ ≤ mass * (2*(totalVariation p q)^2) := by
      have := mul_le_mul_of_nonneg_left hsq (show 0 ≤ 2*mass by positivity)
      nlinarith
    _ ≤ _ := mul_le_mul_of_nonneg_left hpins hm.le

theorem ladder_sqrt_bound (t Δ mass : ℝ) (ht : 0 ≤ t) (hm : 0 < mass)
    (h : 2*mass*t^2 ≤ Δ) : t ≤ Real.sqrt (Δ/(2*mass)) := by
  have hs : t^2 ≤ Δ/(2*mass) := by
    apply (le_div_iff₀ (show 0 < 2*mass by positivity)).2
    nlinarith
  have hd : 0 ≤ Δ/(2*mass) := (sq_nonneg t).trans hs
  have hsq := Real.sq_sqrt hd
  nlinarith [Real.sqrt_nonneg (Δ/(2*mass))]

end Finite
end
end LTIntRelease.LTInt.P04
