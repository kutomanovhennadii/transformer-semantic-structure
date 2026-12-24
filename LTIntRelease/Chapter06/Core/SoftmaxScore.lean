/- Formation and reuse of semantic structures.
In the paper: Sections 6.1, 6.3.
Related paper statements: Corollary 563, Corollary 590. -/
import LTIntRelease.Chapter06.Core.Element

import Mathlib.Analysis.SpecialFunctions.ExpDeriv

import Mathlib.Analysis.SpecialFunctions.Log.Deriv

namespace LTIntRelease.LTInt.P05

open Finset

open scoped BigOperators

noncomputable section

section Softmax

variable {A : Type*} [Fintype A] [Nonempty A]

def expTotal (z : A → ℝ) : ℝ := ∑ a, Real.exp (z a)

theorem expTotal_pos (z : A → ℝ) : 0 < expTotal z := by
  unfold expTotal
  exact Finset.sum_pos (fun a _ => Real.exp_pos _) Finset.univ_nonempty

def softmaxLaw (z : A → ℝ) (a : A) : ℝ := Real.exp (z a) / expTotal z

/- Paper: Corollary 563 "Linear logits" (Section 6.1). -/
theorem softmaxLaw_normalized (z : A → ℝ) :
    (∀ a, 0 < softmaxLaw z a) ∧ ∑ a, softmaxLaw z a = 1 := by
  constructor
  · intro a
    exact div_pos (Real.exp_pos _) (expTotal_pos z)
  · unfold softmaxLaw
    rw [← Finset.sum_div]
    change expTotal z / expTotal z = 1
    exact div_self (expTotal_pos z).ne'

theorem softmax_log_loss (p z : A → ℝ) (hp : ∑ a, p a = 1) :
    LTIntRelease.LTInt.P04.crossEntropy p (softmaxLaw z) =
      Real.log (expTotal z) - ∑ a, p a * z a := by
  unfold LTIntRelease.LTInt.P04.crossEntropy
  have he : ∀ a, p a * (-Real.log (softmaxLaw z a)) =
      p a * Real.log (expTotal z) - p a * z a := by
    intro a
    unfold softmaxLaw
    rw [Real.log_div (Real.exp_pos _).ne' (expTotal_pos z).ne', Real.log_exp]
    ring
  simp_rw [he]
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hp, one_mul]

-- Derive the score on an arbitrary differentiable logit curve, not from an
-- assumed softmax Jacobian. Works also for a one-symbol vocabulary.

/- Paper: Corollary 563 "Linear logits" (Section 6.1). -/
theorem logSoftmax_loss_derivative (p : A → ℝ) (hp : ∑ a, p a = 1)
    (z : ℝ → A → ℝ) (dz : A → ℝ) (t : ℝ)
    (hz : ∀ a, HasDerivAt (fun u => z u a) (dz a) t) :
    HasDerivAt (fun u => LTIntRelease.LTInt.P04.crossEntropy p (softmaxLaw (z u)))
      (∑ a, (softmaxLaw (z t) a - p a) * dz a) t := by
  have he : HasDerivAt (fun u => expTotal (z u))
      (∑ a, Real.exp (z t a) * dz a) t := by
    unfold expTotal
    exact HasDerivAt.sum (fun a _ => (hz a).exp)
  have hl := he.log (expTotal_pos (z t)).ne'
  have hpz : HasDerivAt (fun u => ∑ a, p a * z u a)
      (∑ a, p a * dz a) t :=
    HasDerivAt.sum (fun a _ => (hz a).const_mul (p a))
  have H := hl.sub hpz
  have hfun : (fun u => LTIntRelease.LTInt.P04.crossEntropy p (softmaxLaw (z u))) =
      fun u => Real.log (expTotal (z u)) - ∑ a, p a * z u a := by
    funext u
    exact softmax_log_loss p (z u) hp
  rw [hfun]
  convert H using 1
  simp only [sub_mul, Finset.sum_sub_distrib, Finset.sum_div]
  apply congrArg (fun b : ℝ => b - ∑ a, p a * dz a)
  apply Finset.sum_congr rfl
  intro a ha
  unfold softmaxLaw
  ring

end Softmax

section AffineHead

variable {A I : Type*} [Fintype A] [Nonempty A] [Fintype I]

def headLogits (W : A → I → ℝ) (b : A → ℝ) (h : I → ℝ) (a : A) : ℝ :=
  b a + ∑ i, W a i * h i

theorem head_logit_state_curve (W : A → I → ℝ) (b : A → ℝ)
    (h : ℝ → I → ℝ) (v : I → ℝ) (t : ℝ)
    (hd : ∀ i, HasDerivAt (fun u => h u i) (v i) t) (a : A) :
    HasDerivAt (fun u => headLogits W b (h u) a)
      (∑ i, W a i * v i) t := by
  unfold headLogits
  exact (HasDerivAt.sum (fun i _ => (hd i).const_mul (W a i))).const_add (b a)

theorem head_logit_weight_curve (W : ℝ → A → I → ℝ) (b : ℝ → A → ℝ)
    (h : I → ℝ) (dW : A → I → ℝ) (db : A → ℝ) (t : ℝ)
    (hw : ∀ a i, HasDerivAt (fun u => W u a i) (dW a i) t)
    (hb : ∀ a, HasDerivAt (fun u => b u a) (db a) t) (a : A) :
    HasDerivAt (fun u => headLogits (W u) (b u) h a)
      (db a + ∑ i, dW a i * h i) t := by
  unfold headLogits
  exact (hb a).add (HasDerivAt.sum (fun i _ => (hw a i).mul_const (h i)))

theorem state_score_pairing (p q : A → ℝ) (W : A → I → ℝ) (v : I → ℝ) :
    (∑ a, (q a - p a) * ∑ i, W a i * v i) =
      ∑ i, (∑ a, W a i * (q a - p a)) * v i := by
  calc
    _ = ∑ a, ∑ i, (q a - p a) * (W a i * v i) := by
      simp only [Finset.mul_sum]
    _ = ∑ i, ∑ a, (q a - p a) * (W a i * v i) := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro a ha
      ring

-- Exact affine head state score in every direction. The vector on the right
-- is W^T(q-p), not just a scalar surrogate for it.

/- Paper: Corollary 563 "Linear logits" (Section 6.1). -/
theorem affine_head_state_score (p : A → ℝ) (hp : ∑ a, p a = 1)
    (W : A → I → ℝ) (b : A → ℝ) (h : ℝ → I → ℝ) (v : I → ℝ)
    (t : ℝ) (hd : ∀ i, HasDerivAt (fun u => h u i) (v i) t) :
    HasDerivAt (fun u => LTIntRelease.LTInt.P04.crossEntropy p
        (softmaxLaw (headLogits W b (h u))))
      (∑ i, (∑ a, W a i *
        (softmaxLaw (headLogits W b (h t)) a - p a)) * v i) t := by
  rw [← state_score_pairing p (softmaxLaw (headLogits W b (h t))) W v]
  exact logSoftmax_loss_derivative p hp (fun u => headLogits W b (h u))
    (fun a => ∑ i, W a i * v i) t (head_logit_state_curve W b h v t hd)

theorem affine_head_parameter_score (p : A → ℝ) (hp : ∑ a, p a = 1)
    (W : ℝ → A → I → ℝ) (b : ℝ → A → ℝ) (h : I → ℝ)
    (dW : A → I → ℝ) (db : A → ℝ) (t : ℝ)
    (hw : ∀ a i, HasDerivAt (fun u => W u a i) (dW a i) t)
    (hb : ∀ a, HasDerivAt (fun u => b u a) (db a) t) :
    HasDerivAt (fun u => LTIntRelease.LTInt.P04.crossEntropy p
        (softmaxLaw (headLogits (W u) (b u) h)))
      (∑ a, (softmaxLaw (headLogits (W t) (b t) h) a - p a) *
        (db a + ∑ i, dW a i * h i)) t := by
  exact logSoftmax_loss_derivative p hp
    (fun u => headLogits (W u) (b u) h)
    (fun a => db a + ∑ i, dW a i * h i) t
    (head_logit_weight_curve W b h dW db t hw hb)

end AffineHead

section Moment

variable {X S A I : Type*} [Fintype X] [Fintype S] [DecidableEq S]
  [Fintype A] [Fintype I]

-- The coordinate score equations for W and b are used jointly. Mere
-- W^T times the residual being zero is not sufficient for full equality.

/- Paper: Corollary 590 "Mean prediction by value" (Section 6.3). -/
theorem affine_indicator_moment_match (w : X → ℝ) (p q : X → A → ℝ)
    (h : X → I → ℝ) (indicator : X → ℝ) (c : I → ℝ) (c0 : ℝ)
    (hrep : ∀ x, indicator x = c0 + ∑ i, c i * h x i)
    (hb : ∀ a, ∑ x, w x * (q x a - p x a) = 0)
    (hW : ∀ a i, ∑ x, w x * (q x a - p x a) * h x i = 0) :
    ∀ a, ∑ x, w x * (q x a - p x a) * indicator x = 0 := by
  intro a
  let d : X → ℝ := fun x => w x * (q x a - p x a)
  change ∑ x, d x * indicator x = 0
  have hcalc : (∑ x, d x * indicator x) =
      c0 * (∑ x, d x) + ∑ i, c i * (∑ x, d x * h x i) := by
    calc
      _ = ∑ x, (c0 * d x + ∑ i, c i * (d x * h x i)) := by
        apply Finset.sum_congr rfl
        intro x hx
        rw [hrep, mul_add, Finset.mul_sum]
        congr 1
        · ring
        · apply Finset.sum_congr rfl
          intro i hi
          ring
      _ = _ := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_comm]
        congr 1
        apply Finset.sum_congr rfl
        intro i hi
        rw [Finset.mul_sum]
  rw [hcalc]
  simp [d, hb, hW]

-- Indicator defined on all Ξ by an Option tag: none = outside Z.
-- This prevents replacing a whole-risk balance by stationarity on Z alone.

theorem zone_class_mean_match (w : X → ℝ) (p q : X → A → ℝ)
    (tag : X → Option S) (s : S) (h : X → I → ℝ)
    (c : I → ℝ) (c0 : ℝ)
    (hrep : ∀ x, (if tag x = some s then (1:ℝ) else 0) =
      c0 + ∑ i, c i * h x i)
    (hb : ∀ a, ∑ x, w x * (q x a - p x a) = 0)
    (hW : ∀ a i, ∑ x, w x * (q x a - p x a) * h x i = 0) :
    ∀ a, classMean tag w (fun x => q x a) (some s) =
      classMean tag w (fun x => p x a) (some s) := by
  intro a
  have H := affine_indicator_moment_match w p q h
    (fun x => if tag x = some s then (1:ℝ) else 0) c c0 hrep hb hW a
  have hz : classSum tag (fun x => w x * q x a) (some s) =
      classSum tag (fun x => w x * p x a) (some s) := by
    apply sub_eq_zero.mp
    unfold classSum
    rw [← Finset.sum_sub_distrib]
    have he : ∀ x, (if tag x = some s then w x * q x a else 0) -
        (if tag x = some s then w x * p x a else 0) =
        w x * (q x a - p x a) * (if tag x = some s then 1 else 0) := by
      intro x
      by_cases hs : tag x = some s <;> simp [hs] <;> ring
    simp_rw [he]
    exact H
  unfold classMean
  rw [hz]

end Moment

end

end LTIntRelease.LTInt.P05

