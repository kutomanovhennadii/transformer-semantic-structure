/- Formation and reuse of semantic structures.
Related numbered paper statements: 478. -/
import LTIntRelease.Chapter06.Core.LegacyFunctionalPatternBounds

namespace LTIntRelease.LTInt.P05

open Finset LTIntRelease.LTInt.P01R

open scoped BigOperators

noncomputable section

variable {Ω S X Y Z N : Type*} [Fintype Ω]
  [Fintype S] [DecidableEq S] [Fintype X] [DecidableEq X]
  [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z]
  [Fintype N] [DecidableEq N]

theorem pattern_joint_nll (μ : Ω → ℝ) (y : Ω → Y) (z : Ω → Z)
    (q : Z → Y → ℝ) :
    -(∑ w, μ w * Real.log (q (z w) (y w))) =
      ∑ t : Y × Z, -(prb μ (fun w => (y w,z w)) t) * Real.log (q t.2 t.1) := by
  rw [← Finset.sum_fiberwise univ (fun w => (y w,z w))
      (fun w => μ w * Real.log (q (z w) (y w))), ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro t _
  rw [neg_mul, prb_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro w hw
  rw [← (mem_filter.mp hw).2]

theorem pattern_entropy_le_nll (μ : Ω → ℝ) (hμ : ∀ w, 0 ≤ μ w)
    (y : Ω → Y) (z : Ω → Z) (q : Z → Y → ℝ)
    (pos : ∀ t a, 0 < q t a) (mass : ∀ t, ∑ a, q t a = 1) :
    conditionalEnt μ y z ≤ -(∑ w, μ w * Real.log (q (z w) (y w))) := by
  let p := prb μ (fun w => (y w,z w))
  let r := prb μ z
  have gibbs (t : Y × Z) :
      Real.negMulLog (p t) + p t * Real.log (r t.2) ≤
        -(p t) * Real.log (q t.2 t.1) + (r t.2*q t.2 t.1-p t) := by
    have hpr : p t ≤ r t.2 :=
      prb_le_of_imp μ hμ _ _ _ _ (fun w hw => congrArg Prod.snd hw)
    have hp : 0 ≤ p t := prb_nonneg μ hμ _ _
    have hq := pos t.2 t.1
    rcases hp.eq_or_lt with h|h
    · have hr := prb_nonneg μ hμ z t.2
      have hn := mul_nonneg hr hq.le
      simpa [Real.negMulLog, ← h, r] using hn
    have hr := h.trans_le hpr
    have H := Real.log_le_sub_one_of_pos (div_pos (mul_pos hr hq) h)
    rw [Real.log_div (mul_pos hr hq).ne' h.ne', Real.log_mul hr.ne' hq.ne'] at H
    have B := mul_le_mul_of_nonneg_left H h.le
    rw [mul_sub _ (_ / _) 1, mul_div_cancel₀ _ h.ne', mul_one] at B
    unfold Real.negMulLog
    linarith
  have hr : (∑ t : Y × Z, p t * Real.log (r t.2)) = -ent μ z := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    unfold ent
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro c _
    change (∑ x, p (x,c) * Real.log (r c)) = _
    rw [← Finset.sum_mul]
    simp [p, r, sum_prb_pair, Real.negMulLog]
  have hm : (∑ t : Y × Z, (r t.2*q t.2 t.1-p t)) = 0 := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro c _
    change (∑ x, (r c * q c x - p (x,c))) = 0
    rw [sum_sub_distrib, ← Finset.mul_sum, mass, mul_one]
    simp [p, r, sum_prb_pair]
  have H := Finset.sum_le_sum (s := univ) fun t _ => gibbs t
  rw [sum_add_distrib, hr, sum_add_distrib, hm, add_zero] at H
  rw [pattern_joint_nll, conditionalEnt, sub_eq_add_neg]
  exact H

/- Paper statement 478 (partial). -/
theorem pattern_actual_demand (μ : Ω → ℝ) (hμ : ∀ w, 0 ≤ μ w)
    (s : Ω → S) (y : Ω → Y) (z : Ω → Z) (x : Ω → X) (n : Ω → N)
    (hs : ∀ w v, x w = x v → n w = n v → s w = s v)
    (indep : CondIndep μ y (fun w => (z w,n w)) x)
    (q : Z × N → Y → ℝ) (pos : ∀ t a, 0 < q t a) (mass : ∀ t, ∑ a, q t a = 1) :
    let Δ := -(∑ w, μ w * Real.log (q (z w,n w) (y w))) - conditionalEnt μ y x
    cmi μ s y n - Δ ≤ cmi μ s z n := by
  dsimp only
  apply semantic_demand_risk_lower μ hμ s y z x n hs
  have H := pattern_entropy_le_nll μ hμ y (fun w => (z w,n w)) q pos mass
  have hi := (cmi_eq_zero_iff μ hμ y (fun w => (z w,n w)) x).mpr indep
  have h₁ : ent μ (fun w => ((z w,n w),x w)) = ent μ (fun w => (x w,z w,n w)) :=
    ent_congr μ (fun w v => by simp only [Prod.mk.injEq]; tauto)
  have h₂ : ent μ (fun w => (y w,(z w,n w),x w)) = ent μ (fun w => (y w,x w,z w,n w)) :=
    ent_congr μ (fun w v => by simp only [Prod.mk.injEq]; tauto)
  unfold cmi at hi
  rw [h₁,h₂] at hi
  unfold conditionalEnt at *
  linarith

end

end LTIntRelease.LTInt.P05

