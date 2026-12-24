/- Formation and reuse of semantic structures.
In the paper: Appendix G.5.
Related paper statements: Proposition 842. -/
import LTIntRelease.Chapter06.Core.LegacyRobustTranscript

import Mathlib.Analysis.Calculus.MeanValue

namespace LTIntRelease.LTInt.P05

open Finset Set LTIntRelease.LTInt.P01R

open scoped BigOperators

noncomputable section

def indexLogLoss (s : ℝ) : ℝ := Real.log (1+Real.exp s)-(3/4)*s

theorem indexLogLoss_derivative (s : ℝ) :
    HasDerivAt indexLogLoss (Real.exp s/(1+Real.exp s)-3/4) s := by
  have h := ((Real.hasDerivAt_exp s).const_add 1).log
    (show (1:ℝ)+Real.exp s≠0 by positivity)
  simpa [indexLogLoss] using h.sub ((hasDerivAt_id s).const_mul (3/4:ℝ))

theorem indexLogLoss_left : StrictAntiOn indexLogLoss (Iic (Real.log 3)) := by
  apply strictAntiOn_of_deriv_neg (convex_Iic _)
  · exact fun s _=>(indexLogLoss_derivative s).continuousAt.continuousWithinAt
  · intro s hs
    rw [(indexLogLoss_derivative s).deriv]
    have h : s<Real.log 3 := by simpa using hs
    have h' := Real.exp_lt_exp.mpr h
    rw [Real.exp_log (by norm_num : (0:ℝ)<3)] at h'
    have hp : 0<1+Real.exp s := by positivity
    apply sub_neg.mpr
    apply (div_lt_iff₀ hp).mpr
    linarith

theorem indexLogLoss_right : StrictMonoOn indexLogLoss (Ici (Real.log 3)) := by
  apply strictMonoOn_of_deriv_pos (convex_Ici _)
  · exact fun s _=>(indexLogLoss_derivative s).continuousAt.continuousWithinAt
  · intro s hs
    rw [(indexLogLoss_derivative s).deriv]
    have h : Real.log 3<s := by simpa using hs
    have h' := Real.exp_lt_exp.mpr h
    rw [Real.exp_log (by norm_num : (0:ℝ)<3)] at h'
    have hp : 0<1+Real.exp s := by positivity
    apply sub_pos.mpr
    apply (lt_div_iff₀ hp).mpr
    linarith

def indexMarginPrice (gamma : ℝ) : ℝ :=
  indexLogLoss gamma-indexLogLoss (Real.log 3)

theorem indexMarginPrice_pos (gamma : ℝ) (hg : gamma<Real.log 3) :
    0< indexMarginPrice gamma := by
  unfold indexMarginPrice
  exact sub_pos.mpr (indexLogLoss_left (le_of_lt hg) (Set.mem_Iic.mpr le_rfl) hg)

theorem indexLogLoss_min (s : ℝ) : indexLogLoss (Real.log 3)≤ indexLogLoss s := by
  rcases le_total s (Real.log 3) with h | h
  · exact indexLogLoss_left.antitoneOn h (Set.mem_Iic.mpr le_rfl) h
  · exact indexLogLoss_right.monotoneOn (Set.mem_Ici.mpr le_rfl) h h

def trueProb (b : Bool) (q0 q1 : ℝ) := if b then q1 else q0

def wrongProb (b : Bool) (q0 q1 : ℝ) := if b then q0 else q1

def indexCE (b : Bool) (q0 q1 : ℝ) : ℝ :=
  -(3/4)*Real.log (trueProb b q0 q1)-(1/4)*Real.log (wrongProb b q0 q1)

def indexSignedLogit (b : Bool) (q0 q1 : ℝ) : ℝ :=
  (if b then 1 else -1)*Real.log (q1/q0)

theorem indexCE_actual (b : Bool) (q0 q1 : ℝ) (h0 : 0<q0) (h1 : 0<q1) :
    indexCE b q0 q1 =
      indexLogLoss (indexSignedLogit b q0 q1)-Real.log (q0+q1) := by
  have hp : 0<trueProb b q0 q1 := by cases b <;> simp [trueProb,h0,h1]
  have hr : 0<wrongProb b q0 q1 := by cases b <;> simp [wrongProb,h0,h1]
  have ht : indexSignedLogit b q0 q1 =
      Real.log (trueProb b q0 q1/wrongProb b q0 q1) := by
    cases b <;> simp [indexSignedLogit,trueProb,wrongProb,
      Real.log_div h0.ne' h1.ne',Real.log_div h1.ne' h0.ne'] <;> ring
  have hsum : trueProb b q0 q1+wrongProb b q0 q1=q0+q1 := by
    cases b <;> simp [trueProb,wrongProb,add_comm]
  rw [ht]
  unfold indexCE indexLogLoss
  rw [Real.exp_log (div_pos hp hr)]
  have he : 1+trueProb b q0 q1/wrongProb b q0 q1=
      (trueProb b q0 q1+wrongProb b q0 q1)/wrongProb b q0 q1 := by
    field_simp [hr.ne']; ring
  rw [he,Real.log_div (by positivity) hr.ne',Real.log_div hp.ne' hr.ne',hsum]
  ring

-- Pointwise bound: the full mass of the two answers is not assumed one.

theorem indexCE_margin (b : Bool) (q0 q1 gamma : ℝ)
    (h0 : 0<q0) (h1 : 0<q1) (hsum : q0+q1≤1) (hg : gamma<Real.log 3) :
    (if indexSignedLogit b q0 q1≤gamma then indexMarginPrice gamma else 0) ≤
      indexCE b q0 q1-indexLogLoss (Real.log 3) := by
  rw [indexCE_actual b q0 q1 h0 h1]
  have hm : Real.log (q0+q1)≤0 := Real.log_nonpos (by positivity) hsum
  have hb := indexLogLoss_min (indexSignedLogit b q0 q1)
  split_ifs with h
  · have h' := indexLogLoss_left.antitoneOn
      (show indexSignedLogit b q0 q1∈Iic (Real.log 3) from h.trans hg.le)
      (show gamma∈Iic (Real.log 3) from hg.le) h
    unfold indexMarginPrice
    linarith
  · linarith

section MarginAverage

variable {Ω : Type*} [Fintype Ω]

-- Exactly the average over the uniform address table and natural B law.
-- The final-token excess may be smaller than the whole natural risk gap;
-- using a larger independently established Delta is safe.

theorem index_margin_probability
    (mu : Ω→ℝ) (hmu : ∀ w,0≤ mu w) (m : ℕ) (hm : 0< m)
    (B : ℕ→Ω→Bool) (q0 q1 : ℕ→Ω→ℝ)
    (hp : ∀ i< m,∀ w,0<q0 i w ∧ 0<q1 i w ∧ q0 i w+q1 i w≤1)
    (gamma Delta : ℝ) (hg : gamma<Real.log 3)
    (hDelta : (∑ i∈range m,∑ w,mu w*
      (indexCE (B i w) (q0 i w) (q1 i w)-indexLogLoss (Real.log 3)))/(m:ℝ)≤Delta) :
    (∑ i∈range m,prb mu (fun w=>decide
      (indexSignedLogit (B i w) (q0 i w) (q1 i w)≤gamma)) true)/(m:ℝ)≤
      Delta/indexMarginPrice gamma := by
  classical
  have hd := indexMarginPrice_pos gamma hg
  have hmR : (0:ℝ)< m := by exact_mod_cast hm
  let bad (i : ℕ) (w : Ω) := indexSignedLogit (B i w) (q0 i w) (q1 i w)≤gamma
  have hmul (i : ℕ) : indexMarginPrice gamma*
      prb mu (fun w=>decide (bad i w)) true =
        ∑ w,mu w*(if bad i w then indexMarginPrice gamma else 0) := by
    unfold prb
    rw [Finset.sum_filter,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro w hw
    by_cases h : bad i w <;> simp [h] <;> ring
  have H : indexMarginPrice gamma*
      (∑ i∈range m,prb mu (fun w=>decide (bad i w)) true) ≤
      ∑ i∈range m,∑ w,mu w*
        (indexCE (B i w) (q0 i w) (q1 i w)-indexLogLoss (Real.log 3)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    rw [hmul i]
    apply Finset.sum_le_sum
    intro w hw
    obtain ⟨h0,h1,hs⟩ := hp i (mem_range.mp hi) w
    exact mul_le_mul_of_nonneg_left
      (indexCE_margin (B i w) (q0 i w) (q1 i w) gamma h0 h1 hs hg) (hmu w)
  change (∑ i∈range m,prb mu (fun w=>decide (bad i w)) true)/(m:ℝ)≤_
  apply (le_div_iff₀ hd).mpr
  rw [div_mul_eq_mul_div,mul_comm _ (indexMarginPrice gamma)]
  exact ((div_le_div_of_nonneg_right H hmR.le).trans hDelta)

end MarginAverage

-- Finite backward schedule. Outside j<J only a positive dummy
-- tolerance is defined; the scientific hypotheses stop at J.

/- Paper: Proposition 842 "How many queries must be distinguished" (Appendix G.5). -/
theorem backward_tolerances (J : ℕ) (A : ℕ→ℕ→ℝ) (M L : ℕ→ℝ)
    (gamma P H : ℝ) (hg : 0<gamma)
    (hA : ∀ j<J,∀ i<j,0≤M j*A j i ∧ M j*A j i≤P)
    (hL : ∀ j<J,0≤L j ∧ L j≤H) :
    ∃ eps : ℕ→ℝ, (∀ j,0<eps j ∧ eps j≤1) ∧
      (∀ j<J,M j*(∑ i : Fin j,A j i.val*eps i.val)≤eps j/8) ∧
      (∑ i : Fin J,L i.val*eps i.val)<gamma := by
  let p : ℝ := max 1 P
  let h : ℝ := max 1 H
  let n : ℝ := (J:ℝ)+1
  let r : ℝ := 1/(8*n*p)
  let d : ℝ := min 1 (gamma/(2*n*h))
  have hp : 1≤p := le_max_left _ _
  have hh : 1≤h := le_max_left _ _
  have hn : 1≤n := by dsimp [n]; simp
  have hr : 0<r := by dsimp [r]; positivity
  have hr1 : r≤1 := by
    dsimp [r]
    apply (div_le_iff₀ (by positivity : 0<8*n*p)).mpr
    nlinarith [mul_le_mul hn hp (by norm_num : (0:ℝ)≤1) (by positivity : 0≤n)]
  have hd : 0<d := by dsimp [d]; exact lt_min (by norm_num) (by positivity)
  let eps := fun j=>d*r^(J-j)
  have he (j : ℕ) : 0<eps j ∧ eps j≤d :=
    ⟨by dsimp [eps]; positivity,
      mul_le_of_le_one_right hd.le (pow_le_one₀ hr.le hr1)⟩
  have hsmall (j i : ℕ) (hj : j<J) (hi : i<j) : eps i≤eps j*r := by
    dsimp [eps]
    rw [show J-i=J-j+1+(j-i-1) by omega,pow_add,pow_succ]
    calc
      d*(r^(J-j)*r*r^(j-i-1)) =
        (d*r^(J-j)*r)*r^(j-i-1) := by ring
      _≤d*r^(J-j)*r := mul_le_of_le_one_right (by positivity) (pow_le_one₀ hr.le hr1)
  refine ⟨eps,fun j=>⟨(he j).1,(he j).2.trans (min_le_left _ _)⟩,?_,?_⟩
  · intro j hj
    rw [Finset.mul_sum]
    calc
      _=∑ i : Fin j,(M j*A j i.val)*eps i.val := by
        apply Finset.sum_congr rfl
        intro i hi
        ring
      _≤∑ _i : Fin j,p*(eps j*r) := by
        apply Finset.sum_le_sum
        intro i hi
        exact mul_le_mul ((hA j hj i.val i.isLt).2.trans (le_max_right _ _))
          (hsmall j i.val hj i.isLt) (he i.val).1.le (by positivity)
      _=(j:ℝ)*p*(eps j*r) := by simp; ring
      _≤n*p*(eps j*r) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        dsimp [n]; exact_mod_cast (show j≤J+1 by omega)
      _=eps j/8 := by dsimp [r]; field_simp; ring
  · calc
      _≤∑ _i : Fin J,h*d := by
        apply Finset.sum_le_sum
        intro i hi
        exact mul_le_mul ((hL i.val i.isLt).2.trans (le_max_right _ _))
          (he i.val).2 (he i.val).1.le (by positivity)
      _=(J:ℝ)*h*d := by simp; ring
      _≤n*h*(gamma/(2*n*h)) := by
        apply mul_le_mul
        · apply mul_le_mul_of_nonneg_right _ (by positivity)
          dsimp [n]; linarith
        · exact min_le_right _ _
        · exact hd.le
        · positivity
      _=gamma/2 := by field_simp; ring
      _<gamma := by linarith

end

end LTIntRelease.LTInt.P05

