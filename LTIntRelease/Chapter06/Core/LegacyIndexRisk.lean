/- Formation and reuse of semantic structures. -/
/- Formation and reuse of semantic structures. -/
/- Formation and reuse of semantic structures. -/
/- Formation and reuse of semantic structures.
Auxiliary declarations required by the selected proofs and their elaboration context. -/
import LTIntRelease.Chapter06.Core.LegacyTwoStageIndex

import Mathlib

namespace LTIntRelease.LTInt.P05

open Finset LTIntRelease.LTabs.A04

open scoped BigOperators

noncomputable section

section FullRisk

variable {T : Type*} [Fintype T] [DecidableEq T] [Nonempty T]

def indexOrdinaryExcess (p z : T→ℝ) : ℝ :=
  ∑ t,p t*(Real.log (p t)-Real.log (soft univ z t))

-- Uniform bound on the loss of each supported next token. Shift is
-- one common reference normalization, not a token-dependent oracle.

theorem full_vocab_excess_bound (p z : T→ℝ) (shift e M : ℝ)
    (hp : ∀ t,0≤p t) (hmass : ∑ t,p t=1)
    (he : 0≤e)
    (hon : ∀ t,0<p t→|z t-(shift+Real.log (p t))|≤e)
    (hoff : ∀ t,p t=0→z t≤shift-M+e) :
    indexOrdinaryExcess p z≤2*e+(Fintype.card T:ℝ)*Real.exp (-M) := by
  classical
  let C := Real.exp (shift+e)
  let D := LTabs.A04.mass (univ : Finset T) (fun t=>Real.exp (z t))
  let K := (Fintype.card T:ℝ)*Real.exp (-M)
  have hC : 0<C := Real.exp_pos _
  have hD : 0<D := mass_pos univ Finset.univ_nonempty _
    (fun _ _=>Real.exp_pos _)
  have hK : 0≤K := by dsimp [K]; positivity
  have hterm (t : T) : Real.exp (z t)≤C*(p t+Real.exp (-M)) := by
    rcases (hp t).eq_or_lt with hz|hz
    · have hz' : p t=0 := hz.symm
      have H := Real.exp_le_exp.mpr (hoff t hz')
      have h : Real.exp (shift-M+e)=C*Real.exp (-M) := by
        dsimp [C]
        rw [← Real.exp_add]
        congr 1
        ring
      rw [h] at H
      simpa [hz'] using H
    · have H := Real.exp_le_exp.mpr (show z t≤shift+e+Real.log (p t) by
        linarith [(abs_le.mp (hon t hz)).2])
      rw [Real.exp_add,Real.exp_log hz] at H
      exact H.trans (mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_right (Real.exp_pos _).le) hC.le)
  have hZ : D≤C*(1+K) := by
    unfold D LTabs.A04.mass
    calc
      _≤∑ t,C*(p t+Real.exp (-M)) :=
        Finset.sum_le_sum (fun t _=>hterm t)
      _=C*(1+K) := by
        rw [← Finset.mul_sum,Finset.sum_add_distrib,hmass]
        simp [K,nsmul_eq_mul]
  have hlog : Real.log D≤shift+e+K := by
    have H := Real.strictMonoOn_log.monotoneOn hD
      (mul_pos hC (by linarith)) hZ
    rw [Real.log_mul hC.ne' (by linarith : 1+K≠0)] at H
    have hClog : Real.log C=shift+e := Real.log_exp _
    rw [hClog] at H
    have h := Real.log_le_sub_one_of_pos (show 0<1+K by linarith)
    linarith
  have hpoint (t : T) (ht : 0<p t) :
      Real.log (p t)-Real.log (soft univ z t)≤2*e+K := by
    change Real.log (p t)-Real.log (Real.exp (z t)/D)≤_
    rw [Real.log_div (Real.exp_pos _).ne' hD.ne',Real.log_exp]
    linarith [(abs_le.mp (hon t ht)).1]
  unfold indexOrdinaryExcess
  calc
    _≤∑ t,p t*(2*e+K) := by
      apply Finset.sum_le_sum
      intro t _
      by_cases ht : p t=0
      · simp [ht]
      · exact mul_le_mul_of_nonneg_left (hpoint t (lt_of_le_of_ne (hp t) (Ne.symm ht))) (hp t)
    _=2*e+K := by rw [← Finset.sum_mul,hmass,one_mul]

-- Ordinary full-sequence sum; p is the conditional next-token law
-- at every reached prefix and w is its actual prefix mass. At a
-- fixed length N the total prefix mass (counting time) equals N.

theorem full_vocab_excess_perturbation (p z z' : T→ℝ)
    (shift e M e' : ℝ)
    (hp : ∀ t,0≤p t) (hmass : ∑ t,p t=1)
    (he : 0≤e) (he' : 0≤e')
    (hon : ∀ t,0<p t→|z t-(shift+Real.log (p t))|≤e)
    (hoff : ∀ t,p t=0→z t≤shift-M+e)
    (hclose : ∀ t,|z' t-z t|≤e') :
    indexOrdinaryExcess p z'≤2*(e+e')+(Fintype.card T:ℝ)*Real.exp (-M) := by
  apply full_vocab_excess_bound p z' shift (e+e') M hp hmass (by linarith)
  · intro t ht
    have h := abs_add_le (z' t-z t) (z t-(shift+Real.log (p t)))
    rw [show z' t-z t+(z t-(shift+Real.log (p t)))=
      z' t-(shift+Real.log (p t)) by ring] at h
    exact h.trans (by linarith [hclose t,hon t ht])
  · intro t ht
    linarith [(abs_le.mp (hclose t)).2,hoff t ht]

end FullRisk

section Gate

def indexSilu (x : ℝ) : ℝ := x/(1+Real.exp (-x))

def finalBitLogit (read : ℝ) (b : Bool) : ℝ :=
  Real.log 3/2*addressSign b*read

def finalBitShift : ℝ := Real.log 4-Real.log 3/2

theorem final_bit_logit_exact (truth b : Bool) :
    finalBitLogit (addressSign truth) b=
      finalBitShift+Real.log (indexBitKernel truth b) := by
  have h3 : (3:ℝ)≠0 := by norm_num
  have h4 : (4:ℝ)≠0 := by norm_num
  cases truth <;> cases b <;> simp [finalBitLogit,finalBitShift,indexBitKernel,addressSign,
    Real.log_div h3 h4,Real.log_div one_ne_zero h4] <;> ring

theorem final_bit_shift_nonnegative : 0≤finalBitShift := by
  have h := Real.strictMonoOn_log.monotoneOn (by norm_num : (0:ℝ)<3)
    (by norm_num : (0:ℝ)<4) (by norm_num : (3:ℝ)≤4)
  have h3 := Real.log_nonneg (by norm_num : (1:ℝ)≤3)
  unfold finalBitShift
  linarith

end Gate

section Category

variable {T : Type*} [Fintype T] [DecidableEq T] [Nonempty T]

def categoryLaw (S : Finset T) (t : T) : ℝ :=
  if t∈S then 1/(S.card:ℝ) else 0

def categoryLogit (S : Finset T) (M : ℝ) (t : T) : ℝ :=
  if t∈S then 0 else -M

end Category

end

end LTIntRelease.LTInt.P05

