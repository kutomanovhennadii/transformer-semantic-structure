/- Formation and reuse of semantic structures.
In the paper: Section 5.5; Appendix G.4.
Related paper statements: Theorem 498, Proposition 501, Proposition 837. -/
import LTIntRelease.Chapter05.Core.LadderTraining
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.Convex.Jensen

namespace LTIntRelease.LTInt.P05
open Finset Set
open scoped BigOperators
noncomputable section
open LTIntRelease.LTInt.P04

section Entropy
variable {X Y : Type*} [Fintype X] [Fintype Y]

-- Use the existing finite entropy and finite KL of chapter 5 of the paper. The
-- convention 0 log 0 = 0 is the same Real.negMulLog convention.
theorem entropy_negMulLog (p : X→ℝ) :
    entropy p=∑ x,Real.negMulLog (p x) := by
  unfold entropy crossEntropy
  apply Finset.sum_congr rfl
  intro x hx
  unfold Real.negMulLog
  ring

theorem finiteKL_nonneg_positive_reference (p q : X→ℝ)
    (hp : ∀ x,0≤p x) (hq : ∀ x,0<q x) :
    0≤finiteKL p q := by
  unfold finiteKL
  exact Finset.sum_nonneg (fun x _=>mul_nonneg (hq x).le
    (InformationTheory.klFun_nonneg (div_nonneg (hp x) (hq x).le)))

theorem entropy_nonneg_normalized (p : X→ℝ) (hp : ∀ x,0≤p x)
    (h1 : ∑ x,p x=1) : 0≤entropy p := by
  rw [entropy_negMulLog]
  apply Finset.sum_nonneg
  intro x hx
  have hx1 : p x≤1 := by
    rw [← h1]
    exact Finset.single_le_sum (fun y _=>hp y) (mem_univ x)
  exact Real.negMulLog_nonneg (hp x) hx1

-- Cardinality capacity in nats; convert to bits only by division by log 2.
theorem entropy_card_capacity [Nonempty X] (p : X→ℝ)
    (hp : ∀ x,0≤p x) (h1 : ∑ x,p x=1) :
    entropy p≤Real.log (Fintype.card X) := by
  let n : ℝ := Fintype.card X
  have hn : 0<n := by unfold n; exact_mod_cast (Fintype.card_pos (α := X))
  let q : X→ℝ := fun _=>n⁻¹
  have hq : ∀ x,0<q x := fun _=>inv_pos.mpr hn
  have hq1 : ∑ x,q x=1 := by
    simp only [q, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact mul_inv_cancel₀ hn.ne'
  have H := finiteKL_nonneg_positive_reference p q hp hq
  rw [finiteKL_eq_log p q hq (h1.trans hq1.symm)] at H
  have he : (∑ x,p x*(Real.log (p x)-Real.log (q x))) =
      Real.log n-entropy p := by
    unfold entropy crossEntropy
    simp only [q,Real.log_inv,mul_sub,Finset.sum_sub_distrib,
      ← Finset.sum_mul,h1,one_mul]
    ring_nf
    simp only [mul_neg,Finset.sum_neg_distrib]
    ring
  rw [he] at H
  exact sub_nonneg.mp H

-- Chain rule for a finite table with conditional rows. It permits zero
-- joint masses and does not impose independence of the underlying roles.
theorem entropy_joint_chain (p : X→ℝ) (q : X→Y→ℝ)
    (h1 : ∀ x,∑ y,q x y=1) :
    entropy (fun z : X×Y=>p z.1*q z.1 z.2) =
      entropy p+∑ x,p x*entropy (q x) := by
  simp_rw [entropy_negMulLog]
  rw [Fintype.sum_prod_type]
  simp_rw [Real.negMulLog_mul,Finset.sum_add_distrib,
    ← Finset.sum_mul,← Finset.mul_sum,h1,one_mul]

def mixLaw (w : X→ℝ) (p : X→Y→ℝ) (y : Y) : ℝ :=
  ∑ x,w x*p x y

theorem mixLaw_normalized (w : X→ℝ) (p : X→Y→ℝ)
    (hw : ∑ x,w x=1) (hp : ∀ x,∑ y,p x y=1) :
    ∑ y,mixLaw w p y=1 := by
  unfold mixLaw
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum,hp,mul_one]
  exact hw

theorem mixLaw_nonneg (w : X→ℝ) (p : X→Y→ℝ)
    (hw : ∀ x,0≤w x) (hp : ∀ x y,0≤p x y) :
    ∀ y,0 ≤ mixLaw w p y :=
  fun y=>Finset.sum_nonneg (fun x _=>mul_nonneg (hw x) (hp x y))

theorem mixLaw_pos [Nonempty X] (w : X→ℝ) (p : X→Y→ℝ)
    (hw : ∀ x,0<w x) (hp : ∀ x y,0<p x y) :
    ∀ y,0 < mixLaw w p y :=
  fun y=>Finset.sum_pos (fun x _=>mul_pos (hw x) (hp x y)) Finset.univ_nonempty

-- Conditional entropy cannot exceed entropy of the mixture, from the
-- actual scalar Jensen theorem with zero probabilities permitted.
theorem entropy_mixture_concave (w : X→ℝ) (p : X→Y→ℝ)
    (hw : ∀ x,0≤w x) (hw1 : ∑ x,w x=1) (hp : ∀ x y,0≤p x y) :
    (∑ x,w x*entropy (p x))≤entropy (mixLaw w p) := by
  simp_rw [entropy_negMulLog,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro y hy
  have H := Real.concaveOn_negMulLog.le_map_sum
    (t:=univ) (w:=w) (p:=fun x=>p x y)
    (fun x _=>hw x) hw1 (fun x _=>hp x y)
  simpa [smul_eq_mul,mixLaw] using H

end Entropy

section Binary
variable {T : Type*} [Fintype T]

def binaryEntropy (e : ℝ) : ℝ :=
  Real.negMulLog e+Real.negMulLog (1-e)

theorem legacy_law_binary_entropy_jensen (w e : T→ℝ)
    (hw : ∀ t,0≤w t) (hw1 : ∑ t,w t=1)
    (he : ∀ t,0≤e t ∧ e t≤1) :
    (∑ t,w t*binaryEntropy (e t))≤binaryEntropy (∑ t,w t*e t) := by
  have H1 := Real.concaveOn_negMulLog.le_map_sum
    (t:=univ) (w:=w) (p:=e)
    (fun t _=>hw t) hw1 (fun t _=>(he t).1)
  have H2 := Real.concaveOn_negMulLog.le_map_sum
    (t:=univ) (w:=w) (p:=fun t=>1-e t)
    (fun t _=>hw t) hw1 (fun t _=>sub_nonneg.mpr (he t).2)
  have hsum : (∑ t,w t*(1-e t))=1-∑ t,w t*e t := by
    simp_rw [mul_sub,mul_one,Finset.sum_sub_distrib,hw1]
  simp only [smul_eq_mul] at H1 H2
  rw [hsum] at H2
  unfold binaryEntropy
  simp_rw [mul_add,Finset.sum_add_distrib]
  exact add_le_add H1 H2

-- Binary error entropy of a posterior at one transcript. The error law
-- is taken from the real decoder; it is not assumed to be Bayes optimal.
theorem binary_posterior_entropy (p : Bool→ℝ) (g : Bool)
    (h1 : ∑ b,p b=1) :
    entropy p=binaryEntropy (p (!g)) := by
  rw [entropy_negMulLog]
  simp only [Fintype.sum_bool] at h1 ⊢
  cases g
  · have he : 1-p true=p false := by linarith
    simp [binaryEntropy,he,add_comm]
  · have he : 1-p false=p true := by linarith
    simp [binaryEntropy,he,add_comm]

theorem binary_conditional_error_bound (w : T→ℝ) (p : T→Bool→ℝ)
    (guess : T→Bool) (hw : ∀ t,0≤w t) (hw1 : ∑ t,w t=1)
    (hp : ∀ t b,0≤p t b) (hp1 : ∀ t,∑ b,p t b=1) :
    (∑ t,w t*entropy (p t))≤
      binaryEntropy (∑ t,w t*p t (!(guess t))) := by
  have hrange : ∀ t,0≤p t (!(guess t)) ∧ p t (!(guess t))≤1 := by
    intro t
    refine ⟨hp t _,?_⟩
    rw [← hp1 t]
    exact Finset.single_le_sum (fun b _=>hp t b) (mem_univ _)
  simp_rw [fun t => binary_posterior_entropy (p t) (guess t) (hp1 t)]
  exact legacy_law_binary_entropy_jensen w (fun t=>p t (!(guess t))) hw hw1 hrange

end Binary

section Swap
variable {H Y : Type*} [Fintype H] [Fintype Y] [Nonempty H]

-- KL telescoping through a third normalized law, including zero p.
-- q and r positive, as in the common positive continuation support.
/- Paper: Theorem 498 "Price of insensitivity to a joint group" (Section 5.5);
   Proposition 501 "Directionality of the natural logit contrast" (Section 5.5). -/
theorem KL_insert_intermediate (p q r : Y→ℝ)
    (hq : ∀ y,0<q y) (hr : ∀ y,0<r y)
    (hpq : ∑ y,p y=∑ y,q y) (hpr : ∑ y,p y=∑ y,r y) :
    finiteKL p r=finiteKL p q+
      ∑ y,p y*(Real.log (q y)-Real.log (r y)) := by
  rw [finiteKL_eq_log p r hr hpr,finiteKL_eq_log p q hq hpq,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro y hy
  ring

-- The statement conditional on one B=b: the weights for the natural H and
-- donor H' are the same law, and the draws are independent given B.
-- The mixture is defined by these very weights; no arbitrary p_B.
/- Paper: Proposition 837 "Cost of substitution in logarithmic risk" (Appendix G.4). -/
theorem natural_swap_KL (w : H→ℝ) (p : H→Y→ℝ)
    (hw : ∀ h,0<w h) (hw1 : ∑ h,w h=1)
    (hp : ∀ h y,0<p h y) (hp1 : ∀ h,∑ y,p h y=1) :
    (∑ h,∑ k,w h*w k*finiteKL (p h) (p k)) =
      (∑ h,w h*finiteKL (p h) (mixLaw w p))+
      (∑ k,w k*finiteKL (mixLaw w p) (p k)) := by
  let m := mixLaw w p
  have hm : ∀ y,0 < m y := mixLaw_pos w p hw hp
  have hm1 : ∑ y,m y=1 := mixLaw_normalized w p hw1 hp1
  have hins : ∀ h k,finiteKL (p h) (p k)=
      finiteKL (p h) m+∑ y,p h y*(Real.log (m y)-Real.log (p k y)) :=
    fun h k=>KL_insert_intermediate (p h) m (p k) hm (hp k)
      ((hp1 h).trans hm1.symm) ((hp1 h).trans (hp1 k).symm)
  have hleft : (∑ h,∑ k,w h*w k*finiteKL (p h) m) =
      ∑ h,w h*finiteKL (p h) m := by
    apply Finset.sum_congr rfl
    intro h hh
    calc
      _ = ∑ k,w k*(w h*finiteKL (p h) m) := by
        apply Finset.sum_congr rfl
        intro k hk
        ring
      _ = _ := by rw [← Finset.sum_mul,hw1,one_mul]
  have hright : (∑ h,∑ k,w h*w k*
        ∑ y,p h y*(Real.log (m y)-Real.log (p k y))) =
      ∑ k,w k*finiteKL m (p k) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k hk
    rw [finiteKL_eq_log m (p k) (hp k) (hm1.trans (hp1 k).symm)]
    simp only [Finset.mul_sum]
    calc
      _ = ∑ h,∑ y,w k*((w h*p h y)*(Real.log (m y)-Real.log (p k y))) := by
        apply Finset.sum_congr rfl
        intro h hh
        apply Finset.sum_congr rfl
        intro y hy
        ring
      _ = ∑ y,∑ h,w k*((w h*p h y)*(Real.log (m y)-Real.log (p k y))) :=
        Finset.sum_comm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro y hy
        rw [← Finset.mul_sum,← Finset.sum_mul]
        rfl
  simp_rw [hins,mul_add,Finset.sum_add_distrib]
  rw [hleft,hright]

-- Loss without the external lower factor minus loss with it
-- equals expected KL against the genuine mixture.
/- Paper: Theorem 498 "Price of insensitivity to a joint group" (Section 5.5);
   Proposition 837 "Cost of substitution in logarithmic risk" (Appendix G.4). -/
theorem lower_factor_risk_gap (w : H→ℝ) (p : H→Y→ℝ)
    (hw : ∀ h,0<w h) (hw1 : ∑ h,w h=1)
    (hp : ∀ h y,0<p h y) (hp1 : ∀ h,∑ y,p h y=1) :
    entropy (mixLaw w p)-(∑ h,w h*entropy (p h)) =
      ∑ h,w h*finiteKL (p h) (mixLaw w p) := by
  let m := mixLaw w p
  have hm := mixLaw_pos w p hw hp
  have hm1 := mixLaw_normalized w p hw1 hp1
  have hcross : (∑ h,w h*crossEntropy (p h) m)=entropy m := by
    unfold crossEntropy entropy
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro y hy
    rw [show (∑ h,w h*(p h y*(-Real.log (m y)))) =
        (∑ h,w h*p h y)*(-Real.log (m y)) from by
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro h hh
          ring]
    rfl
  have hk (h : H) : finiteKL (p h) (mixLaw w p) = crossEntropy (p h) m - entropy (p h) :=
    (excess_eq_KL (p h) m hm ((hp1 h).trans hm1.symm)).symm
  simp_rw [hk,
    mul_sub,Finset.sum_sub_distrib]
  rw [hcross]

-- Actual matched donor law yields the same excess NLL as the KL
-- formula. Group replacement equality is an independent physical
-- contract, and is not inferred from prediction accuracy.
/- Paper: Proposition 837 "Cost of substitution in logarithmic risk" (Appendix G.4). -/
theorem natural_donor_risk_identity (w : H→ℝ) (p : H→Y→ℝ)
    (actual : H→H→Y→ℝ)
    (hactual : ∀ h k,actual h k=p k)
    (hp : ∀ h y,0<p h y) (hp1 : ∀ h,∑ y,p h y=1) :
    (∑ h,∑ k,w h*w k*(crossEntropy (p h) (actual h k)-entropy (p h))) =
      ∑ h,∑ k,w h*w k*finiteKL (p h) (p k) := by
  simp_rw [hactual]
  apply Finset.sum_congr rfl
  intro h hh
  apply Finset.sum_congr rfl
  intro k hk
  rw [excess_eq_KL (p h) (p k) (hp k) ((hp1 h).trans (hp1 k).symm)]

end Swap
end
end LTIntRelease.LTInt.P05
