/- Formation and reuse of semantic structures.
In the paper: Appendix G.4.
Related paper statements: Proposition 834, Proposition 835, Proposition 837. -/
import LTIntRelease.Chapter06.Core.SignedKR

import LTIntRelease.Chapter06.Core.LegacyInformation

import LTIntRelease.Chapter06.Core.LegacyFunctionalPatternBounds

import LTIntRelease.Chapter02.Revised.Ident

namespace LTIntRelease.LTInt.P05

open Finset Set LTIntRelease.LTInt.P04

open scoped BigOperators RealInnerProductSpace InnerProductSpace

noncomputable section

section AnchoredReader

variable {D E : Type*} [Fintype D] [DecidableEq D]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]

def anchoredReaderSet (N : Finset D) (y : D→E) (d : D→D→ℝ) : Set (D→E) :=
  {v | (∀ n∈N,v n=y n) ∧ ∀ p q,‖v p-v q‖≤d p q}

def anchoredReaderObjective (w : D→E) (v : D→E) : ℝ :=
  ∑ p,⟪w p,v p⟫_ℝ

/- Paper: Proposition 834 "Exact lower bound for known distances" (Appendix G.4). -/
theorem anchored_reader_compact (N : Finset D) (y : D→E) (d : D→D→ℝ)
    (n : D) (hn : n∈N) :
    IsCompact (anchoredReaderSet N y d) := by
  classical
  have hc : IsClosed (anchoredReaderSet N y d) := by
    have he : anchoredReaderSet N y d =
        (⋂ i : N, {v : D→E | v i=y i}) ∩
          (⋂ p : D, ⋂ q : D, {v : D→E | ‖v p-v q‖≤d p q}) := by
      ext v
      simp [anchoredReaderSet,Subtype.forall]
    rw [he]
    exact (isClosed_iInter fun i=>isClosed_eq (continuous_apply i.val) continuous_const).inter
      (isClosed_iInter fun p=>isClosed_iInter fun q=>
        isClosed_le ((continuous_apply p).sub (continuous_apply q)).norm continuous_const)
  have hb : anchoredReaderSet N y d ⊆
      Set.pi Set.univ (fun p=>Metric.closedBall (y n) (d p n)) := by
    intro v hv
    have hs := hv.2
    rw [Set.mem_pi]
    intro i _
    rw [Metric.mem_closedBall,dist_eq_norm,← hv.1 n hn]
    exact hs i n
  exact (isCompact_univ_pi fun p=>isCompact_closedBall (y n) (d p n)).of_isClosed_subset hc hb

/- Paper: Proposition 834 "Exact lower bound for known distances" (Appendix G.4). -/
theorem anchored_reader_maximum (N : Finset D) (y w : D→E) (d : D→D→ℝ)
    (n : D) (hn : n∈N) (g : D→E) (hg : g∈anchoredReaderSet N y d) :
    ∃ v∈anchoredReaderSet N y d,
      ∀ u∈anchoredReaderSet N y d,
        anchoredReaderObjective w u≤anchoredReaderObjective w v := by
  classical
  have hc := anchored_reader_compact N y d n hn
  have hcont : Continuous (anchoredReaderObjective w) := by
    unfold anchoredReaderObjective
    exact continuous_finset_sum _ (fun p _=>continuous_const.inner (continuous_apply p))
  obtain ⟨v,hv,hmax⟩ := hc.exists_isMaxOn ⟨g,hg⟩ hcont.continuousOn
  exact ⟨v,hv,fun u hu=>hmax hu⟩

/- Paper: Proposition 834 "Exact lower bound for known distances" (Appendix G.4). -/
theorem anchored_reaction_best_bound (N : Finset D) (y w : D→E)
    (d : D→D→ℝ) (g : D→E) (hg : g∈anchoredReaderSet N y d)
    (v : D→E) (hv : v∈anchoredReaderSet N y d)
    (hmax : ∀ u∈anchoredReaderSet N y d,
      anchoredReaderObjective w u≤anchoredReaderObjective w v) (a : ℝ) :
    a-anchoredReaderObjective w v≤a-anchoredReaderObjective w g ∧
      ∃ u∈anchoredReaderSet N y d,
        a-anchoredReaderObjective w u=a-anchoredReaderObjective w v := by
  exact ⟨sub_le_sub_left (hmax g hg) a,⟨v,hv,rfl⟩⟩

end AnchoredReader

section PositiveFiniteRisk

variable {H Y C : Type*} [Fintype H] [Fintype Y] [Fintype C] [Nonempty H]

-- Marginal law for a finite partition. Source-specific positivity is
-- required only on the reached support; unused cells are discarded.

def riskMarginal [DecidableEq C] (f : Y→C) (p : Y→ℝ) (c : C) : ℝ :=
  ∑ y ∈ univ.filter (fun y=>f y=c),p y

theorem risk_marginal_mass [DecidableEq C] (f : Y→C) (p : Y→ℝ) :
    ∑ c,riskMarginal f p c=∑ y,p y := by
  classical
  unfold riskMarginal
  simp only [sum_filter]
  rw [sum_comm]
  simp

-- Positive table chain rule, with only nonempty reached partition cells.

/- Paper: Proposition 837 "Cost of substitution in logarithmic risk" (Appendix G.4). -/
theorem finite_KL_partition_chain [DecidableEq C] (f : Y→C)
    (p q : Y→ℝ) (hp : ∀ y,0<p y) (hq : ∀ y,0<q y)
    (hp1 : ∑ y,p y=1) (hq1 : ∑ y,q y=1)
    (hP : ∀ c,0<riskMarginal f p c)
    (hQ : ∀ c,0<riskMarginal f q c) :
    finiteKL p q=finiteKL (riskMarginal f p) (riskMarginal f q)+
      ∑ y,p y*(Real.log (p y/riskMarginal f p (f y))-
        Real.log (q y/riskMarginal f q (f y))) := by
  classical
  have hm := (risk_marginal_mass f p).trans (hp1.trans (hq1.symm.trans (risk_marginal_mass f q).symm))
  rw [finiteKL_eq_log p q hq (hp1.trans hq1.symm),
    finiteKL_eq_log _ _ hQ hm]
  have hreg : (∑ c,riskMarginal f p c*(Real.log (riskMarginal f p c)-
      Real.log (riskMarginal f q c))) =
      ∑ y,p y*(Real.log (riskMarginal f p (f y))-
        Real.log (riskMarginal f q (f y))) := by
    unfold riskMarginal
    simp only [sum_mul, sum_filter]
    rw [sum_comm]
    apply sum_congr rfl
    intro y _
    simp [sum_filter]
  rw [hreg,← sum_add_distrib]
  apply sum_congr rfl
  intro y _
  rw [Real.log_div (ne_of_gt (hp y)) (ne_of_gt (hP (f y))),
      Real.log_div (ne_of_gt (hq y)) (ne_of_gt (hQ (f y)))]
  ring

-- This finite weighted algebra is used after applying the actual
-- pseudoinverse estimate of P01R.Ident on the declared V.

/- Paper: Proposition 835 "Recovery of the joint distribution" (Appendix G.4). -/
theorem weighted_inverse_risk_bound
    (w e r : H→ℝ) (sigma Delta : ℝ)
    (hw : ∀ h,0≤w h) (hs : 0<sigma)
    (hr : ∀ h,0≤r h) (he : ∀ h,0≤e h)
    (hinv : ∀ h,sigma*r h≤e h)
    (hgap : ∑ h,w h*(e h)^2≤Delta) :
    ∑ h,w h*(r h)^2≤Delta/sigma^2 := by
  apply (le_div_iff₀ (sq_pos_of_pos hs)).2
  rw [sum_mul]
  calc
    _ ≤ ∑ h,w h*(e h)^2 := by
      apply sum_le_sum
      intro h _
      have hsqr := pow_le_pow_left₀ (mul_nonneg hs.le (hr h)) (hinv h) 2
      nlinarith only [mul_le_mul_of_nonneg_left hsqr (hw h)]
    _ ≤ Delta := hgap

-- Exact risk improvement above the lower-factor optimum, on its
-- genuine mixture rather than an unrelated reference law.

/- Paper: Proposition 837 "Cost of substitution in logarithmic risk" (Appendix G.4). -/
theorem lower_factor_reader_excess (w : H→ℝ) (p : H→Y→ℝ) (q : Y→ℝ)
    (hw : ∀ h,0<w h) (hw1 : ∑ h,w h=1)
    (hp : ∀ h y,0<p h y) (hp1 : ∀ h,∑ y,p h y=1)
    (hq : ∀ y,0<q y) (hq1 : ∑ y,q y=1) :
    ∑ h,w h*finiteKL (p h) q =
      (∑ h,w h*finiteKL (p h) (mixLaw w p))+finiteKL (mixLaw w p) q := by
  classical
  let m := mixLaw w p
  have hm := mixLaw_pos w p hw hp
  have hm1 := mixLaw_normalized w p hw1 hp1
  have he (h : H) := KL_insert_intermediate (p h) m q hm hq
    ((hp1 h).trans hm1.symm) ((hp1 h).trans hq1.symm)
  simp only [he,mul_add,sum_add_distrib]
  congr 1
  rw [finiteKL_eq_log m q hq (hm1.trans hq1.symm)]
  unfold m mixLaw
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  rw [sum_mul]
  apply sum_congr rfl
  intro h _
  ring

end PositiveFiniteRisk

end

end LTIntRelease.LTInt.P05

