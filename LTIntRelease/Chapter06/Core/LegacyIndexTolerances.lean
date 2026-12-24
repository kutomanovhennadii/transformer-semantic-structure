/- Formation and reuse of semantic structures.
In the paper: Appendix G.5.
Related paper statements: Proposition 844. -/
import LTIntRelease.Chapter06.Core.LegacyIndexNLLIdentity

namespace LTIntRelease.LTInt.P05

open Finset

open scoped BigOperators

noncomputable section

structure IndexNumericPlan where
  marker : ℝ
  joint : ℝ
  suppress : ℝ
  scale : ℝ
  delta : ℝ
  delta' : ℝ

def indexTolerancePlan (N V K W C G eta : ℝ) : IndexNumericPlan :=
  let t := min 1 eta
  let M := Real.log (4*N*V/t)
  let P := M*(W+3)+C*(1+G)
  let delta := 1/(32*(K+1))
  let delta' := t/(16*N*(1+C))
  ⟨2*Real.log (N/delta),2*Real.log (N/delta'),M,
    t/(32*N*(K+2)*(1+P)),delta,delta'⟩

-- eps=1. All constants are explicit, strictly positive where used,
-- and the same choice applies to every attained token prefix.

set_option maxHeartbeats 600000 in
theorem index_numeric_tolerance_plan (N V K W C G eta : ℝ)
    (hN : 1≤N) (hV : 1≤V) (hK : 0≤K) (hW : 0≤W)
    (hC : 0≤C) (hG : 0≤G) (hEta : 0<eta) :
    let a := indexTolerancePlan N V K W C G eta
    let e := a.scale^2*(a.suppress*(W+3)+C*(1+G))+2*C*a.delta'
    0≤a.marker ∧ 0≤a.joint ∧ 0≤a.suppress ∧
    0<a.scale ∧ a.scale≤1 ∧ 0<a.delta ∧ 0<a.delta' ∧
    a.scale^2≤1/4 ∧
    2*K*(2*a.delta+a.scale^2)≤1 ∧
    4*a.scale^2*(K+2)≤1/2 ∧
    Real.log (N/a.delta)≤a.marker/2 ∧
    Real.log (N/a.delta')≤a.joint/2 ∧
    0≤e ∧ N*(2*e+V*Real.exp (-a.suppress))<eta := by
  dsimp only [indexTolerancePlan]
  let t := min 1 eta
  have ht : 0<t := lt_min zero_lt_one hEta
  have ht1 : t≤1 := min_le_left _ _
  have hte : t≤eta := min_le_right _ _
  have hn : 0<N := by linarith
  have hv : 0<V := by linarith
  let M := Real.log (4*N*V/t)
  have hNV : 1≤N*V := one_le_mul_of_one_le_of_one_le hN hV
  have harg : 1≤4*N*V/t := by
    apply (le_div_iff₀ ht).mpr
    nlinarith
  have hM : 0≤M := Real.log_nonneg harg
  let P := M*(W+3)+C*(1+G)
  have hP : 0≤P := by dsimp [P]; positivity
  let d := 1/(32*(K+1))
  let d' := t/(16*N*(1+C))
  let s := t/(32*N*(K+2)*(1+P))
  have hd : 0<d := by dsimp [d]; positivity
  have hd' : 0<d' := by dsimp [d']; positivity
  have hs : 0<s := by dsimp [s]; positivity
  have hde : 32*(K+1)*d=1 := by
    dsimp [d]
    field_simp
  have hd'e : 16*N*(1+C)*d'=t := by
    dsimp [d']
    field_simp
  have hse : 32*N*(K+2)*(1+P)*s=t := by
    dsimp [s]
    field_simp
  have hdK : K*d≤1/32 := by
    linarith only [hde,hd.le]
  have hd1 : d≤1 := by
    linarith only [hde,mul_nonneg hK hd.le]
  have hd'N : N*d'≤1/16 := by
    have H := mul_nonneg (mul_nonneg hn.le hC) hd'.le
    linarith only [H,hd'e,ht1]
  have hd'1 : d'≤1 := by
    have H := mul_le_mul_of_nonneg_right hN hd'.le
    linarith only [H,hd'N]
  have hA : 0≤2*Real.log (N/d) := by
    apply mul_nonneg (by norm_num)
    apply Real.log_nonneg
    apply (le_div_iff₀ hd).mpr
    linarith
  have hL : 0≤2*Real.log (N/d') := by
    apply mul_nonneg (by norm_num)
    apply Real.log_nonneg
    apply (le_div_iff₀ hd').mpr
    linarith
  have hsp : s*(K+2)≤1/32 := by
    have h1 : 1≤N*(1+P) := one_le_mul_of_one_le_of_one_le hN (by linarith)
    have h2 := mul_le_mul_of_nonneg_right h1
      (show 0≤s*(K+2) by positivity)
    nlinarith only [h2,hse,ht1]
  have hs1 : s≤1 := by linarith only [hsp,mul_nonneg hs.le hK]
  have hsSq : s^2≤s := by linarith only [mul_nonneg hs.le (sub_nonneg.mpr hs1)]
  have hsK : s^2*(K+2)≤1/32 :=
    (mul_le_mul_of_nonneg_right hsSq (by positivity)).trans hsp
  have hsE : s^2≤1/4 := by
    linarith only [hsK,mul_nonneg (sq_nonneg s) hK]
  have hgap1 : 2*K*(2*d+s^2)≤1 := by
    linarith only [hsK,hdK,sq_nonneg s]
  have hgap2 : 4*s^2*(K+2)≤1/2 := by linarith only [hsK]
  have hPd : N*P*s≤t/32 := by
    have H := mul_nonneg (show 0≤N*s by positivity)
      (show 0≤(K+2)*(1+P)-P by nlinarith [mul_nonneg hK hP])
    rw [mul_sub] at H
    calc
      _ = N*s*P := by ring
      _ ≤ N*s*((K+2)*(1+P)) := sub_nonneg.mp H
      _ = t/32 := by rw [← hse]; ring
  have hPe : N*P*s^2≤t/32 := by
    have H := mul_le_mul_of_nonneg_left hsSq (show 0≤N*P by positivity)
    exact H.trans hPd
  have hCd : N*C*d'≤t/16 := by
    linarith only [hd'e,mul_nonneg hn.le hd'.le]
  let e := s^2*P+2*C*d'
  have he : 0≤e := by dsimp [e]; positivity
  have hNe : N*e≤t/4 := by dsimp [e]; nlinarith only [hPe,hCd,ht.le]
  have htail : N*(V*Real.exp (-M))=t/4 := by
    have harg' : 0<4*N*V/t := by positivity
    dsimp [M]
    rw [Real.exp_neg,Real.exp_log harg']
    field_simp
    <;> ring
  have hrisk : N*(2*e+V*Real.exp (-M))<eta := by
    rw [mul_add,htail,mul_left_comm N 2]
    exact lt_of_lt_of_le (by linarith only [hNe,ht] : 2*(N*e)+t/4<t) hte
  change 0≤2*Real.log (N/d) ∧ 0≤2*Real.log (N/d') ∧ 0≤M ∧
    0<s ∧ s≤1 ∧ 0<d ∧ 0<d' ∧ s^2≤1/4 ∧
    2*K*(2*d+s^2)≤1 ∧ 4*s^2*(K+2)≤1/2 ∧
    Real.log (N/d)≤(2*Real.log (N/d))/2 ∧
    Real.log (N/d')≤(2*Real.log (N/d'))/2 ∧ 0≤e ∧
    N*(2*e+V*Real.exp (-M))<eta
  exact ⟨hA,hL,hM,hs,hs1,hd,hd',hsE,hgap1,hgap2,
    by linarith,by linarith,he,hrisk⟩

def indexConcretePlan (n : ℕ) (eta : ℝ) : IndexNumericPlan :=
  indexTolerancePlan (indexPredictionCount n:ℝ) (Fintype.card (IndexFullToken n):ℝ)
    (Fintype.card (JointCoordinates n):ℝ) (indexOutWidth n:ℝ)
    (Real.log 3/2) (2+(5/4)/indexSilu 1) eta

theorem index_layout_mask_bound (n : ℕ) :
    ((naturalIndexLayout n).mask.card:ℝ)≤ indexPredictionCount n := by
  exact_mod_cast (show (naturalIndexLayout n).mask.card≤ indexPredictionCount n by
    simp [naturalIndexLayout,indexFinalReadPos,indexPredictionCount]
    omega)

theorem index_concrete_logit_tolerance (n : ℕ) (a : IndexNumericPlan) :
    indexLogitTolerance n a.suppress 1 a.scale a.delta'=
      a.scale^2*(a.suppress*((indexOutWidth n:ℝ)+3)+
        (Real.log 3/2)*(1+(2+(5/4)/indexSilu 1)))+2*(Real.log 3/2)*a.delta' := by
  unfold indexLogitTolerance indexReadTolerance
  rw [div_one]
  ring

-- Explicit finite parameters, not a limit at infinite weights.

/- Paper: Proposition 844 "Two attention blocks" (Appendix G.5). -/
theorem index_actual_two_block_nll_witness (n : ℕ) (hn : 0<n) (eta : ℝ) (hEta : 0<eta) :
    let a := indexConcretePlan n eta
    0<a.scale ∧
    indexObservedNLL hn a.marker a.joint 1 a.scale a.suppress (by norm_num)-
      indexBayesNLL n<eta := by
  dsimp only
  let a := indexConcretePlan n eta
  have hN : 1≤(indexPredictionCount n:ℝ) := by
    exact_mod_cast (show 1≤ indexPredictionCount n by unfold indexPredictionCount; omega)
  have hV : 1≤(Fintype.card (IndexFullToken n):ℝ) := by
    exact_mod_cast (show 1≤Fintype.card (IndexFullToken n) from Fintype.card_pos)
  have h := index_numeric_tolerance_plan (indexPredictionCount n:ℝ)
    (Fintype.card (IndexFullToken n):ℝ) (Fintype.card (JointCoordinates n):ℝ)
    (indexOutWidth n:ℝ) (Real.log 3/2) (2+(5/4)/indexSilu 1) eta
    hN hV (by positivity) (by positivity) (by positivity)
    (by unfold indexSilu; positivity) hEta
  change 0≤a.marker ∧ 0≤a.joint ∧ 0≤a.suppress ∧
    0<a.scale ∧ a.scale≤1 ∧ 0<a.delta ∧ 0<a.delta' ∧
    a.scale^2≤1/4 ∧
    2*(Fintype.card (JointCoordinates n):ℝ)*(2*a.delta+a.scale^2)≤1 ∧
    4*a.scale^2*((Fintype.card (JointCoordinates n):ℝ)+2)≤1/2 ∧
    Real.log ((indexPredictionCount n:ℝ)/a.delta)≤a.marker/2 ∧
    Real.log ((indexPredictionCount n:ℝ)/a.delta')≤a.joint/2 ∧ _ at h
  rcases h with ⟨hA,hL,hM,hs,hs1,hd,hd',hE,hsmall,hsmall',hscale,hscale',he,hrisk⟩
  refine ⟨hs,?_⟩
  rw [index_ordinary_nll_identity]
  have hclose (i : ℕ) (w : IndexLawWorld n) (t : IndexFullToken n) :=
    scheduled_physical_reference_error hn w.1 w.2.1 w.2.2.1 w.2.2.2
      a.marker a.joint 1 a.scale a.suppress a.delta a.delta' (indexPredictionCount n:ℝ)
      (by norm_num) hs hM hA hL hd hd' (by linarith) (by simpa using hE)
      (by simpa using hsmall) (by simpa using hsmall') (index_layout_mask_bound n)
      hscale hscale' i t
  have H := actual_index_sequence_excess_bound hn a.marker a.joint 1 a.scale a.suppress
    (indexLogitTolerance n a.suppress 1 a.scale a.delta') (by norm_num) hM
    (index_logit_tolerance_nonneg n a.suppress 1 a.scale a.delta' (by norm_num) hM hd'.le)
    hclose
  rw [index_concrete_logit_tolerance] at H
  exact H.trans_lt hrisk

end

end LTIntRelease.LTInt.P05

