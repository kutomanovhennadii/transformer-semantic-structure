/- Formation and reuse of semantic structures. -/
/- Formation and reuse of semantic structures. -/
/- Formation and reuse of semantic structures. -/
/- Formation and reuse of semantic structures.
Auxiliary declarations required by the selected proofs and their elaboration context. -/
import LTIntRelease.Chapter06.Core.LegacyIndexPhysicalModel

namespace LTIntRelease.LTInt.P05

open Finset

open scoped BigOperators

noncomputable section

theorem index_clog_nat_upper (m : ℕ) : indexCodeWidth m≤ m := by
  apply (Nat.le_pow_iff_clog_le (by decide : 1<2)).mp
  induction m with
  | zero=>norm_num
  | succ m ih=>
    rw [pow_succ]
    have hp : 0<2^m := by positivity
    omega

theorem index_clog_log_upper (m : ℕ) (hm : 1≤ m) :
    (indexCodeWidth m:ℝ)≤Real.log (m:ℝ)/Real.log 2+1 := by
  have hl : 0<Real.log 2 := Real.log_pos (by norm_num)
  by_cases h1 : m≤1
  · have he : m=1 := by omega
    subst m
    simp [indexCodeWidth,Nat.clog_of_right_le_one]
  · have h2 : 1< m := by omega
    have hk : 0< indexCodeWidth m := by
      by_contra! h
      have H := Nat.le_pow_clog (by decide : 1<2) m
      have he : indexCodeWidth m=0 := by omega
      change m≤2^(indexCodeWidth m) at H
      rw [he,pow_zero] at H
      omega
    have H := Nat.pow_pred_clog_lt_self (by decide : 1<2) h2
    change 2^(indexCodeWidth m-1)< m at H
    have H' : (2:ℝ)^(indexCodeWidth m-1)<(m:ℝ) := by exact_mod_cast H
    have hlog := Real.strictMonoOn_log (show 0<(2:ℝ)^(indexCodeWidth m-1) by positivity)
      (show 0<(m:ℝ) by exact_mod_cast (show 0< m by omega)) H'
    rw [Real.log_pow] at hlog
    have he : ((indexCodeWidth m-1:ℕ):ℝ)=(indexCodeWidth m:ℝ)-1 := by
      rw [Nat.cast_sub (by omega : 1≤ indexCodeWidth m),Nat.cast_one]
    rw [he] at hlog
    have hdiv := (le_div_iff₀ hl).mpr (le_of_lt hlog)
    linarith

theorem index_joint_dimension (n : ℕ) :
    Fintype.card (JointCoordinates n)=2*indexCodeWidth n := by
  simp [JointCoordinates,Fintype.card_sum]
  omega

theorem index_cap_polynomial (n : ℕ) (hn : 1≤n) :
    indexPredictionCount n≤30*n^2 := by
  unfold indexPredictionCount
  have h : 1≤n*n := one_le_mul_of_one_le_of_one_le hn hn
  nlinarith

theorem index_vocabulary_polynomial (n : ℕ) (hn : 1≤n) :
    Fintype.card (IndexFullToken n)≤33*n^2 := by
  rw [index_full_vocab_card]
  have h : 1≤n*n := one_le_mul_of_one_le_of_one_le hn hn
  have h' : n≤n*n := by nlinarith
  nlinarith

theorem index_numeric_plan_bounds (N V K W C G eta : ℝ)
    (hN : 1≤N) (hV : 1≤V) (hK : 0≤K) (hW : 0≤W)
    (hC : 0≤C) (hG : 0≤G) (hEta : 0<eta) :
    let a := indexTolerancePlan N V K W C G eta
    let t := min 1 eta
    a.marker≤64*N*(K+1) ∧
    a.joint≤32*N^2*(1+C)/t ∧
    a.suppress≤4*N*V/t ∧
    1/a.scale≤32*N*(K+2)*(1+(4*N*V/t)*(W+3)+C*(1+G))/t := by
  dsimp only [indexTolerancePlan]
  let t := min 1 eta
  have ht : 0<t := lt_min zero_lt_one hEta
  have hn : 0<N := by linarith
  have hv : 0<V := by linarith
  let M := Real.log (4*N*V/t)
  have hm := Real.log_le_sub_one_of_pos (show 0<4*N*V/t by positivity)
  have hM : M≤4*N*V/t := by dsimp [M]; linarith
  have hM0 : 0≤M := by
    apply Real.log_nonneg
    apply (le_div_iff₀ ht).mpr
    have H := one_le_mul_of_one_le_of_one_le hN hV
    linarith [min_le_left (1:ℝ) eta]
  let P := M*(W+3)+C*(1+G)
  have hp : 0≤P := by dsimp [P]; positivity
  have hP : P≤(4*N*V/t)*(W+3)+C*(1+G) :=
    add_le_add_right (mul_le_mul_of_nonneg_right hM (by linarith)) _
  have hd : 0<32*(K+1) := by positivity
  have hd' : 0<16*N*(1+C) := by positivity
  have hs : 0<32*N*(K+2)*(1+P) := by positivity
  have harg1 : N/(1/(32*(K+1)))=32*N*(K+1) := by
    field_simp [hd.ne']
    <;> ring
  have harg2 : N/(t/(16*N*(1+C)))=16*N^2*(1+C)/t := by
    field_simp [ht.ne',hd'.ne']
    <;> ring
  have hA := Real.log_le_sub_one_of_pos (show 0<32*N*(K+1) by positivity)
  have hL := Real.log_le_sub_one_of_pos (show 0<16*N^2*(1+C)/t by positivity)
  refine ⟨?_,?_,hM,?_⟩
  · rw [harg1]
    linarith
  · rw [harg2]
    apply (mul_le_mul_of_nonneg_left (hL.trans (sub_le_self _ zero_le_one)) (by norm_num : (0:ℝ)≤2)).trans_eq
    unfold t
    ring
  · change 1/(t/(32*N*(K+2)*(1+P)))≤_
    rw [show 1/(t/(32*N*(K+2)*(1+P)))=32*N*(K+2)*(1+P)/t by
      field_simp [ht.ne',hs.ne']]
    apply div_le_div_of_nonneg_right _ ht.le
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

-- Explicit logarithms, stronger than the polynomial envelope for A,lambda,M.

end

end LTIntRelease.LTInt.P05

