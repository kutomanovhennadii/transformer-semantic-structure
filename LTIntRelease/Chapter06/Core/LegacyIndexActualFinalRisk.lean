/- Formation and reuse of semantic structures. -/
/- Formation and reuse of semantic structures. -/
/- Formation and reuse of semantic structures. -/
/- Formation and reuse of semantic structures.
Auxiliary declarations required by the selected proofs and their elaboration context. -/
import LTIntRelease.Chapter06.Core.LegacyDenseIndexCodes

namespace LTIntRelease.LTInt.P05

open Finset LTIntRelease.LTInt.P01R LTIntRelease.LTabs.A04

open scoped BigOperators

noncomputable section

section Ordinary

variable {T : Type*} [Fintype T] [DecidableEq T] [Nonempty T]

theorem index_soft_full_positive (z : T→ℝ) (t : T) :
    0<soft univ z t := soft_pos univ univ_nonempty z t (mem_univ t)

theorem index_soft_full_mass (z : T→ℝ) :
    ∑ t,soft univ z t=1 := (soft_prob univ univ_nonempty z).2

theorem index_ordinary_excess_nonnegative (p z : T→ℝ)
    (hp : ∀ t,0≤p t) (hm : ∑ t,p t=1) : 0≤ indexOrdinaryExcess p z := by
  have H (t : T) : p t-soft univ z t≤
      p t*(Real.log (p t)-Real.log (soft univ z t)) := by
    have hq := index_soft_full_positive z t
    by_cases h : p t=0
    · simp [h,hq.le]
    · have ht : 0<p t := lt_of_le_of_ne (hp t) (Ne.symm h)
      have hlog := Real.log_le_sub_one_of_pos (div_pos hq ht)
      rw [Real.log_div hq.ne' ht.ne'] at hlog
      have hmul := mul_le_mul_of_nonneg_left hlog ht.le
      have he : p t*(soft univ z t/p t)=soft univ z t := by field_simp
      nlinarith only [hmul,he]
  have H' := Finset.sum_le_sum (fun t (_:t∈(univ:Finset T))=>H t)
  rw [Finset.sum_sub_distrib,hm,index_soft_full_mass,sub_self] at H'
  exact H'

theorem index_soft_two_mass (z : T→ℝ) (t0 t1 : T) (h : t0≠t1) :
    soft univ z t0+soft univ z t1≤1 := by
  have H := Finset.sum_le_sum_of_subset_of_nonneg
    (show ({t0,t1}:Finset T)⊆univ from subset_univ _)
    (fun t _ _=>(index_soft_full_positive z t).le)
  rw [index_soft_full_mass] at H
  simpa [Finset.sum_pair h] using H

theorem index_soft_log_ratio (z : T→ℝ) (t0 t1 : T) :
    Real.log (soft univ z t1/soft univ z t0)=z t1-z t0 := by
  have hD : 0< LTabs.A04.mass univ (fun t=>Real.exp (z t)) :=
    mass_pos univ univ_nonempty _ (fun _ _=>Real.exp_pos _)
  unfold soft LTabs.A04.weight
  rw [show Real.exp (z t1)/LTabs.A04.mass univ (fun t=>Real.exp (z t))/
      (Real.exp (z t0)/LTabs.A04.mass univ (fun t=>Real.exp (z t)))=
      Real.exp (z t1)/Real.exp (z t0) by
        field_simp [(Real.exp_pos (z t0)).ne',hD.ne']]
  rw [Real.log_div (Real.exp_pos _).ne' (Real.exp_pos _).ne',Real.log_exp,Real.log_exp]

end Ordinary

variable {n : ℕ}

theorem index_answer_names_distinct (n : ℕ) :
    indexBitEmission n false≠indexBitEmission n true :=
  fun h=>Bool.false_ne_true ((indexBitEmission n).injective h)

theorem index_final_law_support (b : Bool) (t : IndexFullToken n)
    (h : t∉({indexBitEmission n false,indexBitEmission n true}:Finset (IndexFullToken n))) :
    indexFinalLaw b t=0 := by
  cases t with
  | bos=>rfl
  | eos=>rfl
  | lex t=>
    cases t <;> try rfl
    case name a=>
      cases a <;> try rfl
      case y c=>
        cases c <;> simp [indexBitEmission] at h

theorem index_bayes_binary_entropy :
    (3/4:ℝ)*Real.log (3/4)+(1/4:ℝ)*Real.log (1/4)=
      -indexLogLoss (Real.log 3) := by
  unfold indexLogLoss
  rw [Real.exp_log (by norm_num : (0:ℝ)<3)]
  rw [Real.log_div (by norm_num : (3:ℝ)≠0) (by norm_num : (4:ℝ)≠0),
    Real.log_div (by norm_num : (1:ℝ)≠0) (by norm_num : (4:ℝ)≠0),Real.log_one]
  norm_num
  ring

theorem index_final_law_excess_exact (b : Bool) (z : IndexFullToken n→ℝ) :
    indexOrdinaryExcess (indexFinalLaw b) z=
      indexCE b (soft univ z (indexBitEmission n false))
        (soft univ z (indexBitEmission n true))-indexLogLoss (Real.log 3) := by
  classical
  let t0 := indexBitEmission n false
  let t1 := indexBitEmission n true
  let f := fun t=>indexFinalLaw b t*(Real.log (indexFinalLaw b t)-Real.log (soft univ z t))
  have h : (∑ t∈({t0,t1}:Finset (IndexFullToken n)),f t)=∑ t,f t := by
    apply Finset.sum_subset (subset_univ _)
    intro t _ ht
    simp [f,index_final_law_support b t ht]
  unfold indexOrdinaryExcess
  change (∑ t,f t)=_
  rw [← h,Finset.sum_pair (index_answer_names_distinct n)]
  cases b <;>
    simp only [f,t0,t1,indexBitEmission,indexFinalLaw,indexBitKernel,indexCE,
      trueProb,wrongProb,if_true,Bool.false_eq_true, Bool.true_eq_false, if_false] <;>
    linarith only [index_bayes_binary_entropy]

-- Uniform array law is the actual table marginal.

def indexTableMass (n : ℕ) (_ : IndexBits n) : ℝ :=
  1/(Fintype.card (IndexBits n):ℝ)

theorem index_table_mass_total (n : ℕ) :
    ∑ B:IndexBits n,indexTableMass n B=1 := by
  have hc : (Fintype.card (IndexBits n):ℝ)≠0 := by exact_mod_cast Fintype.card_ne_zero
  simp [indexTableMass,nsmul_eq_mul,hc]

theorem index_table_mass_nonnegative (n : ℕ) (B : IndexBits n) :
    0≤ indexTableMass n B := by unfold indexTableMass; positivity

def indexAddressAt (n : ℕ) (hn : 0<n) (i : ℕ) : Fin n×Fin n :=
  if hi:i<n*n then addressEnumeration n ⟨i,hi⟩ else (⟨0,hn⟩,⟨0,hn⟩)

def indexEnumeratedBit (n : ℕ) (hn : 0<n) (i : ℕ) (B : IndexBits n) : Bool :=
  B (indexAddressAt n hn i).1 (indexAddressAt n hn i).2

def indexTableEnumeration (n : ℕ) : IndexBits n≃(Fin (n*n)→Bool) where
  toFun B i:=B (addressEnumeration n i).1 (addressEnumeration n i).2
  invFun b u v:=b ((addressEnumeration n).symm (u,v))
  left_inv B:=by funext u v; simp
  right_inv b:=by funext i; simp

theorem index_table_pre_exact (n : ℕ) (hn : 0<n) (B : IndexBits n) :
    pre (indexEnumeratedBit n hn) (n*n) B=indexTableEnumeration n B := by
  funext i
  simp [pre,indexEnumeratedBit,indexAddressAt,indexTableEnumeration,i.isLt]

theorem index_table_pre_uniform (n : ℕ) (hn : 0<n) (b : Fin (n*n)→Bool) :
    prb (indexTableMass n) (pre (indexEnumeratedBit n hn) (n*n)) b=1/(2:ℝ)^(n*n) := by
  classical
  have hf : (univ:Finset (IndexBits n)).filter
      (fun B=>pre (indexEnumeratedBit n hn) (n*n) B=b)={(indexTableEnumeration n).symm b} := by
    ext B
    simp only [mem_filter,mem_univ,true_and,mem_singleton,index_table_pre_exact]
    exact (indexTableEnumeration n).apply_eq_iff_eq_symm_apply
  unfold prb
  rw [hf,Finset.sum_singleton,indexTableMass,index_table_card,Nat.cast_pow,Nat.cast_ofNat]

def indexFinalRisk (n : ℕ) (hn : 0<n)
    (z : IndexBits n→Fin n×Fin n→IndexFullToken n→ℝ) : ℝ :=
  (∑ i∈range (n*n),∑ B:IndexBits n,indexTableMass n B*
    indexOrdinaryExcess (indexFinalLaw (indexEnumeratedBit n hn i B))
      (z B (indexAddressAt n hn i)))/(n*n:ℕ)

theorem index_final_risk_nonnegative (n : ℕ) (hn : 0<n)
    (z : IndexBits n→Fin n×Fin n→IndexFullToken n→ℝ) :
    0≤ indexFinalRisk n hn z := by
  unfold indexFinalRisk
  apply div_nonneg _ (by positivity)
  apply Finset.sum_nonneg
  intro i hi
  apply Finset.sum_nonneg
  intro B _
  apply mul_nonneg (index_table_mass_nonnegative n B)
  rw [index_final_law_excess_exact]
  have h := indexCE_margin (indexEnumeratedBit n hn i B)
    (soft univ (z B (indexAddressAt n hn i)) (indexBitEmission n false))
    (soft univ (z B (indexAddressAt n hn i)) (indexBitEmission n true)) 0
    (index_soft_full_positive _ _) (index_soft_full_positive _ _)
    (index_soft_two_mass _ _ _ (index_answer_names_distinct n))
    (Real.log_pos (by norm_num : (1:ℝ)<3))
  have h0 : 0≤(if indexSignedLogit (indexEnumeratedBit n hn i B)
    (soft univ (z B (indexAddressAt n hn i)) (indexBitEmission n false))
    (soft univ (z B (indexAddressAt n hn i)) (indexBitEmission n true))≤0
      then indexMarginPrice 0 else 0) := by
    split <;> simp [indexMarginPrice_pos 0 (Real.log_pos (by norm_num : (1:ℝ)<3)) |>.le]
  exact h0.trans h

theorem index_final_risk_margin (n : ℕ) (hn : 0<n)
    (z : IndexBits n→Fin n×Fin n→IndexFullToken n→ℝ)
    (gamma : ℝ) (hg : gamma<Real.log 3) :
    (∑ i∈range (n*n),prb (indexTableMass n) (fun B=>decide
      ((if indexEnumeratedBit n hn i B then 1 else -1)*
        indexLogitContrast (z B (indexAddressAt n hn i))≤gamma)) true)/(n*n:ℕ)≤
      indexFinalRisk n hn z/indexMarginPrice gamma := by
  let q0 := fun i B=>soft univ (z B (indexAddressAt n hn i)) (indexBitEmission n false)
  let q1 := fun i B=>soft univ (z B (indexAddressAt n hn i)) (indexBitEmission n true)
  have hp (i : ℕ) (hi : i<n*n) (B : IndexBits n) :
      0<q0 i B ∧ 0<q1 i B ∧ q0 i B+q1 i B≤1 :=
    ⟨index_soft_full_positive _ _,index_soft_full_positive _ _,
      index_soft_two_mass _ _ _ (index_answer_names_distinct n)⟩
  have hDelta : (∑ i∈range (n*n),∑ B:IndexBits n,indexTableMass n B*
      (indexCE (indexEnumeratedBit n hn i B) (q0 i B) (q1 i B)-
        indexLogLoss (Real.log 3)))/(n*n:ℕ)≤ indexFinalRisk n hn z := by
    unfold indexFinalRisk
    simp_rw [index_final_law_excess_exact]
    exact le_rfl
  have H := index_margin_probability (indexTableMass n) (index_table_mass_nonnegative n)
    (n*n) (Nat.mul_pos hn hn) (indexEnumeratedBit n hn) q0 q1 hp gamma
    (indexFinalRisk n hn z) hg hDelta
  have he (i : ℕ) (B : IndexBits n) :
      indexSignedLogit (indexEnumeratedBit n hn i B) (q0 i B) (q1 i B)=
        (if indexEnumeratedBit n hn i B then 1 else -1)*
          indexLogitContrast (z B (indexAddressAt n hn i)) := by
    unfold indexSignedLogit indexLogitContrast q0 q1
    rw [index_soft_log_ratio]
  simp_rw [he] at H
  exact H

end

end LTIntRelease.LTInt.P05

