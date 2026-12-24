/- Formation and reuse of semantic structures.
In the paper: Appendix G.5.
Related paper statements: Proposition 844. -/
import LTIntRelease.Chapter06.Core.LegacyIndexActualExcess

namespace LTIntRelease.LTInt.P05

open Finset LTIntRelease.LTInt.P01R LTIntRelease.LTabs.A04

open scoped BigOperators

noncomputable section

section FiniteTower

variable {X H T : Type*} [Fintype X] [Fintype H] [Fintype T]
  [DecidableEq H] [DecidableEq T]

theorem index_prb_expectation (m : X→ℝ) (P : X→H) (f : H→ℝ) :
    ∑ h,prb m P h*f h=∑ x,m x*f (P x) := by
  classical
  unfold prb
  simp only [Finset.sum_mul,Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  simp [eq_comm]

-- Conditional probabilities in the tower are actual mass ratios.
-- Zero-mass fibers contribute zero, including off-support histories.

theorem index_conditional_tower (m : X→ℝ) (hm : ∀ x,0≤ m x)
    (P : X→H) (N : X→T) (f : H→T→ℝ) :
    ∑ x,m x*(∑ t,
      (prb m (fun z=>(P z,N z)) (P x,t)/prb m P (P x))*f (P x) t)=
      ∑ x,m x*f (P x) (N x) := by
  classical
  let J := fun h t=>prb m (fun z=>(P z,N z)) (h,t)
  let D := fun h=>prb m P h
  have hrow (h : H) :
      D h*(∑ t,J h t/D h*f h t)=∑ t,J h t*f h t := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro t _
    by_cases hd : D h=0
    · have hle : J h t≤D h :=
        prb_le_of_imp m hm _ _ _ _ (fun x hx=>congrArg Prod.fst hx)
      have hj : J h t=0 := le_antisymm (hle.trans_eq hd)
        (prb_nonneg m hm _ _)
      rw [hd,hj]
      simp
    · field_simp [hd]
  have H1 := index_prb_expectation m P (fun h=>∑ t,J h t/D h*f h t)
  have H2 := index_prb_expectation m (fun x=>(P x,N x))
    (fun ht=>f ht.1 ht.2)
  change (∑ h,D h*(∑ t,J h t/D h*f h t))=_ at H1
  simp_rw [hrow] at H1
  rw [Fintype.sum_prod_type] at H2
  exact H1.symm.trans H2

end FiniteTower

variable {n : ℕ}

-- Representative selection is only a proof device to factor a
-- causal function through the actual finite observed prefix.

def indexPrefixLogits (hn : 0<n) (A lam eps s M : ℝ)
    (he : 0<eps) (i : ℕ) (h : Fin (i+1)→IndexFullToken n) :
    IndexFullToken n→ℝ :=
  if hh : ∃ w:IndexLawWorld n,indexPrefixAt i w=h then
    let w := Classical.choose hh
    actualScheduledLogit n hn w.1 w.2.1 w.2.2.1 w.2.2.2 A lam eps s M he i
  else fun _=>0

theorem index_prefix_logits_exact (hn : 0<n) (A lam eps s M : ℝ)
    (he : 0<eps) (i : ℕ) (w : IndexLawWorld n) :
    indexPrefixLogits hn A lam eps s M he i (indexPrefixAt i w)=
      actualScheduledLogit n hn w.1 w.2.1 w.2.2.1 w.2.2.2 A lam eps s M he i := by
  classical
  unfold indexPrefixLogits
  let h : ∃ z:IndexLawWorld n,indexPrefixAt i z=indexPrefixAt i w := ⟨w,rfl⟩
  rw [dif_pos h]
  funext t
  exact scheduled_actual_prefix_causal hn A lam eps s M he i
    (Classical.choose h) w (Classical.choose_spec h) t

def indexObservedNLL (hn : 0<n) (A lam eps s M : ℝ)
    (he : 0<eps) : ℝ :=
  ∑ i:Fin (indexPredictionCount n),∑ w:IndexLawWorld n,
    indexWorldMass n w*(-Real.log (soft univ
      (actualScheduledLogit n hn w.1 w.2.1 w.2.2.1 w.2.2.2
        A lam eps s M he i.val) (indexNextAt i.val w)))

def indexBayesNLL (n : ℕ) : ℝ :=
  ∑ i:Fin (indexPredictionCount n),∑ w:IndexLawWorld n,
    indexWorldMass n w*(-Real.log (indexActualLaw i.val w (indexNextAt i.val w)))

theorem index_conditional_excess_observed (hn : 0<n) (A lam eps s M : ℝ)
    (he : 0<eps) (i : ℕ) :
    ∑ w:IndexLawWorld n,indexWorldMass n w*actualIndexExcess hn A lam eps s M he i w=
    ∑ w:IndexLawWorld n,indexWorldMass n w*
      (Real.log (indexActualLaw i w (indexNextAt i w))-
        Real.log (soft univ
          (actualScheduledLogit n hn w.1 w.2.1 w.2.2.1 w.2.2.2 A lam eps s M he i)
          (indexNextAt i w))) := by
  classical
  let m := indexWorldMass n
  let P := indexPrefixAt (n:=n) i
  let N := indexNextAt (n:=n) i
  let f := fun h t=>Real.log (prb m (fun z=>(P z,N z)) (h,t)/prb m P h)-
    Real.log (soft univ (indexPrefixLogits hn A lam eps s M he i h) t)
  have H := index_conditional_tower m index_world_nonnegative P N f
  have hleft (w : IndexLawWorld n) :
      actualIndexExcess hn A lam eps s M he i w=
        ∑ t,(prb m (fun z=>(P z,N z)) (P w,t)/prb m P (P w))*f (P w) t := by
    unfold actualIndexExcess indexOrdinaryExcess
    dsimp only [f]
    rw [index_prefix_logits_exact]
    rfl
  have hright (w : IndexLawWorld n) :
      f (P w) (N w)=Real.log (indexActualLaw i w (indexNextAt i w))-
        Real.log (soft univ
          (actualScheduledLogit n hn w.1 w.2.1 w.2.2.1 w.2.2.2 A lam eps s M he i)
          (indexNextAt i w)) := by
    dsimp only [f,P,N,m]
    rw [index_prefix_logits_exact]
    rfl
  simp_rw [hleft]
  exact H.trans (Finset.sum_congr rfl (fun w _=>congrArg (fun z=>m w*z) (hright w)))

/- Paper: Proposition 844 "Two attention blocks" (Appendix G.5). -/
theorem index_ordinary_nll_identity (hn : 0<n) (A lam eps s M : ℝ)
    (he : 0<eps) :
    indexObservedNLL hn A lam eps s M he-indexBayesNLL n=
      indexOrdinarySequenceExcess hn A lam eps s M he := by
  unfold indexObservedNLL indexBayesNLL indexOrdinarySequenceExcess
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_sub_distrib,index_conditional_excess_observed]
  apply Finset.sum_congr rfl
  intro w _
  ring

end

end LTIntRelease.LTInt.P05

