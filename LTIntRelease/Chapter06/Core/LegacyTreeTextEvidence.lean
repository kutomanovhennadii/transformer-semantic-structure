/- Formation and reuse of semantic structures. -/
/- Formation and reuse of semantic structures. -/
/- Formation and reuse of semantic structures. -/
/- Formation and reuse of semantic structures.
Auxiliary declarations required by the selected proofs and their elaboration context. -/
import LTIntRelease.Chapter06.Core.LegacyTreePrediction

namespace LTIntRelease.LTInt.P05

open Finset

open scoped BigOperators Classical

noncomputable section

def learnedTextAgrees (t : LearnedTree) {m : ℕ}
    (obs : List Bool → Option (LearnedToken m)) (x : LearnedText t m) : Prop :=
  ∀ i : Fin (learnedLeafCount t), ∀ a, obs (learnedLeafAddress t i)=some a → x i=a

def learnedTextEvidence (t : LearnedTree) (m : ℕ) (rho : ℝ)
    (obs : List Bool → Option (LearnedToken m)) : ℝ := by
  classical
  exact ∑ x : LearnedText t m, if learnedTextAgrees t obs x then learnedTextMass t m rho x else 0

theorem learned_text_evidence_world (t : LearnedTree) (m : ℕ) (rho : ℝ)
    (obs : List Bool → Option (LearnedToken m)) :
    learnedTextEvidence t m rho obs=
      ∑ w : LearnedWorld t m,
        if learnedTextAgrees t obs (learnedEmit t m w) then learnedWorldMass t m rho w else 0 := by
  classical
  unfold learnedTextEvidence
  have H := learned_text_expectation t m rho
    (fun x=>if learnedTextAgrees t obs x then 1 else 0)
  simpa [mul_ite] using H

def learnedSynonymFactor {m : ℕ} (o : Option (LearnedToken m))
    (b : Bool) (a : Fin m) : ℝ := by
  classical
  exact if ∀ x, o=some x → (b,a)=x then (1:ℝ)/m else 0

theorem learned_synonym_factor_total (m : ℕ) (hm : 0< m)
    (o : Option (LearnedToken m)) (b : Bool) :
    ∑ a:Fin m,learnedSynonymFactor o b a=learnedObsWeight m o (bitSign b) := by
  classical
  have hm' : (m:ℝ)≠0 := by exact_mod_cast hm.ne'
  cases o with
  | none=>simp [learnedSynonymFactor,learnedObsWeight,nsmul_eq_mul,hm']
  | some x=>
    rcases x with ⟨c,j⟩
    by_cases h : b=c
    · subst c
      simp [learnedSynonymFactor,learnedObsWeight,Prod.mk.injEq]
    · have hs : bitSign c≠bitSign b := by
        cases b <;> cases c <;> simp_all [bitSign] <;> norm_num
      simp [learnedSynonymFactor,learnedObsWeight,Prod.mk.injEq,h,hs]

theorem learned_synonym_factor_product (t : LearnedTree) (m : ℕ)
    (obs : List Bool → Option (LearnedToken m)) (w : Bool×(LearnedEdge t→Bool))
    (a : Fin (learnedLeafCount t)→Fin m) :
    (∏ i:Fin (learnedLeafCount t),
      learnedSynonymFactor (obs (learnedLeafAddress t i)) (learnedLeafBit t i w) (a i))=
      if learnedTextAgrees t obs (learnedEmit t m (w,a))
      then ∏ i:Fin (learnedLeafCount t),(1:ℝ)/m else 0 := by
  classical
  by_cases h : learnedTextAgrees t obs (learnedEmit t m (w,a))
  · rw [if_pos h]
    apply Finset.prod_congr rfl
    intro i _
    unfold learnedSynonymFactor
    apply if_pos
    exact h i
  · rw [if_neg h]
    unfold learnedTextAgrees at h
    push_neg at h
    obtain ⟨i,x,hx,hne⟩ := h
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    unfold learnedSynonymFactor
    apply if_neg
    intro H
    exact hne (H x hx)

theorem learned_list_product_index {A : Type*} (l : List A) (f : A→ℝ) :
    (l.map f).prod=∏ i:Fin l.length,f (l.get i) := by
  induction l with
  | nil=>simp
  | cons a l ih=>
    simp only [List.map_cons,List.prod_cons,List.length_cons,Fin.prod_univ_succ]
    exact congrArg (fun v=>f a * v) ih

theorem learned_evidence_leaf_index (t : LearnedTree) (m : ℕ)
    (obs : List Bool → Option (LearnedToken m)) (w : Bool×(LearnedEdge t→Bool)) :
    learnedEvidence t m obs w.1 w.2=
      ∏ i:Fin (learnedLeafCount t),
        learnedObsWeight m (obs (learnedLeafAddress t i)) (bitSign (learnedLeafBit t i w)) := by
  unfold learnedEvidence
  rw [learned_list_product_index]
  apply Finset.prod_congr rfl
  intro i _
  rw [learned_leaf_bit_sign]
  rfl

theorem learned_synonym_marginal_evidence (t : LearnedTree) (m : ℕ) (hm : 0< m)
    (obs : List Bool → Option (LearnedToken m)) (w : Bool×(LearnedEdge t→Bool)) :
    (∑ a:Fin (learnedLeafCount t)→Fin m,
      if learnedTextAgrees t obs (learnedEmit t m (w,a))
      then ∏ i:Fin (learnedLeafCount t),(1:ℝ)/m else 0)=
      learnedEvidence t m obs w.1 w.2 := by
  classical
  simp_rw [← learned_synonym_factor_product t m obs w]
  rw [← Fintype.prod_sum (fun i a=>learnedSynonymFactor (obs (learnedLeafAddress t i)) (learnedLeafBit t i w) a)]
  simp_rw [learned_synonym_factor_total m hm]
  exact (learned_evidence_leaf_index t m obs w).symm

theorem learned_text_evidence_exact (t : LearnedTree) (m : ℕ) (hm : 0< m)
    (rho : ℝ) (obs : List Bool → Option (LearnedToken m)) :
    learnedTextEvidence t m rho obs=learnedMarginalEvidence t m rho 0 obs := by
  classical
  rw [learned_text_evidence_world,Fintype.sum_prod_type]
  have h (w : Bool×(LearnedEdge t→Bool)) :
      (∑ a:Fin (learnedLeafCount t)→Fin m,
        if learnedTextAgrees t obs (learnedEmit t m (w,a))
        then learnedWorldMass t m rho (w,a) else 0)=
      treeRootEdgeMass rho w*learnedEvidence t m obs w.1 w.2 := by
    unfold learnedWorldMass
    rw [← learned_synonym_marginal_evidence t m hm obs w, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    rw [mul_ite,mul_zero]
  simp_rw [h]
  rw [Fintype.sum_prod_type]
  unfold learnedMarginalEvidence learnedLikelihood treeRootEdgeMass learnedPrior
  simp only [mul_zero,add_zero]
  apply Finset.sum_congr rfl
  intro s _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro z _
  ring

theorem learned_actual_text_evidence_ratio (t : LearnedTree) (m : ℕ) (hm : 0< m)
    (rho : ℝ) (hr : 0≤rho ∧ rho<1)
    (obs : List Bool→Option (LearnedToken m)) (p : List Bool)
    (hp : p∈learnedLeafPaths t) (hmiss : obs p=none) (x : LearnedToken m) :
    learnedTextEvidence t m rho (learnedObserve obs p x)/learnedTextEvidence t m rho obs=
      treeTokenProb m (learnedPredictionMean m rho t obs p 0) x := by
  rw [learned_text_evidence_exact t m hm,learned_text_evidence_exact t m hm]
  exact learned_target_evidence_ratio t m hm rho 0 hr (by simpa using hr.1) obs p hp hmiss x

end

end LTIntRelease.LTInt.P05

