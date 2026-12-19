/- Formation and reuse of semantic structures. -/
/- Formation and reuse of semantic structures. -/
/- Formation and reuse of semantic structures. -/
/- Formation and reuse of semantic structures.
Auxiliary declarations required by the selected proofs and their elaboration context. -/
import LTIntRelease.Chapter06.Core.LegacyTreeTaggedDown

namespace LTIntRelease.LTInt.P05

open Finset

open scoped BigOperators

noncomputable section

def TreeTagged.sumList {A : Type} : List (TreeTagged A)→TreeTagged A
  | []=>.plain (.const 0)
  | e::es=>e.add (TreeTagged.sumList es)

theorem tree_tag_sum_erase {A : Type} (es : List (TreeTagged A)) :
    (TreeTagged.sumList es).expr=TreeArithmetic.sumList (es.map TreeTagged.expr) := by
  induction es <;> simp [TreeTagged.sumList,TreeTagged.add,TreeTagged.plain,TreeArithmetic.sumList, *]

theorem tree_tag_sum_valid {A : Type} (es : List (TreeTagged A)) (h : ∀ a∈es,a.Valid) :
    (TreeTagged.sumList es).Valid := by
  induction es with
  | nil=>exact tree_tag_plain_valid _
  | cons a es ih =>
    exact tree_tag_add_valid _ _ (h a (by simp))
      (ih (fun b hb=>h b (List.mem_cons_of_mem _ hb)))

theorem tree_tag_sum_eval {A : Type} (es : List (TreeTagged A)) (f : A→ℝ) (z : ℝ) :
    (TreeTagged.sumList es).eval f z=(es.map (fun e=>e.eval f z)).sum := by
  induction es <;> simp [TreeTagged.sumList,tree_tag_plain_eval,tree_tag_add_eval,TreeArithmetic.eval, *]

def treeMarkedBranchMean (t : LearnedTree) (R : ℝ) (hR : 0≤R∧R<1)
    (v : List Bool) (k : Fin (learnedLeafCount t)) : TreeTagged (TreeInput (learnedLeafCount t)) :=
  treeTagDownAt R hR (.input .rho) t (treeBranchObservation t k)
    (learnedLeafAddress t k) v (.plain (.const 0))

def treeMarkedBranchLogit (t : LearnedTree) (R : ℝ) (hR : 0≤R∧R<1)
    (v : List Bool) (k : Fin (learnedLeafCount t)) (b : Bool) :
    TreeTagged (TreeInput (learnedLeafCount t)) :=
  .mul (.plain (.input (.pos k))) (treeTagLogit R hR b (treeMarkedBranchMean t R hR v k))

def treeMarkedPositionLogit (t : LearnedTree) (R : ℝ) (hR : 0≤R∧R<1)
    (v : List Bool) (b : Bool) : TreeTagged (TreeInput (learnedLeafCount t)) :=
  TreeTagged.sumList (List.ofFn (fun k=>treeMarkedBranchLogit t R hR v k b))

theorem tree_marked_branch_mean_erase (t : LearnedTree) (R : ℝ) (hR : 0≤R∧R<1)
    (v : List Bool) (k : Fin (learnedLeafCount t)) :
    (treeMarkedBranchMean t R hR v k).expr=treeBranchMean t R hR k := by
  unfold treeMarkedBranchMean treeBranchMean
  rw [tree_tag_down_erase]
  rfl

theorem tree_marked_branch_logit_erase (t : LearnedTree) (R : ℝ) (hR : 0≤R∧R<1)
    (v : List Bool) (k : Fin (learnedLeafCount t)) (b : Bool) :
    (treeMarkedBranchLogit t R hR v k b).expr=treeBranchLogit t R hR k b := by
  unfold treeMarkedBranchLogit treeBranchLogit TreeTagged.mul
  simp [tree_tag_logit_erase,tree_marked_branch_mean_erase,TreeTagged.plain]

theorem tree_marked_position_erase (t : LearnedTree) (R : ℝ) (hR : 0≤R∧R<1)
    (v : List Bool) (b : Bool) :
    (treeMarkedPositionLogit t R hR v b).expr=treePositionLogit t R hR b := by
  unfold treeMarkedPositionLogit treePositionLogit
  rw [tree_tag_sum_erase,List.map_ofFn]
  simp_rw [Function.comp_def,tree_marked_branch_logit_erase]

theorem tree_marked_branch_valid (t : LearnedTree) (R : ℝ) (hR : 0≤R∧R<1)
    (v : List Bool) (k : Fin (learnedLeafCount t)) (b : Bool) :
    (treeMarkedBranchLogit t R hR v k b).Valid := by
  apply tree_tag_mul_valid _ _ (tree_tag_plain_valid _)
  apply tree_tag_logit_valid
  exact tree_tag_down_valid _ _ _ _ _ _ _ _ (tree_tag_plain_valid _)

theorem tree_marked_position_valid (t : LearnedTree) (R : ℝ) (hR : 0≤R∧R<1)
    (v : List Bool) (b : Bool) : (treeMarkedPositionLogit t R hR v b).Valid := by
  apply tree_tag_sum_valid
  intro a ha
  obtain ⟨k,rfl⟩:=List.mem_ofFn.mp ha
  exact tree_marked_branch_valid t R hR v k b

theorem tree_marked_branch_mean_eval {m : ℕ} (t : LearnedTree) (R rho z : ℝ)
    (hR : 0≤R∧R<1) (hr : 0≤rho∧rho≤R) (hz : |z|≤1)
    (i : Fin (learnedLeafCount t)) (x : LearnedText t m) (v : List Bool) :
    (treeMarkedBranchMean t R hR v i).eval (treeNaturalRead t rho i x) z=
      learnedDownOverride rho t (learnedPrefixObservation t i.val x) (learnedLeafAddress t i) v 0 z := by
  unfold treeMarkedBranchMean
  have H:=tree_tag_down_eval (treeNaturalRead t rho i x) R z hR hz
    (.input .rho) (by simpa [TreeArithmetic.eval,treeNaturalRead] using hr)
    t (treeBranchObservation t i) (learnedPrefixObservation t i.val x)
    (tree_branch_observation_exact t rho i x) (learnedLeafAddress t i) v
    (.plain (.const 0)) (by simp [tree_tag_plain_eval,TreeArithmetic.eval,treeNaturalRead,hr.1])
  simpa [tree_tag_plain_eval,TreeArithmetic.eval,treeNaturalRead] using H

theorem tree_marked_position_eval {m : ℕ} (t : LearnedTree) (R rho z : ℝ)
    (hR : 0≤R∧R<1) (hr : 0≤rho∧rho≤R) (hz : |z|≤1)
    (i : Fin (learnedLeafCount t)) (x : LearnedText t m) (v : List Bool) (b : Bool) :
    (treeMarkedPositionLogit t R hR v b).eval (treeNaturalRead t rho i x) z=
      Real.log (1+bitSign b*learnedDownOverride rho t (learnedPrefixObservation t i.val x)
        (learnedLeafAddress t i) v 0 z) := by
  unfold treeMarkedPositionLogit
  rw [tree_tag_sum_eval,List.map_ofFn,List.sum_ofFn]
  let f:=treeNaturalRead t rho i x
  have H (k : Fin (learnedLeafCount t)) :
      (treeMarkedBranchLogit t R hR v k b).eval f z=
        (if k=i then 1 else 0)*(treeTagLogit R hR b (treeMarkedBranchMean t R hR v k)).eval f z := by
    simp [treeMarkedBranchLogit,tree_tag_mul_eval,tree_tag_plain_eval,TreeArithmetic.eval,f,treeNaturalRead]
  change (∑ k : Fin (learnedLeafCount t), (treeMarkedBranchLogit t R hR v k b).eval (treeNaturalRead t rho i x) z) = _
  unfold f at H
  simp_rw [H]
  rw [Finset.sum_eq_single i]
  · simp only [if_true,one_mul]
    have h:=tree_marked_branch_mean_eval t R rho z hR hr hz i x v
    have hρ : 0≤rho∧rho<1:=⟨hr.1,hr.2.trans_lt hR.2⟩
    rw [tree_tag_logit_eval _ _ _ _ _ _
      (by rw [h];exact (learned_down_override_range t rho 0 z hρ (by simpa using hr.1) hz _ _ _).trans hr.2),h]
  · intro k _ hk
    simp [hk]
  · simp

end

end LTIntRelease.LTInt.P05

