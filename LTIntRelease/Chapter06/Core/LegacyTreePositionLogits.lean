/- Formation and reuse of semantic structures. -/
/- Formation and reuse of semantic structures. -/
/- Formation and reuse of semantic structures. -/
/- Formation and reuse of semantic structures.
Auxiliary declarations required by the selected proofs and their elaboration context. -/
import LTIntRelease.Chapter06.Core.LegacyTreeFreshRegisterCompiler

namespace LTIntRelease.LTInt.P05

open Finset LTIntRelease.Literature.ModernCausal

open LocalMaps DenseDecoder

open scoped BigOperators

noncomputable section

inductive TreeInput (N : ℕ)
  | rho
  | pos (i : Fin N)
  | sign (i : Fin N)

def TreeArithmetic.rename {A B : Type} (f : A→B) : TreeArithmetic A→TreeArithmetic B
  | .input a=>.input (f a)
  | .const c=>.const c
  | .add x y=>.add (x.rename f) (y.rename f)
  | .mul x y=>.mul (x.rename f) (y.rename f)
  | .inv x c hc=>.inv (x.rename f) c hc
  | .log x c hc=>.log (x.rename f) c hc
  | .clip x a b h=>.clip (x.rename f) a b h

theorem tree_arith_rename_eval {A B : Type} (f : A→B)
    (e : TreeArithmetic A) (v : B→ℝ) :
    (e.rename f).eval v=e.eval (v∘f) := by
  induction e <;> simp [TreeArithmetic.rename,TreeArithmetic.eval,Function.comp_def, *]

theorem tree_arith_rename_paths {A B : Type} (f : A→B) (e : TreeArithmetic A) :
    (e.rename f).paths=e.paths := by
  induction e <;> simp [TreeArithmetic.rename,TreeArithmetic.paths, *]

def TreeArithmetic.sumList {A : Type} (es : List (TreeArithmetic A)) : TreeArithmetic A :=
  es.foldr TreeArithmetic.add (.const 0)

theorem tree_arith_sum_list {A : Type} (v : A→ℝ) (es : List (TreeArithmetic A)) :
    (TreeArithmetic.sumList es).eval v=(es.map (TreeArithmetic.eval v)).sum := by
  unfold TreeArithmetic.sumList
  induction es <;> simp [TreeArithmetic.eval, *]

def treeBranchObservation (t : LearnedTree) (k : Fin (learnedLeafCount t))
    (p : List Bool) : TreeArithmetic (TreeInput (learnedLeafCount t)) := by
  classical
  exact if h : ∃ j:Fin (learnedLeafCount t),j.val<k.val∧learnedLeafAddress t j=p
    then .input (.sign (Classical.choose h)) else .const 0

def treeBranchMean (t : LearnedTree) (R : ℝ) (hR : 0≤R∧R<1)
    (k : Fin (learnedLeafCount t)) : TreeArithmetic (TreeInput (learnedLeafCount t)) :=
  tree_arith_down R hR (.input .rho) t (treeBranchObservation t k)
    (learnedLeafAddress t k) (.const 0)

def treeBranchLogit (t : LearnedTree) (R : ℝ) (hR : 0≤R∧R<1)
    (k : Fin (learnedLeafCount t)) (b : Bool) : TreeArithmetic (TreeInput (learnedLeafCount t)) :=
  .mul (.input (.pos k)) (tree_arith_logit R hR b (treeBranchMean t R hR k))

def treePositionLogit (t : LearnedTree) (R : ℝ) (hR : 0≤R∧R<1)
    (b : Bool) : TreeArithmetic (TreeInput (learnedLeafCount t)) :=
  TreeArithmetic.sumList ((List.ofFn (fun k=>treeBranchLogit t R hR k b)))

def treeNaturalRead {m : ℕ} (t : LearnedTree) (rho : ℝ)
    (i : Fin (learnedLeafCount t)) (x : LearnedText t m) : TreeInput (learnedLeafCount t)→ℝ
  | .rho=>rho
  | .pos k=>if k=i then 1 else 0
  | .sign j=>if j.val< i.val then bitSign (x j).1 else 0

theorem tree_branch_observation_exact {m : ℕ} (t : LearnedTree) (rho : ℝ)
    (i : Fin (learnedLeafCount t)) (x : LearnedText t m) (p : List Bool) :
    (treeBranchObservation t i p).eval (treeNaturalRead t rho i x)=
      learnedObservedSign (learnedPrefixObservation t i.val x p) := by
  classical
  unfold treeBranchObservation learnedPrefixObservation
  split
  · rename_i h
    simp [TreeArithmetic.eval,treeNaturalRead,learnedObservedSign,(Classical.choose_spec h).1]
  · simp [TreeArithmetic.eval,learnedObservedSign]

theorem tree_branch_mean_exact {m : ℕ} (t : LearnedTree) (R rho : ℝ)
    (hR : 0≤R∧R<1) (hr : 0≤rho∧rho≤R)
    (i : Fin (learnedLeafCount t)) (x : LearnedText t m) :
    (treeBranchMean t R hR i).eval (treeNaturalRead t rho i x)=
      learnedDown rho t (learnedPrefixObservation t i.val x) (learnedLeafAddress t i) 0 := by
  unfold treeBranchMean
  exact tree_arith_down_exact (treeNaturalRead t rho i x) R hR (.input .rho) hr t _ _
    (tree_branch_observation_exact t rho i x) _ (.const 0) (by simp [TreeArithmetic.eval,treeNaturalRead,hr.1])

theorem tree_position_logit_exact {m : ℕ} (t : LearnedTree) (R rho : ℝ)
    (hR : 0≤R∧R<1) (hr : 0≤rho∧rho≤R)
    (i : Fin (learnedLeafCount t)) (x : LearnedText t m) (b : Bool) :
    (treePositionLogit t R hR b).eval (treeNaturalRead t rho i x)=
      Real.log (1+bitSign b*learnedDown rho t (learnedPrefixObservation t i.val x)
        (learnedLeafAddress t i) 0) := by
  classical
  let v:=treeNaturalRead t rho i x
  unfold treePositionLogit
  rw [tree_arith_sum_list,List.map_ofFn,List.sum_ofFn]
  have H : ∀ k:Fin (learnedLeafCount t), (treeBranchLogit t R hR k b).eval v=
      if k=i then (tree_arith_logit R hR b (treeBranchMean t R hR i)).eval v else 0 := by
    intro k
    by_cases h:k=i
    · subst k; simp [treeBranchLogit,TreeArithmetic.eval,treeNaturalRead,v]
    · simp [treeBranchLogit,TreeArithmetic.eval,treeNaturalRead,v,h]
  change (∑ k : Fin (learnedLeafCount t), (treeBranchLogit t R hR k b).eval (treeNaturalRead t rho i x)) = _
  unfold v at H
  simp_rw [H]
  simp only [Finset.sum_ite_eq',Finset.mem_univ,if_true]
  have hm:=tree_branch_mean_exact t R rho hR hr i x
  rw [tree_arith_logit_exact _ R hR b _ (by
    rw [hm]
    exact (learned_down_range t rho 0 ⟨hr.1,hr.2.trans_lt hR.2⟩
      (by simpa using hr.1) _ _).trans hr.2),hm]

def treePhysicalReadSlot (N extra : ℕ) :
    TreeInput N→Fin (TreePrefixDim N (extra+1))
  | .rho=>treeWorkSlot N (extra+1) 0
  | .pos i=>treeBankSlot N (extra+1) 0 i
  | .sign i=>if h:i.val+1<N then treeBankSlot N (extra+1) 2 ⟨i.val+1,h⟩
    else treeBankSlot N (extra+1) 2 ⟨0,by have H:=i.isLt; omega⟩

-- For N=0 there is no sign index; the BOS index is justified by i.isLt.

theorem tree_prefix_position_preserved (N extra m : ℕ) (rho : ℝ)
    (x : Fin N→LearnedToken m) (i : ℕ) (hi : i<N) (k : Fin N) :
    blockEval (treePrefixBlock N (extra+1)) (learnedTreeInput N extra m rho x)
      i (treeBankSlot N (extra+1) 0 k)=if k.val=i then 1 else 0 := by
  rw [tree_prefix_preserves_nonwrites _ _ _ _ _
    (fun j h=>by have H:=(tree_bank_slot_inj _ _ _ _ _ _ h).1; norm_num at H)
    (fun j h=> (by decide : (0:Fin 3) ≠ 2) (tree_bank_slot_inj _ _ _ _ _ _ h).1)]
  exact learned_tree_position_input N extra m rho x i hi k

theorem tree_natural_physical_read {m : ℕ} (t : LearnedTree) (extra : ℕ)
    (rho : ℝ) (i : Fin (learnedLeafCount t)) (x : LearnedText t m) :
    let N:=learnedLeafCount t
    let y:=blockEval (treePrefixBlock N (extra+1)) (learnedTreeInput N extra m rho x) i.val
    ∀ a:TreeInput N,y (treePhysicalReadSlot N extra a)=treeNaturalRead t rho i x a := by
  dsimp
  intro a
  cases a with
  | rho=>simp [treePhysicalReadSlot,treeNaturalRead,learned_tree_prefix_work_unchanged]
  | pos k=>
    rw [treePhysicalReadSlot,tree_prefix_position_preserved _ _ _ _ _ _ i.isLt]
    simp [treeNaturalRead,Fin.ext_iff]
  | sign j=>
    simp only [treePhysicalReadSlot]
    split
    · rename_i h
      exact learned_tree_prefix_visible _ _ _ _ _ _ i.isLt j h
    · rename_i h
      have hji : ¬j.val< i.val:=by omega
      rw [treeNaturalRead,if_neg hji,learned_tree_prefix_recovery _ _ _ _ _ _ i.isLt]
      simp [learnedMaskedSigns,learned_input_bos,learnedObservedSign]

theorem tree_actual_initial_logit_expression {m : ℕ} (t : LearnedTree) (extra : ℕ)
    (R rho : ℝ) (hR : 0≤R∧R<1) (hr : 0≤rho∧rho≤R)
    (i : Fin (learnedLeafCount t)) (x : LearnedText t m) (b : Bool) :
    let N:=learnedLeafCount t
    let y:=blockEval (treePrefixBlock N (extra+1)) (learnedTreeInput N extra m rho x) i.val
    ((treePositionLogit t R hR b).rename (treePhysicalReadSlot N extra)).eval y=
      Real.log (1+bitSign b*learnedDown rho t (learnedPrefixObservation t i.val x)
        (learnedLeafAddress t i) 0) := by
  dsimp
  rw [tree_arith_rename_eval]
  have H:=tree_natural_physical_read t extra rho i x
  rw [show (blockEval (treePrefixBlock (learnedLeafCount t) (extra+1))
      (learnedTreeInput (learnedLeafCount t) extra m rho x) i.val ∘
        treePhysicalReadSlot (learnedLeafCount t) extra)=treeNaturalRead t rho i x from funext H]
  exact tree_position_logit_exact t R rho hR hr i x b

end

end LTIntRelease.LTInt.P05

