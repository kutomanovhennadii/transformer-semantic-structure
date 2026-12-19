/- Formation and reuse of semantic structures. -/
/- Formation and reuse of semantic structures. -/
/- Formation and reuse of semantic structures. -/
/- Formation and reuse of semantic structures.
Auxiliary declarations required by the selected proofs and their elaboration context. -/
import LTIntRelease.Chapter06.Core.LegacyTreePositionLogits

namespace LTIntRelease.LTInt.P05

open Finset LTIntRelease.Literature.ModernCausal

open DenseHeads LocalMaps DenseDecoder

noncomputable section

def TreeLogitOccurrence (t : LearnedTree) (R : ℝ) (hR : 0≤R∧R<1) :=
  Σ b : Bool, {p : List Bool // p∈(treePositionLogit t R hR b).paths}

instance treeLogitOccurrenceFintype (t : LearnedTree) (R : ℝ) (hR : 0≤R∧R<1) :
    Fintype (TreeLogitOccurrence t R hR) := by
  unfold TreeLogitOccurrence
  infer_instance

abbrev treeExtra (t : LearnedTree) (R : ℝ) (hR : 0≤R∧R<1) :=
  Fintype.card (TreeLogitOccurrence t R hR)

abbrev treeFullDim (t : LearnedTree) (R : ℝ) (hR : 0≤R∧R<1) :=
  TreePrefixDim (learnedLeafCount t) (treeExtra t R hR+1)

def treeOccurrenceSlot (t : LearnedTree) (R : ℝ) (hR : 0≤R∧R<1)
    (a : TreeLogitOccurrence t R hR) : Fin (treeFullDim t R hR) :=
  treeWorkSlot (learnedLeafCount t) (treeExtra t R hR+1)
    ((Fintype.equivFin (TreeLogitOccurrence t R hR) a).succ)

theorem tree_occurrence_slot_injective (t : LearnedTree) (R : ℝ) (hR : 0≤R∧R<1) :
    Function.Injective (treeOccurrenceSlot t R hR) := by
  intro a b he
  apply (Fintype.equivFin (TreeLogitOccurrence t R hR)).injective
  have H:=tree_work_injective _ _ he
  exact Fin.succ_injective _ H

def treeAllocatedSlot (t : LearnedTree) (R : ℝ) (hR : 0≤R∧R<1)
    (b : Bool) (p : List Bool) : Fin (treeFullDim t R hR) :=
  if h:p∈(treePositionLogit t R hR b).paths
  then treeOccurrenceSlot t R hR ⟨b,⟨p,h⟩⟩
  else treeWorkSlot (learnedLeafCount t) (treeExtra t R hR+1) 0

theorem tree_allocated_injOn (t : LearnedTree) (R : ℝ) (hR : 0≤R∧R<1) (b : Bool) :
    Set.InjOn (treeAllocatedSlot t R hR b)
      (↑(treePositionLogit t R hR b).paths : Set (List Bool)) := by
  intro p hp q hq he
  change p ∈ (treePositionLogit t R hR b).paths at hp
  change q ∈ (treePositionLogit t R hR b).paths at hq
  unfold treeAllocatedSlot at he
  rw [dif_pos hp,dif_pos hq] at he
  have H:=tree_occurrence_slot_injective t R hR he
  cases H
  rfl

def treeAllocatedExpr (t : LearnedTree) (R : ℝ) (hR : 0≤R∧R<1) (b : Bool) :
    TreeArithmetic (Fin (treeFullDim t R hR)) :=
  (treePositionLogit t R hR b).rename
    (treePhysicalReadSlot (learnedLeafCount t) (treeExtra t R hR))

theorem tree_renamed_input_origin {A : Type} {d : ℕ} (f : A→Fin d)
    (e : TreeArithmetic A) (i : Fin d) (hi : i∈(e.rename f).inputs) :
    ∃ a,f a=i := by
  induction e with
  | input a=>exact ⟨a,by simpa [TreeArithmetic.rename,TreeArithmetic.inputs,eq_comm] using hi⟩
  | const c=>simp [TreeArithmetic.rename,TreeArithmetic.inputs] at hi
  | add x y ihx ihy=>
    rcases (Finset.mem_union.mp hi) with h|h
    · exact ihx h
    · exact ihy h
  | mul x y ihx ihy=>
    rcases (Finset.mem_union.mp hi) with h|h
    · exact ihx h
    · exact ihy h
  | inv x c hc ih=>exact ih hi
  | log x c hc ih=>exact ih hi
  | clip x a b h ih=>exact ih hi

theorem tree_occurrence_ne_read (t : LearnedTree) (R : ℝ) (hR : 0≤R∧R<1)
    (o : TreeLogitOccurrence t R hR) (a : TreeInput (learnedLeafCount t)) :
    treeOccurrenceSlot t R hR o≠
      treePhysicalReadSlot (learnedLeafCount t) (treeExtra t R hR) a := by
  cases a with
  | rho=>
    intro he
    have H:=tree_work_injective _ _ he
    have Hv:=congrArg Fin.val H
    simp at Hv
  | pos i=>exact tree_work_ne_bank _ _ _ _ _
  | sign i=>
    simp only [treePhysicalReadSlot]
    split <;> exact tree_work_ne_bank _ _ _ _ _

theorem tree_allocated_cross_disjoint (t : LearnedTree) (R : ℝ) (hR : 0≤R∧R<1)
    (b b' : Bool) (hbb : b≠b') :
    Disjoint ((treeAllocatedExpr t R hR b).writes (treeAllocatedSlot t R hR b))
      ((treeAllocatedExpr t R hR b').writes (treeAllocatedSlot t R hR b')) := by
  rw [Finset.disjoint_left]
  intro i hi hj
  obtain ⟨p,hp,he⟩:=Finset.mem_image.mp hi
  obtain ⟨q,hq,hf⟩:=Finset.mem_image.mp hj
  simp only [treeAllocatedExpr,tree_arith_rename_paths] at hp hq
  have H:=he.trans hf.symm
  unfold treeAllocatedSlot at H
  rw [dif_pos hp,dif_pos hq] at H
  exact hbb (congrArg Sigma.fst (tree_occurrence_slot_injective t R hR H))

theorem tree_allocated_no_input_write (t : LearnedTree) (R : ℝ) (hR : 0≤R∧R<1)
    (b b' : Bool) :
    Disjoint ((treeAllocatedExpr t R hR b).writes (treeAllocatedSlot t R hR b))
      (treeAllocatedExpr t R hR b').inputs := by
  rw [Finset.disjoint_left]
  intro i hi hj
  obtain ⟨p,hp,he⟩:=Finset.mem_image.mp hi
  obtain ⟨a,ha⟩:=tree_renamed_input_origin _ _ i hj
  simp only [treeAllocatedExpr,tree_arith_rename_paths] at hp
  unfold treeAllocatedSlot at he
  rw [dif_pos hp] at he
  exact tree_occurrence_ne_read t R hR ⟨b,⟨p,hp⟩⟩ a (he.trans ha.symm)

def treeNaturalPrefixState {m : ℕ} (t : LearnedTree) (R rho : ℝ)
    (hR : 0≤R∧R<1) (i : Fin (learnedLeafCount t)) (x : LearnedText t m) :
    V (treeFullDim t R hR) :=
  blockEval (treePrefixBlock (learnedLeafCount t) (treeExtra t R hR+1))
    (learnedTreeInput (learnedLeafCount t) (treeExtra t R hR) m rho x) i.val

theorem tree_allocated_initial_fresh {m : ℕ} (t : LearnedTree) (R rho : ℝ)
    (hR : 0≤R∧R<1) (i : Fin (learnedLeafCount t)) (x : LearnedText t m) (b : Bool) :
    TreeFresh (treeAllocatedExpr t R hR b) (treeAllocatedSlot t R hR b)
      (treeNaturalPrefixState t R rho hR i x) := by
  refine ⟨?_,tree_allocated_no_input_write t R hR b b,?_⟩
  · simpa [treeAllocatedExpr,tree_arith_rename_paths] using tree_allocated_injOn t R hR b
  · intro j hj
    obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hj
    simp only [treeAllocatedExpr,tree_arith_rename_paths] at hp
    rw [treeAllocatedSlot,dif_pos hp]
    unfold treeOccurrenceSlot treeNaturalPrefixState
    rw [learned_tree_prefix_work_unchanged]
    simp

def treeBothPrograms (t : LearnedTree) (R : ℝ) (hR : 0≤R∧R<1) :
    List (TreeStage (treeFullDim t R hR)) :=
  treeCompileArithmetic (treeAllocatedExpr t R hR false) (treeAllocatedSlot t R hR false)++
  treeCompileArithmetic (treeAllocatedExpr t R hR true) (treeAllocatedSlot t R hR true)

theorem tree_both_programs_exact {m : ℕ} (t : LearnedTree) (R rho : ℝ)
    (hR : 0≤R∧R<1) (hr : 0≤rho∧rho≤R)
    (i : Fin (learnedLeafCount t)) (x : LearnedText t m) (b : Bool) :
    treeRun (treeBothPrograms t R hR) (treeNaturalPrefixState t R rho hR i x)
      (treeAllocatedSlot t R hR b [])=
      Real.log (1+bitSign b*learnedDown rho t (learnedPrefixObservation t i.val x)
        (learnedLeafAddress t i) 0) := by
  let e:=treeAllocatedExpr t R hR false
  let f:=treeAllocatedExpr t R hR true
  let se:=treeAllocatedSlot t R hR false
  let sf:=treeAllocatedSlot t R hR true
  let y:=treeNaturalPrefixState t R rho hR i x
  have he:=tree_allocated_initial_fresh t R rho hR i x false
  have hf:=tree_allocated_initial_fresh t R rho hR i x true
  have hd:=tree_allocated_cross_disjoint t R hR false true (by decide)
  have hi:=tree_allocated_no_input_write t R hR false true
  have hm : se []∈e.writes se := Finset.mem_image.mpr ⟨[],tree_arith_root_mem e,rfl⟩
  unfold treeBothPrograms
  rw [tree_run_append]
  cases b
  · rw [tree_compiler_preserves f sf _ _ (fun hj=>Finset.disjoint_left.mp hd hm hj),
      tree_compile_arithmetic_exact e se y he]
    exact tree_actual_initial_logit_expression t (treeExtra t R hR) R rho hR hr i x false
  · rw [tree_compile_arithmetic_exact f sf _ (tree_fresh_after_disjoint e f se sf y hf hd)]
    rw [tree_arith_eval_input_congr f _ y (fun j hj=>tree_compiler_preserves e se y j
      (fun hmem=>Finset.disjoint_left.mp hi hmem hj))]
    exact tree_actual_initial_logit_expression t (treeExtra t R hR) R rho hR hr i x true

def treeLogitReadout {m : ℕ} (t : LearnedTree) (R : ℝ) (hR : 0≤R∧R<1) :
    LocalMap (Fin (treeFullDim t R hR)) (LearnedToken m) :=
  affine (fun a=>treeSelector (treeAllocatedSlot t R hR a.1 [])) (fun _=>0)

theorem tree_logit_readout_exact {m : ℕ} (t : LearnedTree) (R : ℝ)
    (hR : 0≤R∧R<1) (y : V (treeFullDim t R hR)) (a : LearnedToken m) :
    evalMap (treeLogitReadout t R hR) y a=y (treeAllocatedSlot t R hR a.1 []) := by
  unfold treeLogitReadout
  rw [affine_eval]
  simp [treeSelector,ite_mul]

theorem tree_natural_prefix_cube {m : ℕ} (t : LearnedTree) (R : ℝ) (hR : 0≤R∧R<1) :
    ∃ B : ℝ,0<B ∧ ∀ rho∈Set.Icc 0 R,∀ (i : Fin (learnedLeafCount t)) (x : LearnedText t m),
      Cube B (treeNaturalPrefixState t R rho hR i x) := by
  -- Uniform bound from the actual first block's certified input radius:
  -- embedding entries <= 1, positions form a finite table.
  let N:=learnedLeafCount t
  let E:=treeExtra t R hR
  let P:=1+∑ j:Fin N,|Real.log (learnedXi j.val)|
  have hP : 0<P := by positivity
  have Hpos : ∀ j c,|learnedTreePosition N E j c|≤P := by
    intro j c
    unfold learnedTreePosition
    split
    · rename_i hj
      have H:=Finset.single_le_sum (fun k:Fin N=>fun _=>abs_nonneg (Real.log (learnedXi k.val)))
        (Finset.mem_univ (⟨j,hj⟩:Fin N))
      change |Real.log (learnedXi j)| ≤ _ at H
      unfold P
      apply (abs_add_le _ _).trans
      rw [add_comm (1:ℝ)]
      apply add_le_add
      · split
        · exact H
        · rw [abs_zero]
          positivity
      · split <;> norm_num
    · simp; positivity
  let B0:=1+P
  have hB0 : 0≤B0 := by positivity
  let B:=1+blockRadius (treePrefixBlock N (E+1)) B0
  refine ⟨B,by unfold B; linarith [blockRadius_nonneg (treePrefixBlock N (E+1)) B0 hB0],?_⟩
  intro rho hr i x
  have Hinput : ∀ j,Cube B0 (learnedTreeInput N E m rho x j) := by
    intro j c
    unfold learnedTreeInput
    have HE : |learnedTreeEmbedding N E m rho (learnedInputStream x j) c|≤1 := by
      unfold learnedTreeEmbedding
      split
      · unfold learnedObservedSign
        split
        · simp
        · rename_i a _
          cases a.1 <;> norm_num [bitSign]
      · split
        · rw [abs_of_nonneg hr.1]; exact hr.2.trans hR.2.le
        · simp
    exact (abs_add_le _ _).trans (add_le_add HE (Hpos j c))
  intro c
  have H:=block_bound (treePrefixBlock N (E+1)) B0 hB0
    (learnedTreeInput N E m rho x) Hinput i.val c
  exact H.trans (by unfold B; linarith)

end

end LTIntRelease.LTInt.P05

