/- Formation and reuse of semantic structures. -/
/- Formation and reuse of semantic structures. -/
/- Formation and reuse of semantic structures. -/
/- Formation and reuse of semantic structures.
Auxiliary declarations required by the selected proofs and their elaboration context. -/
import LTIntRelease.Chapter06.Core.LegacyTreeMarkedPosition

namespace LTIntRelease.LTInt.P05

open Finset LTIntRelease.Literature.ModernCausal

open DenseHeads DenseDecoder LocalMaps

open scoped BigOperators

noncomputable section

def treeGroupSlots (t : LearnedTree) (R : ℝ) (hR : 0≤R∧R<1) (v : List Bool) :
    Finset (Fin (treeFullDim t R hR)) :=
  ((treeMarkedPositionLogit t R hR v false).marks.image (treeAllocatedSlot t R hR false))∪
  ((treeMarkedPositionLogit t R hR v true).marks.image (treeAllocatedSlot t R hR true))

theorem tree_marked_path_valid (t : LearnedTree) (R : ℝ) (hR : 0≤R∧R<1)
    (v : List Bool) (b : Bool) (p : List Bool)
    (hp : p∈(treeMarkedPositionLogit t R hR v b).marks) :
    p∈(treePositionLogit t R hR b).paths := by
  rw [←tree_marked_position_erase t R hR v b]
  exact tree_marked_position_valid t R hR v b hp

theorem tree_allocated_slot_cross_injective (t : LearnedTree) (R : ℝ) (hR : 0≤R∧R<1)
    (b b' : Bool) (p q : List Bool)
    (hp : p∈(treePositionLogit t R hR b).paths)
    (hq : q∈(treePositionLogit t R hR b').paths)
    (he : treeAllocatedSlot t R hR b p=treeAllocatedSlot t R hR b' q) :
    b=b' ∧ p=q := by
  unfold treeAllocatedSlot at he
  rw [dif_pos hp,dif_pos hq] at he
  have H:=tree_occurrence_slot_injective t R hR he
  cases H
  exact ⟨rfl,rfl⟩

theorem tree_group_slot_mem (t : LearnedTree) (R : ℝ) (hR : 0≤R∧R<1)
    (v : List Bool) (b : Bool) (p : List Bool)
    (hp : p∈(treePositionLogit t R hR b).paths) :
    treeAllocatedSlot t R hR b p∈treeGroupSlots t R hR v ↔
      p∈(treeMarkedPositionLogit t R hR v b).marks := by
  constructor
  · intro h
    rw [treeGroupSlots,Finset.mem_union] at h
    rcases h with h|h
    · obtain ⟨q,hq,he⟩:=Finset.mem_image.mp h
      obtain ⟨hb,hpq⟩:=tree_allocated_slot_cross_injective t R hR false b q p
        (tree_marked_path_valid t R hR v false q hq) hp he
      subst b
      subst p
      exact hq
    · obtain ⟨q,hq,he⟩:=Finset.mem_image.mp h
      obtain ⟨hb,hpq⟩:=tree_allocated_slot_cross_injective t R hR true b q p
        (tree_marked_path_valid t R hR v true q hq) hp he
      subst b
      subst p
      exact hq
  · intro h
    cases b
    · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨p,h,rfl⟩)
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨p,h,rfl⟩)

-- Every marked coordinate is really written by the original compiler.

def treeGroupCut (t : LearnedTree) (R : ℝ) (hR : 0≤R∧R<1) (v : List Bool) (z : ℝ) :
    TreeCut (treeFullDim t R hR) :=
  fun j=>if j∈treeGroupSlots t R hR v then some z else none

theorem tree_group_cut_bound (t : LearnedTree) (R : ℝ) (hR : 0≤R∧R<1)
    (v : List Bool) (z B : ℝ) (hz : |z|≤B) :
    TreeCutBound B (treeGroupCut t R hR v z) := by
  intro j a ha
  unfold treeGroupCut at ha
  split at ha
  · have he : z=a:=Option.some.inj ha
    rwa [←he]
  · contradiction

theorem tree_group_slot_eval {m : ℕ} (t : LearnedTree) (R rho z : ℝ)
    (hR : 0≤R∧R<1) (hr : 0≤rho∧rho≤R) (hz : |z|≤1)
    (i : Fin (learnedLeafCount t)) (x : LearnedText t m) (v : List Bool) (b : Bool) :
    treeSlotEval (treeNaturalPrefixState t R rho hR i x) (treeGroupCut t R hR v z)
      (treeAllocatedExpr t R hR b) (treeAllocatedSlot t R hR b)=
    Real.log (1+bitSign b*learnedDownOverride rho t (learnedPrefixObservation t i.val x)
      (learnedLeafAddress t i) v 0 z) := by
  rw [tree_slot_path_eval_exact]
  unfold treeAllocatedExpr
  rw [tree_path_eval_rename]
  have H:=tree_natural_physical_read t (treeExtra t R hR) rho i x
  have he : (fun a=>treeNaturalPrefixState t R rho hR i x
    (treePhysicalReadSlot (learnedLeafCount t) (treeExtra t R hR) a))=
      treeNaturalRead t rho i x := funext H
  rw [he]
  rw [←tree_marked_position_erase t R hR v b]
  let e:=treeMarkedPositionLogit t R hR v b
  have hcut : treePathEval (treeNaturalRead t rho i x) e.expr
      (fun p=>treeGroupCut t R hR v z (treeAllocatedSlot t R hR b p))=
      e.eval (treeNaturalRead t rho i x) z := by
    unfold TreeTagged.eval
    apply tree_path_eval_congr
    intro p hp
    have hp' : p∈(treePositionLogit t R hR b).paths := by
      simpa [e,tree_marked_position_erase] using hp
    simp [treeGroupCut,tree_group_slot_mem t R hR v b p hp',e]
  rw [hcut]
  exact tree_marked_position_eval t R rho z hR hr hz i x v b

theorem tree_both_programs_group_exact {m : ℕ} (t : LearnedTree) (R rho z : ℝ)
    (hR : 0≤R∧R<1) (hr : 0≤rho∧rho≤R) (hz : |z|≤1)
    (i : Fin (learnedLeafCount t)) (x : LearnedText t m) (v : List Bool) (b : Bool) :
    treeRunCut (treeBothPrograms t R hR) (treeNaturalPrefixState t R rho hR i x)
      (treeGroupCut t R hR v z) (treeAllocatedSlot t R hR b [])=
      Real.log (1+bitSign b*learnedDownOverride rho t (learnedPrefixObservation t i.val x)
        (learnedLeafAddress t i) v 0 z) := by
  let e:=treeAllocatedExpr t R hR false
  let f:=treeAllocatedExpr t R hR true
  let se:=treeAllocatedSlot t R hR false
  let sf:=treeAllocatedSlot t R hR true
  let y:=treeNaturalPrefixState t R rho hR i x
  let c:=treeGroupCut t R hR v z
  have he:=tree_allocated_initial_fresh t R rho hR i x false
  have hf:=tree_allocated_initial_fresh t R rho hR i x true
  have hd:=tree_allocated_cross_disjoint t R hR false true (by decide)
  have hi:=tree_allocated_no_input_write t R hR false true
  have hm : se []∈e.writes se := Finset.mem_image.mpr ⟨[],tree_arith_root_mem e,rfl⟩
  unfold treeBothPrograms
  rw [tree_run_cut_append]
  cases b
  · rw [tree_cut_compiler_preserves f sf _ c _ (fun hj=>Finset.disjoint_left.mp hd hm hj),
      tree_compile_arithmetic_cut_exact e se y c he]
    exact tree_group_slot_eval t R rho z hR hr hz i x v false
  · rw [tree_compile_arithmetic_cut_exact f sf _ c
      (tree_cut_fresh_after_disjoint e f se sf y c hf hd)]
    rw [tree_slot_eval_input_congr f sf c _ y (fun j hj=>tree_cut_compiler_preserves e se y c j
      (fun hmem=>Finset.disjoint_left.mp hi hmem hj))]
    exact tree_group_slot_eval t R rho z hR hr hz i x v true

end

end LTIntRelease.LTInt.P05

