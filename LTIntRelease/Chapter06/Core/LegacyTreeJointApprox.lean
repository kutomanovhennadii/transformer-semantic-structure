/- Formation and reuse of semantic structures. -/
/- Formation and reuse of semantic structures. -/
/- Formation and reuse of semantic structures. -/
/- Formation and reuse of semantic structures.
Auxiliary declarations required by the selected proofs and their elaboration context. -/
import LTIntRelease.Chapter06.Core.LegacyTreePhysicalGroupMap

namespace LTIntRelease.LTInt.P05

open Finset LTIntRelease.Literature.ModernCausal

open DenseHeads DenseDecoder LocalMaps AnchorSimulation

open scoped BigOperators

noncomputable section

theorem tree_apply_empty_write_cut {d : ℕ} (dst : Fin d) (x : V d) :
    treeApplyCut (treeWriteCut (fun _=>none) dst) x=x := by
  funext j
  by_cases h:j=dst <;> simp [treeApplyCut,treeWriteCut,h]

theorem tree_run_cut_empty {d : ℕ} (ss : List (TreeStage d)) (x : V d) :
    treeRunCut ss x (fun _=>none)=treeRun ss x := by
  induction ss generalizing x with
  | nil=>rfl
  | cons s ss ih=>
    change treeRunCut ss (treeApplyCut (treeWriteCut (fun _=>none) s.dst) (s.eval x))
      (fun _=>none)=treeRun ss (s.eval x)
    rw [tree_apply_empty_write_cut,ih]

theorem tree_physical_write_cut_empty {d : ℕ} (N : ℕ)
    (fs : List (TreeReluStage d)) (x : State d) :
    treePhysicalWriteCut N fs x (fun _ _=>none)=treePhysicalProgram N fs x := by
  induction fs generalizing x with
  | nil=>rfl
  | cons s ss ih=>
    rw [treePhysicalWriteCut,treePhysicalProgram]
    have H : (fun i=>treeApplyCut (treeWriteCut (fun _=>none) s.dst)
      (blockEval (s.block N) x i))=blockEval (s.block N) x := by
      funext i
      exact tree_apply_empty_write_cut _ _
    rw [H,ih]

def treeActualGroupLogits {m : ℕ} (t : LearnedTree) (R rho : ℝ)
    (hR : 0≤R∧R<1) (fs : List (TreeReluStage (treeFullDim t R hR)))
    (i : Fin (learnedLeafCount t)) (x : LearnedText t m) (v : List Bool) (z : ℝ) :
    LearnedToken m→ℝ :=
  evalMap (treeLogitReadout t R hR)
    (treePhysicalWriteCut (learnedLeafCount t) fs
      (blockEval (treePrefixBlock (learnedLeafCount t) (treeExtra t R hR+1))
        (learnedTreeInput (learnedLeafCount t) (treeExtra t R hR) m rho x))
      (fun _=>treeGroupCut t R hR v z) i.val)

def treeNaturalMean {m : ℕ} (t : LearnedTree) (rho : ℝ)
    (i : Fin (learnedLeafCount t)) (x : LearnedText t m) : ℝ :=
  learnedDown rho t (learnedPrefixObservation t i.val x) (learnedLeafAddress t i) 0

def treeIntervenedMean {m : ℕ} (t : LearnedTree) (rho : ℝ)
    (i : Fin (learnedLeafCount t)) (x : LearnedText t m) (v : List Bool) (z : ℝ) : ℝ :=
  learnedDownOverride rho t (learnedPrefixObservation t i.val x) (learnedLeafAddress t i) v 0 z

-- Both error bounds are for the SAME list of weights.

def TreeNaturalGroupApprox {m : ℕ} (t : LearnedTree) (R eta : ℝ)
    (hR : 0≤R∧R<1) (fs : List (TreeReluStage (treeFullDim t R hR))) : Prop :=
  List.Forall₂ treeStageMatches (treeBothPrograms t R hR) fs ∧
  (∀ rho∈Set.Icc 0 R,∀ (i : Fin (learnedLeafCount t)) (x : LearnedText t m)
    (a : LearnedToken m),
    |treeActualLogits t R rho hR fs i x a-treeIdealLogit (treeNaturalMean t rho i x) a|≤eta) ∧
  (∀ rho∈Set.Icc 0 R,∀ (i : Fin (learnedLeafCount t)) (x : LearnedText t m)
    (v : List Bool) (z : ℝ),|z|≤1→∀ a : LearnedToken m,
    |treeActualGroupLogits t R rho hR fs i x v z a-
      treeIdealLogit (treeIntervenedMean t rho i x v z) a|≤eta)

theorem tree_actual_natural_group_uniform {m : ℕ} (t : LearnedTree)
    (R eta : ℝ) (hR : 0≤R∧R<1) (heta : 0<eta) :
    ∃ fs,TreeNaturalGroupApprox (m:=m) t R eta hR fs := by
  obtain ⟨B,hB,HB⟩:=tree_natural_prefix_cube (m:=m) t R hR
  let B':=max B 1
  have hB':0<B':=hB.trans_le (le_max_left _ _)
  have HC (rho : ℝ) (hr : rho∈Set.Icc 0 R) (i) (x : LearnedText t m) :
      Cube B' (treeNaturalPrefixState t R rho hR i x) :=
    fun j=>(HB rho hr i x j).trans (le_max_left _ _)
  obtain ⟨fs,hfs,H⟩:=tree_compile_write_cut_accuracy (treeBothPrograms t R hR) B' eta hB' heta
  refine ⟨fs,hfs,?_,?_⟩
  · intro rho hr i x a
    let y:=treeNaturalPrefixState t R rho hR i x
    have HE:=H y (fun _=>none) (HC rho hr i x)
      (by intro j z hz; simp at hz) (treeAllocatedSlot t R hR a.1 [])
    rw [tree_run_cut_empty,tree_both_programs_exact t R rho hR hr i x a.1] at HE
    unfold treeActualLogits
    rw [tree_logit_readout_exact,←tree_physical_write_cut_empty]
    rw [tree_physical_write_cut_eval]
    simpa [treeIdealLogit,treeNaturalMean,y,abs_sub_comm] using HE
  · intro rho hr i x v z hz a
    have HE:=H (treeNaturalPrefixState t R rho hR i x) (treeGroupCut t R hR v z)
      (HC rho hr i x) (tree_group_cut_bound t R hR v z B' (hz.trans (le_max_right _ _)))
      (treeAllocatedSlot t R hR a.1 [])
    rw [tree_both_programs_group_exact t R rho z hR hr hz i x v a.1] at HE
    unfold treeActualGroupLogits
    rw [tree_logit_readout_exact,tree_physical_write_cut_eval]
    simpa [treeIdealLogit,treeIntervenedMean,treeNaturalPrefixState,abs_sub_comm] using HE

theorem tree_group_logits_synonyms {m : ℕ} (t : LearnedTree) (R rho : ℝ)
    (hR : 0≤R∧R<1) (fs : List (TreeReluStage (treeFullDim t R hR)))
    (i : Fin (learnedLeafCount t)) (x : LearnedText t m) (v : List Bool) (z : ℝ)
    (a b : LearnedToken m) (h : a.1=b.1) :
    treeActualGroupLogits t R rho hR fs i x v z a=
      treeActualGroupLogits t R rho hR fs i x v z b := by
  unfold treeActualGroupLogits
  rw [tree_logit_readout_exact,tree_logit_readout_exact,h]

theorem tree_natural_logits_synonyms {m : ℕ} (t : LearnedTree) (R rho : ℝ)
    (hR : 0≤R∧R<1) (fs : List (TreeReluStage (treeFullDim t R hR)))
    (i : Fin (learnedLeafCount t)) (x : LearnedText t m)
    (a b : LearnedToken m) (h : a.1=b.1) :
    treeActualLogits t R rho hR fs i x a=treeActualLogits t R rho hR fs i x b := by
  unfold treeActualLogits
  rw [tree_logit_readout_exact,tree_logit_readout_exact,h]

end

end LTIntRelease.LTInt.P05

