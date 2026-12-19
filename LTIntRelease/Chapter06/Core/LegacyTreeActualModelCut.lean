/- Formation and reuse of semantic structures.
Related numbered paper statements: 492. -/
import LTIntRelease.Chapter06.Core.LegacyTreeJointNLLGrid

namespace LTIntRelease.LTInt.P05

open Finset LTIntRelease.Literature.ModernCausal

open DenseHeads DenseDecoder LocalMaps AnchorSimulation

noncomputable section

-- The instrumented execution consumes the actual model's blocks
-- in the same order. The intervention schedule is indexed by block,
-- and can replace only coordinates of the post-block state.

def treeBlockCutRun {d : ℕ} :
    List (Block d)→State d→(ℕ→ℕ→TreeCut d)→State d
  | [],x,_=>x
  | B::bs,x,c=>treeBlockCutRun bs
      (fun i=>treeApplyCut (c 0 i) (blockEval B x i)) (fun j i=>c (j+1) i)

theorem tree_block_cut_run_empty {d : ℕ} (bs : List (Block d)) (x : State d) :
    treeBlockCutRun bs x (fun _ _ _=>none)=bs.foldl (fun y B=>blockEval B y) x := by
  induction bs generalizing x with
  | nil=>rfl
  | cons B bs ih=>
    rw [treeBlockCutRun,List.foldl_cons]
    have H : (fun i=>treeApplyCut (fun _=>none) (blockEval B x i))=blockEval B x := by
      funext i j
      rfl
    rw [H,ih]

def treeBlockGroupSchedule {d : ℕ} (fs : List (TreeReluStage d))
    (c : ℕ→TreeCut d) (k i : ℕ) : TreeCut d :=
  if h:k<fs.length then treeWriteCut (c i) (fs[k].dst) else fun _=>none

theorem tree_block_group_schedule_zero {d : ℕ} (s : TreeReluStage d)
    (fs : List (TreeReluStage d)) (c : ℕ→TreeCut d) (i : ℕ) :
    treeBlockGroupSchedule (s::fs) c 0 i=treeWriteCut (c i) s.dst := by
  simp [treeBlockGroupSchedule]

theorem tree_block_group_schedule_succ {d : ℕ} (s : TreeReluStage d)
    (fs : List (TreeReluStage d)) (c : ℕ→TreeCut d) (k i : ℕ) :
    treeBlockGroupSchedule (s::fs) c (k+1) i=treeBlockGroupSchedule fs c k i := by
  by_cases h:k<fs.length <;> simp [treeBlockGroupSchedule,h]

theorem tree_block_group_prefix_tail {d : ℕ} (N : ℕ)
    (fs : List (TreeReluStage d)) (bs : List (Block d)) (x : State d)
    (c : ℕ→TreeCut d) :
    treeBlockCutRun (fs.map (fun s=>s.block N)++bs) x (treeBlockGroupSchedule fs c)=
      bs.foldl (fun y B=>blockEval B y) (treePhysicalWriteCut N fs x c) := by
  induction fs generalizing x with
  | nil=>
    simpa [treeBlockGroupSchedule,treePhysicalWriteCut] using tree_block_cut_run_empty bs x
  | cons s fs ih=>
    simp only [List.map_cons,List.cons_append,treeBlockCutRun,treePhysicalWriteCut,
      tree_block_group_schedule_zero,tree_block_group_schedule_succ]
    exact ih _

def treeModelGroupSchedule {d : ℕ} (fs : List (TreeReluStage d))
    (c : ℕ→TreeCut d) : ℕ→ℕ→TreeCut d
  | 0,_=>fun _=>none
  | k+1,i=>treeBlockGroupSchedule fs c k i

def treeCommonGroupLogits {N a b W L m : ℕ} (h : a≤b)
    (hW : Fintype.card (TreeGateUnit N)≤W)
    (fs : List (TreeReluStage (TreePrefixDim N (a+1))))
    (hw : ∀ s∈fs,s.ff.width≤W) (rho : ℝ)
    (dst : Bool→Fin (TreePrefixDim N (a+1)))
    (x : Fin N→LearnedToken m) (c : ℕ→TreeCut (TreePrefixDim N (a+1))) (i : ℕ) :
    LearnedToken m→ℝ :=
  let e:=treePrefixEmbed N (a+1) (b+1) (by omega)
  let ss:=treeCommonStages N a b W L h fs hw
  let M:=treeDenseModel N b m W hW rho ss (fun z=>e (dst z))
  evalMap M.readout
    (treeBlockCutRun (List.ofFn M.blocks) (input M (learnedInputStream x))
      (treeModelGroupSchedule (treePadStages e W fs hw) (fun j=>treePadCut e (c j))) i)

/- Paper statement 492 (partial). -/
theorem tree_common_group_logits_exact {N a b W L m : ℕ} (h : a≤b)
    (hW : Fintype.card (TreeGateUnit N)≤W)
    (fs : List (TreeReluStage (TreePrefixDim N (a+1))))
    (hw : ∀ s∈fs,s.ff.width≤W) (rho : ℝ)
    (dst : Bool→Fin (TreePrefixDim N (a+1)))
    (x : Fin N→LearnedToken m) (c : ℕ→TreeCut (TreePrefixDim N (a+1))) (i : ℕ) :
    treeCommonGroupLogits (L:=L) h hW fs hw rho dst x c i=
      evalMap (treeModelReadout dst) (treePhysicalWriteCut N fs
        (blockEval (treePrefixBlock N (a+1)) (learnedTreeInput N a m rho x)) c i) := by
  let e:=treePrefixEmbed N (a+1) (b+1) (by omega)
  let ss:=treeCommonStages N a b W L h fs hw
  let M:=treeDenseModel N b m W hW rho ss (fun z=>e (dst z))
  have hblocks : List.ofFn M.blocks=treeModelBlocks N b W hW ss := by
    change List.ofFn (fun j=>(treeModelBlocks N b W hW ss).get j)=_
    exact List.ofFn_get _
  unfold treeCommonGroupLogits
  change evalMap M.readout (treeBlockCutRun (List.ofFn M.blocks)
    (input M (learnedInputStream x)) (treeModelGroupSchedule (treePadStages e W fs hw)
      (fun j=>treePadCut e (c j))) i)=_
  rw [hblocks]
  unfold treeModelBlocks
  rw [treeBlockCutRun]
  have hp : (fun j=>treeApplyCut (fun _=>none)
      (blockEval (treePaddedPrefixBlock N (b+1) W hW) (input M (learnedInputStream x)) j))=
      blockEval (treePrefixBlock N (b+1)) (learnedTreeInput N b m rho x) := by
    rw [tree_padded_prefix_block_exact]
    funext j k
    rfl
  change evalMap M.readout (treeBlockCutRun (ss.map (fun s=>s.block N))
    (fun j=>treeApplyCut (fun _=>none)
      (blockEval (treePaddedPrefixBlock N (b+1) W hW) (input M (learnedInputStream x)) j))
    (treeBlockGroupSchedule (treePadStages e W fs hw) (fun j=>treePadCut e (c j))) i)=_
  rw [hp]
  unfold ss treeCommonStages
  rw [List.map_append,tree_block_group_prefix_tail]
  rw [tree_fold_local_blocks,tree_physical_idle_tail]
  funext tok
  change evalMap (treeModelReadout (fun z=>e (dst z))) _ tok=_
  rw [tree_model_readout_eval,tree_model_readout_eval,tree_physical_write_cut_eval,
    tree_physical_write_cut_eval]
  have H:=tree_padded_write_cut_restrict e W fs hw
    (blockEval (treePrefixBlock N (b+1)) (learnedTreeInput N b m rho x) i) (c i)
  have G:=tree_prefix_block_restrict N (a+1) (b+1) (by omega) _ _
    (fun j=>tree_input_restrict N a b m h rho x j) i
  rw [G] at H
  exact congrFun H (dst tok.1)

end

end LTIntRelease.LTInt.P05

