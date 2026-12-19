/- Formation and reuse of semantic structures. -/
/- Formation and reuse of semantic structures. -/
/- Formation and reuse of semantic structures. -/
/- Formation and reuse of semantic structures.
Auxiliary declarations required by the selected proofs and their elaboration context. -/
import LTIntRelease.Chapter06.Core.LegacyTreeCommonFFN

namespace LTIntRelease.LTInt.P05

open Finset LTIntRelease.Literature.ModernCausal

open DenseHeads DenseDecoder LocalMaps

open scoped BigOperators

noncomputable section

def treeModelReadout {d m : ℕ} (dst : Bool→Fin d) : LocalMap (Fin d) (LearnedToken m) :=
  affine (fun a=>treeSelector (dst a.1)) (fun _=>0)

theorem tree_model_readout_eval {d m : ℕ} (dst : Bool→Fin d) (x : V d)
    (a : LearnedToken m) :
    evalMap (treeModelReadout dst) x a=x (dst a.1) := by
  rw [treeModelReadout,affine_eval]
  simp [treeSelector,ite_mul]

def treeModelBlocks (N extra W : ℕ) (hW : Fintype.card (TreeGateUnit N)≤W)
    (fs : List (TreeReluStage (TreePrefixDim N (extra+1)))) :
    List (Block (TreePrefixDim N (extra+1))) :=
  treePaddedPrefixBlock N (extra+1) W hW::fs.map (fun s=>s.block N)

def treeDenseModel (N extra m W : ℕ) (hW : Fintype.card (TreeGateUnit N)≤W)
    (rho : ℝ) (fs : List (TreeReluStage (TreePrefixDim N (extra+1))))
    (dst : Bool→Fin (TreePrefixDim N (extra+1))) :
    Model (Option (LearnedToken m)) (LearnedToken m) (TreePrefixDim N (extra+1)) where
  depth := (treeModelBlocks N extra W hW fs).length
  blocks := fun j=>(treeModelBlocks N extra W hW fs).get j
  embed := learnedTreeEmbedding N extra m rho
  pos := learnedTreePosition N extra
  posBound := treePositionBound N
  posBound_nonneg := tree_position_bound_nonnegative N
  pos_bounded := tree_position_bound N extra
  readout := treeModelReadout dst

theorem tree_model_states_take (N extra m W : ℕ) (hW : Fintype.card (TreeGateUnit N)≤W)
    (rho : ℝ) (fs : List (TreeReluStage (TreePrefixDim N (extra+1))))
    (dst : Bool→Fin (TreePrefixDim N (extra+1))) (tok : ℕ→Option (LearnedToken m))
    (l : ℕ) (hl:l≤(treeModelBlocks N extra W hW fs).length) :
    states (treeDenseModel N extra m W hW rho fs dst) tok l=
      ((treeModelBlocks N extra W hW fs).take l).foldl
        (fun x B=>blockEval B x) (input (treeDenseModel N extra m W hW rho fs dst) tok) := by
  let M:=treeDenseModel N extra m W hW rho fs dst
  let bs:=treeModelBlocks N extra W hW fs
  induction l with
  | zero=>rfl
  | succ l ih=>
    have h:l<bs.length := hl
    change (if h':l<M.depth then blockEval (M.blocks ⟨l,h'⟩) (states M tok l)
      else states M tok l)=(bs.take (l+1)).foldl _ (input M tok)
    rw [dif_pos (show l<M.depth from h),ih (by omega)]
    rw [List.take_succ_eq_append_getElem h,List.foldl_append]
    rfl

theorem tree_fold_local_blocks {d : ℕ} (N : ℕ) (fs : List (TreeReluStage d)) (x : State d) :
    (fs.map (fun s=>s.block N)).foldl (fun y B=>blockEval B y) x=
      treePhysicalProgram N fs x := by
  induction fs generalizing x with
  | nil=>rfl
  | cons s ss ih=>exact ih (blockEval (s.block N) x)

theorem tree_model_actual_logits (N extra m W : ℕ) (hW : Fintype.card (TreeGateUnit N)≤W)
    (rho : ℝ) (fs : List (TreeReluStage (TreePrefixDim N (extra+1))))
    (dst : Bool→Fin (TreePrefixDim N (extra+1))) (x : Fin N→LearnedToken m)
    (i : ℕ) :
    logits (treeDenseModel N extra m W hW rho fs dst) (learnedInputStream x) i=
      evalMap (treeModelReadout dst) (treePhysicalProgram N fs
        (blockEval (treePrefixBlock N (extra+1)) (learnedTreeInput N extra m rho x)) i) := by
  let M:=treeDenseModel N extra m W hW rho fs dst
  unfold logits
  rw [tree_model_states_take N extra m W hW rho fs dst (learnedInputStream x) M.depth le_rfl]
  change evalMap (treeModelReadout dst)
    (((treeModelBlocks N extra W hW fs).take (treeModelBlocks N extra W hW fs).length).foldl
      (fun y B=>blockEval B y) (learnedTreeInput N extra m rho x) i)=_
  rw [List.take_length]
  unfold treeModelBlocks
  rw [List.foldl_cons,tree_padded_prefix_block_exact,tree_fold_local_blocks]

def treeCommonStages (N a b W L : ℕ) (h : a≤b)
    (fs : List (TreeReluStage (TreePrefixDim N (a+1))))
    (hw : ∀ s∈fs,s.ff.width≤W) :
    List (TreeReluStage (TreePrefixDim N (b+1))) :=
  treePadStages (treePrefixEmbed N (a+1) (b+1) (by omega)) W fs hw++
    List.replicate (L-fs.length) (treeIdleStage (TreePrefixDim N (b+1)) W (by
      unfold TreePrefixDim; omega))

theorem tree_common_stages_length (N a b W L : ℕ) (h : a≤b)
    (fs : List (TreeReluStage (TreePrefixDim N (a+1))))
    (hw : ∀ s∈fs,s.ff.width≤W) (hl : fs.length≤L) :
    (treeCommonStages N a b W L h fs hw).length=L := by
  unfold treeCommonStages
  rw [List.length_append,tree_pad_stages_length,List.length_replicate]
  omega

theorem tree_common_stages_width (N a b W L : ℕ) (h : a≤b)
    (fs : List (TreeReluStage (TreePrefixDim N (a+1))))
    (hw : ∀ s∈fs,s.ff.width≤W) :
    ∀ s∈treeCommonStages N a b W L h fs hw,s.ff.width=W := by
  intro s hs
  unfold treeCommonStages at hs
  rw [List.mem_append] at hs
  rcases hs with hs|hs
  · exact tree_pad_stages_width _ W fs hw s hs
  · have H: s=treeIdleStage (TreePrefixDim N (b+1)) W (by unfold TreePrefixDim; omega) :=
      List.eq_of_mem_replicate hs
    rw [H]
    rfl

theorem tree_common_stages_restrict (N a b W L : ℕ) (h : a≤b)
    (fs : List (TreeReluStage (TreePrefixDim N (a+1))))
    (hw : ∀ s∈fs,s.ff.width≤W) (rho : ℝ) {m : ℕ} (x : Fin N→LearnedToken m)
    (i : ℕ) :
    treeRestrictVector (treePrefixEmbed N (a+1) (b+1) (by omega))
      (treePhysicalProgram N (treeCommonStages N a b W L h fs hw)
        (blockEval (treePrefixBlock N (b+1)) (learnedTreeInput N b m rho x)) i)=
      treePhysicalProgram N fs
        (blockEval (treePrefixBlock N (a+1)) (learnedTreeInput N a m rho x)) i := by
  unfold treeCommonStages
  rw [tree_physical_append,tree_physical_idle_tail]
  exact tree_pad_physical_program_restrict N W _ fs hw _ _
    (fun j=>tree_prefix_block_restrict N (a+1) (b+1) (by omega) _ _
      (tree_input_restrict N a b m h rho x) j) i

theorem tree_common_model_logits_exact (N a b m W L : ℕ) (h : a≤b)
    (hW : Fintype.card (TreeGateUnit N)≤W)
    (fs : List (TreeReluStage (TreePrefixDim N (a+1))))
    (hw : ∀ s∈fs,s.ff.width≤W) (rho : ℝ) (dst : Bool→Fin (TreePrefixDim N (a+1)))
    (x : Fin N→LearnedToken m) (i : ℕ) :
    logits (treeDenseModel N b m W hW rho (treeCommonStages N a b W L h fs hw)
      (fun z=>treePrefixEmbed N (a+1) (b+1) (by omega) (dst z)))
      (learnedInputStream x) i=
    evalMap (treeModelReadout dst) (treePhysicalProgram N fs
      (blockEval (treePrefixBlock N (a+1)) (learnedTreeInput N a m rho x)) i) := by
  rw [tree_model_actual_logits]
  funext t
  rw [tree_model_readout_eval,tree_model_readout_eval]
  exact congrFun (tree_common_stages_restrict N a b W L h fs hw rho x i) (dst t.1)

end

end LTIntRelease.LTInt.P05

