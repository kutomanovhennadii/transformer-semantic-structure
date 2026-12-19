/- Formation and reuse of semantic structures. -/
/- Formation and reuse of semantic structures. -/
/- Formation and reuse of semantic structures. -/
/- Formation and reuse of semantic structures.
Auxiliary declarations required by the selected proofs and their elaboration context. -/
import LTIntRelease.Chapter06.Core.LegacyTreeActualModelCut

namespace LTIntRelease.LTInt.P05

open Finset Filter Topology LTIntRelease.Literature.ModernCausal

open DenseHeads DenseDecoder LocalMaps

open scoped BigOperators

noncomputable section

-- A witness retains BOTH exact identities for the same model:
-- natural execution and instrumented execution of that model's blocks.

theorem tree_candidate_joint_model_exists {m : ℕ} (t : LearnedTree) (N b W L : ℕ)
    (hN : learnedLeafCount t=N) (R : ℝ) (hR : 0≤R∧R<1)
    (hW : Fintype.card (TreeGateUnit N)≤W)
    (hb : treeExtra t R hR≤b)
    (fs : List (TreeReluStage (treeFullDim t R hR)))
    (hw : ∀ s∈fs,s.ff.width≤W) (hL : fs.length≤L) (rho : ℝ) :
    ∃ (M : Model (Option (LearnedToken m)) (LearnedToken m) (TreePrefixDim N (b+1)))
      (schedule : List Bool→ℝ→ℕ→ℕ→TreeCut (TreePrefixDim N (b+1))),
      TreeModelProfile N b m W L M ∧
      (∀ x:Fin N→LearnedToken m,∀ i:Fin (learnedLeafCount t),
        logits M (learnedInputStream x) i.val=
          treeActualLogits t R rho hR fs i (fun j=>x (Fin.cast hN j))) ∧
      (∀ x:Fin N→LearnedToken m,∀ i:Fin (learnedLeafCount t),∀ v z,
        evalMap M.readout (treeBlockCutRun (List.ofFn M.blocks)
          (input M (learnedInputStream x)) (schedule v z) i.val)=
          treeActualGroupLogits t R rho hR fs i (fun j=>x (Fin.cast hN j)) v z) := by
  subst N
  let a:=treeExtra t R hR
  let e:=treePrefixEmbed (learnedLeafCount t) (a+1) (b+1) (by omega)
  let dst:=fun z=>treeAllocatedSlot t R hR z []
  let ss:=treeCommonStages (learnedLeafCount t) a b W L hb fs hw
  let M:=treeDenseModel (learnedLeafCount t) b m W hW rho ss (fun z=>e (dst z))
  let schedule (v : List Bool) (z : ℝ):=
    treeModelGroupSchedule (treePadStages e W fs hw)
      (fun _=>treePadCut e (treeGroupCut t R hR v z))
  refine ⟨M,schedule,⟨hW,rho,ss,fun z=>e (dst z),
    tree_common_stages_length _ a b W L hb fs hw hL,
    tree_common_stages_width _ a b W L hb fs hw,rfl⟩,?_,?_⟩
  · intro x i
    have H:=tree_common_model_logits_exact (learnedLeafCount t) a b m W L hb hW
      fs hw rho dst x i.val
    simpa [M,ss,e,dst,treeActualLogits,treeModelReadout,treeLogitReadout] using H
  · intro x i v z
    change treeCommonGroupLogits (L:=L) hb hW fs hw rho dst x
      (fun _=>treeGroupCut t R hR v z) i.val=_
    rw [tree_common_group_logits_exact]
    rfl

variable {C : Type*} [Fintype C] [Nonempty C]

variable (N : ℕ) (trees : C→LearnedTree)

variable (counts : ∀ c,learnedLeafCount (trees c)=N) (m : ℕ)

variable (hm : 0< m) (R : ℝ) (hR : 0≤R∧R<1)

-- Each n has a fixed common profile; every candidate is constructed
-- before observing the sample. Cuts are diagnostics, not training loss.

theorem tree_joint_common_grid_models
    (fs : TreeGridPrograms trees R hR) (n : ℕ) :
    ∃ (b W L : ℕ)
      (M : C×Fin (n+2)→Model (Option (LearnedToken m)) (LearnedToken m)
        (TreePrefixDim N (b+1)))
      (S : C×Fin (n+2)→List Bool→ℝ→ℕ→ℕ→TreeCut (TreePrefixDim N (b+1))),
      (∀ k,TreeModelProfile N b m W L (M k)) ∧
      (∀ k x,treeModelTextNLL hm (M k) x=
        treeActualGridLoss N trees counts m hm R hR fs n k x) ∧
      (∀ k x i,logits (M k) (learnedInputStream x) i.val=
        treeActualLogits (trees k.1) R (treeGridPoint R n k.2) hR (fs n k.1) i
          (fun j=>x (Fin.cast (counts k.1) j))) ∧
      ∀ k x i v z,evalMap (M k).readout (treeBlockCutRun (List.ofFn (M k).blocks)
        (input (M k) (learnedInputStream x)) (S k v z) i.val)=
          treeActualGroupLogits (trees k.1) R (treeGridPoint R n k.2) hR (fs n k.1) i
            (fun j=>x (Fin.cast (counts k.1) j)) v z := by
  classical
  let b:=treeCommonExtra (fun c=>treeExtra (trees c) R hR)
  let W:=treeCommonWidth N (fs n)
  let L:=treeCommonDepth (fs n)
  have H (k : C×Fin (n+2)):=
    tree_candidate_joint_model_exists (m:=m) (trees k.1) N b W L (counts k.1) R hR
      (tree_common_width_prefix N (fs n)) (tree_common_extra_ge (fun c => treeExtra (trees c) R hR) k.1)
      (fs n k.1) (fun s hs=>tree_common_width_stage N (fs n) k.1 s hs)
      (tree_common_depth_ge (fs n) k.1) (treeGridPoint R n k.2)
  choose M S hprof hlog hcut using H
  refine ⟨b,W,L,M,S,hprof,?_,hlog,hcut⟩
  intro k
  exact tree_candidate_model_nll N trees counts m hm k.1
    (treeGridPoint R n k.2) (fs n k.1) (M k) (hlog k)

end

end LTIntRelease.LTInt.P05

