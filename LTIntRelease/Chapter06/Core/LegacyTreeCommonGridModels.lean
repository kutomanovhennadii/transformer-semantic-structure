/- Formation and reuse of semantic structures.
In the paper: Appendix G.5.
Related paper statements: Proposition 845. -/
import LTIntRelease.Chapter06.Core.LegacyTreeDenseModel

namespace LTIntRelease.LTInt.P05

open Finset LTIntRelease.Literature.ModernCausal

open DenseHeads DenseDecoder LocalMaps

open scoped BigOperators

noncomputable section

-- A certificate retains the actual physical hidden-channel width;
-- LocalMap alone erases the intermediate FFN dimension.

def TreeModelProfile (N extra m W L : ℕ)
    (M : Model (Option (LearnedToken m)) (LearnedToken m) (TreePrefixDim N (extra+1))) : Prop :=
  ∃ (hW : Fintype.card (TreeGateUnit N)≤W) (rho : ℝ)
    (ss : List (TreeReluStage (TreePrefixDim N (extra+1))))
    (dst : Bool→Fin (TreePrefixDim N (extra+1))),
    ss.length=L ∧ (∀ s∈ss,s.ff.width=W) ∧ M=treeDenseModel N extra m W hW rho ss dst

theorem tree_candidate_model_exists {m : ℕ} (t : LearnedTree) (N b W L : ℕ)
    (hN : learnedLeafCount t=N) (R : ℝ) (hR : 0≤R∧R<1)
    (hW : Fintype.card (TreeGateUnit N)≤W)
    (hb : treeExtra t R hR≤b)
    (fs : List (TreeReluStage (treeFullDim t R hR)))
    (hw : ∀ s∈fs,s.ff.width≤W) (hL : fs.length≤L) (rho : ℝ) :
    ∃ M : Model (Option (LearnedToken m)) (LearnedToken m) (TreePrefixDim N (b+1)),
      TreeModelProfile N b m W L M ∧
      ∀ x:Fin N→LearnedToken m,∀ i:Fin (learnedLeafCount t),
        logits M (learnedInputStream x) i.val=
          treeActualLogits t R rho hR fs i (fun j=>x (Fin.cast hN j)) := by
  subst N
  let a:=treeExtra t R hR
  let e:=treePrefixEmbed (learnedLeafCount t) (a+1) (b+1) (by omega)
  let dst:=fun z=>treeAllocatedSlot t R hR z []
  let ss:=treeCommonStages (learnedLeafCount t) a b W L hb fs hw
  let M:=treeDenseModel (learnedLeafCount t) b m W hW rho ss (fun z=>e (dst z))
  refine ⟨M,⟨hW,rho,ss,fun z=>e (dst z),
    tree_common_stages_length _ a b W L hb fs hw hL,
    tree_common_stages_width _ a b W L hb fs hw,rfl⟩,?_⟩
  intro x i
  have H:=tree_common_model_logits_exact (learnedLeafCount t) a b m W L hb hW
    fs hw rho dst x i.val
  unfold M ss e dst at *
  simpa [treeActualLogits,treeModelReadout,treeLogitReadout] using H

def treeModelTextNLL {N m d : ℕ} (hm : 0< m)
    (M : Model (Option (LearnedToken m)) (LearnedToken m) d)
    (x : TreeCommonText N m) : ℝ :=
  letI : Nonempty (LearnedToken m):=⟨(false,⟨0,hm⟩)⟩
  ∑ i:Fin N,-Real.log (softmaxLaw (logits M (learnedInputStream x) i.val) (x i))

variable {C : Type*} [Fintype C] [Nonempty C]

variable (N : ℕ) (trees : C→LearnedTree)

variable (counts : ∀ c,learnedLeafCount (trees c)=N) (m : ℕ)

theorem tree_candidate_model_nll {R : ℝ} {hR : 0≤R∧R<1} (hm : 0< m)
    (c : C) (rho : ℝ) (fs : List (TreeReluStage (treeFullDim (trees c) R hR)))
    {d : ℕ} (M : Model (Option (LearnedToken m)) (LearnedToken m) d)
    (h : ∀ x:TreeCommonText N m,∀ i:Fin (learnedLeafCount (trees c)),
      logits M (learnedInputStream x) i.val=
        treeActualLogits (trees c) R rho hR fs i (fun j=>x (Fin.cast (counts c) j))) :
    ∀ x:TreeCommonText N m,
      treeModelTextNLL hm M x=treeCommonActualNLL N trees counts m hm R hR c rho fs x := by
  intro x
  unfold treeModelTextNLL treeCommonActualNLL treeActualTextNLL
  symm
  apply Fintype.sum_equiv (finCongr (counts c))
  intro i
  rw [←h x i]
  rfl

-- All candidates on a given precision grid share D, depth, W and
-- head count, chosen before any sample; rho is an ordinary fixed
-- embedding weight. The models preserve the exact empirical loss
-- of the already constructed candidate programs.

/- Paper: Proposition 845 "Training in a finite class of trees" (Appendix G.5). -/
theorem tree_common_grid_models (hm : 0< m) (R : ℝ) (hR : 0≤R∧R<1)
    (fs : TreeGridPrograms trees R hR) (n : ℕ) :
    ∃ (b W L : ℕ)
      (M : C×Fin (n+2)→Model (Option (LearnedToken m)) (LearnedToken m)
        (TreePrefixDim N (b+1))),
      (∀ k,TreeModelProfile N b m W L (M k)) ∧
      ∀ k x,treeModelTextNLL hm (M k) x=
        treeActualGridLoss N trees counts m hm R hR fs n k x := by
  classical
  let b:=treeCommonExtra (fun c=>treeExtra (trees c) R hR)
  let W:=treeCommonWidth N (fs n)
  let L:=treeCommonDepth (fs n)
  have H (k : C×Fin (n+2)) :=
    tree_candidate_model_exists (m:=m) (trees k.1) N b W L (counts k.1) R hR
      (tree_common_width_prefix N (fs n)) (tree_common_extra_ge (fun c => treeExtra (trees c) R hR) k.1)
      (fs n k.1) (fun s hs=>tree_common_width_stage N (fs n) k.1 s hs)
      (tree_common_depth_ge (fs n) k.1) (treeGridPoint R n k.2)
  choose M hM hlog using H
  refine ⟨b,W,L,M,hM,?_⟩
  intro k
  exact tree_candidate_model_nll N trees counts m hm k.1
    (treeGridPoint R n k.2) (fs n k.1) (M k) (hlog k)

end

end LTIntRelease.LTInt.P05

