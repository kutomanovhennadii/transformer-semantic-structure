/- Formation and reuse of semantic structures.
Related numbered paper statements: 492. -/
import LTIntRelease.Chapter06.Core.LegacyTreeAllSelectedReads

namespace LTIntRelease.LTInt.P05

open Finset Filter Topology MeasureTheory ProbabilityTheory Function

open LTIntRelease.Literature.ModernCausal DenseHeads DenseDecoder LocalMaps

noncomputable section

variable {C : Type*} [Fintype C] [Nonempty C]

-- The model family and its diagnostic schedules are fixed before
-- training. Retain the identities, not just existential loss values.

structure TreeJointGridCertificate (N : ℕ) (trees : C→LearnedTree)
    (counts : ∀ c,learnedLeafCount (trees c)=N) (m : ℕ) (hm : 0< m)
    (R : ℝ) (hR : 0≤R∧R<1) (fs : TreeGridPrograms trees R hR) (n : ℕ) where
  b : ℕ
  W : ℕ
  L : ℕ
  model : C×Fin (n+2)→Model (Option (LearnedToken m)) (LearnedToken m)
    (TreePrefixDim N (b+1))
  schedule : C×Fin (n+2)→List Bool→ℝ→ℕ→ℕ→TreeCut (TreePrefixDim N (b+1))
  profile : ∀ k,TreeModelProfile N b m W L (model k)
  loss_eq : ∀ k x,treeModelTextNLL hm (model k) x=
    treeActualGridLoss N trees counts m hm R hR fs n k x
  logits_eq : ∀ k x i,logits (model k) (learnedInputStream x) i.val=
    treeActualLogits (trees k.1) R (treeGridPoint R n k.2) hR (fs n k.1) i
      (fun j=>x (Fin.cast (counts k.1) j))
  cut_eq : ∀ k x i v z,evalMap (model k).readout
    (treeBlockCutRun (List.ofFn (model k).blocks)
      (input (model k) (learnedInputStream x)) (schedule k v z) i.val)=
    treeActualGroupLogits (trees k.1) R (treeGridPoint R n k.2) hR (fs n k.1) i
      (fun j=>x (Fin.cast (counts k.1) j)) v z

/- Paper statement 492 (partial). -/
theorem tree_joint_grid_certificate_exists (N : ℕ) (trees : C→LearnedTree)
    (counts : ∀ c,learnedLeafCount (trees c)=N) (m : ℕ) (hm : 0< m)
    (R : ℝ) (hR : 0≤R∧R<1) (fs : TreeGridPrograms trees R hR) (n : ℕ) :
    Nonempty (TreeJointGridCertificate N trees counts m hm R hR fs n) := by
  obtain ⟨b,W,L,M,S,hprof,hNLL,hlog,hcut⟩:=
    tree_joint_common_grid_models N trees counts m hm R hR fs n
  exact ⟨⟨b,W,L,M,S,hprof,hNLL,hlog,hcut⟩⟩

/- Paper statement 492 (partial). -/
theorem tree_joint_preobserved_family_exists (N : ℕ) (trees : C→LearnedTree)
    (counts : ∀ c,learnedLeafCount (trees c)=N) (m : ℕ) (hm : 0< m)
    (R : ℝ) (hR : 0≤R∧R<1) :
    ∃ (fs : TreeGridPrograms trees R hR)
      (G : ∀ n,TreeJointGridCertificate N trees counts m hm R hR fs n),
      (∀ n c,TreeNaturalGroupApprox (m:=m) (trees c) R (treeGridAccuracy N n) hR (fs n c)) ∧
      ∀ n k x,|treeModelTextNLL hm ((G n).model k) x-
        treeIdealGridLoss N trees counts m R n k x|≤1/((n+1:ℕ):ℝ) := by
  obtain ⟨fs,H,happrox⟩:=tree_joint_grid_family_exists N trees counts m hm R hR
  let G:=fun n=>Classical.choice (tree_joint_grid_certificate_exists N trees counts m hm R hR fs n)
  exact ⟨fs,G,H,fun n k x=>by rw [(G n).loss_eq]; exact happrox n k x⟩

def treeCommonCompletedRead (N : ℕ) (trees : C→LearnedTree)
    (counts : ∀ c,learnedLeafCount (trees c)=N) (m : ℕ) (hm : 0< m)
    (R : ℝ) (hR : 0≤R∧R<1) (fs : TreeGridPrograms trees R hR) (n : ℕ)
    (G : TreeJointGridCertificate N trees counts m hm R hR fs n)
    (k : C×Fin (n+2)) (v : List Bool) (hv : v∈learnedNodePaths (trees k.1))
    (hn : (learnedLastDescendant (trees k.1) v hv).val+1<learnedLeafCount (trees k.1))
    (x : LearnedText (trees k.1) m) : Prop :=
  letI : Nonempty (LearnedToken m):=⟨(false,⟨0,hm⟩)⟩
  let t:=trees k.1
  let rho:=treeGridPoint R n k.2
  let i:=learnedCompletionTarget t v hv hn
  let y:=fun j:Fin N=>learnedNaturalText t hm v x false (Fin.cast (counts k.1).symm j)
  let y':=fun j:Fin N=>learnedNaturalText t hm v x true (Fin.cast (counts k.1).symm j)
  let z:=treeCompletedDonor hm t rho v hv hn x true
  let M:=G.model k
  let l:=logits M (learnedInputStream y) i.val
  let l':=logits M (learnedInputStream y') i.val
  let lc:=evalMap M.readout (treeBlockCutRun (List.ofFn M.blocks)
    (input M (learnedInputStream y)) (G.schedule k v z) i.val)
  softmaxLaw l (true,⟨0,hm⟩)<softmaxLaw lc (true,⟨0,hm⟩) ∧
  softmaxLaw l (true,⟨0,hm⟩)<softmaxLaw l' (true,⟨0,hm⟩)

theorem tree_common_completed_read_iff (N : ℕ) (trees : C→LearnedTree)
    (counts : ∀ c,learnedLeafCount (trees c)=N) (m : ℕ) (hm : 0< m)
    (R : ℝ) (hR : 0≤R∧R<1) (fs : TreeGridPrograms trees R hR) (n : ℕ)
    (G : TreeJointGridCertificate N trees counts m hm R hR fs n)
    (k : C×Fin (n+2)) (v : List Bool) (hv : v∈learnedNodePaths (trees k.1))
    (hn : (learnedLastDescendant (trees k.1) v hv).val+1<learnedLeafCount (trees k.1))
    (x : LearnedText (trees k.1) m) :
    treeCommonCompletedRead N trees counts m hm R hR fs n G k v hv hn x ↔
      TreeCompletedRead hm (trees k.1) R (treeGridPoint R n k.2) hR (fs n k.1) v hv hn x := by
  unfold treeCommonCompletedRead TreeCompletedRead
  simp only [G.logits_eq,G.cut_eq,Fin.cast_trans,Fin.cast_refl,id_eq]

/- Paper statement 492 (partial). -/
theorem tree_joint_certificate_selected_reads
    (N : ℕ) (trees : C→LearnedTree) (counts : ∀ c,learnedLeafCount (trees c)=N)
    (m : ℕ) (hm : 0< m) (R : ℝ) (hR : 0≤R∧R<1)
    (fs : TreeGridPrograms trees R hR)
    (G : ∀ n,TreeJointGridCertificate N trees counts m hm R hR fs n)
    (freq : ℕ→TreeCommonText N m→ℝ) (c0 : C)
    (H : ∀ᶠ n in atTop,
      treeSelectedTopology N trees counts m hm R hR fs freq n=c0 ∧
      ∀ v,∀ hv:v∈learnedNodePaths (trees c0),
        ∀ hn:(learnedLastDescendant (trees c0) v hv).val+1<learnedLeafCount (trees c0),
        ∀ x:LearnedText (trees c0) m,
        TreeCompletedRead hm (trees c0) R
          (treeSelectedParameter N trees counts m hm R hR fs freq n) hR (fs n c0) v hv hn x) :
    ∀ᶠ n in atTop,
      let k:=treeSelectedCandidate N trees counts m hm R hR fs freq n
      k.1=c0 ∧
      ∀ v,∀ hv:v∈learnedNodePaths (trees k.1),
        ∀ hn:(learnedLastDescendant (trees k.1) v hv).val+1<learnedLeafCount (trees k.1),
        ∀ x:LearnedText (trees k.1) m,
        treeCommonCompletedRead N trees counts m hm R hR fs n (G n) k v hv hn x := by
  filter_upwards [H] with n hn
  dsimp only
  let k:=treeSelectedCandidate N trees counts m hm R hR fs freq n
  have hk:k.1=c0:=hn.1
  refine ⟨hk,?_⟩
  intro v hv hnext x
  apply (tree_common_completed_read_iff N trees counts m hm R hR fs n (G n) k v hv hnext x).mpr
  have Hread:=hn.2
  change ∀ v,∀ hv:v∈learnedNodePaths (trees c0),
    ∀ hn:(learnedLastDescendant (trees c0) v hv).val+1<learnedLeafCount (trees c0),
    ∀ x:LearnedText (trees c0) m,
    TreeCompletedRead hm (trees c0) R (treeGridPoint R n k.2) hR (fs n c0) v hv hn x at Hread
  rw [←hk] at Hread
  exact Hread v hv hnext x

end

end LTIntRelease.LTInt.P05

