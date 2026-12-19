/- Formation and reuse of semantic structures. -/
/- Formation and reuse of semantic structures. -/
/- Formation and reuse of semantic structures. -/
/- Formation and reuse of semantic structures.
Auxiliary declarations required by the selected proofs and their elaboration context. -/
import LTIntRelease.Chapter06.Core.LegacyTreePrefixPadding

namespace LTIntRelease.LTInt.P05

open Finset LTIntRelease.Literature.ModernCausal

open DenseHeads DenseDecoder LocalMaps

open scoped BigOperators

noncomputable section

-- The prefix FFN uses precisely 2N² hidden ReLU units before padding.

def treeGateEmbed (N W : ℕ) (h : Fintype.card (TreeGateUnit N)≤W) :
    TreeGateUnit N↪Fin W :=
  (Fintype.equivFin _).toEmbedding.trans (treeFinEmbed h)

def treePaddedGateHidden (N extra W : ℕ) (h : Fintype.card (TreeGateUnit N)≤W) :
    LocalMap (Fin (TreePrefixDim N extra)) (Fin W) :=
  fun j=>if hj:∃ u,treeGateEmbed N W h u=j then
    treeGateHidden N extra (Classical.choose hj)
    else constant 0

theorem tree_padded_gate_inside (N extra W : ℕ) (h : Fintype.card (TreeGateUnit N)≤W)
    (x : V (TreePrefixDim N extra)) (u : TreeGateUnit N) :
    evalMap (treePaddedGateHidden N extra W h) x (treeGateEmbed N W h u)=
      evalMap (treeGateHidden N extra) x u := by
  unfold evalMap treePaddedGateHidden
  let H : ∃ v,treeGateEmbed N W h v=treeGateEmbed N W h u := ⟨u,rfl⟩
  rw [dif_pos H,(treeGateEmbed N W h).injective (Classical.choose_spec H)]

def treeGateDownWeight (N extra : ℕ) (c : Fin (TreePrefixDim N extra))
    (u : TreeGateUnit N) : ℝ :=
  ∑ j:Fin N,if c=treeBankSlot N extra 2 j then
    (learnedVandermonde N)⁻¹ j u.1*learnedPrefixDen u.1.val u.2.1.val*
      bitSign u.2.2 else 0

def treePaddedGateDown (N extra W : ℕ) (h : Fintype.card (TreeGateUnit N)≤W) :
    LocalMap (Fin W) (Fin (TreePrefixDim N extra)) :=
  affine (fun c j=>if hj:∃ u,treeGateEmbed N W h u=j then
    treeGateDownWeight N extra c (Classical.choose hj) else 0) (fun _=>0)

-- There is one shared W-dimensional hidden vector, not a separate
-- collection of hidden channels for each output coordinate.

def treePaddedPrefixFF (N extra W : ℕ) (h : Fintype.card (TreeGateUnit N)≤W) :
    LocalMap (Fin (TreePrefixDim N extra)) (Fin (TreePrefixDim N extra)) :=
  compose (treePaddedGateDown N extra W h) (treePaddedGateHidden N extra W h)

theorem tree_padded_prefix_ff_exact (N extra W : ℕ)
    (h : Fintype.card (TreeGateUnit N)≤W) (x : V (TreePrefixDim N extra)) :
    evalMap (treePaddedPrefixFF N extra W h) x=evalMap (treePrefixFF N extra) x := by
  classical
  let e:=treeGateEmbed N W h
  let z:=evalMap (treePaddedGateHidden N extra W h) x
  funext c
  change evalMap (treePaddedGateDown N extra W h) z c=
    evalMap (treePrefixDown N extra) (evalMap (treeGateHidden N extra) x) c
  rw [treePaddedGateDown,treePrefixDown,affine_eval,affine_eval,zero_add,zero_add]
  let f : Fin W→ℝ := fun j=>(if hj:∃ u,e u=j then
    treeGateDownWeight N extra c (Classical.choose hj) else 0)*z j
  change ∑ j,f j=_
  calc
    _=∑ j∈(univ:Finset (TreeGateUnit N)).map e,f j := by
      symm
      apply Finset.sum_subset (subset_univ _)
      intro j _ hj
      have hh : ¬∃ u,e u=j := by
        rintro ⟨u,rfl⟩
        exact hj (Finset.mem_map.mpr ⟨u,mem_univ _,rfl⟩)
      simp only [f,dif_neg hh,zero_mul]
    _=∑ u,f (e u) := by rw [Finset.sum_map]
    _=_ := by
      apply Finset.sum_congr rfl
      intro u _
      unfold f
      let hh : ∃ v,e v=e u := ⟨u,rfl⟩
      rw [dif_pos hh,e.injective (Classical.choose_spec hh)]
      rw [show z (e u)=evalMap (treeGateHidden N extra) x u from
        tree_padded_gate_inside N extra W h x u]
      rfl

def treePaddedPrefixBlock (N extra W : ℕ) (h : Fintype.card (TreeGateUnit N)≤W) :
    Block (TreePrefixDim N extra) :=
  {treePrefixBlock N extra with ff:=treePaddedPrefixFF N extra W h}

theorem tree_padded_prefix_block_exact (N extra W : ℕ)
    (h : Fintype.card (TreeGateUnit N)≤W) (x : State (TreePrefixDim N extra)) :
    blockEval (treePaddedPrefixBlock N extra W h) x=
      blockEval (treePrefixBlock N extra) x := by
  funext i c
  let y:=attResidual (treePrefixBlock N extra) x i
  change y c+evalMap (treePaddedPrefixFF N extra W h) y c=
    y c+evalMap (treePrefixFF N extra) y c
  rw [tree_padded_prefix_ff_exact]

-- Family-wide bounds by finite sums, without selecting a topology
-- from observed samples. A stage list is already fixed for each
-- candidate and requested accuracy.

variable {C : Type*} [Fintype C]

def treeCommonExtra (extra : C→ℕ) : ℕ := ∑ c,extra c

theorem tree_common_extra_ge (extra : C→ℕ) (c : C) :
    extra c≤treeCommonExtra extra :=
  Finset.single_le_sum (fun _ _=>Nat.zero_le _) (mem_univ c)

def treeCommonDepth {d : C→ℕ} (fs : ∀ c,List (TreeReluStage (d c))) : ℕ :=
  ∑ c,(fs c).length

theorem tree_common_depth_ge {d : C→ℕ} (fs : ∀ c,List (TreeReluStage (d c))) (c : C) :
    (fs c).length≤treeCommonDepth fs :=
  Finset.single_le_sum (f := fun a => (fs a).length) (fun _ _=>Nat.zero_le _) (mem_univ c)

def treeCommonWidth {d : C→ℕ} (N : ℕ) (fs : ∀ c,List (TreeReluStage (d c))) : ℕ :=
  Fintype.card (TreeGateUnit N)+∑ c,((fs c).map (fun s=>s.ff.width)).sum

theorem tree_common_width_prefix {d : C→ℕ} (N : ℕ)
    (fs : ∀ c,List (TreeReluStage (d c))) :
    Fintype.card (TreeGateUnit N)≤treeCommonWidth N fs := by
  unfold treeCommonWidth
  omega

theorem tree_list_width_le_sum {d : ℕ} (fs : List (TreeReluStage d))
    (s : TreeReluStage d) (hs : s∈fs) :
    s.ff.width≤(fs.map (fun s=>s.ff.width)).sum := by
  induction fs with
  | nil=>simp at hs
  | cons a as ih=>
    simp only [List.mem_cons] at hs
    simp only [List.map_cons,List.sum_cons]
    rcases hs with rfl|hs
    · omega
    · have H:=ih hs
      omega

theorem tree_common_width_stage {d : C→ℕ} (N : ℕ)
    (fs : ∀ c,List (TreeReluStage (d c))) (c : C)
    (s : TreeReluStage (d c)) (hs : s∈fs c) :
    s.ff.width≤treeCommonWidth N fs := by
  have H:=tree_list_width_le_sum (fs c) s hs
  have H' : ((fs c).map (fun s=>s.ff.width)).sum≤
    ∑ a,((fs a).map (fun s=>s.ff.width)).sum :=
      Finset.single_le_sum (f := fun a => ((fs a).map (fun u => u.ff.width)).sum)
        (fun _ _=>Nat.zero_le _) (mem_univ c)
  unfold treeCommonWidth
  omega

end

end LTIntRelease.LTInt.P05

