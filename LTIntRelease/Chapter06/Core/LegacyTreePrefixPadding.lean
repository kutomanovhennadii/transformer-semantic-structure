/- Formation and reuse of semantic structures.
In the paper: Appendix G.5.
Related paper statements: Proposition 845. -/
import LTIntRelease.Chapter06.Core.LegacyTreeExactPadding

namespace LTIntRelease.LTInt.P05

open Finset LTIntRelease.Literature.ModernCausal

open DenseHeads DenseDecoder LocalMaps HeadKernel

open scoped BigOperators

noncomputable section

def treePrefixEmbed (N a b : ℕ) (h : a≤b) :
    Fin (TreePrefixDim N a)↪Fin (TreePrefixDim N b) :=
  treeFinEmbed (by unfold TreePrefixDim; omega)

theorem tree_prefix_embed_sign (N a b : ℕ) (h : a≤b) :
    treePrefixEmbed N a b h (treeSignSlot N a)=treeSignSlot N b := by
  apply Fin.ext
  rfl

theorem tree_prefix_embed_key (N a b : ℕ) (h : a≤b) :
    treePrefixEmbed N a b h (treeKeySlot N a)=treeKeySlot N b := by
  apply Fin.ext
  rfl

theorem tree_prefix_embed_bank (N a b : ℕ) (h : a≤b) (k : Fin 3) (j : Fin N) :
    treePrefixEmbed N a b h (treeBankSlot N a k j)=treeBankSlot N b k j := by
  apply Fin.ext
  rfl

/- Paper: Proposition 845 "Training in a finite class of trees" (Appendix G.5). -/
theorem tree_prefix_raw_restrict (N a b : ℕ) (h : a≤b) (k : Fin N)
    (y : State (TreePrefixDim N b)) (x : State (TreePrefixDim N a))
    (hy : ∀ i,treeRestrictVector (treePrefixEmbed N a b h) (y i)=x i)
    (i : ℕ) :
    rawHead (treePrefixHead N b k) y i (0 : Fin 1)=
      rawHead (treePrefixHead N a k) x i (0 : Fin 1) := by
  have hk (j : ℕ) : y j (treeKeySlot N b)=x j (treeKeySlot N a) := by
    have H := congrFun (hy j) (treeKeySlot N a)
    simpa [treeRestrictVector,tree_prefix_embed_key] using H
  have hs (j : ℕ) : y j (treeSignSlot N b)=x j (treeSignSlot N a) := by
    have H := congrFun (hy j) (treeSignSlot N a)
    simpa [treeRestrictVector,tree_prefix_embed_sign] using H
  unfold rawHead headVector
  simp only [tree_prefix_head_score]
  have hv (e : ℕ) (z : State (TreePrefixDim N e)) (j : ℕ) :
      evalMap (treePrefixHead N e k).value (z j) (0 : Fin 1)=z j (treeSignSlot N e) :=
    tree_selector_read _ _
  simp_rw [hv,hk,hs]

theorem tree_prefix_residual_restrict (N a b : ℕ) (h : a≤b)
    (y : State (TreePrefixDim N b)) (x : State (TreePrefixDim N a))
    (hy : ∀ i,treeRestrictVector (treePrefixEmbed N a b h) (y i)=x i)
    (i : ℕ) :
    treeRestrictVector (treePrefixEmbed N a b h)
      (attResidual (treePrefixBlock N b) y i)=attResidual (treePrefixBlock N a) x i := by
  funext c
  unfold treeRestrictVector
  rw [tree_prefix_block_residual,tree_prefix_block_residual]
  have H := congrFun (hy i) c
  change y i (treePrefixEmbed N a b h c)=x i c at H
  rw [H]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  simp only [←tree_prefix_embed_bank N a b h 1 k,
    (treePrefixEmbed N a b h).injective.eq_iff,tree_prefix_raw_restrict N a b h k y x hy i]

theorem tree_prefix_ff_restrict (N a b : ℕ) (h : a≤b)
    (y : V (TreePrefixDim N b)) (x : V (TreePrefixDim N a))
    (hy : treeRestrictVector (treePrefixEmbed N a b h) y=x) :
    treeRestrictVector (treePrefixEmbed N a b h) (evalMap (treePrefixFF N b) y)=
      evalMap (treePrefixFF N a) x := by
  funext c
  change evalMap (treePrefixFF N b) y (treePrefixEmbed N a b h c)=_
  by_cases hc : ∃ j:Fin N,c=treeBankSlot N a 2 j
  · obtain ⟨j,rfl⟩:=hc
    rw [tree_prefix_embed_bank,tree_prefix_ff_write,tree_prefix_ff_write]
    have hb (k : Fin 3) (j : Fin N) : y (treeBankSlot N b k j)=x (treeBankSlot N a k j) := by
      have H:=congrFun hy (treeBankSlot N a k j)
      simpa [treeRestrictVector,tree_prefix_embed_bank] using H
    simp_rw [hb]
  · rw [tree_prefix_ff_outside N a x c (fun j hj=>hc ⟨j,hj⟩)]
    apply tree_prefix_ff_outside
    intro j hj
    rw [←tree_prefix_embed_bank N a b h 2 j] at hj
    exact hc ⟨j,(treePrefixEmbed N a b h).injective hj⟩

theorem tree_prefix_block_restrict (N a b : ℕ) (h : a≤b)
    (y : State (TreePrefixDim N b)) (x : State (TreePrefixDim N a))
    (hy : ∀ i,treeRestrictVector (treePrefixEmbed N a b h) (y i)=x i)
    (i : ℕ) :
    treeRestrictVector (treePrefixEmbed N a b h)
      (blockEval (treePrefixBlock N b) y i)=blockEval (treePrefixBlock N a) x i := by
  funext c
  change blockEval (treePrefixBlock N b) y i (treePrefixEmbed N a b h c)=_
  rw [tree_prefix_block_eval,tree_prefix_block_eval]
  have H:=tree_prefix_residual_restrict N a b h y x hy i
  have G:=tree_prefix_ff_restrict N a b h _ _ H
  exact congrArg₂ (·+·) (congrFun H c) (congrFun G c)

theorem tree_embedding_restrict (N a b m : ℕ) (h : a≤b) (rho : ℝ)
    (tok : Option (LearnedToken m)) :
    treeRestrictVector (treePrefixEmbed N (a+1) (b+1) (by omega))
      (learnedTreeEmbedding N b m rho tok)=learnedTreeEmbedding N a m rho tok := by
  let e:=treePrefixEmbed N (a+1) (b+1) (by omega)
  have h0 : e (treeWorkSlot N (a+1) 0)=treeWorkSlot N (b+1) 0 := by
    apply Fin.ext
    rfl
  funext c
  change learnedTreeEmbedding N b m rho tok (e c)=_
  unfold learnedTreeEmbedding
  rw [←tree_prefix_embed_sign N (a+1) (b+1) (by omega),←h0]
  simp [(treePrefixEmbed N (a+1) (b+1) (by omega)).injective.eq_iff,e]

theorem tree_position_restrict (N a b : ℕ) (h : a≤b) (i : ℕ) :
    treeRestrictVector (treePrefixEmbed N (a+1) (b+1) (by omega))
      (learnedTreePosition N b i)=learnedTreePosition N a i := by
  funext c
  change learnedTreePosition N b i (treePrefixEmbed N (a+1) (b+1) (by omega) c)=_
  unfold learnedTreePosition
  by_cases hi:i<N
  · rw [dif_pos hi,dif_pos hi,
      ←tree_prefix_embed_key N (a+1) (b+1) (by omega),
      ←tree_prefix_embed_bank N (a+1) (b+1) (by omega) 0 ⟨i,hi⟩]
    simp [(treePrefixEmbed N (a+1) (b+1) (by omega)).injective.eq_iff]
  · simp [hi]

theorem tree_input_restrict (N a b m : ℕ) (h : a≤b) (rho : ℝ)
    (x : Fin N→LearnedToken m) (i : ℕ) :
    treeRestrictVector (treePrefixEmbed N (a+1) (b+1) (by omega))
      (learnedTreeInput N b m rho x i)=learnedTreeInput N a m rho x i := by
  funext c
  exact congrArg₂ (·+·) (congrFun (tree_embedding_restrict N a b m h rho (learnedInputStream x i)) c)
    (congrFun (tree_position_restrict N a b h i) c)

-- Bound the finite absolute position table, with its actual zero extension.

def treePositionBound (N : ℕ) : ℝ :=
  1+∑ j:Fin N,|Real.log (learnedXi j.val)|

theorem tree_position_bound_nonnegative (N : ℕ) : 0≤treePositionBound N := by
  unfold treePositionBound
  positivity

theorem tree_position_bound (N a i : ℕ) :
    Cube (treePositionBound N) (learnedTreePosition N a i) := by
  intro c
  unfold learnedTreePosition
  by_cases hi:i<N
  · rw [dif_pos hi]
    have H : |Real.log (learnedXi i)|≤∑ j:Fin N,|Real.log (learnedXi j.val)| :=
      Finset.single_le_sum (f := fun j : Fin N => |Real.log (learnedXi j.val)|)
        (fun j _=>abs_nonneg _) (mem_univ (⟨i,hi⟩:Fin N))
    unfold treePositionBound
    apply (abs_add_le _ _).trans
    rw [add_comm (1:ℝ)]
    apply add_le_add
    · split
      · exact H
      · rw [abs_zero]
        positivity
    · split <;> norm_num
  · rw [dif_neg hi]
    simpa using tree_position_bound_nonnegative N

end

end LTIntRelease.LTInt.P05

