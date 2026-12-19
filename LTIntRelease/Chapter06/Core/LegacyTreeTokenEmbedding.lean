/- Formation and reuse of semantic structures. -/
/- Formation and reuse of semantic structures. -/
/- Formation and reuse of semantic structures. -/
/- Formation and reuse of semantic structures.
Auxiliary declarations required by the selected proofs and their elaboration context. -/
import LTIntRelease.Chapter06.Core.LegacyTreePhysicalPrefix

namespace LTIntRelease.LTInt.P05

open Finset

open LTIntRelease.Literature.ModernCausal

open DenseHeads DenseDecoder LocalMaps HeadKernel

open scoped BigOperators

noncomputable section

def treeWorkSlot (N extra : ℕ) (i : Fin extra) : Fin (TreePrefixDim N extra) :=
  ⟨2+3*N+i.val,by unfold TreePrefixDim; omega⟩

theorem tree_work_injective (N extra : ℕ) : Function.Injective (treeWorkSlot N extra) := by
  intro i j h
  apply Fin.ext
  have H:=congrArg Fin.val h
  change 2+3*N+i.val=2+3*N+j.val at H
  omega

theorem tree_work_ne_bank (N extra : ℕ) (a : Fin extra) (b : Fin 3) (j : Fin N) :
    treeWorkSlot N extra a≠treeBankSlot N extra b j := by
  intro h
  have H:=congrArg Fin.val h
  change 2+3*N+a.val=2+b.val*N+j.val at H
  have hb : b.val≤2:=by have hb':=b.isLt; omega
  have hprod:=Nat.mul_le_mul_right N hb
  have hj:=j.isLt
  omega

theorem tree_work_ne_sign (N extra : ℕ) (a : Fin extra) :
    treeWorkSlot N extra a≠treeSignSlot N extra := by
  intro h
  have H:=congrArg Fin.val h
  change 2+3*N+a.val=0 at H
  omega

theorem tree_work_ne_key (N extra : ℕ) (a : Fin extra) :
    treeWorkSlot N extra a≠treeKeySlot N extra := by
  intro h
  have H:=congrArg Fin.val h
  change 2+3*N+a.val=1 at H
  omega

def learnedInputStream {N m : ℕ} (x : Fin N→LearnedToken m) (j : ℕ) :
    Option (LearnedToken m) :=
  if j=0 then none else if h:j-1<N then some (x ⟨j-1,h⟩) else none

theorem learned_input_bos {N m : ℕ} (x : Fin N→LearnedToken m) :
    learnedInputStream x 0=none := by simp [learnedInputStream]

theorem learned_input_token {N m : ℕ} (x : Fin N→LearnedToken m) (j : Fin N) :
    learnedInputStream x (j.val+1)=some (x j) := by
  unfold learnedInputStream
  rw [if_neg (by omega : j.val+1≠0)]
  simp [j.isLt]

def learnedTreeEmbedding (N extra m : ℕ) (rho : ℝ)
    (a : Option (LearnedToken m)) : V (TreePrefixDim N (extra+1)) :=
  fun c=>if c=treeSignSlot N (extra+1) then learnedObservedSign a
    else if c=treeWorkSlot N (extra+1) 0 then rho else 0

def learnedTreePosition (N extra : ℕ) (j : ℕ) : V (TreePrefixDim N (extra+1)) :=
  fun c=>if h:j<N then
      (if c=treeKeySlot N (extra+1) then Real.log (learnedXi j) else 0)+
      (if c=treeBankSlot N (extra+1) 0 ⟨j,h⟩ then 1 else 0)
    else 0

def learnedTreeInput (N extra m : ℕ) (rho : ℝ)
    (x : Fin N→LearnedToken m) : State (TreePrefixDim N (extra+1)) :=
  fun j c=>learnedTreeEmbedding N extra m rho (learnedInputStream x j) c+
    learnedTreePosition N extra j c

theorem learned_tree_sign_input (N extra m : ℕ) (rho : ℝ)
    (x : Fin N→LearnedToken m) (j : ℕ) :
    learnedTreeInput N extra m rho x j (treeSignSlot N (extra+1))=
      learnedObservedSign (learnedInputStream x j) := by
  unfold learnedTreeInput learnedTreeEmbedding learnedTreePosition
  rw [if_pos rfl]
  split
  · have hne : treeSignSlot N (extra+1) ≠ treeKeySlot N (extra+1) := by
      intro e
      exact (by decide : (0:ℕ) ≠ 1) (congrArg Fin.val e)
    rw [if_neg hne,if_neg (Ne.symm (tree_bank_ne_sign _ _ _ _)),add_zero,add_zero]
  · rw [add_zero]

theorem learned_tree_key_input (N extra m : ℕ) (rho : ℝ)
    (x : Fin N→LearnedToken m) (j : ℕ) (hj : j<N) :
    learnedTreeInput N extra m rho x j (treeKeySlot N (extra+1))=
      Real.log (learnedXi j) := by
  unfold learnedTreeInput learnedTreeEmbedding learnedTreePosition
  rw [dif_pos hj]
  have hne : treeKeySlot N (extra+1) ≠ treeSignSlot N (extra+1) := by
    intro e
    have := congrArg Fin.val e
    exact (by decide : (1:ℕ) ≠ 0) this
  rw [if_neg hne,if_neg (Ne.symm (tree_work_ne_key _ _ _)),if_pos rfl,
    if_neg (Ne.symm (tree_bank_ne_key _ _ _ _)),zero_add,add_zero]

theorem learned_tree_position_input (N extra m : ℕ) (rho : ℝ)
    (x : Fin N→LearnedToken m) (j : ℕ) (hj : j<N) (k : Fin N) :
    learnedTreeInput N extra m rho x j (treeBankSlot N (extra+1) 0 k)=
      if k.val=j then 1 else 0 := by
  unfold learnedTreeInput learnedTreeEmbedding learnedTreePosition
  rw [dif_pos hj,if_neg (tree_bank_ne_sign _ _ _ _),
    if_neg (Ne.symm (tree_work_ne_bank _ _ _ _ _)),
    if_neg (tree_bank_ne_key _ _ _ _),zero_add,zero_add]
  have h : treeBankSlot N (extra+1) 0 k=treeBankSlot N (extra+1) 0 ⟨j,hj⟩ ↔
      k.val=j := by
    constructor
    · intro he
      exact congrArg Fin.val (tree_bank_slot_inj _ _ _ _ _ _ he).2
    · intro he
      exact congrArg (treeBankSlot N (extra+1) 0) (Fin.ext he)
  simp [h]

theorem learned_tree_zero_bank (N extra m : ℕ) (rho : ℝ)
    (x : Fin N→LearnedToken m) (i : ℕ) (b : Fin 3) (hb : b≠0) (k : Fin N) :
    learnedTreeInput N extra m rho x i (treeBankSlot N (extra+1) b k)=0 := by
  unfold learnedTreeInput learnedTreeEmbedding learnedTreePosition
  rw [if_neg (tree_bank_ne_sign _ _ _ _),
    if_neg (Ne.symm (tree_work_ne_bank _ _ _ _ _))]
  split
  · simp [tree_bank_ne_key,show treeBankSlot N (extra+1) b k≠
      treeBankSlot N (extra+1) 0 ⟨i,by assumption⟩ from
      fun H=>hb (tree_bank_slot_inj _ _ _ _ _ _ H).1]
  · simp

theorem learned_tree_work_input (N extra m : ℕ) (rho : ℝ)
    (x : Fin N→LearnedToken m) (i : ℕ) (a : Fin (extra+1)) :
    learnedTreeInput N extra m rho x i (treeWorkSlot N (extra+1) a)=
      if a=0 then rho else 0 := by
  unfold learnedTreeInput learnedTreeEmbedding learnedTreePosition
  rw [if_neg (tree_work_ne_sign _ _ _)]
  have h : treeWorkSlot N (extra+1) a=treeWorkSlot N (extra+1) 0↔a=0 :=
    (tree_work_injective _ _).eq_iff
  by_cases hj : i < N <;> simp [h,hj,tree_work_ne_key,tree_work_ne_bank]

theorem learned_tree_sign_bound (N extra m : ℕ) (rho : ℝ)
    (x : Fin N→LearnedToken m) (j : ℕ) :
    |learnedTreeInput N extra m rho x j (treeSignSlot N (extra+1))|≤1 := by
  rw [learned_tree_sign_input]
  unfold learnedObservedSign
  split
  · norm_num
  · rename_i a _
    cases a.1 <;> norm_num [bitSign]

theorem tree_prefix_preserves_nonwrites (N extra : ℕ)
    (x : State (TreePrefixDim N extra)) (i : ℕ) (c : Fin (TreePrefixDim N extra))
    (h1 : ∀ j,c≠treeBankSlot N extra 1 j)
    (h2 : ∀ j,c≠treeBankSlot N extra 2 j) :
    blockEval (treePrefixBlock N extra) x i c=x i c := by
  rw [tree_prefix_block_eval]
  dsimp only
  rw [tree_prefix_ff_outside N extra _ c h2,add_zero,tree_prefix_block_residual]
  simp [h1]

theorem learned_tree_prefix_recovery (N extra m : ℕ) (rho : ℝ)
    (x : Fin N→LearnedToken m) (i : ℕ) (hi : i<N) (j : Fin N) :
    blockEval (treePrefixBlock N (extra+1)) (learnedTreeInput N extra m rho x)
      i (treeBankSlot N (extra+1) 2 j)=
      learnedMaskedSigns N i (fun k=>learnedObservedSign (learnedInputStream x k)) j := by
  have H := tree_prefix_actual_recovery N (extra+1) i hi
    (learnedTreeInput N extra m rho x)
    (fun k hk=>learned_tree_key_input N extra m rho x k (hk.trans_lt hi))
    (fun k _=>learned_tree_sign_bound N extra m rho x k)
    (learned_tree_position_input N extra m rho x i hi)
    (learned_tree_zero_bank N extra m rho x i 1 (by decide))
    (learned_tree_zero_bank N extra m rho x i 2 (by decide)) j
  simpa only [learnedMaskedSigns,learned_tree_sign_input] using H

theorem learned_tree_prefix_visible (N extra m : ℕ) (rho : ℝ)
    (x : Fin N→LearnedToken m) (i : ℕ) (hi : i<N)
    (j : Fin N) (hj : j.val+1<N) :
    blockEval (treePrefixBlock N (extra+1)) (learnedTreeInput N extra m rho x) i
      (treeBankSlot N (extra+1) 2 ⟨j.val+1,hj⟩)=
      if j.val< i then bitSign (x j).1 else 0 := by
  rw [learned_tree_prefix_recovery N extra m rho x i hi]
  have h : j.val+1≤ i↔j.val< i := by omega
  simp [learnedMaskedSigns,h,learned_input_token,learnedObservedSign]

theorem learned_tree_prefix_work_unchanged (N extra m : ℕ) (rho : ℝ)
    (x : Fin N→LearnedToken m) (i : ℕ) (a : Fin (extra+1)) :
    blockEval (treePrefixBlock N (extra+1)) (learnedTreeInput N extra m rho x) i
      (treeWorkSlot N (extra+1) a)=if a=0 then rho else 0 := by
  rw [tree_prefix_preserves_nonwrites _ _ _ _ _
    (fun j=>tree_work_ne_bank _ _ _ _ _) (fun j=>tree_work_ne_bank _ _ _ _ _)]
  exact learned_tree_work_input N extra m rho x i a

end

end LTIntRelease.LTInt.P05

