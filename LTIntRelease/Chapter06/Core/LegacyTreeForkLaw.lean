/- Formation and reuse of semantic structures. -/
/- Formation and reuse of semantic structures. -/
/- Formation and reuse of semantic structures. -/
/- Formation and reuse of semantic structures.
Auxiliary declarations required by the selected proofs and their elaboration context. -/
import LTIntRelease.Chapter06.Core.LegacyTreeSupport

namespace LTIntRelease.LTInt.P05

open Finset

open scoped BigOperators

noncomputable section

theorem learned_tree_edge_nonempty (t : LearnedTree) (e : LearnedEdge t) :
    e.val ≠ [] := by
  obtain ⟨p, hp, he⟩ := Finset.mem_biUnion.mp e.property
  exact learned_root_edge_nonempty p e.val he

theorem learned_fork_edge_membership (l r : LearnedTree) (e : List Bool) :
    e ∈ learnedTreeEdges (.fork l r) ↔
      e = [false] ∨ e = [true] ∨
      (∃ p ∈ learnedTreeEdges l, e = false :: p) ∨
      (∃ p ∈ learnedTreeEdges r, e = true :: p) := by
  constructor
  · intro he
    obtain ⟨q, hq, hqe⟩ := Finset.mem_biUnion.mp he
    have hq' : q ∈ learnedLeafPaths (.fork l r) := List.mem_toFinset.mp hq
    simp only [learnedLeafPaths, List.mem_append, List.mem_map] at hq'
    rcases hq' with ⟨q, hqLeaf, rfl⟩ | ⟨q, hqLeaf, rfl⟩
    · simp only [learnedRootEdges, Finset.mem_insert, Finset.mem_map] at hqe
      rcases hqe with he | ⟨p, hp, rfl⟩
      · exact Or.inl he
      · exact Or.inr (Or.inr (Or.inl
          ⟨p, Finset.mem_biUnion.mpr ⟨q, List.mem_toFinset.mpr hqLeaf, hp⟩, rfl⟩))
    · simp only [learnedRootEdges, Finset.mem_insert, Finset.mem_map] at hqe
      rcases hqe with he | ⟨p, hp, rfl⟩
      · exact Or.inr (Or.inl he)
      · exact Or.inr (Or.inr (Or.inr
          ⟨p, Finset.mem_biUnion.mpr ⟨q, List.mem_toFinset.mpr hqLeaf, hp⟩, rfl⟩))
  · intro h
    rcases h with rfl | rfl | ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩
    · obtain ⟨q, hq⟩ : ∃ q, q ∈ learnedLeafPaths l := by
        let i : Fin (learnedLeafCount l) := ⟨0, learned_leaf_count_pos l⟩
        exact ⟨learnedLeafAddress l i, learned_leaf_address_in l i⟩
      refine Finset.mem_biUnion.mpr ⟨false :: q, ?_, ?_⟩
      · simp [learnedLeafPaths, hq]
      · simp [learnedRootEdges]
    · obtain ⟨q, hq⟩ : ∃ q, q ∈ learnedLeafPaths r := by
        let i : Fin (learnedLeafCount r) := ⟨0, learned_leaf_count_pos r⟩
        exact ⟨learnedLeafAddress r i, learned_leaf_address_in r i⟩
      refine Finset.mem_biUnion.mpr ⟨true :: q, ?_, ?_⟩
      · simp [learnedLeafPaths, hq]
      · simp [learnedRootEdges]
    · obtain ⟨q, hq, hpq⟩ := Finset.mem_biUnion.mp hp
      refine Finset.mem_biUnion.mpr ⟨false :: q, ?_, ?_⟩
      · simp [learnedLeafPaths, List.mem_toFinset.mp hq]
      · exact Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨p, hpq, rfl⟩)
    · obtain ⟨q, hq, hpq⟩ := Finset.mem_biUnion.mp hp
      refine Finset.mem_biUnion.mpr ⟨true :: q, ?_, ?_⟩
      · simp [learnedLeafPaths, List.mem_toFinset.mp hq]
      · exact Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨p, hpq, rfl⟩)

def learnedForkRootEdge (l r : LearnedTree) (b : Bool) : LearnedEdge (.fork l r) :=
  ⟨[b], (learned_fork_edge_membership l r [b]).mpr (by cases b <;> simp)⟩

def learnedForkLeftEdge (l r : LearnedTree) (e : LearnedEdge l) :
    LearnedEdge (.fork l r) :=
  ⟨false :: e.val, (learned_fork_edge_membership l r _).mpr
    (Or.inr (Or.inr (Or.inl ⟨e.val, e.property, rfl⟩)))⟩

def learnedForkRightEdge (l r : LearnedTree) (e : LearnedEdge r) :
    LearnedEdge (.fork l r) :=
  ⟨true :: e.val, (learned_fork_edge_membership l r _).mpr
    (Or.inr (Or.inr (Or.inr ⟨e.val, e.property, rfl⟩)))⟩

def learnedForkEdgeMap (l r : LearnedTree) :
    Bool ⊕ (LearnedEdge l ⊕ LearnedEdge r) → LearnedEdge (.fork l r)
  | .inl b => learnedForkRootEdge l r b
  | .inr (.inl e) => learnedForkLeftEdge l r e
  | .inr (.inr e) => learnedForkRightEdge l r e

theorem learned_fork_edge_bijective (l r : LearnedTree) :
    Function.Bijective (learnedForkEdgeMap l r) := by
  constructor
  · intro x y h
    have he := congrArg Subtype.val h
    rcases x with b | (e | e) <;> rcases y with c | (f | f)
    · have hb : b = c := (List.cons.inj he).1
      rw [hb]
    · have hf : f.val = [] := (List.cons.inj he).2.symm
      exact (learned_tree_edge_nonempty l f hf).elim
    · have hf : f.val = [] := (List.cons.inj he).2.symm
      exact (learned_tree_edge_nonempty r f hf).elim
    · have he' : e.val = [] := (List.cons.inj he).2
      exact (learned_tree_edge_nonempty l e he').elim
    · have hh : e = f := Subtype.ext (List.cons.inj he).2
      rw [hh]
    · exact (Bool.false_ne_true (List.cons.inj he).1).elim
    · have he' : e.val = [] := (List.cons.inj he).2
      exact (learned_tree_edge_nonempty r e he').elim
    · exact ((Ne.symm Bool.false_ne_true) (List.cons.inj he).1).elim
    · have hh : e = f := Subtype.ext (List.cons.inj he).2
      rw [hh]
  · intro e
    rcases (learned_fork_edge_membership l r e.val).mp e.property with h | h |
      ⟨p, hp, h⟩ | ⟨p, hp, h⟩
    · exact ⟨.inl false, Subtype.ext h.symm⟩
    · exact ⟨.inl true, Subtype.ext h.symm⟩
    · exact ⟨.inr (.inl ⟨p, hp⟩), Subtype.ext h.symm⟩
    · exact ⟨.inr (.inr ⟨p, hp⟩), Subtype.ext h.symm⟩

def learnedForkEdgeEquiv (l r : LearnedTree) :
    Bool ⊕ (LearnedEdge l ⊕ LearnedEdge r) ≃ LearnedEdge (.fork l r) :=
  Equiv.ofBijective (learnedForkEdgeMap l r) (learned_fork_edge_bijective l r)

def learnedLeftBits (l r : LearnedTree) (z : LearnedEdge (.fork l r) → Bool) :
    LearnedEdge l → Bool := fun e => z (learnedForkLeftEdge l r e)

def learnedRightBits (l r : LearnedTree) (z : LearnedEdge (.fork l r) → Bool) :
    LearnedEdge r → Bool := fun e => z (learnedForkRightEdge l r e)

def learnedForkBits (l r : LearnedTree) :
    (LearnedEdge (.fork l r) → Bool) ≃
      (Bool → Bool) × ((LearnedEdge l → Bool) × (LearnedEdge r → Bool)) where
  toFun z := (fun b => z (learnedForkRootEdge l r b),
    learnedLeftBits l r z, learnedRightBits l r z)
  invFun z e := match (learnedForkEdgeEquiv l r).symm e with
    | .inl b => z.1 b
    | .inr (.inl e') => z.2.1 e'
    | .inr (.inr e') => z.2.2 e'
  left_inv z := by
    funext e
    obtain ⟨x, rfl⟩ := (learnedForkEdgeEquiv l r).surjective e
    simp only [Equiv.symm_apply_apply]
    rcases x with b | (e | e) <;> rfl
  right_inv z := by
    rcases z with ⟨a, b, c⟩
    apply Prod.ext
    · funext x
      change (match (learnedForkEdgeEquiv l r).symm
        (learnedForkEdgeEquiv l r (.inl x)) with
        | .inl y => a y
        | .inr (.inl y) => b y
        | .inr (.inr y) => c y) = _
      rw [Equiv.symm_apply_apply]
    · apply Prod.ext
      · funext x
        change (match (learnedForkEdgeEquiv l r).symm
          (learnedForkEdgeEquiv l r (.inr (.inl x))) with
          | .inl y => a y
          | .inr (.inl y) => b y
          | .inr (.inr y) => c y) = _
        rw [Equiv.symm_apply_apply]
      · funext x
        change (match (learnedForkEdgeEquiv l r).symm
          (learnedForkEdgeEquiv l r (.inr (.inr x))) with
          | .inl y => a y
          | .inr (.inl y) => b y
          | .inr (.inr y) => c y) = _
        rw [Equiv.symm_apply_apply]

theorem learned_fork_edge_mass_split (l r : LearnedTree) (rho : ℝ)
    (z : LearnedEdge (.fork l r) → Bool) :
    treeEdgeProduct rho z =
      (treeEdgeMass rho (z (learnedForkRootEdge l r false)) *
       treeEdgeMass rho (z (learnedForkRootEdge l r true))) *
      (treeEdgeProduct rho (learnedLeftBits l r z) *
       treeEdgeProduct rho (learnedRightBits l r z)) := by
  unfold treeEdgeProduct
  rw [← Fintype.prod_equiv (learnedForkEdgeEquiv l r)
    (fun x => treeEdgeMass rho (z (learnedForkEdgeEquiv l r x)))
    (fun e => treeEdgeMass rho (z e)) (fun _ => rfl)]
  rw [Fintype.prod_sum_type, Fintype.prod_sum_type, Fintype.prod_bool]
  rw [mul_comm (treeEdgeMass rho (z (learnedForkEdgeEquiv l r (.inl true))))]
  rfl

end

end LTIntRelease.LTInt.P05

