/- Formation and reuse of semantic structures. -/
/- Formation and reuse of semantic structures. -/
/- Formation and reuse of semantic structures. -/
/- Formation and reuse of semantic structures.
Auxiliary declarations required by the selected proofs and their elaboration context. -/
import LTIntRelease.Chapter06.Core.LegacyTreeEdgeLaw

namespace LTIntRelease.LTInt.P05

open Finset

open scoped BigOperators

noncomputable section

-- A full ordered binary tree, with no labels supplied by the samples.

inductive LearnedTree where
  | leaf
  | fork (left right : LearnedTree)
deriving DecidableEq

def learnedLeafPaths : LearnedTree → List (List Bool)
  | .leaf => [[]]
  | .fork l r => (learnedLeafPaths l).map (List.cons false) ++
      (learnedLeafPaths r).map (List.cons true)

def learnedLeafCount (t : LearnedTree) : ℕ := (learnedLeafPaths t).length

theorem learned_leaf_count_pos (t : LearnedTree) : 0 < learnedLeafCount t := by
  induction t with
  | leaf => simp [learnedLeafCount, learnedLeafPaths]
  | fork l r ihl ihr =>
    simp only [learnedLeafCount, learnedLeafPaths, List.length_append, List.length_map] at *
    omega

def learnedConsEmbedding (b : Bool) : List Bool ↪ List Bool :=
  ⟨List.cons b, fun _ _ h => (List.cons.inj h).2⟩

-- Each nonempty root prefix names exactly one edge, by its child.

def learnedRootEdges : List Bool → Finset (List Bool)
  | [] => ∅
  | b :: p => insert [b] ((learnedRootEdges p).map (learnedConsEmbedding b))

theorem learned_root_edge_nonempty (p e : List Bool)
    (he : e ∈ learnedRootEdges p) : e ≠ [] := by
  cases p with
  | nil => simp [learnedRootEdges] at he
  | cons b p =>
    simp only [learnedRootEdges, Finset.mem_insert, Finset.mem_map] at he
    rcases he with rfl | ⟨x, hx, rfl⟩ <;> simp [learnedConsEmbedding]

theorem learned_root_edge_head (b : Bool) (p e : List Bool)
    (he : e ∈ learnedRootEdges (b :: p)) : ∃ q, e = b :: q := by
  simp only [learnedRootEdges, Finset.mem_insert, Finset.mem_map] at he
  rcases he with rfl | ⟨x, hx, rfl⟩
  · exact ⟨[], rfl⟩
  · exact ⟨x, rfl⟩

theorem learned_root_edge_card (p : List Bool) :
    (learnedRootEdges p).card = p.length := by
  induction p with
  | nil => simp [learnedRootEdges]
  | cons b p ih =>
    have h : [b] ∉ (learnedRootEdges p).map (learnedConsEmbedding b) := by
      intro hm
      obtain ⟨x, hx, he⟩ := Finset.mem_map.mp hm
      have hx0 : x = [] := (List.cons.inj he).2
      exact learned_root_edge_nonempty p x hx hx0
    simp [learnedRootEdges, Finset.card_insert_of_not_mem h, ih]

-- Unique path in the ordered tree: go up to the longest common
-- prefix, then down. The recursive distance is its edge length.

def learnedPathDistance : List Bool → List Bool → ℕ
  | [], q => q.length
  | p, [] => p.length
  | a :: p, b :: q =>
    if a = b then learnedPathDistance p q else (a :: p).length + (b :: q).length

theorem learned_path_disjoint_heads (a b : Bool) (p q : List Bool) (h : a ≠ b) :
    Disjoint (learnedRootEdges (a :: p)) (learnedRootEdges (b :: q)) := by
  rw [Finset.disjoint_left]
  intro e ha hb
  obtain ⟨x, hx⟩ := learned_root_edge_head a p e ha
  obtain ⟨y, hy⟩ := learned_root_edge_head b q e hb
  exact h ((List.cons.inj (hx.symm.trans hy)).1)

theorem learned_path_diff_same_head (b : Bool) (p q : List Bool) :
    treePathDifference (learnedRootEdges (b :: p)) (learnedRootEdges (b :: q)) =
      (treePathDifference (learnedRootEdges p) (learnedRootEdges q)).map
        (learnedConsEmbedding b) := by
  ext e
  cases e with
  | nil => simp [treePathDifference, learnedRootEdges, learnedConsEmbedding]
  | cons a x =>
    by_cases h : a = b
    · subst a
      by_cases hx : x = []
      · subst x
        have h₁ : [] ∉ learnedRootEdges p := fun he => learned_root_edge_nonempty p [] he rfl
        have h₂ : [] ∉ learnedRootEdges q := fun he => learned_root_edge_nonempty q [] he rfl
        simp [treePathDifference, learnedRootEdges, Finset.mem_map', learnedConsEmbedding, h₁, h₂]
      · simp [treePathDifference, learnedRootEdges, Finset.mem_map', learnedConsEmbedding, hx]
    · simp [treePathDifference, learnedRootEdges, Finset.mem_map, learnedConsEmbedding, h, Ne.symm h]

theorem learned_path_distance_card (p q : List Bool) :
    (treePathDifference (learnedRootEdges p) (learnedRootEdges q)).card =
      learnedPathDistance p q := by
  induction p generalizing q with
  | nil => simp [treePathDifference, learnedRootEdges, learnedPathDistance, learned_root_edge_card]
  | cons a p ih =>
    cases q with
    | nil =>
      rw [treePathDifference,show learnedRootEdges [] = ∅ from rfl]
      simp only [sdiff_empty,empty_sdiff,union_empty,learned_root_edge_card]
      rfl
    | cons b q =>
      by_cases h : a = b
      · subst b
        rw [learned_path_diff_same_head, Finset.card_map, ih]
        simp [learnedPathDistance]
      · have hd := learned_path_disjoint_heads a b p q h
        have h₁ : learnedRootEdges (a :: p) \ learnedRootEdges (b :: q) =
            learnedRootEdges (a :: p) := Finset.sdiff_eq_self_iff_disjoint.mpr hd
        have h₂ : learnedRootEdges (b :: q) \ learnedRootEdges (a :: p) =
            learnedRootEdges (b :: q) := Finset.sdiff_eq_self_iff_disjoint.mpr hd.symm
        rw [treePathDifference, h₁, h₂, Finset.card_union_of_disjoint hd]
        simp [learnedPathDistance, h, learned_root_edge_card]

-- The edge universe is finite and consists of just the actual edges
-- appearing on some root-to-leaf path.

def learnedTreeEdges (t : LearnedTree) : Finset (List Bool) :=
  (learnedLeafPaths t).toFinset.biUnion learnedRootEdges

abbrev LearnedEdge (t : LearnedTree) := {e : List Bool // e ∈ learnedTreeEdges t}

def learnedLeafAddress (t : LearnedTree) (i : Fin (learnedLeafCount t)) : List Bool :=
  (learnedLeafPaths t).get i

def learnedTypedPath (t : LearnedTree) (i : Fin (learnedLeafCount t)) :
    Finset (LearnedEdge t) :=
  Finset.univ.filter (fun e => e.val ∈ learnedRootEdges (learnedLeafAddress t i))

theorem learned_leaf_address_in (t : LearnedTree) (i : Fin (learnedLeafCount t)) :
    learnedLeafAddress t i ∈ learnedLeafPaths t := by
  exact List.get_mem _ _

theorem learned_root_path_subset (t : LearnedTree) (i : Fin (learnedLeafCount t)) :
    learnedRootEdges (learnedLeafAddress t i) ⊆ learnedTreeEdges t := by
  intro e he
  unfold learnedTreeEdges
  exact Finset.mem_biUnion.mpr ⟨learnedLeafAddress t i, by
    simpa using learned_leaf_address_in t i, he⟩

theorem learned_typed_path_image (t : LearnedTree) (i j : Fin (learnedLeafCount t)) :
    (treePathDifference (learnedTypedPath t i) (learnedTypedPath t j)).map
      ⟨Subtype.val, Subtype.val_injective⟩ =
    treePathDifference (learnedRootEdges (learnedLeafAddress t i))
      (learnedRootEdges (learnedLeafAddress t j)) := by
  ext e
  constructor
  · intro he
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp he
    simpa [treePathDifference, learnedTypedPath] using hx
  · intro he
    have hm : e ∈ learnedTreeEdges t := by
      simp only [treePathDifference, Finset.mem_union, Finset.mem_sdiff] at he
      exact he.elim (fun h => learned_root_path_subset t i h.1)
        (fun h => learned_root_path_subset t j h.1)
    exact Finset.mem_map.mpr ⟨⟨e, hm⟩, by
      simpa [treePathDifference, learnedTypedPath] using he, rfl⟩

theorem learned_actual_tree_correlation (t : LearnedTree) (rho : ℝ)
    (i j : Fin (learnedLeafCount t)) :
    ∑ w : Bool × (LearnedEdge t → Bool), treeRootEdgeMass rho w *
      (treeLeafSign (learnedTypedPath t i) w.1 w.2 *
       treeLeafSign (learnedTypedPath t j) w.1 w.2) =
      rho ^ learnedPathDistance (learnedLeafAddress t i) (learnedLeafAddress t j) := by
  rw [tree_actual_path_correlation]
  have hc := congrArg Finset.card (learned_typed_path_image t i j)
  rw [Finset.card_map, learned_path_distance_card] at hc
  rw [hc]

end

end LTIntRelease.LTInt.P05

