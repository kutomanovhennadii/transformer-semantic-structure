/- Formation and reuse of semantic structures. -/
/- Formation and reuse of semantic structures. -/
/- Formation and reuse of semantic structures. -/
/- Formation and reuse of semantic structures.
Auxiliary declarations required by the selected proofs and their elaboration context. -/
import LTIntRelease.Chapter06.Core.LegacyTreeTokenLaw

namespace LTIntRelease.LTInt.P05

open Finset

open scoped BigOperators

noncomputable section

-- Prefix relation on actual edge addresses, including the empty root.

def learnedPrefix : List Bool → List Bool → Prop
  | [], _ => True
  | _ :: _, [] => False
  | a :: p, b :: q => a = b ∧ learnedPrefix p q

theorem learned_root_edge_prefix (p e : List Bool) (h : e ∈ learnedRootEdges p) :
    learnedPrefix e p := by
  induction p generalizing e with
  | nil => simp [learnedRootEdges] at h
  | cons b p ih =>
    simp only [learnedRootEdges, Finset.mem_insert, Finset.mem_map] at h
    rcases h with rfl | ⟨q, hq, rfl⟩
    · exact ⟨rfl, trivial⟩
    · exact ⟨rfl, ih q hq⟩

theorem learned_leaf_prefix_free (t : LearnedTree) (p q : List Bool)
    (hp : p ∈ learnedLeafPaths t) (hq : q ∈ learnedLeafPaths t)
    (h : learnedPrefix p q) : p = q := by
  induction t generalizing p q with
  | leaf =>
    simp [learnedLeafPaths] at hp hq
    exact hp.trans hq.symm
  | fork l r ihl ihr =>
    simp only [learnedLeafPaths, List.mem_append, List.mem_map] at hp hq
    rcases hp with ⟨p', hp', rfl⟩ | ⟨p', hp', rfl⟩ <;>
      rcases hq with ⟨q', hq', rfl⟩ | ⟨q', hq', rfl⟩
    · exact congrArg (List.cons false) (ihl p' q' hp' hq' h.2)
    · exact (Bool.false_ne_true h.1).elim
    · exact (Bool.false_ne_true h.1.symm).elim
    · exact congrArg (List.cons true) (ihr p' q' hp' hq' h.2)

theorem learned_leaf_paths_nodup (t : LearnedTree) : (learnedLeafPaths t).Nodup := by
  induction t with
  | leaf => simp [learnedLeafPaths]
  | fork l r ihl ihr =>
    rw [learnedLeafPaths, List.nodup_append]
    refine ⟨ihl.map (learnedConsEmbedding false).injective,
      ihr.map (learnedConsEmbedding true).injective, ?_⟩
    intro e hl hr
    obtain ⟨p, hp, hpe⟩ := List.mem_map.mp hl
    obtain ⟨q, hq, hqe⟩ := List.mem_map.mp hr
    exact Bool.false_ne_true ((List.cons.inj (hpe.trans hqe.symm)).1)

theorem learned_leaf_address_injective (t : LearnedTree) :
    Function.Injective (learnedLeafAddress t) := by
  intro i j h
  exact (learned_leaf_paths_nodup t).get_inj_iff.mp h

theorem learned_own_leaf_edge (p : List Bool) (hp : p ≠ []) :
    p ∈ learnedRootEdges p := by
  induction p with
  | nil => exact (hp rfl).elim
  | cons b p ih =>
    cases p with
    | nil => simp [learnedRootEdges]
    | cons a p =>
      apply Finset.mem_insert_of_mem
      exact Finset.mem_map.mpr ⟨a :: p, ih (by simp), rfl⟩

theorem learned_fork_leaf_nonempty (l r : LearnedTree)
    (i : Fin (learnedLeafCount (.fork l r))) :
    learnedLeafAddress (.fork l r) i ≠ [] := by
  have h := learned_leaf_address_in (.fork l r) i
  simp only [learnedLeafPaths, List.mem_append, List.mem_map] at h
  rcases h with ⟨p, hp, he⟩ | ⟨p, hp, he⟩ <;> rw [← he] <;> simp

-- A pendant edge belongs to precisely the path of its own leaf.

theorem learned_pendant_edge_unique (t : LearnedTree)
    (i j : Fin (learnedLeafCount t)) (he : learnedLeafAddress t i ∈
      learnedRootEdges (learnedLeafAddress t j)) : i = j := by
  apply learned_leaf_address_injective t
  exact learned_leaf_prefix_free t _ _ (learned_leaf_address_in t i)
    (learned_leaf_address_in t j) (learned_root_edge_prefix _ _ he)

-- Construct a realization of every vector of visible signs. For a
-- nontrivial tree take a positive root, set each pendant edge to
-- the prescribed sign, and set every other edge positive.

theorem learned_sign_realization (t : LearnedTree)
    (b : Fin (learnedLeafCount t) → Bool) :
    ∃ w : Bool × (LearnedEdge t → Bool), ∀ i, learnedLeafBit t i w = b i := by
  classical
  cases t with
  | leaf =>
    let i₀ : Fin (learnedLeafCount .leaf) := ⟨0, by simp [learnedLeafCount, learnedLeafPaths]⟩
    refine ⟨(b i₀, fun _ => true), ?_⟩
    intro i
    have hi : i = i₀ := by
      apply Fin.ext
      change i.val = 0
      have hl : i.val < 1 := i.isLt
      omega
    subst i
    have hpath : learnedTypedPath .leaf i₀ = ∅ := by
      ext e
      have he : learnedTreeEdges .leaf = ∅ := by
        simp [learnedTreeEdges,learnedLeafPaths,learnedRootEdges]
      exact False.elim (Finset.not_mem_empty e.val ((congrArg (fun s => e.val ∈ s) he).mp e.property))
    cases hb : b i₀ <;> simp [learnedLeafBit, treeLeafSign, treePathSign, hpath, bitSign, hb]
  | fork l r =>
    let t := LearnedTree.fork l r
    let z : LearnedEdge t → Bool := fun e =>
      if h : ∃ i : Fin (learnedLeafCount t), learnedLeafAddress t i = e.val then
        b (Classical.choose h) else true
    refine ⟨(true, z), ?_⟩
    intro i
    let e : LearnedEdge t :=
      ⟨learnedLeafAddress t i, learned_root_path_subset t i
        (learned_own_leaf_edge _ (learned_fork_leaf_nonempty l r i))⟩
    have he : e ∈ learnedTypedPath t i := by
      exact Finset.mem_filter.mpr ⟨mem_univ _, learned_own_leaf_edge _ (learned_fork_leaf_nonempty l r i)⟩
    have hz : z e = b i := by
      unfold z
      have h : ∃ j : Fin (learnedLeafCount t), learnedLeafAddress t j = e.val := ⟨i, rfl⟩
      rw [dif_pos h]
      have hci := learned_leaf_address_injective t (Classical.choose_spec h)
      rw [hci]
    have hother (f : LearnedEdge t) (hf : f ≠ e) :
        (if f ∈ learnedTypedPath t i then bitSign (z f) else 1) = 1 := by
      by_cases hm : f ∈ learnedTypedPath t i
      · rw [if_pos hm]
        have hno : ¬ ∃ j : Fin (learnedLeafCount t), learnedLeafAddress t j = f.val := by
          rintro ⟨j, hj⟩
          have hmem : f.val ∈ learnedRootEdges (learnedLeafAddress t i) := by
            simpa [learnedTypedPath] using hm
          rw [← hj] at hmem
          have hji := learned_pendant_edge_unique t j i hmem
          apply hf
          apply Subtype.ext
          simpa [e, hji] using hj.symm
        simp [z, hno, bitSign]
      · simp [hm]
    have hprod : treePathSign (learnedTypedPath t i) z = bitSign (b i) := by
      unfold treePathSign
      rw [Finset.prod_eq_single e]
      · simp [he, hz]
      · intro f hf hfe
        exact hother f hfe
      · simp
    change decide (0 < treeLeafSign (learnedTypedPath t i) true z) = b i
    unfold treeLeafSign
    rw [hprod]
    cases h : b i <;> simp [bitSign, h]

theorem learned_emit_surjective (t : LearnedTree) (m : ℕ) :
    Function.Surjective (learnedEmit t m) := by
  intro x
  obtain ⟨w, hw⟩ := learned_sign_realization t (fun i => (x i).1)
  refine ⟨(w, fun i => (x i).2), ?_⟩
  funext i
  exact Prod.ext (hw i) rfl

theorem learned_text_full_support (t : LearnedTree) (m : ℕ) (hm : 0 < m)
    (rho : ℝ) (hr : |rho| < 1) (x : LearnedText t m) :
    0 < learnedTextMass t m rho x := by
  obtain ⟨w, hw⟩ := learned_emit_surjective t m x
  exact learned_text_mass_positive_of_realized t m hm rho hr x w hw

end

end LTIntRelease.LTInt.P05

