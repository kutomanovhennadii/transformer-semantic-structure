/- Formation and reuse of semantic structures. -/
/- Formation and reuse of semantic structures. -/
/- Formation and reuse of semantic structures. -/
/- Formation and reuse of semantic structures.
Auxiliary declarations required by the selected proofs and their elaboration context. -/
import LTIntRelease.Chapter06.Core.LegacyTreeForkLaw

namespace LTIntRelease.LTInt.P05

open Finset

open scoped BigOperators

noncomputable section

def learnedAddressPath (t : LearnedTree) (p : List Bool) : Finset (LearnedEdge t) :=
  univ.filter (fun e => e.val ∈ learnedRootEdges p)

def learnedAddressSign (t : LearnedTree) (p : List Bool) (s : Bool)
    (z : LearnedEdge t → Bool) : ℝ :=
  treeLeafSign (learnedAddressPath t p) s z

def learnedChildBit (s e : Bool) : Bool := if e then s else !s

theorem learned_child_sign (s e : Bool) :
    bitSign (learnedChildBit s e) = bitSign s * bitSign e := by
  cases s <;> cases e <;> norm_num [learnedChildBit, bitSign]

def learnedTransition (rho : ℝ) (s c : Bool) : ℝ :=
  (1 + rho * bitSign s * bitSign c) / 2

theorem learned_transition_mass_total (rho : ℝ) (s : Bool) :
    ∑ c : Bool, learnedTransition rho s c = 1 := by
  rw [Fintype.sum_bool]
  simp [learnedTransition, bitSign]
  ring

theorem learned_transition_positive (rho : ℝ) (hr : |rho| < 1) (s c : Bool) :
    0 < learnedTransition rho s c := by
  obtain ⟨hl, hu⟩ := abs_lt.mp hr
  cases s <;> cases c <;> simp [learnedTransition, bitSign] <;> linarith

theorem learned_transition_reindex (rho : ℝ) (s : Bool) (f : Bool → ℝ) :
    ∑ e : Bool, treeEdgeMass rho e * f (learnedChildBit s e) =
      ∑ c : Bool, learnedTransition rho s c * f c := by
  cases s <;> rw [Fintype.sum_bool, Fintype.sum_bool] <;>
    simp [treeEdgeMass, learnedTransition, learnedChildBit, bitSign] <;> ring

theorem learned_root_cons_mem (b : Bool) (p e : List Bool) (he : e ≠ []) :
    b :: e ∈ learnedRootEdges (b :: p) ↔ e ∈ learnedRootEdges p := by
  simp [learnedRootEdges, Finset.mem_map, learnedConsEmbedding, he]

theorem learned_root_other_head_not_mem (a b : Bool) (p e : List Bool)
    (h : a ≠ b) : a :: e ∉ learnedRootEdges (b :: p) := by
  intro hm
  obtain ⟨q, he⟩ := learned_root_edge_head b p _ hm
  exact h (List.cons.inj he).1

theorem learned_fork_path_left (l r : LearnedTree) (p : List Bool)
    (z : LearnedEdge (.fork l r) → Bool) :
    treePathSign (learnedAddressPath (.fork l r) (false :: p)) z =
      bitSign (z (learnedForkRootEdge l r false)) *
        treePathSign (learnedAddressPath l p) (learnedLeftBits l r z) := by
  unfold treePathSign
  let f : LearnedEdge (.fork l r) → ℝ := fun e =>
    if e ∈ learnedAddressPath (.fork l r) (false :: p) then bitSign (z e) else 1
  change (∏ e, f e) = _
  rw [← Fintype.prod_equiv (learnedForkEdgeEquiv l r)
      (fun x => f (learnedForkEdgeEquiv l r x)) f (fun _ => rfl)]
  rw [Fintype.prod_sum_type, Fintype.prod_sum_type, Fintype.prod_bool]
  have hroot : f (learnedForkRootEdge l r false) = bitSign (z (learnedForkRootEdge l r false)) := by
    simp [f, learnedAddressPath, learnedForkRootEdge, learnedRootEdges]
  have hroot' : f (learnedForkRootEdge l r true) = 1 := by
    simp [f, learnedAddressPath, learnedForkRootEdge,
      learned_root_other_head_not_mem true false p [] (by decide)]
  have hl (e : LearnedEdge l) : f (learnedForkLeftEdge l r e) =
      if e ∈ learnedAddressPath l p then bitSign (learnedLeftBits l r z e) else 1 := by
    simp [f, learnedAddressPath, learnedForkLeftEdge, learnedLeftBits,
      learned_root_cons_mem false p e.val (learned_tree_edge_nonempty l e)]
  have hr (e : LearnedEdge r) : f (learnedForkRightEdge l r e) = 1 := by
    simp [f, learnedAddressPath, learnedForkRightEdge,
      learned_root_other_head_not_mem true false p e.val (by decide)]
  change f (learnedForkRootEdge l r true) * f (learnedForkRootEdge l r false) *
      ((∏ e : LearnedEdge l, f (learnedForkLeftEdge l r e)) *
       ∏ e : LearnedEdge r, f (learnedForkRightEdge l r e)) = _
  simp_rw [hroot, hroot', hl, hr]
  simp

theorem learned_fork_path_right (l r : LearnedTree) (p : List Bool)
    (z : LearnedEdge (.fork l r) → Bool) :
    treePathSign (learnedAddressPath (.fork l r) (true :: p)) z =
      bitSign (z (learnedForkRootEdge l r true)) *
        treePathSign (learnedAddressPath r p) (learnedRightBits l r z) := by
  unfold treePathSign
  let f : LearnedEdge (.fork l r) → ℝ := fun e =>
    if e ∈ learnedAddressPath (.fork l r) (true :: p) then bitSign (z e) else 1
  change (∏ e, f e) = _
  rw [← Fintype.prod_equiv (learnedForkEdgeEquiv l r)
      (fun x => f (learnedForkEdgeEquiv l r x)) f (fun _ => rfl)]
  rw [Fintype.prod_sum_type, Fintype.prod_sum_type, Fintype.prod_bool]
  have hroot : f (learnedForkRootEdge l r true) = bitSign (z (learnedForkRootEdge l r true)) := by
    simp [f, learnedAddressPath, learnedForkRootEdge, learnedRootEdges]
  have hroot' : f (learnedForkRootEdge l r false) = 1 := by
    simp [f, learnedAddressPath, learnedForkRootEdge,
      learned_root_other_head_not_mem false true p [] (by decide)]
  have hr (e : LearnedEdge r) : f (learnedForkRightEdge l r e) =
      if e ∈ learnedAddressPath r p then bitSign (learnedRightBits l r z e) else 1 := by
    simp [f, learnedAddressPath, learnedForkRightEdge, learnedRightBits,
      learned_root_cons_mem true p e.val (learned_tree_edge_nonempty r e)]
  have hl (e : LearnedEdge l) : f (learnedForkLeftEdge l r e) = 1 := by
    simp [f, learnedAddressPath, learnedForkLeftEdge,
      learned_root_other_head_not_mem false true p e.val (by decide)]
  change f (learnedForkRootEdge l r true) * f (learnedForkRootEdge l r false) *
      ((∏ e : LearnedEdge l, f (learnedForkLeftEdge l r e)) *
       ∏ e : LearnedEdge r, f (learnedForkRightEdge l r e)) = _
  simp_rw [hroot, hroot', hl, hr]
  simp

theorem learned_fork_sign_left (l r : LearnedTree) (p : List Bool) (s : Bool)
    (z : LearnedEdge (.fork l r) → Bool) :
    learnedAddressSign (.fork l r) (false :: p) s z =
      learnedAddressSign l p (learnedChildBit s (z (learnedForkRootEdge l r false)))
        (learnedLeftBits l r z) := by
  unfold learnedAddressSign treeLeafSign
  rw [learned_fork_path_left, learned_child_sign]
  ring

theorem learned_fork_sign_right (l r : LearnedTree) (p : List Bool) (s : Bool)
    (z : LearnedEdge (.fork l r) → Bool) :
    learnedAddressSign (.fork l r) (true :: p) s z =
      learnedAddressSign r p (learnedChildBit s (z (learnedForkRootEdge l r true)))
        (learnedRightBits l r z) := by
  unfold learnedAddressSign treeLeafSign
  rw [learned_fork_path_right, learned_child_sign]
  ring

-- Observation weights are actual leaf-token likelihoods after
-- marginalizing the independent synonym choice; none is unobserved.

def learnedObsWeight (m : ℕ) (o : Option (LearnedToken m)) (s : ℝ) : ℝ :=
  match o with
  | none => 1
  | some x => if bitSign x.1 = s then (1 : ℝ) / m else 0

def learnedEvidence (t : LearnedTree) (m : ℕ)
    (obs : List Bool → Option (LearnedToken m)) (s : Bool)
    (z : LearnedEdge t → Bool) : ℝ :=
  ((learnedLeafPaths t).map (fun p => learnedObsWeight m (obs p)
    (learnedAddressSign t p s z))).prod

theorem learned_evidence_fork (l r : LearnedTree) (m : ℕ)
    (obs : List Bool → Option (LearnedToken m)) (s : Bool)
    (z : LearnedEdge (.fork l r) → Bool) :
    learnedEvidence (.fork l r) m obs s z =
      learnedEvidence l m (fun p => obs (false :: p))
        (learnedChildBit s (z (learnedForkRootEdge l r false))) (learnedLeftBits l r z) *
      learnedEvidence r m (fun p => obs (true :: p))
        (learnedChildBit s (z (learnedForkRootEdge l r true))) (learnedRightBits l r z) := by
  unfold learnedEvidence
  rw [learnedLeafPaths]
  rw [List.map_append, List.prod_append, List.map_map, List.map_map]
  simp only [Function.comp_def, learned_fork_sign_left, learned_fork_sign_right]

def learnedLikelihood (t : LearnedTree) (m : ℕ) (rho : ℝ)
    (obs : List Bool → Option (LearnedToken m)) (s : Bool) : ℝ :=
  ∑ z : LearnedEdge t → Bool, treeEdgeProduct rho z * learnedEvidence t m obs s z

theorem learned_likelihood_leaf (m : ℕ) (rho : ℝ)
    (obs : List Bool → Option (LearnedToken m)) (s : Bool) :
    learnedLikelihood .leaf m rho obs s = learnedObsWeight m (obs []) (bitSign s) := by
  have h (z : LearnedEdge .leaf → Bool) :
      learnedAddressSign .leaf [] s z = bitSign s := by
    have he : learnedAddressPath .leaf [] = ∅ := by
      ext e
      simp only [learnedAddressPath, mem_filter, learnedRootEdges, Finset.not_mem_empty, and_false]
    simp only [learnedAddressSign, treeLeafSign, he, treePathSign, Finset.not_mem_empty,
      if_false, Finset.prod_const_one, mul_one]
  unfold learnedLikelihood learnedEvidence
  simp only [learnedLeafPaths, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  simp_rw [h]
  rw [← Finset.sum_mul, tree_edge_product_total, one_mul]

end

end LTIntRelease.LTInt.P05

