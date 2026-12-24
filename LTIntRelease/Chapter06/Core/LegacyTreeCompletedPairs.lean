/- Formation and reuse of semantic structures.
In the paper: Appendix G.5.
Related paper statements: Proposition 845. -/
import LTIntRelease.Chapter06.Core.LegacyTreeNaturalWitness

namespace LTIntRelease.LTInt.P05

open Finset

noncomputable section

theorem learned_node_descendant_exists (t : LearnedTree) (v : List Bool)
    (hv : v∈learnedNodePaths t) :
    ∃ p∈learnedLeafPaths t,learnedPrefix v p := by
  induction t generalizing v with
  | leaf=>
    have h : v=[] := by simpa [learnedNodePaths] using hv
    subst v
    exact ⟨[],by simp [learnedLeafPaths],trivial⟩
  | fork l r ihl ihr=>
    cases v with
    | nil=>
      let i : Fin (learnedLeafCount (.fork l r)) := ⟨0,learned_leaf_count_pos _⟩
      exact ⟨learnedLeafAddress (.fork l r) i,learned_leaf_address_in _ _,trivial⟩
    | cons b v=>
      cases b
      · obtain ⟨p,hp,hpre⟩:=ihl v (by simpa [learnedNodePaths] using hv)
        exact ⟨false::p,by simp [learnedLeafPaths,hp],⟨rfl,hpre⟩⟩
      · obtain ⟨p,hp,hpre⟩:=ihr v (by simpa [learnedNodePaths] using hv)
        exact ⟨true::p,by simp [learnedLeafPaths,hp],⟨rfl,hpre⟩⟩

def learnedDescendantIndices (t : LearnedTree) (v : List Bool) :
    Finset (Fin (learnedLeafCount t)) := by
  classical
  exact univ.filter (fun i=>learnedPrefix v (learnedLeafAddress t i))

theorem learned_mem_descendant (t : LearnedTree) (v : List Bool)
    (i : Fin (learnedLeafCount t)) :
    i∈learnedDescendantIndices t v↔learnedPrefix v (learnedLeafAddress t i) := by
  classical
  simp [learnedDescendantIndices]

theorem learned_descendants_nonempty (t : LearnedTree) (v : List Bool)
    (hv : v∈learnedNodePaths t) :
    (learnedDescendantIndices t v).Nonempty := by
  obtain ⟨p,hp,hpre⟩:=learned_node_descendant_exists t v hv
  obtain ⟨i,hi⟩:=List.mem_iff_get.mp hp
  change learnedLeafAddress t i=p at hi
  exact ⟨i,(learned_mem_descendant t v i).mpr (by rw [hi]; exact hpre)⟩

def learnedLastDescendant (t : LearnedTree) (v : List Bool)
    (hv : v∈learnedNodePaths t) : Fin (learnedLeafCount t) :=
  (learnedDescendantIndices t v).max' (learned_descendants_nonempty t v hv)

theorem learned_last_descendant_bound (t : LearnedTree) (v : List Bool)
    (hv : v∈learnedNodePaths t) (i : Fin (learnedLeafCount t))
    (hi : learnedPrefix v (learnedLeafAddress t i)) :
    i≤learnedLastDescendant t v hv :=
  Finset.le_max' _ _ ((learned_mem_descendant t v i).mpr hi)

def learnedCompletionTarget (t : LearnedTree) (v : List Bool)
    (hv : v∈learnedNodePaths t)
    (hnext : (learnedLastDescendant t v hv).val+1<learnedLeafCount t) :
    Fin (learnedLeafCount t) :=
  ⟨(learnedLastDescendant t v hv).val+1,hnext⟩

theorem learned_completion_before_target (t : LearnedTree) (v : List Bool)
    (hv : v∈learnedNodePaths t)
    (hnext : (learnedLastDescendant t v hv).val+1<learnedLeafCount t)
    (i : Fin (learnedLeafCount t)) (hi : learnedPrefix v (learnedLeafAddress t i)) :
    i.val<(learnedCompletionTarget t v hv hnext).val := by
  have H := learned_last_descendant_bound t v hv i hi
  change i.val≤(learnedLastDescendant t v hv).val at H
  exact Nat.lt_succ_of_le H

theorem learned_completion_disjoint_target (t : LearnedTree) (v : List Bool)
    (hv : v∈learnedNodePaths t)
    (hnext : (learnedLastDescendant t v hv).val+1<learnedLeafCount t) :
    ¬learnedPrefix v (learnedLeafAddress t (learnedCompletionTarget t v hv hnext)) := by
  intro h
  exact Nat.lt_irrefl _ (learned_completion_before_target t v hv hnext _ h)

def learnedNaturalText {m : ℕ} (t : LearnedTree) (hm : 0< m)
    (v : List Bool) (x : LearnedText t m) (b : Bool) : LearnedText t m := by
  classical
  exact fun i=>if learnedPrefix v (learnedLeafAddress t i) then (b,⟨0,hm⟩) else x i

theorem learned_natural_outside_equal (t : LearnedTree) {m : ℕ} (hm : 0< m)
    (v : List Bool) (x : LearnedText t m) (i : Fin (learnedLeafCount t))
    (hi : ¬learnedPrefix v (learnedLeafAddress t i)) :
    learnedNaturalText t hm v x false i=learnedNaturalText t hm v x true i := by
  simp [learnedNaturalText,hi]

/- Paper: Proposition 845 "Training in a finite class of trees" (Appendix G.5). -/
theorem learned_actual_completed_text_pair (t : LearnedTree) (m : ℕ) (hm : 0< m)
    (rho : ℝ) (hr : 0<rho ∧ rho<1)
    (v : List Bool) (hv : v∈learnedNodePaths t)
    (hnext : (learnedLastDescendant t v hv).val+1<learnedLeafCount t)
    (x : LearnedText t m) :
    let j := learnedCompletionTarget t v hv hnext
    let x₀ := learnedNaturalText t hm v x false
    let x₁ := learnedNaturalText t hm v x true
    (0<learnedTextMass t m rho x₀) ∧ (0<learnedTextMass t m rho x₁) ∧
    (∀ i,¬learnedPrefix v (learnedLeafAddress t i)→x₀ i=x₁ i) ∧
    learnedCausalPrediction t m rho j x₀ (true,⟨0,hm⟩)<
      learnedCausalPrediction t m rho j x₁ (true,⟨0,hm⟩) := by
  dsimp only
  let j := learnedCompletionTarget t v hv hnext
  let x₀ := learnedNaturalText t hm v x false
  let x₁ := learnedNaturalText t hm v x true
  let o := learnedPrefixObservation t j.val x₀
  let o' := learnedPrefixObservation t j.val x₁
  have habs : |rho|<1 := by simpa [abs_of_pos hr.1] using hr.2
  refine ⟨learned_text_full_support t m hm rho habs x₀,
    learned_text_full_support t m hm rho habs x₁,
    learned_natural_outside_equal t hm v x,?_⟩
  have hout : ∀ p∈learnedLeafPaths t,¬learnedPrefix v p→ o p=o' p := by
    intro p hp hpre
    obtain ⟨i,hi⟩:=List.mem_iff_get.mp hp
    change learnedLeafAddress t i=p at hi
    rw [← hi] at hpre ⊢
    unfold o o'
    rw [learned_prefix_observation_at,learned_prefix_observation_at]
    unfold x₀ x₁
    rw [learned_natural_outside_equal t hm v x i hpre]
  have hin (b : Bool) : ∀ p∈learnedLeafPaths t,learnedPrefix v p→
      ∃ a,learnedPrefixObservation t j.val (learnedNaturalText t hm v x b) p=some a ∧ a.1=b := by
    intro p hp hpre
    obtain ⟨i,hi⟩:=List.mem_iff_get.mp hp
    change learnedLeafAddress t i=p at hi
    rw [← hi] at hpre ⊢
    have hlt := learned_completion_before_target t v hv hnext i hpre
    refine ⟨(b,⟨0,hm⟩),?_,rfl⟩
    rw [learned_prefix_observation_at,if_pos hlt]
    simp [learnedNaturalText,hpre]
  have H := learned_natural_subtree_reaction t rho hr o o'
    (learnedLeafAddress t j) v (learned_leaf_address_in t j) hv
    (learned_completion_disjoint_target t v hv hnext) hout (hin false) (hin true)
  unfold learnedCausalPrediction
  rw [← learned_down_exact t m hm rho ⟨hr.1.le,hr.2⟩,
    ← learned_down_exact t m hm rho ⟨hr.1.le,hr.2⟩]
  change treeTokenProb m (learnedDown rho t o (learnedLeafAddress t j) 0) _<
    treeTokenProb m (learnedDown rho t o' (learnedLeafAddress t j) 0) _
  unfold treeTokenProb
  simp only [bitSign,if_true,one_mul]
  apply (div_lt_div_iff_of_pos_right (show 0<2*(m:ℝ) by positivity)).mpr
  linarith

end

end LTIntRelease.LTInt.P05

