/- Formation and reuse of semantic structures. -/
/- Formation and reuse of semantic structures. -/
/- Formation and reuse of semantic structures. -/
/- Formation and reuse of semantic structures.
Auxiliary declarations required by the selected proofs and their elaboration context. -/
import LTIntRelease.Chapter06.Core.LegacyTreeStrictPhysicalMargin

namespace LTIntRelease.LTInt.P05

open Finset Filter Topology LTIntRelease.Literature.ModernCausal

open DenseHeads DenseDecoder LocalMaps

noncomputable section

def treeCompletedDonor {m : ℕ} (hm : 0< m) (t : LearnedTree) (rho : ℝ)
    (v : List Bool) (hv : v∈learnedNodePaths t)
    (hn : (learnedLastDescendant t v hv).val+1<learnedLeafCount t)
    (x : LearnedText t m) (b : Bool) : ℝ :=
  learnedNodeMessage rho t (learnedPrefixObservation t
    (learnedCompletionTarget t v hv hn).val (learnedNaturalText t hm v x b)) v

theorem tree_completed_donor_sign {m : ℕ} (hm : 0< m) (t : LearnedTree) (rho : ℝ)
    (hr : 0<rho∧rho<1) (v : List Bool) (hv : v∈learnedNodePaths t)
    (hn : (learnedLastDescendant t v hv).val+1<learnedLeafCount t)
    (x : LearnedText t m) (b : Bool) :
    0<bitSign b*treeCompletedDonor hm t rho v hv hn x b := by
  unfold treeCompletedDonor
  apply learned_node_message_all_sign t rho hr _ v hv b
  intro p hp hpre
  obtain ⟨i,hi⟩:=List.mem_iff_get.mp hp
  change learnedLeafAddress t i=p at hi
  rw [←hi] at hpre ⊢
  refine ⟨(b,⟨0,hm⟩),?_,rfl⟩
  rw [learned_prefix_observation_at,if_pos (learned_completion_before_target t v hv hn i hpre)]
  simp [learnedNaturalText,hpre]

theorem tree_completed_donor_range {m : ℕ} (hm : 0< m) (t : LearnedTree) (rho : ℝ)
    (hr : 0≤rho∧rho<1) (v : List Bool) (hv : v∈learnedNodePaths t)
    (hn : (learnedLastDescendant t v hv).val+1<learnedLeafCount t)
    (x : LearnedText t m) (b : Bool) :
    |treeCompletedDonor hm t rho v hv hn x b|≤1 :=
  learned_node_message_range t rho hr _ v

theorem tree_completed_donors_order {m : ℕ} (hm : 0< m) (t : LearnedTree) (rho : ℝ)
    (hr : 0<rho∧rho<1) (v : List Bool) (hv : v∈learnedNodePaths t)
    (hn : (learnedLastDescendant t v hv).val+1<learnedLeafCount t)
    (x : LearnedText t m) :
    treeCompletedDonor hm t rho v hv hn x false<
      treeCompletedDonor hm t rho v hv hn x true := by
  have H₀:=tree_completed_donor_sign hm t rho hr v hv hn x false
  have H₁:=tree_completed_donor_sign hm t rho hr v hv hn x true
  simp [bitSign] at H₀ H₁
  linarith

theorem tree_completed_donor_restore {m : ℕ} (hm : 0< m) (t : LearnedTree) (rho : ℝ)
    (v : List Bool) (hv : v∈learnedNodePaths t)
    (hn : (learnedLastDescendant t v hv).val+1<learnedLeafCount t)
    (x : LearnedText t m) (b : Bool) :
    let i:=learnedCompletionTarget t v hv hn
    let y:=learnedNaturalText t hm v x false
    let y':=learnedNaturalText t hm v x b
    treeIntervenedMean t rho i y v (treeCompletedDonor hm t rho v hv hn x b)=
      treeNaturalMean t rho i y' := by
  dsimp only
  let i:=learnedCompletionTarget t v hv hn
  let y:=learnedNaturalText t hm v x false
  let y':=learnedNaturalText t hm v x b
  let o:=learnedPrefixObservation t i.val y
  let o':=learnedPrefixObservation t i.val y'
  have hout : ∀ p∈learnedLeafPaths t,¬learnedPrefix v p→ o p=o' p := by
    intro p hp hd
    obtain ⟨j,hj⟩:=List.mem_iff_get.mp hp
    change learnedLeafAddress t j=p at hj
    rw [←hj] at hd ⊢
    unfold o o'
    rw [learned_prefix_observation_at,learned_prefix_observation_at]
    simp [y,y',learnedNaturalText,hd]
  change learnedDownOverride rho t o (learnedLeafAddress t i) v 0
    (learnedNodeMessage rho t o' v)=learnedDown rho t o' (learnedLeafAddress t i) 0
  rw [learned_down_override_outside t rho 0 _ o o' _ v
      (learned_leaf_address_in t i) hv (learned_completion_disjoint_target t v hv hn) hout,
    learned_down_override_restore]

def treeCompletedGap {m : ℕ} (hm : 0< m) (t : LearnedTree) (rho : ℝ)
    (v : List Bool) (hv : v∈learnedNodePaths t)
    (hn : (learnedLastDescendant t v hv).val+1<learnedLeafCount t)
    (x : LearnedText t m) : ℝ :=
  let i:=learnedCompletionTarget t v hv hn
  treeSignContrast (treeNaturalMean t rho i (learnedNaturalText t hm v x true))-
    treeSignContrast (treeNaturalMean t rho i (learnedNaturalText t hm v x false))

theorem tree_completed_gap_positive {m : ℕ} (hm : 0< m) (t : LearnedTree)
    (R rho : ℝ) (hR : 0≤R∧R<1) (hr : 0<rho∧rho≤R)
    (v : List Bool) (hv : v∈learnedNodePaths t)
    (hn : (learnedLastDescendant t v hv).val+1<learnedLeafCount t)
    (x : LearnedText t m) :
    0<treeCompletedGap hm t rho v hv hn x := by
  have hρ : 0<rho∧rho<1:=⟨hr.1,hr.2.trans_lt hR.2⟩
  have H:=tree_group_exact_margin_positive t R rho hR hr
    (learnedCompletionTarget t v hv hn) (learnedNaturalText t hm v x false) v hv
    (learned_completion_disjoint_target t v hv hn)
    (treeCompletedDonor hm t rho v hv hn x false)
    (treeCompletedDonor hm t rho v hv hn x true)
    (tree_completed_donor_range hm t rho ⟨hr.1.le,hρ.2⟩ v hv hn x false)
    (tree_completed_donor_range hm t rho ⟨hr.1.le,hρ.2⟩ v hv hn x true)
    (tree_completed_donors_order hm t rho hρ v hv hn x)
  rw [tree_completed_donor_restore hm t rho v hv hn x true,
    tree_completed_donor_restore hm t rho v hv hn x false] at H
  exact H

-- The baseline is the unmodified physical computation. Both group
-- substitutions use ideal natural donor values; no exact equality of
-- approximate copies at distinct writes is asserted.

theorem tree_completed_physical_reaction {m : ℕ} (hm : 0< m) (t : LearnedTree)
    (R rho eta : ℝ) (hR : 0≤R∧R<1) (hr : 0<rho∧rho≤R)
    (fs : List (TreeReluStage (treeFullDim t R hR)))
    (H : TreeNaturalGroupApprox (m:=m) t R eta hR fs)
    (v : List Bool) (hv : v∈learnedNodePaths t)
    (hn : (learnedLastDescendant t v hv).val+1<learnedLeafCount t)
    (x : LearnedText t m) (hgap : 4*eta<treeCompletedGap hm t rho v hv hn x) :
    letI : Nonempty (LearnedToken m):=⟨(false,⟨0,hm⟩)⟩
    let i:=learnedCompletionTarget t v hv hn
    let y:=learnedNaturalText t hm v x false
    let y':=learnedNaturalText t hm v x true
    let z:=treeCompletedDonor hm t rho v hv hn x true
    softmaxLaw (treeActualLogits t R rho hR fs i y) (true,⟨0,hm⟩)<
      softmaxLaw (treeActualGroupLogits t R rho hR fs i y v z) (true,⟨0,hm⟩) ∧
    softmaxLaw (treeActualLogits t R rho hR fs i y) (true,⟨0,hm⟩)<
      softmaxLaw (treeActualLogits t R rho hR fs i y') (true,⟨0,hm⟩) := by
  dsimp only
  let i:=learnedCompletionTarget t v hv hn
  let y:=learnedNaturalText t hm v x false
  let y':=learnedNaturalText t hm v x true
  let z:=treeCompletedDonor hm t rho v hv hn x true
  let f:=treeActualLogits t R rho hR fs i y
  let g:=treeActualGroupLogits t R rho hR fs i y v z
  let g':=treeActualLogits t R rho hR fs i y'
  have hρ : 0≤rho∧rho<1:=⟨hr.1.le,hr.2.trans_lt hR.2⟩
  have hz:=tree_completed_donor_range hm t rho hρ v hv hn x true
  have hf:=tree_sign_contrast_error hm f _ eta (H.2.1 rho ⟨hr.1.le,hr.2⟩ i y)
  have hg:=tree_sign_contrast_error hm g _ eta (H.2.2 rho ⟨hr.1.le,hr.2⟩ i y v z hz)
  have hg':=tree_sign_contrast_error hm g' _ eta (H.2.1 rho ⟨hr.1.le,hr.2⟩ i y')
  rw [show treeIntervenedMean t rho i y v z=treeNaturalMean t rho i y' from
    tree_completed_donor_restore hm t rho v hv hn x true] at hg
  change 4*eta<treeSignContrast (treeNaturalMean t rho i y')-
    treeSignContrast (treeNaturalMean t rho i y) at hgap
  constructor
  · apply tree_synonym_probability_strict hm f g
    · exact fun a b hab=>tree_natural_logits_synonyms t R rho hR fs i y a b hab
    · exact fun a b hab=>tree_group_logits_synonyms t R rho hR fs i y v z a b hab
    linarith [(abs_le.mp hf).2,(abs_le.mp hg).1]
  · apply tree_synonym_probability_strict hm f g'
    · exact fun a b hab=>tree_natural_logits_synonyms t R rho hR fs i y a b hab
    · exact fun a b hab=>tree_natural_logits_synonyms t R rho hR fs i y' a b hab
    linarith [(abs_le.mp hf).2,(abs_le.mp hg').1]

end

end LTIntRelease.LTInt.P05

