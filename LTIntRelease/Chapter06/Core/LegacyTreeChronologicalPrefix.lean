/- Formation and reuse of semantic structures. -/
/- Formation and reuse of semantic structures. -/
/- Formation and reuse of semantic structures. -/
/- Formation and reuse of semantic structures.
Auxiliary declarations required by the selected proofs and their elaboration context. -/
import LTIntRelease.Chapter06.Core.LegacyTreeTextEvidence

namespace LTIntRelease.LTInt.P05

open Finset

open scoped BigOperators

noncomputable section

def learnedPrefixObservation (t : LearnedTree) {m : ℕ}
    (k : ℕ) (x : LearnedText t m) (p : List Bool) : Option (LearnedToken m) := by
  classical
  exact if h : ∃ i : Fin (learnedLeafCount t), i.val<k ∧ learnedLeafAddress t i=p
    then some (x (Classical.choose h)) else none

theorem learned_prefix_observation_at (t : LearnedTree) {m : ℕ}
    (k : ℕ) (x : LearnedText t m) (i : Fin (learnedLeafCount t)) :
    learnedPrefixObservation t k x (learnedLeafAddress t i)=
      if i.val<k then some (x i) else none := by
  classical
  unfold learnedPrefixObservation
  by_cases hi : i.val<k
  · let h : ∃ j : Fin (learnedLeafCount t), j.val<k ∧
        learnedLeafAddress t j=learnedLeafAddress t i := ⟨i,hi,rfl⟩
    rw [dif_pos h,if_pos hi]
    have he : Classical.choose h=i :=
      learned_leaf_address_injective t (Classical.choose_spec h).2
    rw [he]
  · have h : ¬∃ j : Fin (learnedLeafCount t), j.val<k ∧
        learnedLeafAddress t j=learnedLeafAddress t i := by
      rintro ⟨j,hj,he⟩
      have hji := learned_leaf_address_injective t he
      subst j
      exact hi hj
    rw [dif_neg h,if_neg hi]

def learnedSamePrefix (t : LearnedTree) {m : ℕ}
    (k : ℕ) (x y : LearnedText t m) : Prop :=
  ∀ i : Fin (learnedLeafCount t), i.val<k → x i=y i

theorem learned_prefix_agreement_iff (t : LearnedTree) {m : ℕ}
    (k : ℕ) (x y : LearnedText t m) :
    learnedTextAgrees t (learnedPrefixObservation t k x) y ↔ learnedSamePrefix t k y x := by
  constructor
  · intro h i hi
    exact h i (x i) (by rw [learned_prefix_observation_at,if_pos hi])
  · intro h i a ha
    rw [learned_prefix_observation_at] at ha
    by_cases hi : i.val<k
    · rw [if_pos hi] at ha
      exact (h i hi).trans (Option.some.inj ha)
    · simp [hi] at ha

theorem learned_prefix_observe_next (t : LearnedTree) {m : ℕ}
    (x y : LearnedText t m) (j : Fin (learnedLeafCount t)) (a : LearnedToken m) :
    learnedTextAgrees t
      (learnedObserve (learnedPrefixObservation t j.val x) (learnedLeafAddress t j) a) y
      ↔ learnedSamePrefix t j.val y x ∧ y j=a := by
  constructor
  · intro h
    refine ⟨?_,?_⟩
    · intro i hi
      have hij : i≠j := by intro he; subst i; omega
      have hn : learnedLeafAddress t i≠learnedLeafAddress t j :=
        fun he=>hij (learned_leaf_address_injective t he)
      exact h i (x i) (by simp [learnedObserve,hn,learned_prefix_observation_at,hi])
    · exact h j a (by simp [learnedObserve])
  · rintro ⟨h,ha⟩ i b hb
    by_cases hij : i=j
    · subst i
      simp [learnedObserve] at hb
      exact ha.trans hb
    · have hn : learnedLeafAddress t i≠learnedLeafAddress t j :=
        fun he=>hij (learned_leaf_address_injective t he)
      simp only [learnedObserve,if_neg hn,learned_prefix_observation_at] at hb
      by_cases hi : i.val<j.val
      · rw [if_pos hi] at hb
        exact (h i hi).trans (Option.some.inj hb)
      · simp [hi] at hb

def learnedPrefixMass (t : LearnedTree) (m : ℕ) (rho : ℝ)
    (k : ℕ) (x : LearnedText t m) : ℝ := by
  classical
  exact ∑ y : LearnedText t m,
    if learnedSamePrefix t k y x then learnedTextMass t m rho y else 0

def learnedPrefixJoint (t : LearnedTree) (m : ℕ) (rho : ℝ)
    (j : Fin (learnedLeafCount t)) (x : LearnedText t m) (a : LearnedToken m) : ℝ := by
  classical
  exact ∑ y : LearnedText t m,
    if learnedSamePrefix t j.val y x ∧ y j=a then learnedTextMass t m rho y else 0

theorem learned_prefix_mass_evidence (t : LearnedTree) (m : ℕ) (rho : ℝ)
    (k : ℕ) (x : LearnedText t m) :
    learnedPrefixMass t m rho k x=
      learnedTextEvidence t m rho (learnedPrefixObservation t k x) := by
  classical
  unfold learnedPrefixMass learnedTextEvidence
  simp_rw [learned_prefix_agreement_iff]

theorem learned_prefix_joint_evidence (t : LearnedTree) (m : ℕ) (rho : ℝ)
    (j : Fin (learnedLeafCount t)) (x : LearnedText t m) (a : LearnedToken m) :
    learnedPrefixJoint t m rho j x a=
      learnedTextEvidence t m rho
        (learnedObserve (learnedPrefixObservation t j.val x) (learnedLeafAddress t j) a) := by
  classical
  unfold learnedPrefixJoint learnedTextEvidence
  simp_rw [learned_prefix_observe_next]

theorem learned_prefix_mass_positive (t : LearnedTree) (m : ℕ) (hm : 0< m)
    (rho : ℝ) (hr : |rho|<1) (k : ℕ) (x : LearnedText t m) :
    0<learnedPrefixMass t m rho k x := by
  classical
  unfold learnedPrefixMass
  have H := Finset.single_le_sum
    (f:=fun y:LearnedText t m=>if learnedSamePrefix t k y x then learnedTextMass t m rho y else 0)
    (fun y _=>by dsimp only; split_ifs; exact learned_text_mass_nonnegative t m hm rho hr y; exact le_rfl)
    (mem_univ x)
  dsimp only at H
  rw [if_pos (show learnedSamePrefix t k x x from fun _ _=>rfl)] at H
  exact (learned_text_full_support t m hm rho hr x).trans_le H

def learnedCausalPrediction (t : LearnedTree) (m : ℕ) (rho : ℝ)
    (j : Fin (learnedLeafCount t)) (x : LearnedText t m) (a : LearnedToken m) : ℝ :=
  treeTokenProb m (learnedPredictionMean m rho t
    (learnedPrefixObservation t j.val x) (learnedLeafAddress t j) 0) a

theorem learned_causal_prediction_exact (t : LearnedTree) (m : ℕ) (hm : 0< m)
    (rho : ℝ) (hr : 0≤rho ∧ rho<1)
    (j : Fin (learnedLeafCount t)) (x : LearnedText t m) (a : LearnedToken m) :
    learnedPrefixJoint t m rho j x a/learnedPrefixMass t m rho j.val x=
      learnedCausalPrediction t m rho j x a := by
  rw [learned_prefix_joint_evidence,learned_prefix_mass_evidence]
  exact learned_actual_text_evidence_ratio t m hm rho hr
    (learnedPrefixObservation t j.val x) (learnedLeafAddress t j)
    (learned_leaf_address_in t j)
    (by rw [learned_prefix_observation_at,if_neg (Nat.lt_irrefl _)]) a

end

end LTIntRelease.LTInt.P05

