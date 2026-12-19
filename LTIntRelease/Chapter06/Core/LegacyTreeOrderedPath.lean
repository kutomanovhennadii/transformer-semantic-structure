/- Formation and reuse of semantic structures. -/
/- Formation and reuse of semantic structures. -/
/- Formation and reuse of semantic structures. -/
/- Formation and reuse of semantic structures.
Auxiliary declarations required by the selected proofs and their elaboration context. -/
import LTIntRelease.Chapter06.Core.LegacyTreeChronologicalPrefix

namespace LTIntRelease.LTInt.P05

open Finset

open scoped BigOperators

noncomputable section

theorem learned_prefix_empty_mass (t : LearnedTree) (m : ℕ) (hm : 0< m)
    (rho : ℝ) (x : LearnedText t m) :
    learnedPrefixMass t m rho 0 x=1 := by
  classical
  unfold learnedPrefixMass
  simp only [show ∀ y:LearnedText t m,learnedSamePrefix t 0 y x from
    fun y i hi=>(Nat.not_lt_zero _ hi).elim,if_true]
  exact learned_text_mass_total t m hm rho

theorem learned_prefix_full_mass (t : LearnedTree) (m : ℕ) (rho : ℝ)
    (x : LearnedText t m) :
    learnedPrefixMass t m rho (learnedLeafCount t) x=learnedTextMass t m rho x := by
  classical
  unfold learnedPrefixMass
  have h (y : LearnedText t m) :
      learnedSamePrefix t (learnedLeafCount t) y x↔y=x := by
    constructor
    · intro H
      funext i
      exact H i i.isLt
    · rintro rfl i hi
      rfl
  simp_rw [h]
  simp

theorem learned_prefix_next_mass (t : LearnedTree) (m : ℕ) (rho : ℝ)
    (j : Fin (learnedLeafCount t)) (x : LearnedText t m) :
    learnedPrefixMass t m rho (j.val+1) x=learnedPrefixJoint t m rho j x (x j) := by
  classical
  unfold learnedPrefixMass learnedPrefixJoint
  apply Finset.sum_congr rfl
  intro y _
  have h : learnedSamePrefix t (j.val+1) y x↔
      learnedSamePrefix t j.val y x ∧ y j=x j := by
    constructor
    · intro H
      exact ⟨fun i hi=>H i (by omega),H j (by omega)⟩
    · rintro ⟨H,hj⟩ i hi
      by_cases he : i=j
      · simpa [he] using hj
      · have hval : i.val≠j.val := fun e=>he (Fin.ext e)
        exact H i (by omega)
  simp only [h]

theorem learned_prefix_step (t : LearnedTree) (m : ℕ) (hm : 0< m)
    (rho : ℝ) (hr : 0≤rho ∧ rho<1) (j : Fin (learnedLeafCount t))
    (x : LearnedText t m) :
    learnedPrefixMass t m rho (j.val+1) x=
      learnedPrefixMass t m rho j.val x*learnedCausalPrediction t m rho j x (x j) := by
  have h := learned_causal_prediction_exact t m hm rho hr j x (x j)
  rw [← learned_prefix_next_mass] at h
  have hp := learned_prefix_mass_positive t m hm rho
    (by simpa [abs_of_nonneg hr.1] using hr.2) j.val x
  have H := (div_eq_iff hp.ne').mp h
  simpa [mul_comm] using H

-- Finite product with the actual ordered indices. No EOS probability.

theorem learned_prefix_product (t : LearnedTree) (m : ℕ) (hm : 0< m)
    (rho : ℝ) (hr : 0≤rho ∧ rho<1) (x : LearnedText t m)
    (k : ℕ) (hk : k≤learnedLeafCount t) :
    learnedPrefixMass t m rho k x=
      ∏ i:Fin k,learnedCausalPrediction t m rho
        ⟨i.val,lt_of_lt_of_le i.isLt hk⟩ x (x ⟨i.val,lt_of_lt_of_le i.isLt hk⟩) := by
  induction k with
  | zero=>simp [learned_prefix_empty_mass t m hm]
  | succ k ih=>
    let j : Fin (learnedLeafCount t) := ⟨k,by omega⟩
    have hs := learned_prefix_step t m hm rho hr j x
    change learnedPrefixMass t m rho (k+1) x=
      learnedPrefixMass t m rho k x*learnedCausalPrediction t m rho j x (x j) at hs
    rw [hs,ih (by omega),Fin.prod_univ_castSucc]
    rfl

theorem learned_autoregressive_text_law (t : LearnedTree) (m : ℕ) (hm : 0< m)
    (rho : ℝ) (hr : 0≤rho ∧ rho<1) (x : LearnedText t m) :
    learnedTextMass t m rho x=
      ∏ j:Fin (learnedLeafCount t),learnedCausalPrediction t m rho j x (x j) := by
  rw [← learned_prefix_full_mass t m rho x]
  exact learned_prefix_product t m hm rho hr x _ le_rfl

end

end LTIntRelease.LTInt.P05

