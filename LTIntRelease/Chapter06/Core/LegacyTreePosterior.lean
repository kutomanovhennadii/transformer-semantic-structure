/- Formation and reuse of semantic structures.
In the paper: Appendix G.5.
Related paper statements: Proposition 845. -/
import LTIntRelease.Chapter06.Core.LegacyTreeLikelihood

namespace LTIntRelease.LTInt.P05

open Finset

open scoped BigOperators

noncomputable section

def learnedPrior (u : ℝ) (s : Bool) : ℝ := (1 + bitSign s * u) / 2

theorem learned_prior_positive (u : ℝ) (hu : |u| < 1) (s : Bool) :
    0 < learnedPrior u s := by
  obtain ⟨hl, hu⟩ := abs_lt.mp hu
  cases s <;> simp [learnedPrior, bitSign] <;> linarith

theorem learned_normalized_binary_mass (L : Bool → ℝ)
    (ht : 0 < learnedLikelihoodTotal L) (s : Bool) :
    L s / learnedLikelihoodTotal L = learnedPrior (learnedLikelihoodMean L) s := by
  unfold learnedLikelihoodTotal learnedLikelihoodMean learnedPrior at *
  cases s <;> simp [bitSign] <;> field_simp [ht.ne'] <;> ring

def learnedSiblingWeight (rho u : ℝ) (L : Bool → ℝ) (s : Bool) : ℝ :=
  learnedPrior u s * ∑ c : Bool, learnedTransition rho s c * L c

def learnedChildWeight (rho u : ℝ) (L : Bool → ℝ) (c : Bool) : ℝ :=
  ∑ s : Bool, learnedSiblingWeight rho u L s * learnedTransition rho s c

theorem learned_child_weight_total (rho u : ℝ) (L : Bool → ℝ) :
    learnedLikelihoodTotal (learnedChildWeight rho u L) =
      learnedLikelihoodTotal (learnedSiblingWeight rho u L) := by
  unfold learnedLikelihoodTotal learnedChildWeight
  rw [← Finset.sum_add_distrib, ← Fintype.sum_bool (learnedSiblingWeight rho u L)]
  apply Finset.sum_congr rfl
  intro s hs
  rw [← mul_add]
  have h := learned_transition_mass_total rho s
  rw [Fintype.sum_bool] at h
  rw [h, mul_one]

theorem learned_sibling_weight_total_positive (rho u : ℝ) (L : Bool → ℝ)
    (hr : |rho| < 1) (hu : |u| < 1) (hL : ∀ s, 0 ≤ L s)
    (hLt : 0 < learnedLikelihoodTotal L) :
    0 < learnedLikelihoodTotal (learnedSiblingWeight rho u L) := by
  have h (s : Bool) : 0 < ∑ c : Bool, learnedTransition rho s c * L c := by
    rw [Fintype.sum_bool]
    unfold learnedLikelihoodTotal at hLt
    by_cases hp : 0 < L false
    · exact add_pos_of_nonneg_of_pos
        (mul_nonneg (learned_transition_positive rho hr s true).le (hL true))
        (mul_pos (learned_transition_positive rho hr s false) hp)
    · exact add_pos_of_pos_of_nonneg
        (mul_pos (learned_transition_positive rho hr s true) (by linarith))
        (mul_nonneg (learned_transition_positive rho hr s false).le (hL false))
  unfold learnedLikelihoodTotal learnedSiblingWeight
  exact add_pos (mul_pos (learned_prior_positive u hu true) (h true))
    (mul_pos (learned_prior_positive u hu false) (h false))

theorem learned_child_weight_mean (rho u : ℝ) (L : Bool → ℝ)
    (ht : 0 < learnedLikelihoodTotal (learnedSiblingWeight rho u L)) :
    learnedLikelihoodMean (learnedChildWeight rho u L) =
      rho * learnedLikelihoodMean (learnedSiblingWeight rho u L) := by
  unfold learnedLikelihoodMean
  rw [show learnedChildWeight rho u L true + learnedChildWeight rho u L false =
    learnedLikelihoodTotal (learnedSiblingWeight rho u L) from
      learned_child_weight_total rho u L]
  have h : learnedChildWeight rho u L true - learnedChildWeight rho u L false =
      rho * (learnedSiblingWeight rho u L true - learnedSiblingWeight rho u L false) := by
    unfold learnedChildWeight
    rw [Fintype.sum_bool, Fintype.sum_bool]
    simp [learnedTransition, bitSign]
    ring
  rw [h, mul_div_assoc]
  rfl

/- Paper: Proposition 845 "Training in a finite class of trees" (Appendix G.5). -/
theorem learned_actual_downward_message (rho u : ℝ) (L : Bool → ℝ)
    (hr : 0 ≤ rho ∧ rho < 1) (hu : |u| ≤ rho)
    (hL : ∀ s, 0 ≤ L s) (ht : 0 < learnedLikelihoodTotal L) :
    learnedLikelihoodMean (learnedChildWeight rho u L) =
      treePsi rho u (learnedLikelihoodMean L) := by
  have hρ : |rho| < 1 := by simpa [abs_of_nonneg hr.1] using hr.2
  have hU := hu.trans_lt hr.2
  have hLm := learned_likelihood_mean_range L hL ht
  have hm : |rho * learnedLikelihoodMean L| ≤ 1 := by
    rw [abs_mul, abs_of_nonneg hr.1]
    exact (mul_le_of_le_one_right hr.1 hLm).trans hr.2.le
  have hd := tree_combine_denom_pos u _ hU hm
  have hs := learned_sibling_weight_total_positive rho u L hρ hU hL ht
  rw [learned_child_weight_mean rho u L hs]
  have h := tree_external_likelihood rho u (learnedLikelihoodMean L) hU hm
  unfold learnedLikelihoodMean learnedSiblingWeight
  rw [learned_likelihood_transition_message rho L ht true,
    learned_likelihood_transition_message rho L ht false]
  simp only [learnedPrior, bitSign, if_true, Bool.false_eq_true, if_false, mul_one]
  change _ = treePsi rho u (learnedLikelihoodMean L)
  rw [← h, ← mul_div_assoc]
  have hc : learnedLikelihoodTotal L / 4 ≠ 0 := by positivity
  conv_rhs => rw [← mul_div_mul_left _ _ hc]
  congr 1 <;> ring

-- Exact scale times normalized child law; this is the actual
-- Bayesian marginal after the sibling evidence, not a fitted reader.

theorem learned_child_weight_factor (rho u : ℝ) (L : Bool → ℝ)
    (hr : 0 ≤ rho ∧ rho < 1) (hu : |u| ≤ rho)
    (hL : ∀ s, 0 ≤ L s) (ht : 0 < learnedLikelihoodTotal L) (c : Bool) :
    learnedChildWeight rho u L c =
      learnedLikelihoodTotal (learnedSiblingWeight rho u L) *
        learnedPrior (treePsi rho u (learnedLikelihoodMean L)) c := by
  have hρ : |rho| < 1 := by simpa [abs_of_nonneg hr.1] using hr.2
  have hs := learned_sibling_weight_total_positive rho u L hρ (hu.trans_lt hr.2) hL ht
  have hc : 0 < learnedLikelihoodTotal (learnedChildWeight rho u L) := by
    rw [learned_child_weight_total]
    exact hs
  have h := learned_normalized_binary_mass (learnedChildWeight rho u L) hc c
  rw [learned_actual_downward_message rho u L hr hu hL ht,
    learned_child_weight_total] at h
  exact (div_eq_iff hs.ne').mp h |>.trans (mul_comm _ _)

def learnedMarginalEvidence (t : LearnedTree) (m : ℕ) (rho u : ℝ)
    (obs : List Bool → Option (LearnedToken m)) : ℝ :=
  ∑ s : Bool, learnedPrior u s * learnedLikelihood t m rho obs s

theorem learned_marginal_fork_left (l r : LearnedTree) (m : ℕ) (hm : 0 < m)
    (rho u : ℝ) (hr : 0 ≤ rho ∧ rho < 1) (hu : |u| ≤ rho)
    (obs : List Bool → Option (LearnedToken m)) :
    learnedMarginalEvidence (.fork l r) m rho u obs =
      learnedLikelihoodTotal (learnedSiblingWeight rho u
        (learnedLikelihood r m rho (fun p => obs (true :: p)))) *
      learnedMarginalEvidence l m rho
        (treePsi rho u (learnedLikelihoodMean
          (learnedLikelihood r m rho (fun p => obs (true :: p)))))
        (fun p => obs (false :: p)) := by
  let R := learnedLikelihood r m rho (fun p => obs (true :: p))
  let L := learnedLikelihood l m rho (fun p => obs (false :: p))
  have habs : |rho| < 1 := by simpa [abs_of_nonneg hr.1] using hr.2
  unfold learnedMarginalEvidence
  simp_rw [learned_likelihood_fork]
  change (∑ s : Bool, learnedPrior u s *
    ((∑ c : Bool, learnedTransition rho s c * L c) *
     (∑ c : Bool, learnedTransition rho s c * R c))) = _
  have h (s : Bool) : learnedPrior u s *
      ((∑ c : Bool, learnedTransition rho s c * L c) *
       (∑ c : Bool, learnedTransition rho s c * R c)) =
      ∑ c : Bool, (learnedSiblingWeight rho u R s * learnedTransition rho s c) * L c := by
    rw [Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro c hc
    unfold learnedSiblingWeight
    ring
  simp_rw [h]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul]
  change (∑ c : Bool, learnedChildWeight rho u R c * L c) = _
  simp_rw [learned_child_weight_factor rho u R hr hu
    (learned_likelihood_nonnegative r m rho habs _)
    (learned_likelihood_total_positive r m hm rho habs _), mul_assoc, ← Finset.mul_sum]
  rfl

end

end LTIntRelease.LTInt.P05

