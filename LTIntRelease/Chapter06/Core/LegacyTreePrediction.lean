/- Formation and reuse of semantic structures. -/
/- Formation and reuse of semantic structures. -/
/- Formation and reuse of semantic structures. -/
/- Formation and reuse of semantic structures.
Auxiliary declarations required by the selected proofs and their elaboration context. -/
import LTIntRelease.Chapter06.Core.LegacyTreePosterior

namespace LTIntRelease.LTInt.P05

open Finset

open scoped BigOperators

noncomputable section

theorem learned_marginal_fork_right (l r : LearnedTree) (m : ℕ) (hm : 0 < m)
    (rho u : ℝ) (hr : 0 ≤ rho ∧ rho < 1) (hu : |u| ≤ rho)
    (obs : List Bool → Option (LearnedToken m)) :
    learnedMarginalEvidence (.fork l r) m rho u obs =
      learnedLikelihoodTotal (learnedSiblingWeight rho u
        (learnedLikelihood l m rho (fun p => obs (false :: p)))) *
      learnedMarginalEvidence r m rho
        (treePsi rho u (learnedLikelihoodMean
          (learnedLikelihood l m rho (fun p => obs (false :: p)))))
        (fun p => obs (true :: p)) := by
  let L := learnedLikelihood l m rho (fun p => obs (false :: p))
  let R := learnedLikelihood r m rho (fun p => obs (true :: p))
  have habs : |rho| < 1 := by simpa [abs_of_nonneg hr.1] using hr.2
  unfold learnedMarginalEvidence
  simp_rw [learned_likelihood_fork]
  change (∑ s : Bool, learnedPrior u s *
    ((∑ c : Bool, learnedTransition rho s c * L c) *
     (∑ c : Bool, learnedTransition rho s c * R c))) = _
  have h (s : Bool) : learnedPrior u s *
      ((∑ c : Bool, learnedTransition rho s c * L c) *
       (∑ c : Bool, learnedTransition rho s c * R c)) =
      ∑ c : Bool, (learnedSiblingWeight rho u L s * learnedTransition rho s c) * R c := by
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro c hc
    unfold learnedSiblingWeight
    ring
  simp_rw [h]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul]
  change (∑ c : Bool, learnedChildWeight rho u L c * R c) = _
  simp_rw [learned_child_weight_factor rho u L hr hu
    (learned_likelihood_nonnegative l m rho habs _)
    (learned_likelihood_total_positive l m hm rho habs _), mul_assoc, ← Finset.mul_sum]
  rfl

def learnedPredictionMean (m : ℕ) (rho : ℝ) :
    LearnedTree → (List Bool → Option (LearnedToken m)) → List Bool → ℝ → ℝ
  | .leaf, _, _, u => u
  | .fork l r, obs, false :: p, u =>
      learnedPredictionMean m rho l (fun q => obs (false :: q)) p
        (treePsi rho u (learnedLikelihoodMean
          (learnedLikelihood r m rho (fun q => obs (true :: q)))))
  | .fork l r, obs, true :: p, u =>
      learnedPredictionMean m rho r (fun q => obs (true :: q)) p
        (treePsi rho u (learnedLikelihoodMean
          (learnedLikelihood l m rho (fun q => obs (false :: q)))))
  | .fork _ _, _, [], u => u

theorem learned_prediction_mean_bound (t : LearnedTree) (m : ℕ) (hm : 0 < m)
    (rho u : ℝ) (hr : 0 ≤ rho ∧ rho < 1) (hu : |u| ≤ rho)
    (obs : List Bool → Option (LearnedToken m)) (p : List Bool) :
    |learnedPredictionMean m rho t obs p u| ≤ rho := by
  have habs : |rho| < 1 := by simpa [abs_of_nonneg hr.1] using hr.2
  induction t generalizing obs p u with
  | leaf => exact hu
  | fork l r ihl ihr =>
    cases p with
    | nil => exact hu
    | cons b p =>
      cases b
      · apply ihl _ (tree_psi_range rho u _ hr hu
          (learned_likelihood_mean_range _ (learned_likelihood_nonnegative r m rho habs _)
            (learned_likelihood_total_positive r m hm rho habs _))) _ _
      · apply ihr _ (tree_psi_range rho u _ hr hu
          (learned_likelihood_mean_range _ (learned_likelihood_nonnegative l m rho habs _)
            (learned_likelihood_total_positive l m hm rho habs _))) _ _

def learnedObserve {m : ℕ} (obs : List Bool → Option (LearnedToken m))
    (p : List Bool) (x : LearnedToken m) : List Bool → Option (LearnedToken m) :=
  fun q => if q = p then some x else obs q

theorem learned_observe_same_branch {m : ℕ} (obs : List Bool → Option (LearnedToken m))
    (b : Bool) (p : List Bool) (x : LearnedToken m) :
    (fun q => learnedObserve obs (b :: p) x (b :: q)) =
      learnedObserve (fun q => obs (b :: q)) p x := by
  funext q
  simp [learnedObserve]

theorem learned_observe_other_branch {m : ℕ} (obs : List Bool → Option (LearnedToken m))
    (a b : Bool) (hab : a ≠ b) (p : List Bool) (x : LearnedToken m) :
    (fun q => learnedObserve obs (a :: p) x (b :: q)) =
      (fun q => obs (b :: q)) := by
  funext q
  simp [learnedObserve, Ne.symm hab]

-- Evidence ratio after observing the target token, with the external
-- parent prior propagated on the actual root-to-target path.

theorem learned_target_evidence_ratio (t : LearnedTree) (m : ℕ) (hm : 0 < m)
    (rho u : ℝ) (hr : 0 ≤ rho ∧ rho < 1) (hu : |u| ≤ rho)
    (obs : List Bool → Option (LearnedToken m)) (p : List Bool)
    (hp : p ∈ learnedLeafPaths t) (hmiss : obs p = none) (x : LearnedToken m) :
    learnedMarginalEvidence t m rho u (learnedObserve obs p x) /
      learnedMarginalEvidence t m rho u obs =
      treeTokenProb m (learnedPredictionMean m rho t obs p u) x := by
  have habs : |rho| < 1 := by simpa [abs_of_nonneg hr.1] using hr.2
  induction t generalizing obs p u with
  | leaf =>
    have hp' : p = [] := by simpa [learnedLeafPaths] using hp
    subst p
    unfold learnedMarginalEvidence
    simp_rw [learned_likelihood_leaf]
    rw [Fintype.sum_bool, Fintype.sum_bool]
    have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
    cases h : x.1 <;> norm_num [learnedObserve, hmiss, learnedObsWeight,
      learnedPrior, learnedPredictionMean, treeTokenProb, h, bitSign] <;>
      field_simp [hmR] <;> ring_nf <;> simp [mul_assoc,hmR,add_comm,sub_eq_add_neg]
  | fork l r ihl ihr =>
    simp only [learnedLeafPaths, List.mem_append, List.mem_map] at hp
    rcases hp with ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩
    · rw [learned_marginal_fork_left l r m hm rho u hr hu,
        learned_marginal_fork_left l r m hm rho u hr hu,
        learned_observe_other_branch obs false true (by decide),
        learned_observe_same_branch]
      let L := learnedLikelihood r m rho (fun q => obs (true :: q))
      have hL := learned_likelihood_total_positive r m hm rho habs (fun q => obs (true :: q))
      have hLn := learned_likelihood_nonnegative r m rho habs (fun q => obs (true :: q))
      have hZ := learned_sibling_weight_total_positive rho u L habs
        (hu.trans_lt hr.2) hLn hL
      have hU := tree_psi_range rho u _ hr hu (learned_likelihood_mean_range L hLn hL)
      rw [mul_div_mul_left _ _ hZ.ne']
      exact ihl _ hU _ _ hp hmiss
    · rw [learned_marginal_fork_right l r m hm rho u hr hu,
        learned_marginal_fork_right l r m hm rho u hr hu,
        learned_observe_other_branch obs true false (by decide),
        learned_observe_same_branch]
      let L := learnedLikelihood l m rho (fun q => obs (false :: q))
      have hL := learned_likelihood_total_positive l m hm rho habs (fun q => obs (false :: q))
      have hLn := learned_likelihood_nonnegative l m rho habs (fun q => obs (false :: q))
      have hZ := learned_sibling_weight_total_positive rho u L habs
        (hu.trans_lt hr.2) hLn hL
      have hU := tree_psi_range rho u _ hr hu (learned_likelihood_mean_range L hLn hL)
      rw [mul_div_mul_left _ _ hZ.ne']
      exact ihr _ hU _ _ hp hmiss

end

end LTIntRelease.LTInt.P05

