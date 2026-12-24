/- Formation and reuse of semantic structures.
In the paper: Appendix G.5.
Related paper statements: Proposition 845. -/
import LTIntRelease.Chapter06.Core.LegacyTreeEvidence

namespace LTIntRelease.LTInt.P05

open Finset

open scoped BigOperators

noncomputable section

def learnedBoolPair : (Bool → Bool) ≃ Bool × Bool where
  toFun f := (f false, f true)
  invFun p := fun b => if b then p.2 else p.1
  left_inv f := by funext b; cases b <;> rfl
  right_inv p := by cases p; rfl

theorem learned_four_sum_factor {A B C D : Type*}
    [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    (f : A → C → ℝ) (g : B → D → ℝ) :
    (∑ a, ∑ b, ∑ c, ∑ d, f a c * g b d) =
      (∑ a, ∑ c, f a c) * ∑ b, ∑ d, g b d := by
  simp only [← Finset.mul_sum, ← Finset.sum_mul]

theorem learned_likelihood_fork (l r : LearnedTree) (m : ℕ) (rho : ℝ)
    (obs : List Bool → Option (LearnedToken m)) (s : Bool) :
    learnedLikelihood (.fork l r) m rho obs s =
      (∑ c : Bool, learnedTransition rho s c *
        learnedLikelihood l m rho (fun p => obs (false :: p)) c) *
      (∑ c : Bool, learnedTransition rho s c *
        learnedLikelihood r m rho (fun p => obs (true :: p)) c) := by
  let f (a : Bool) (z : LearnedEdge l → Bool) :=
    treeEdgeMass rho a * (treeEdgeProduct rho z *
      learnedEvidence l m (fun p => obs (false :: p)) (learnedChildBit s a) z)
  let g (a : Bool) (z : LearnedEdge r → Bool) :=
    treeEdgeMass rho a * (treeEdgeProduct rho z *
      learnedEvidence r m (fun p => obs (true :: p)) (learnedChildBit s a) z)
  let eqv := (learnedForkBits l r).trans
    (Equiv.prodCongr learnedBoolPair (Equiv.refl _))
  have h (z : LearnedEdge (.fork l r) → Bool) :
      treeEdgeProduct rho z * learnedEvidence (.fork l r) m obs s z =
        f (eqv z).1.1 (eqv z).2.1 * g (eqv z).1.2 (eqv z).2.2 := by
    rw [learned_fork_edge_mass_split, learned_evidence_fork]
    dsimp [eqv, learnedForkBits, learnedBoolPair, f, g]
    ring
  unfold learnedLikelihood
  rw [Fintype.sum_equiv eqv _ (fun x=>f x.1.1 x.2.1 * g x.1.2 x.2.2) h]
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type]
  rw [learned_four_sum_factor f g]
  have hf : (∑ a : Bool, ∑ z : LearnedEdge l → Bool, f a z) =
      ∑ c : Bool, learnedTransition rho s c *
        ∑ z : LearnedEdge l → Bool, treeEdgeProduct rho z *
          learnedEvidence l m (fun p => obs (false :: p)) c z := by
    simp only [f, ← Finset.mul_sum]
    exact learned_transition_reindex rho s (fun c=>learnedLikelihood l m rho (fun p => obs (false :: p)) c)
  have hg : (∑ a : Bool, ∑ z : LearnedEdge r → Bool, g a z) =
      ∑ c : Bool, learnedTransition rho s c *
        ∑ z : LearnedEdge r → Bool, treeEdgeProduct rho z *
          learnedEvidence r m (fun p => obs (true :: p)) c z := by
    simp only [g, ← Finset.mul_sum]
    exact learned_transition_reindex rho s (fun c=>learnedLikelihood r m rho (fun p => obs (true :: p)) c)
  rw [hf, hg]

def learnedLikelihoodMean (L : Bool → ℝ) : ℝ :=
  (L true - L false) / (L true + L false)

def learnedLikelihoodTotal (L : Bool → ℝ) : ℝ :=
  L true + L false

theorem learned_likelihood_mean_range (L : Bool → ℝ)
    (h : ∀ b, 0 ≤ L b) (ht : 0 < learnedLikelihoodTotal L) :
    |learnedLikelihoodMean L| ≤ 1 := by
  unfold learnedLikelihoodMean
  apply abs_le.mpr
  constructor
  · apply (le_div_iff₀ ht).mpr
    unfold learnedLikelihoodTotal at ht ⊢
    linarith [h true]
  · apply (div_le_iff₀ ht).mpr
    unfold learnedLikelihoodTotal
    linarith [h true, h false]

theorem learned_likelihood_transition_message (rho : ℝ) (L : Bool → ℝ)
    (h : 0 < learnedLikelihoodTotal L) (s : Bool) :
    (∑ c : Bool, learnedTransition rho s c * L c) =
      (learnedLikelihoodTotal L / 2) *
        (1 + rho * bitSign s * learnedLikelihoodMean L) := by
  rw [Fintype.sum_bool]
  unfold learnedLikelihoodTotal learnedLikelihoodMean learnedTransition
  have ht : L true + L false ≠ 0 := h.ne'
  field_simp [ht]
  cases s <;> simp [bitSign] <;> ring

theorem learned_likelihood_nonnegative (t : LearnedTree) (m : ℕ)
    (rho : ℝ) (hr : |rho| < 1) (obs : List Bool → Option (LearnedToken m))
    (s : Bool) : 0 ≤ learnedLikelihood t m rho obs s := by
  induction t generalizing obs s with
  | leaf =>
    rw [learned_likelihood_leaf]
    unfold learnedObsWeight
    split <;> first | positivity | split_ifs <;> positivity
  | fork l r ihl ihr =>
    rw [learned_likelihood_fork]
    apply mul_nonneg <;> apply Finset.sum_nonneg <;> intro c hc
    · exact mul_nonneg (learned_transition_positive rho hr s c).le (ihl _ _)
    · exact mul_nonneg (learned_transition_positive rho hr s c).le (ihr _ _)

theorem learned_likelihood_total_positive (t : LearnedTree) (m : ℕ) (hm : 0 < m)
    (rho : ℝ) (hr : |rho| < 1) (obs : List Bool → Option (LearnedToken m)) :
    0 < learnedLikelihoodTotal (learnedLikelihood t m rho obs) := by
  induction t generalizing obs with
  | leaf =>
    unfold learnedLikelihoodTotal
    rw [learned_likelihood_leaf, learned_likelihood_leaf]
    cases h : obs [] with
    | none => norm_num [learnedObsWeight, h]
    | some x =>
      cases hb : x.1 <;> simp [learnedObsWeight, h, hb, bitSign] <;> positivity
  | fork l r ihl ihr =>
    have pos (a : LearnedTree) (o : List Bool → Option (LearnedToken m))
        (ht : 0 < learnedLikelihoodTotal (learnedLikelihood a m rho o)) (s : Bool) :
        0 < ∑ c : Bool, learnedTransition rho s c * learnedLikelihood a m rho o c := by
      rw [Fintype.sum_bool]
      have h₀ := learned_likelihood_nonnegative a m rho hr o false
      have h₁ := learned_likelihood_nonnegative a m rho hr o true
      have hp₀ := learned_transition_positive rho hr s false
      have hp₁ := learned_transition_positive rho hr s true
      unfold learnedLikelihoodTotal at ht
      by_cases h : 0 < learnedLikelihood a m rho o false
      · exact add_pos_of_nonneg_of_pos (mul_nonneg hp₁.le h₁) (mul_pos hp₀ h)
      · exact add_pos_of_pos_of_nonneg (mul_pos hp₁ (by linarith)) (mul_nonneg hp₀.le h₀)
    unfold learnedLikelihoodTotal
    rw [learned_likelihood_fork, learned_likelihood_fork]
    exact add_pos
      (mul_pos (pos l _ (ihl _) true) (pos r _ (ihr _) true))
      (mul_pos (pos l _ (ihl _) false) (pos r _ (ihr _) false))

/- Paper: Proposition 845 "Training in a finite class of trees" (Appendix G.5). -/
theorem learned_actual_upward_message (l r : LearnedTree) (m : ℕ) (hm : 0 < m)
    (rho : ℝ) (hr : 0 ≤ rho ∧ rho < 1) (obs : List Bool → Option (LearnedToken m)) :
    learnedLikelihoodMean (learnedLikelihood (.fork l r) m rho obs) =
      treePhi rho
        (learnedLikelihoodMean (learnedLikelihood l m rho (fun p => obs (false :: p))))
        (learnedLikelihoodMean (learnedLikelihood r m rho (fun p => obs (true :: p)))) := by
  let L := learnedLikelihood l m rho (fun p => obs (false :: p))
  let R := learnedLikelihood r m rho (fun p => obs (true :: p))
  have habs : |rho| < 1 := by simpa [abs_of_nonneg hr.1] using hr.2
  have hL := learned_likelihood_total_positive l m hm rho habs (fun p => obs (false :: p))
  have hR := learned_likelihood_total_positive r m hm rho habs (fun p => obs (true :: p))
  have hLm := learned_likelihood_mean_range L (learned_likelihood_nonnegative l m rho habs _) hL
  have hRm := learned_likelihood_mean_range R (learned_likelihood_nonnegative r m rho habs _) hR
  have h₁ : |rho * learnedLikelihoodMean L| < 1 := by
    rw [abs_mul, abs_of_nonneg hr.1]
    exact (mul_le_of_le_one_right hr.1 hLm).trans_lt hr.2
  have h₂ : |rho * learnedLikelihoodMean R| ≤ 1 := by
    rw [abs_mul, abs_of_nonneg hr.1]
    exact (mul_le_of_le_one_right hr.1 hRm).trans hr.2.le
  have hd := tree_combine_denom_pos _ _ h₁ h₂
  have h := tree_internal_likelihood rho (learnedLikelihoodMean L) (learnedLikelihoodMean R) h₁ h₂
  unfold learnedLikelihoodMean at ⊢
  rw [learned_likelihood_fork, learned_likelihood_fork]
  change ((∑ c : Bool, learnedTransition rho true c * L c) *
      (∑ c : Bool, learnedTransition rho true c * R c) -
    (∑ c : Bool, learnedTransition rho false c * L c) *
      (∑ c : Bool, learnedTransition rho false c * R c)) /
      ((∑ c : Bool, learnedTransition rho true c * L c) *
       (∑ c : Bool, learnedTransition rho true c * R c) +
       (∑ c : Bool, learnedTransition rho false c * L c) *
       (∑ c : Bool, learnedTransition rho false c * R c)) =
      treePhi rho (learnedLikelihoodMean L) (learnedLikelihoodMean R)
  rw [learned_likelihood_transition_message rho L hL true,
      learned_likelihood_transition_message rho R hR true,
      learned_likelihood_transition_message rho L hL false,
      learned_likelihood_transition_message rho R hR false]
  rw [← h]
  simp only [bitSign, if_true, Bool.false_eq_true, if_false, mul_one, mul_neg,
    ← sub_eq_add_neg]
  let c := (learnedLikelihoodTotal L / 2) * (learnedLikelihoodTotal R / 2)
  have hc : c ≠ 0 := by unfold c; positivity
  conv_rhs => rw [← mul_div_mul_left _ _ hc]
  unfold c
  congr 1 <;> ring

end

end LTIntRelease.LTInt.P05

