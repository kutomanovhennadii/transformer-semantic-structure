/- Formation and reuse of semantic structures.
In the paper: Appendix G.5.
Related paper statements: Proposition 845. -/
import LTIntRelease.Chapter06.Core.LegacyOrderedTree

namespace LTIntRelease.LTInt.P05

open Finset

open scoped BigOperators

noncomputable section

theorem tree_path_sign_square {E : Type*} [Fintype E] [DecidableEq E]
    (A : Finset E) (z : E → Bool) : treePathSign A z * treePathSign A z = 1 := by
  unfold treePathSign
  rw [← Finset.prod_mul_distrib]
  have h (e : E) :
      (if e ∈ A then bitSign (z e) else 1) *
      (if e ∈ A then bitSign (z e) else 1) = 1 := by
    by_cases he : e ∈ A <;> simp [he, tree_sign_square]
  simp_rw [h]
  simp

theorem tree_leaf_sign_square {E : Type*} [Fintype E] [DecidableEq E]
    (A : Finset E) (r : Bool) (z : E → Bool) :
    treeLeafSign A r z * treeLeafSign A r z = 1 := by
  unfold treeLeafSign
  calc
    _ = (bitSign r * bitSign r) * (treePathSign A z * treePathSign A z) := by ring
    _ = 1 := by rw [tree_sign_square, tree_path_sign_square, one_mul]

def learnedLeafBit (t : LearnedTree) (i : Fin (learnedLeafCount t))
    (w : Bool × (LearnedEdge t → Bool)) : Bool :=
  decide (0 < treeLeafSign (learnedTypedPath t i) w.1 w.2)

theorem learned_leaf_bit_sign (t : LearnedTree) (i : Fin (learnedLeafCount t))
    (w : Bool × (LearnedEdge t → Bool)) :
    bitSign (learnedLeafBit t i w) =
      treeLeafSign (learnedTypedPath t i) w.1 w.2 := by
  have hs := tree_leaf_sign_square (learnedTypedPath t i) w.1 w.2
  let x := treeLeafSign (learnedTypedPath t i) w.1 w.2
  have h : x = 1 ∨ x = -1 := by
    have he : (x-1)*(x+1) = 0 := by dsimp [x]; nlinarith only [hs]
    rcases mul_eq_zero.mp he with h | h
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  change bitSign (decide (0 < x)) = x
  rcases h with h | h <;> rw [h] <;> norm_num [bitSign]

abbrev LearnedToken (m : ℕ) := Bool × Fin m

abbrev LearnedText (t : LearnedTree) (m : ℕ) :=
  Fin (learnedLeafCount t) → LearnedToken m

abbrev LearnedWorld (t : LearnedTree) (m : ℕ) :=
  (Bool × (LearnedEdge t → Bool)) × (Fin (learnedLeafCount t) → Fin m)

def learnedWorldMass (t : LearnedTree) (m : ℕ) (rho : ℝ)
    (w : LearnedWorld t m) : ℝ :=
  treeRootEdgeMass rho w.1 * ∏ i : Fin (learnedLeafCount t), (1 : ℝ) / m

def learnedEmit (t : LearnedTree) (m : ℕ) (w : LearnedWorld t m) :
    LearnedText t m :=
  fun i => (learnedLeafBit t i w.1, w.2 i)

def learnedTextMass (t : LearnedTree) (m : ℕ) (rho : ℝ) (x : LearnedText t m) : ℝ :=
  ∑ w : LearnedWorld t m, if learnedEmit t m w = x then learnedWorldMass t m rho w else 0

theorem learned_synonym_mass_total (t : LearnedTree) (m : ℕ) (hm : 0 < m) :
    ∑ a : Fin (learnedLeafCount t) → Fin m,
      ∏ i : Fin (learnedLeafCount t), (1 : ℝ) / m = 1 := by
  have he (i : Fin (learnedLeafCount t)) : (∑ j : Fin m, (1 : ℝ) / m) = 1 := by
    simp [nsmul_eq_mul, ne_of_gt (show 0 < (m : ℝ) by exact_mod_cast hm)]
  rw [← Fintype.prod_sum (fun (_ : Fin (learnedLeafCount t)) (_ : Fin m) => (1 : ℝ) / m)]
  simp only [he ⟨0, learned_leaf_count_pos t⟩, Finset.prod_const_one]

theorem learned_world_mass_total (t : LearnedTree) (m : ℕ) (hm : 0 < m) (rho : ℝ) :
    ∑ w : LearnedWorld t m, learnedWorldMass t m rho w = 1 := by
  rw [Fintype.sum_prod_type]
  unfold learnedWorldMass
  simp only [← Finset.mul_sum]
  rw [show (∑ a : Fin (learnedLeafCount t) → Fin m,
       ∏ i : Fin (learnedLeafCount t), (1 : ℝ) / m) = 1 from
       learned_synonym_mass_total t m hm]
  simp [tree_root_edge_mass_total]

theorem learned_world_mass_positive (t : LearnedTree) (m : ℕ) (hm : 0 < m)
    (rho : ℝ) (hr : |rho| < 1) (w : LearnedWorld t m) :
    0 < learnedWorldMass t m rho w := by
  have hmR : 0 < (m : ℝ) := by exact_mod_cast hm
  unfold learnedWorldMass treeRootEdgeMass
  exact mul_pos (mul_pos (by norm_num) (tree_edge_product_positive rho hr w.1.2))
    (Finset.prod_pos (fun _ _ => div_pos zero_lt_one hmR))

theorem learned_text_expectation (t : LearnedTree) (m : ℕ) (rho : ℝ)
    (f : LearnedText t m → ℝ) :
    ∑ x, learnedTextMass t m rho x * f x =
      ∑ w, learnedWorldMass t m rho w * f (learnedEmit t m w) := by
  classical
  unfold learnedTextMass
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro w hw
  simp only [ite_mul, zero_mul]
  simp [eq_comm]

theorem learned_text_mass_total (t : LearnedTree) (m : ℕ) (hm : 0 < m) (rho : ℝ) :
    ∑ x, learnedTextMass t m rho x = 1 := by
  simpa using (learned_text_expectation t m rho (fun _ => 1)).trans
    (by simpa using learned_world_mass_total t m hm rho)

theorem learned_text_mass_nonnegative (t : LearnedTree) (m : ℕ) (hm : 0 < m)
    (rho : ℝ) (hr : |rho| < 1) (x : LearnedText t m) :
    0 ≤ learnedTextMass t m rho x := by
  unfold learnedTextMass
  apply Finset.sum_nonneg
  intro w hw
  split_ifs
  · exact (learned_world_mass_positive t m hm rho hr w).le
  · exact le_rfl

theorem learned_text_mass_positive_of_realized (t : LearnedTree) (m : ℕ) (hm : 0 < m)
    (rho : ℝ) (hr : |rho| < 1) (x : LearnedText t m)
    (w : LearnedWorld t m) (hw : learnedEmit t m w = x) :
    0 < learnedTextMass t m rho x := by
  unfold learnedTextMass
  have h := Finset.single_le_sum
    (f := fun v : LearnedWorld t m => if learnedEmit t m v = x then learnedWorldMass t m rho v else 0)
    (fun v _ => by dsimp only; split_ifs <;> first
      | exact (learned_world_mass_positive t m hm rho hr v).le
      | exact le_rfl)
    (Finset.mem_univ w)
  dsimp only at h
  rw [if_pos hw] at h
  exact (learned_world_mass_positive t m hm rho hr w).trans_le h

-- The observable token-sign correlation is the same path moment:
-- independent uniform synonym labels disappear from the sum.

theorem learned_observed_correlation (t : LearnedTree) (m : ℕ) (hm : 0 < m)
    (rho : ℝ) (i j : Fin (learnedLeafCount t)) :
    ∑ x : LearnedText t m, learnedTextMass t m rho x *
      (bitSign (x i).1 * bitSign (x j).1) =
      rho ^ learnedPathDistance (learnedLeafAddress t i) (learnedLeafAddress t j) := by
  rw [learned_text_expectation, Fintype.sum_prod_type]
  simp only [learnedEmit, learned_leaf_bit_sign, learnedWorldMass]
  have h (w : Bool × (LearnedEdge t → Bool)) :
      (∑ a : Fin (learnedLeafCount t) → Fin m,
        (treeRootEdgeMass rho w * ∏ i : Fin (learnedLeafCount t), (1 : ℝ) / m) *
        (treeLeafSign (learnedTypedPath t i) w.1 w.2 *
         treeLeafSign (learnedTypedPath t j) w.1 w.2)) =
        treeRootEdgeMass rho w *
          (treeLeafSign (learnedTypedPath t i) w.1 w.2 *
           treeLeafSign (learnedTypedPath t j) w.1 w.2) := by
    rw [← Finset.sum_mul, ← Finset.mul_sum, learned_synonym_mass_total t m hm, mul_one]
  simp_rw [h]
  exact learned_actual_tree_correlation t rho i j

-- The candidate class has a shared ordered leaf count. Transfer to
-- the common token space via the declared equality of counts.

def learnedCommonTextMass (N : ℕ) (t : LearnedTree) (ht : learnedLeafCount t = N)
    (m : ℕ) (rho : ℝ) (x : Fin N → LearnedToken m) : ℝ :=
  learnedTextMass t m rho (fun i => x (Fin.cast ht i))

theorem learned_common_observed_correlation (N : ℕ) (t : LearnedTree)
    (ht : learnedLeafCount t = N) (m : ℕ) (hm : 0 < m) (rho : ℝ) (i j : Fin N) :
    ∑ x : Fin N → LearnedToken m, learnedCommonTextMass N t ht m rho x *
      (bitSign (x i).1 * bitSign (x j).1) =
      rho ^ learnedPathDistance (learnedLeafAddress t (Fin.cast ht.symm i))
        (learnedLeafAddress t (Fin.cast ht.symm j)) := by
  subst N
  simpa [learnedCommonTextMass] using learned_observed_correlation t m hm rho i j

/- Paper: Proposition 845 "Training in a finite class of trees" (Appendix G.5). -/
theorem learned_token_law_identifies {C : Type*} (N : ℕ) (trees : C → LearnedTree)
    (counts : ∀ t, learnedLeafCount (trees t) = N)
    (m : ℕ) (hm : 0 < m) (i₀ j₀ : Fin N)
    (D : C → Fin N → Fin N → ℕ)
    (hD : ∀ t i j, D t i j = learnedPathDistance
      (learnedLeafAddress (trees t) (Fin.cast (counts t).symm i))
      (learnedLeafAddress (trees t) (Fin.cast (counts t).symm j)))
    (hsib : ∀ t, D t i₀ j₀ = 2)
    (hinj : ∀ t t', (∀ i j, D t i j = D t' i j) → t = t')
    (t t' : C) (rho rho' : ℝ) (hr : 0 < rho ∧ rho < 1) (hr' : 0 ≤ rho')
    (he : ∀ x, learnedCommonTextMass N (trees t) (counts t) m rho x =
      learnedCommonTextMass N (trees t') (counts t') m rho' x) :
    t = t' ∧ rho = rho' := by
  apply tree_distance_identification D i₀ j₀ hsib hinj t t' rho rho' hr hr'
  intro i j
  rw [hD, hD, ← learned_common_observed_correlation N (trees t) (counts t) m hm rho,
    ← learned_common_observed_correlation N (trees t') (counts t') m hm rho']
  simp_rw [he]

end

end LTIntRelease.LTInt.P05

