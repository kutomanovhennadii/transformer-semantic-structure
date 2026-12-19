/- Formation and reuse of semantic structures. -/
/- Formation and reuse of semantic structures. -/
/- Formation and reuse of semantic structures. -/
/- Formation and reuse of semantic structures.
Auxiliary declarations required by the selected proofs and their elaboration context. -/
import LTIntRelease.Chapter06.Core.LegacyHiddenTree

import LTIntRelease.Chapter02.Revised.Masses

namespace LTIntRelease.LTInt.P05

open Finset

open scoped BigOperators

noncomputable section

def treeEdgeMass (rho : ℝ) (b : Bool) : ℝ :=
  (1 + rho * bitSign b) / 2

theorem tree_edge_mass_total (rho : ℝ) :
    ∑ b : Bool, treeEdgeMass rho b = 1 := by
  rw [Fintype.sum_bool]
  simp [treeEdgeMass, bitSign]
  ring

theorem tree_edge_mass_mean (rho : ℝ) :
    ∑ b : Bool, treeEdgeMass rho b * bitSign b = rho := by
  rw [Fintype.sum_bool]
  simp [treeEdgeMass, bitSign]
  ring

theorem tree_edge_mass_positive (rho : ℝ) (hr : |rho| < 1) (b : Bool) :
    0 < treeEdgeMass rho b := by
  obtain ⟨hl, hu⟩ := abs_lt.mp hr
  cases b <;> simp [treeEdgeMass, bitSign] <;> linarith

theorem tree_sign_square (b : Bool) : bitSign b * bitSign b = 1 := by
  cases b <;> norm_num [bitSign]

variable {E : Type*} [Fintype E] [DecidableEq E]

def treeEdgeProduct (rho : ℝ) (z : E → Bool) : ℝ :=
  ∏ e, treeEdgeMass rho (z e)

def treePathSign (A : Finset E) (z : E → Bool) : ℝ :=
  ∏ e : E, if e ∈ A then bitSign (z e) else 1

def treePathDifference (A B : Finset E) : Finset E :=
  (A \ B) ∪ (B \ A)

theorem tree_edge_product_total (rho : ℝ) :
    ∑ z : E → Bool, treeEdgeProduct rho z = 1 := by
  unfold treeEdgeProduct
  rw [← Fintype.prod_sum]
  simp only [tree_edge_mass_total, Finset.prod_const_one]

theorem tree_edge_product_positive (rho : ℝ) (hr : |rho| < 1)
    (z : E → Bool) : 0 < treeEdgeProduct rho z := by
  unfold treeEdgeProduct
  exact Finset.prod_pos (fun e _ => tree_edge_mass_positive rho hr (z e))

theorem tree_path_sign_cancellation (A B : Finset E) (z : E → Bool) :
    treePathSign A z * treePathSign B z =
      treePathSign (treePathDifference A B) z := by
  unfold treePathSign
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro e he
  by_cases ha : e ∈ A <;> by_cases hb : e ∈ B <;>
    simp [treePathDifference, ha, hb, tree_sign_square]

theorem tree_path_mean (rho : ℝ) (A : Finset E) :
    ∑ z : E → Bool, treeEdgeProduct rho z * treePathSign A z =
      rho ^ A.card := by
  unfold treeEdgeProduct treePathSign
  simp only [← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun (e : E) (b : Bool) => treeEdgeMass rho b * (if e ∈ A then bitSign b else 1))]
  have h (e : E) :
      (∑ b : Bool, treeEdgeMass rho b * (if e ∈ A then bitSign b else 1)) =
        if e ∈ A then rho else 1 := by
    by_cases he : e ∈ A
    · simpa only [he, if_true] using tree_edge_mass_mean rho
    · simpa only [he, if_false, mul_one] using tree_edge_mass_total rho
  simp_rw [h]
  rw [← Finset.prod_filter]
  simp

def treeLeafSign (A : Finset E) (root : Bool) (z : E → Bool) : ℝ :=
  bitSign root * treePathSign A z

def treeRootEdgeMass (rho : ℝ) (w : Bool × (E → Bool)) : ℝ :=
  (1/2) * treeEdgeProduct rho w.2

theorem tree_root_edge_mass_total (rho : ℝ) :
    ∑ w : Bool × (E → Bool), treeRootEdgeMass rho w = 1 := by
  rw [Fintype.sum_prod_type]
  simp [treeRootEdgeMass, ← Finset.mul_sum, tree_edge_product_total, Fintype.sum_bool]

theorem tree_actual_path_correlation (rho : ℝ) (A B : Finset E) :
    ∑ w : Bool × (E → Bool), treeRootEdgeMass rho w *
      (treeLeafSign A w.1 w.2 * treeLeafSign B w.1 w.2) =
      rho ^ (treePathDifference A B).card := by
  have h (r : Bool) (z : E → Bool) :
      treeLeafSign A r z * treeLeafSign B r z =
        treePathSign (treePathDifference A B) z := by
    unfold treeLeafSign
    calc
      _ = (bitSign r * bitSign r) * (treePathSign A z * treePathSign B z) := by ring
      _ = _ := by rw [tree_sign_square, one_mul, tree_path_sign_cancellation]
  rw [Fintype.sum_prod_type]
  simp_rw [h, treeRootEdgeMass, mul_assoc, ← Finset.mul_sum, tree_path_mean]
  rw [Fintype.sum_bool]
  ring

theorem tree_distance_identification {T I : Type*}
    (dist : T → I → I → ℕ) (i₀ j₀ : I)
    (hsib : ∀ t, dist t i₀ j₀ = 2)
    (hinj : ∀ t t', (∀ i j, dist t i j = dist t' i j) → t = t')
    (t t' : T) (rho rho' : ℝ)
    (hr : 0 < rho ∧ rho < 1) (hr' : 0 ≤ rho')
    (he : ∀ i j, rho ^ dist t i j = rho' ^ dist t' i j) :
    t = t' ∧ rho = rho' := by
  have hs := he i₀ j₀
  rw [hsib, hsib] at hs
  have hρ := tree_rho_identified rho rho' hr.1.le hr' hs
  subst rho'
  refine ⟨hinj t t' ?_, rfl⟩
  intro i j
  exact (pow_right_strictAnti₀ hr.1 hr.2).injective (he i j)

end

end LTIntRelease.LTInt.P05

