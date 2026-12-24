/- Formation and reuse of semantic structures.
In the paper: Sections 6.2, 6.3.
Related paper statements: Definition 570, Lemma 573, Corollary 576, Lemma 579, Theorem 589. -/
import LTIntRelease.Chapter06.Core.SignalModel

import Mathlib.Analysis.Analytic.Uniqueness

import Mathlib.Analysis.Calculus.Deriv.Slope

namespace LTIntRelease.LTInt.P05

open Set Filter Finset

open scoped BigOperators Topology RealInnerProductSpace

noncomputable section

section SlotTable

variable {X I J : Type*} [Fintype X] [Fintype I] [Fintype J]

/- Paper: Definition 570 "Element on the boundary" (Section 6.2). -/
def slotTable (b : X → I → ℝ) (A : I → J → ℝ)
    (a : X → J → ℝ) : X → I → ℝ :=
  fun x i => b x i + ∑ j, A i j * a x j

/- Paper: Definition 570 "Element on the boundary" (Section 6.2). -/
theorem slot_zero_table (b : X → I → ℝ) (a : X → J → ℝ) :
    slotTable b (fun _ _ => 0) a = b := by
  funext x i
  simp [slotTable]

/- Paper: Definition 570 "Element on the boundary" (Section 6.2). -/
theorem slotTable_curve_derivative (b : X → I → ℝ)
    (A : ℝ → I → J → ℝ) (a : ℝ → X → J → ℝ)
    (dA : I → J → ℝ) (da : X → J → ℝ) (t : ℝ)
    (hA : ∀ i j, HasDerivAt (fun z => A z i j) (dA i j) t)
    (ha : ∀ x j, HasDerivAt (fun z => a z x j) (da x j) t) :
    HasDerivAt (fun z => slotTable b (A z) (a z))
      (fun x i => ∑ j, (dA i j * a t x j + A t i j * da x j)) t := by
  apply hasDerivAt_pi.mpr
  intro x
  apply hasDerivAt_pi.mpr
  intro i
  simpa [slotTable] using
    (HasDerivAt.sum (fun j (_ : j ∈ (univ : Finset J)) =>
      (hA i j).mul (ha x j))).const_add (b x i)

-- These identities use the actual coordinate differential obtained from the
-- previous lemma. They do not assume a gradient equality.

/- Paper: Lemma 573 "Gradient with respect to an element" (Section 6.2). -/
theorem matrix_direction_pairing (delta : X → I → ℝ)
    (dA : I → J → ℝ) (a : X → J → ℝ) :
    (∑ x, ∑ i, delta x i * ∑ j, dA i j * a x j) =
      ∑ i, ∑ j, (∑ x, delta x i * a x j) * dA i j := by
  classical
  calc
    _ = ∑ x, ∑ i, ∑ j, delta x i * (dA i j * a x j) := by
      simp only [Finset.mul_sum]
    _ = ∑ i, ∑ j, ∑ x, delta x i * (dA i j * a x j) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.sum_comm]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro j hj
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro x hx
      ring

/- Paper: Lemma 573 "Gradient with respect to an element" (Section 6.2). -/
theorem setting_direction_pairing {K : Type*} [Fintype K]
    (delta : X → I → ℝ) (A : I → J → ℝ)
    (da : X → J → K → ℝ) (v : K → ℝ) :
    (∑ x, ∑ i, delta x i * ∑ j, A i j * ∑ k, da x j k * v k) =
      ∑ k, (∑ x, ∑ i, ∑ j, delta x i * A i j * da x j k) * v k := by
  classical
  calc
    _ = ∑ x, ∑ i, ∑ j, ∑ k, delta x i * (A i j * (da x j k * v k)) := by
      simp only [Finset.mul_sum]
    _ = ∑ k, ∑ x, ∑ i, ∑ j, delta x i * (A i j * (da x j k * v k)) := by
      calc
        _ = ∑ x, ∑ i, ∑ k, ∑ j, delta x i * (A i j * (da x j k * v k)) := by
          apply Finset.sum_congr rfl
          intro x hx
          apply Finset.sum_congr rfl
          intro i hi
          rw [Finset.sum_comm]
        _ = ∑ x, ∑ k, ∑ i, ∑ j, delta x i * (A i j * (da x j k * v k)) := by
          apply Finset.sum_congr rfl
          intro x hx
          rw [Finset.sum_comm]
        _ = _ := by rw [Finset.sum_comm]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro k hk
      simp only [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro x hx
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro j hj
      ring

/- Paper: Corollary 576 "Switching on in one step" (Section 6.2);
   Theorem 589 "Gradient contributions and their balance" (Section 6.3). -/
theorem inactive_setting_zero {K : Type*} [Fintype K]
    (delta : X → I → ℝ) (da : X → J → K → ℝ) :
    (fun k => ∑ x, ∑ i, ∑ j, delta x i * (0:ℝ) * da x j k) = 0 := by
  funext k
  simp

end SlotTable

section Visibility

variable {U A : Type*} [Fintype U] [DecidableEq U]

def visibilityFunctional (g : U → ℝ) : (U → ℝ) →ₗ[ℝ] ℝ where
  toFun f := ∑ u, g u * f u
  map_add' f h := by
    simp [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c f := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro u hu
    ring

-- Lemma B(a), one output coordinate; A is the entire feature family
-- (setting, feature coordinate), not one chosen basis or one fitted probe.

/- Paper: Lemma 579 "Visibility criterion" (Section 6.2). -/
theorem invisible_iff_fiber_zero (g : U → ℝ) (feature : A → U → ℝ)
    (hspan : Submodule.span ℝ (Set.range feature) = ⊤) :
    (∀ a, (∑ u, g u * feature a u) = 0) ↔ ∀ u, g u = 0 := by
  classical
  constructor
  · intro h u
    let L := visibilityFunctional g
    have hsub : Submodule.span ℝ (Set.range feature) ≤ LinearMap.ker L := by
      apply Submodule.span_le.mpr
      rintro f ⟨a,rfl⟩
      apply LinearMap.mem_ker.mpr
      exact h a
    have hmem : (fun u' => if u' = u then (1:ℝ) else 0) ∈
        LinearMap.ker L := by
      apply hsub
      rw [hspan]
      trivial
    have hz := LinearMap.mem_ker.mp hmem
    simpa [L, visibilityFunctional, mul_ite] using hz
  · intro h a
    simp [h]

end Visibility

section AnalyticInactive

variable {E W : Type*}

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

variable [NormedAddCommGroup W] [NormedSpace ℝ W]

-- Analytic principle for the actual independent weight slot E.
-- M is the weight gradient at A=0, not a substitute for the whole gradient.

end AnalyticInactive

end

end LTIntRelease.LTInt.P05

