/- Semantic invariants and carriers.
In the paper: Appendices H.2, H.3.
Related paper statements: Definition 847, Proposition 849. -/
import Mathlib

import LTIntRelease.Chapter06.Core.ActualTransport

namespace LTIntRelease.LTInt.P06

noncomputable section

variable {I K : Type*} [Fintype I] [Fintype K] [DecidableEq K]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

-- Coefficients of the finite atomic measures on the union of keys.

/- Paper: Definition 847 "Measure representation of an already computed cache" (Appendix H.2). -/
def keyMass (k : I → K) (a : K) : ℝ :=
  ∑ i,if k i=a then 1 else 0

/- Paper: Definition 847 "Measure representation of an already computed cache" (Appendix H.2). -/
def valueMass (k : I → K) (v : I → E) (a : K) : E :=
  ∑ i,if k i=a then v i else 0

/- Paper: Definition 847 "Measure representation of an already computed cache" (Appendix H.2). -/
theorem key_mass_factor (k : I → K) (w : K → ℝ) :
    (∑ i,w (k i)) = ∑ a,w a * keyMass k a := by
  classical
  symm
  unfold keyMass
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  simp [mul_ite]

/- Paper: Definition 847 "Measure representation of an already computed cache" (Appendix H.2). -/
theorem value_mass_factor (k : I → K) (v : I → E) (w : K → ℝ) :
    (∑ i,w (k i) • v i) = ∑ a,w a • valueMass k v a := by
  classical
  symm
  unfold valueMass
  simp only [Finset.smul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  simp [smul_ite]

/- Paper: Definition 847 "Measure representation of an already computed cache" (Appendix H.2). -/
theorem cache_pair_equal {I' : Type*} [Fintype I']
    (k : I → K) (k' : I' → K) (v : I → E) (v' : I' → E)
    (hμ : ∀ a,keyMass k a=keyMass k' a)
    (hν : ∀ a,valueMass k v a=valueMass k' v' a)
    (w : K → ℝ) :
    (∑ i,w (k i)) = (∑ i,w (k' i)) ∧
      (∑ i,w (k i) • v i) = (∑ i,w (k' i) • v' i) := by
  constructor
  · rw [key_mass_factor k w,key_mass_factor k' w]
    apply Finset.sum_congr rfl
    intro a _
    rw [hμ a]
  · rw [value_mass_factor k v w,value_mass_factor k' v' w]
    apply Finset.sum_congr rfl
    intro a _
    rw [hν a]

/- Paper: Definition 847 "Measure representation of an already computed cache" (Appendix H.2). -/
theorem cache_mass_sum {I' : Type*} [Fintype I']
    (k : I → K) (k' : I' → K) (v : I → E) (v' : I' → E) (a : K) :
    keyMass (Sum.elim k k') a = keyMass k a + keyMass k' a ∧
      valueMass (Sum.elim k k') (Sum.elim v v') a =
        valueMass k v a + valueMass k' v' a := by
  classical
  constructor
  · unfold keyMass
    rw [Fintype.sum_sum_type]
    rfl
  · unfold valueMass
    rw [Fintype.sum_sum_type]
    rfl

/- Paper: Definition 847 "Measure representation of an already computed cache" (Appendix H.2). -/
def normalizedRead (d : ℝ) (n : E) : E := d⁻¹ • n

/- Paper: Definition 847 "Measure representation of an already computed cache" (Appendix H.2). -/
theorem normalized_eq_iff_cross (d d' : ℝ) (n n' : E)
    (hd : d ≠ 0) (hd' : d' ≠ 0) :
    normalizedRead d n = normalizedRead d' n' ↔ d' • n = d • n' := by
  constructor
  · intro h
    have hh := congrArg (fun x : E => (d*d') • x) h
    simp only [normalizedRead,smul_smul] at hh
    have h1 : d*d'*d⁻¹=d' := by field_simp
    have h2 : d*d'*d'⁻¹=d := by field_simp
    simpa [h1,h2] using hh
  · intro h
    have hh := congrArg (fun x : E => (d*d')⁻¹ • x) h
    simp only [smul_smul] at hh
    have h1 : (d*d')⁻¹*d'=d⁻¹ := by field_simp <;> ring
    have h2 : (d*d')⁻¹*d=d'⁻¹ := by field_simp <;> ring
    rw [h1,h2] at hh
    exact hh

-- Vector-valued normalized difference; denominator includes
-- suffix mass and is already divided by the common prefix length.

/- Paper: Proposition 849 "Differences of normalized reads through moments" (Appendix H.3). -/
theorem normalized_difference_bound
    (d d' a U W V : ℝ) (n n' y y' : E)
    (hd : Real.exp (-a) ≤ d)
    (hy : d • y=n) (hy' : d' • y'=n')
    (hU : |d-d'|≤U) (hW : ‖n-n'‖≤W)
    (hV : ‖y'‖≤V) :
    ‖y-y'‖ ≤ Real.exp a * (W+V*U) := by
  have hp : 0<d := (Real.exp_pos _).trans_le hd
  have he : d • (y-y') = (n-n') - (d-d') • y' := by
    rw [smul_sub,← hy,← hy',sub_smul]
    abel
  have hU0 : 0≤U := (abs_nonneg _).trans hU
  have hV0 : 0≤V := (norm_nonneg _).trans hV
  have hh : d*‖y-y'‖≤W+V*U := by
    calc
      _ = ‖d • (y-y')‖ := by rw [norm_smul,Real.norm_eq_abs,abs_of_pos hp]
      _ = ‖(n-n')-(d-d') • y'‖ := congrArg norm he
      _ ≤ ‖n-n'‖ + ‖(d-d') • y'‖ := norm_sub_le _ _
      _ ≤ W+V*U := by
        rw [norm_smul,Real.norm_eq_abs]
        exact add_le_add hW (by
          rw [mul_comm V U]
          exact mul_le_mul hU hV (norm_nonneg _) hU0)
  have h := (mul_le_mul_of_nonneg_right hd (norm_nonneg (y-y'))).trans hh
  have h' := mul_le_mul_of_nonneg_left h (Real.exp_pos a).le
  rw [← mul_assoc,← Real.exp_add,add_neg_cancel,Real.exp_zero,one_mul] at h'
  exact h'

-- When all values equal a single value, normalized output loses all
-- information about scores. No reverse implication for one head output.

/- Paper: Definition 847 "Measure representation of an already computed cache" (Appendix H.2). -/
theorem constant_value_normalized (w : I → ℝ) (v : E)
    (hw : (∑ i,w i) ≠ 0) :
    normalizedRead (∑ i,w i) (∑ i,w i • v) = v := by
  rw [← Finset.sum_smul]
  simp [normalizedRead,smul_smul,hw]

end

end LTIntRelease.LTInt.P06

