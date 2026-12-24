/- Formation and reuse of semantic structures.
In the paper: Section 6.8.
Related paper statements: Theorem 661. -/
import LTIntRelease.Chapter06.Core.LegacyCommonKernelBasis

import Mathlib.Analysis.SpecialFunctions.Sqrt

import Mathlib.Analysis.Calculus.Deriv.Inv

import Mathlib.Analysis.InnerProductSpace.Calculus

namespace LTIntRelease.LTInt.P05

open scoped RealInnerProductSpace

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem resource_rms_factor_hasDerivAt (a t : ℝ) (ha : 0≤a) (ht : 0≤t) :
    HasDerivAt (resourceRMSFactor a)
      (-(a/2)*(resourceRMSFactor a t)^3) t := by
  have hpos : 0<1+a*t := by positivity
  have hroot : 0<Real.sqrt (1+a*t) := Real.sqrt_pos.2 hpos
  have hlin : HasDerivAt (fun x : ℝ=>1+a*x) a t := by
    simpa using (((hasDerivAt_id t).const_mul a).const_add 1)
  have hs := (hlin.sqrt hpos.ne').inv hroot.ne'
  convert hs using 1
  unfold resourceRMSFactor
  field_simp [hroot.ne'] <;> ring
  left
  rw [show Real.sqrt (1+a*t)^3 = (1+a*t)*Real.sqrt (1+a*t) by
    rw [show (3:ℕ) = 2+1 by decide,pow_succ,Real.sq_sqrt hpos.le]]
  ring

def resourceRMSFDeriv (a : ℝ) (z : E) : E →L[ℝ] E :=
  let f := resourceRMSFactor a (‖z‖^2)
  f • ContinuousLinearMap.id ℝ E -
    (a*f^3) • (innerSL ℝ z).smulRight z

theorem resource_rms_fderiv_apply (a : ℝ) (z u : E) :
    resourceRMSFDeriv a z u=resourceNormalizedDerivative a z u := by
  simp [resourceRMSFDeriv,resourceNormalizedDerivative,smul_smul]

-- Connect the previously bounded action to the actual Fréchet
-- derivative of the normalized function, with no free derivative.

/- Paper: Theorem 661 "Sufficient reserve for positive participation" (Section 6.8). -/
theorem resource_normalized_read_hasFDerivAt (a : ℝ) (ha : 0≤a) (z : E) :
    HasFDerivAt (resourceNormalizedRead a) (resourceRMSFDeriv a z) z := by
  have hi := hasFDerivAt_id (𝕜 := ℝ) z
  have hn : HasFDerivAt (fun x : E=>‖x‖^2) (2 • innerSL ℝ z) z := by
    simpa using hi.norm_sq
  have hf := (resource_rms_factor_hasDerivAt a (‖z‖^2) ha
    (sq_nonneg _)).comp_hasFDerivAt z hn
  have H := hf.smul hi
  convert H using 1
  ext u
  simp [resourceRMSFDeriv,smul_smul,sub_eq_add_neg]
  module

theorem resource_normalized_read_fderiv (a : ℝ) (ha : 0≤a) (z : E) :
    fderiv ℝ (resourceNormalizedRead a) z=resourceRMSFDeriv a z :=
  (resource_normalized_read_hasFDerivAt a ha z).fderiv

theorem resource_normalized_read_derivative_op_bound
    (a : ℝ) (ha : 0≤a) (z : E) :
    ‖fderiv ℝ (resourceNormalizedRead a) z-ContinuousLinearMap.id ℝ E‖≤
      3*a*‖z‖^2/2 := by
  rw [resource_normalized_read_fderiv a ha]
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro u
  change ‖resourceRMSFDeriv a z u-u‖≤_
  rw [resource_rms_fderiv_apply]
  exact resource_rms_derivative_difference a ha z u

theorem resource_normalized_read_uniform_ball (a R : ℝ) (ha : 0≤a) (hR : 0≤R)
    (z : E) (hz : ‖z‖≤R) :
    ‖resourceNormalizedRead a z-z‖≤a*R^3/2 ∧
    ‖fderiv ℝ (resourceNormalizedRead a) z-ContinuousLinearMap.id ℝ E‖≤
      3*a*R^2/2 := by
  constructor
  · apply (resource_rms_forward_difference a ha z).trans
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg z) hz 3) ha) (by norm_num)
  · apply (resource_normalized_read_derivative_op_bound a ha z).trans
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg z) hz 2) (by positivity)) (by norm_num)

-- Explicit scale limit on the fixed ball: both errors can be made
-- small simultaneously with positive epsilon, in decoded units.

/- Paper: Theorem 661 "Sufficient reserve for positive participation" (Section 6.8). -/
theorem resource_normalized_read_uniform_small (R delta : ℝ)
    (hR : 0≤R) (hd : 0<delta) :
    ∃ A : ℝ, 0<A ∧ ∀ a : ℝ, 0≤a → a≤A → ∀ z : E, ‖z‖≤R →
      ‖resourceNormalizedRead a z-z‖≤delta ∧
      ‖fderiv ℝ (resourceNormalizedRead a) z-ContinuousLinearMap.id ℝ E‖≤delta := by
  let C := 1+R^3+3*R^2
  have hC : 0<C := by dsimp [C]; positivity
  refine ⟨delta/C,div_pos hd hC,?_⟩
  intro a ha hA z hz
  have H := resource_normalized_read_uniform_ball a R ha hR z hz
  have hAC : a*C≤delta := (le_div_iff₀ hC).mp hA
  have h1 : R^3/2≤C := by dsimp [C]; nlinarith [pow_nonneg hR 3, sq_nonneg R]
  have h2 : 3*R^2/2≤C := by dsimp [C]; nlinarith [pow_nonneg hR 3, sq_nonneg R]
  refine ⟨H.1.trans ?_, H.2.trans ?_⟩
  · rw [show a*R^3/2 = a*(R^3/2) by ring]
    exact (mul_le_mul_of_nonneg_left h1 ha).trans hAC
  · rw [show 3*a*R^2/2 = a*(3*R^2/2) by ring]
    exact (mul_le_mul_of_nonneg_left h2 ha).trans hAC

end

end LTIntRelease.LTInt.P05

