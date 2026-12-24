/- Formation and reuse of semantic structures.
In the paper: Section 6.8.
Related paper statements: Theorem 652, Proposition 660, Theorem 661. -/
import LTIntRelease.Chapter06.Core.LegacyFunctionalPatternBounds

import LTIntRelease.Chapter06.Core.LegacyPhysicalValueGroup

import LTIntRelease.Chapter06.Core.LegacyDuplicateRecordCost

namespace LTIntRelease.LTInt.P05

open Finset Matrix

open LTIntRelease.Literature.ModernCausal AnchorSimulation

open scoped BigOperators RealInnerProductSpace Matrix InnerProductSpace

noncomputable section

section CommonKernel

variable {V J H O : Type*} [Fintype V] [Fintype J] [Fintype H] [Fintype O]
  [DecidableEq V] [DecidableEq J] [DecidableEq H]

-- Columns of U form an orthonormal basis of the full common kernel.
-- C selects r orthonormal columns; its existence is exactly the
-- dimension condition, not a new assumption about the reader.

/- Paper: Proposition 660 "Free coordinates of an actual channel" (Section 6.8). -/
theorem resource_common_kernel_matrices
    (U : Matrix V J ℝ) (C : Matrix J H ℝ) (Oold : Matrix O V ℝ)
    (hU : U.transpose*U=1) (hC : C.transpose*C=1) (hO : Oold*U=0) :
    let P := U*U.transpose
    let E := U*C
    P*P=P ∧ P.transpose=P ∧
      E.transpose*E=1 ∧ E.transpose*P=E.transpose ∧
      Oold*P=0 ∧ Oold*E=0 := by
  dsimp only
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · calc
      (U*U.transpose)*(U*U.transpose)=U*(U.transpose*U)*U.transpose:=by simp only [Matrix.mul_assoc]
      _=U*U.transpose:=by rw [hU,Matrix.mul_one]
  · rw [Matrix.transpose_mul,Matrix.transpose_transpose]
  · rw [Matrix.transpose_mul]
    calc
      (C.transpose*U.transpose)*(U*C)=C.transpose*(U.transpose*U)*C:=by simp only [Matrix.mul_assoc]
      _=1:=by rw [hU,Matrix.mul_one,hC]
  · rw [Matrix.transpose_mul]
    calc
      (C.transpose*U.transpose)*(U*U.transpose)=C.transpose*(U.transpose*U)*U.transpose:=by simp only [Matrix.mul_assoc]
      _=C.transpose*U.transpose:=by rw [hU,Matrix.mul_one]
  · rw [← Matrix.mul_assoc,hO,Matrix.zero_mul]
  · rw [← Matrix.mul_assoc,hO,Matrix.zero_mul]

/- Paper: Proposition 660 "Free coordinates of an actual channel" (Section 6.8). -/
theorem resource_common_kernel_reader_exact
    (P : Matrix V V ℝ) (E : Matrix V H ℝ)
    (v : V→ℝ) (t : H→ℝ) (hEP : E.transpose*P=E.transpose)
    (hEE : E.transpose*E=1) :
    E.transpose.mulVec (v-P.mulVec v+E.mulVec t)=t := by
  rw [Matrix.mulVec_add,Matrix.mulVec_sub,Matrix.mulVec_mulVec,
    Matrix.mulVec_mulVec,hEP,hEE,Matrix.one_mulVec,sub_self,zero_add]

/- Paper: Proposition 660 "Free coordinates of an actual channel" (Section 6.8). -/
theorem resource_common_kernel_old_exact
    (P : Matrix V V ℝ) (E : Matrix V H ℝ) (Oold : Matrix O V ℝ)
    (v : V→ℝ) (t : H→ℝ) (hOP : Oold*P=0) (hOE : Oold*E=0) :
    Oold.mulVec (v-P.mulVec v+E.mulVec t)=Oold.mulVec v := by
  rw [Matrix.mulVec_add,Matrix.mulVec_sub,Matrix.mulVec_mulVec,
    Matrix.mulVec_mulVec,hOP,hOE,Matrix.zero_mulVec,Matrix.zero_mulVec,sub_zero,add_zero]

end CommonKernel

section SmoothRead
-- Exactly the factor of positive-epsilon RMS normalization with
-- the stated gain and decoded units. alpha=s²/(d epsilon).

def resourceRMSFactor (a t : ℝ) : ℝ := (Real.sqrt (1+a*t))⁻¹

theorem resource_rms_factor_bounds (a t : ℝ) (ha : 0≤a) (ht : 0≤t) :
    0<resourceRMSFactor a t ∧ resourceRMSFactor a t≤1 ∧
      1-resourceRMSFactor a t≤a*t/2 := by
  let b := Real.sqrt (1+a*t)
  have hab : 0≤a*t := mul_nonneg ha ht
  have hb : 1≤b := by
    dsimp [b]
    simpa using Real.sqrt_le_sqrt (show 1≤1+a*t by linarith)
  have hb0 : 0<b := by linarith
  have hbs : b^2=1+a*t := Real.sq_sqrt (by linarith)
  have hsub : b-1≤a*t/2 := by nlinarith [sq_nonneg (b-1)]
  have hdiv : (b-1)/b≤b-1 := by
    apply (div_le_iff₀ hb0).mpr
    nlinarith [sq_nonneg (b-1)]
  have he : 1-b⁻¹=(b-1)/b := by field_simp [hb0.ne']
  change 0<b⁻¹ ∧ b⁻¹≤1 ∧ 1-b⁻¹≤a*t/2
  exact ⟨inv_pos.mpr hb0,inv_le_one_of_one_le₀ hb,by rw [he]; exact hdiv.trans hsub⟩

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def resourceNormalizedRead (alpha : ℝ) (z : E) : E :=
  resourceRMSFactor alpha (‖z‖^2) • z

-- Actual derivative action, whose formula is obtained by the chain
-- rule on the smooth positive denominator in the bridge.

def resourceNormalizedDerivative (alpha : ℝ) (z u : E) : E :=
  let f := resourceRMSFactor alpha (‖z‖^2)
  f • u-(alpha*f^3*⟪z,u⟫_ℝ) • z

/- Paper: Theorem 661 "Sufficient reserve for positive participation" (Section 6.8). -/
theorem resource_rms_forward_difference (alpha : ℝ) (ha : 0≤alpha)
    (z : E) :
    ‖resourceNormalizedRead alpha z-z‖≤alpha*‖z‖^3/2 := by
  let f := resourceRMSFactor alpha (‖z‖^2)
  have h := resource_rms_factor_bounds alpha (‖z‖^2) ha (sq_nonneg _)
  change ‖f • z-z‖≤_
  rw [show f • z-z=(f-1) • z by module,norm_smul,Real.norm_eq_abs,
    abs_of_nonpos (sub_nonpos.mpr h.2.1)]
  have H := mul_le_mul_of_nonneg_right h.2.2 (norm_nonneg z)
  rw [neg_sub]
  change (1-f)*‖z‖≤_
  nlinarith

/- Paper: Theorem 652 "Price of the residual path" (Section 6.8);
   Theorem 661 "Sufficient reserve for positive participation" (Section 6.8). -/
theorem resource_rms_derivative_difference (alpha : ℝ) (ha : 0≤alpha)
    (z u : E) :
    ‖resourceNormalizedDerivative alpha z u-u‖≤
      (3*alpha*‖z‖^2/2)*‖u‖ := by
  let f := resourceRMSFactor alpha (‖z‖^2)
  have hf := resource_rms_factor_bounds alpha (‖z‖^2) ha (sq_nonneg _)
  have hfp : 0≤f^3 := pow_nonneg hf.1.le 3
  have hf1 : f^3≤1 := pow_le_one₀ hf.1.le hf.2.1
  change ‖f • u-(alpha*f^3*⟪z,u⟫_ℝ) • z-u‖≤_
  rw [show f • u-(alpha*f^3*⟪z,u⟫_ℝ) • z-u=
    (f-1) • u-(alpha*f^3*⟪z,u⟫_ℝ) • z by module]
  apply (norm_sub_le _ _).trans
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonpos (sub_nonpos.mpr hf.2.1),abs_mul,abs_mul,
    abs_of_nonneg ha,abs_of_nonneg hfp]
  have hinner : |⟪z,u⟫_ℝ|≤‖z‖*‖u‖ := abs_real_inner_le_norm z u
  have h1 := mul_le_mul_of_nonneg_right hf.2.2 (norm_nonneg u)
  have h2 : alpha*f^3*|⟪z,u⟫_ℝ| *‖z‖≤alpha*‖z‖^2*‖u‖ := by
    calc
      _≤alpha*f^3*(‖z‖*‖u‖)*‖z‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hinner (mul_nonneg ha hfp)) (norm_nonneg z)
      _≤alpha*1*(‖z‖*‖u‖)*‖z‖ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hf1 ha)
            (mul_nonneg (norm_nonneg z) (norm_nonneg u))) (norm_nonneg z)
      _=_:=by ring
  rw [neg_sub]
  change (1-f)*‖u‖+alpha*f^3*|⟪z,u⟫_ℝ| *‖z‖≤_
  nlinarith

-- Ordinary two gated SiLU branches implement one product exactly
-- before the normalization approximation. No ReLU is added.

theorem resource_silu_odd_difference (x : ℝ) :
    siluValue x-siluValue (-x)=x := by
  unfold siluValue
  rw [neg_neg,Real.exp_neg]
  have h : 0<Real.exp x := Real.exp_pos x
  field_simp [h.ne',show 1+Real.exp x≠0 by positivity,
    show 1+(Real.exp x)⁻¹≠0 by positivity]
  <;> ring

/- Paper: Theorem 661 "Sufficient reserve for positive participation" (Section 6.8). -/
theorem resource_silu_product_exact (x y : ℝ) :
    siluValue x*y-siluValue (-x)*y=x*y := by
  rw [← sub_mul,resource_silu_odd_difference]

end SmoothRead

end

end LTIntRelease.LTInt.P05

