/- Formation and reuse of semantic structures.
In the paper: Section 6.8.
Related paper statements: Proposition 658. -/
import LTIntRelease.Chapter06.Core.LegacyResourceRegularizedReader

namespace LTIntRelease.LTInt.P05

open Finset Matrix

open scoped BigOperators

noncomputable section

variable {I O P X : Type*} [Fintype I] [DecidableEq I]
  [Fintype O] [Fintype P] [Fintype X]

def resourcePairNorm (x : P→ℝ) (z : I→ℝ) : ℝ :=
  Real.sqrt (resourceVectorSq x+resourceVectorSq z)

theorem resource_vector_scale_sq {J : Type*} [Fintype J] (a : ℝ) (x : J→ℝ) :
    resourceVectorSq (a • x)=a^2*resourceVectorSq x := by
  unfold resourceVectorSq
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp only [Pi.smul_apply,smul_eq_mul]
  ring

theorem resource_pair_norm_right (x : P→ℝ) (z : I→ℝ) :
    resourceVectorNorm z≤resourcePairNorm x z :=
  Real.sqrt_le_sqrt (le_add_of_nonneg_left (resource_vector_sq_nonnegative x))

theorem resource_vector_scale_norm {J : Type*} [Fintype J] (a : ℝ) (x : J→ℝ) :
    resourceVectorNorm (a • x)=|a| *resourceVectorNorm x := by
  unfold resourceVectorNorm
  rw [resource_vector_scale_sq,Real.sqrt_mul (sq_nonneg a),Real.sqrt_sq_eq_abs]

def duplicateRecordReader (A : Matrix O I ℝ) (eps : ℝ) (he : 0<eps)
    (lam : ℝ) (z : (P→ℝ)×(I→ℝ)) : O→ℝ :=
  resourceGramReader A eps he (lam⁻¹ • z.2)

/- Paper: Proposition 658 "Linear accessibility of the record" (Section 6.8). -/
theorem duplicate_record_reader_exact (A : Matrix O I ℝ) (D : Matrix P I ℝ)
    (eps lam : ℝ) (he : 0<eps) (hl : 0<lam) (h : I→ℝ) :
    duplicateRecordReader A eps he lam
      (D.mulVec h,lam • (resourceGramRoot A eps).mulVec h)=A.mulVec h := by
  unfold duplicateRecordReader
  simp only [smul_smul,inv_mul_cancel₀ hl.ne',one_smul]
  exact resource_gram_reader_exact A eps he h

/- Paper: Proposition 658 "Linear accessibility of the record" (Section 6.8). -/
theorem duplicate_record_reader_bound (A : Matrix O I ℝ) (eps lam : ℝ)
    (he : 0<eps) (hl : 0<lam) (x : P→ℝ) (z : I→ℝ) :
    resourceVectorNorm (duplicateRecordReader A eps he lam (x,z))≤
      lam⁻¹*resourcePairNorm x z := by
  unfold duplicateRecordReader
  apply (resource_gram_reader_contraction A eps he _).trans
  rw [resource_vector_scale_norm,abs_of_pos (inv_pos.mpr hl)]
  exact mul_le_mul_of_nonneg_left (resource_pair_norm_right x z) (inv_nonneg.mpr hl.le)

/- Paper: Proposition 658 "Linear accessibility of the record" (Section 6.8). -/
theorem duplicate_record_natural_energy (A : Matrix O I ℝ) (D : Matrix P I ℝ)
    (eps lam : ℝ) (mu : X→ℝ) (h : X→I→ℝ)
    (ho : ∀ i j,∑ x,mu x*h x i*h x j=if i=j then 1 else 0) :
    ∑ x,mu x*(resourceVectorSq (D.mulVec (h x))+
      resourceVectorSq (lam • (resourceGramRoot A eps).mulVec (h x)))=
      resourceMatrixEnergy D+lam^2*(resourceMatrixEnergy A+eps^2*(Fintype.card I:ℝ)) := by
  simp_rw [resource_vector_scale_sq,mul_add]
  rw [Finset.sum_add_distrib]
  have he : (∑ x,mu x*(lam^2*resourceVectorSq ((resourceGramRoot A eps).mulVec (h x))))=
      lam^2*(∑ x,mu x*resourceVectorSq ((resourceGramRoot A eps).mulVec (h x))) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    ring
  rw [he,resource_matrix_natural_energy D mu h ho,
    resource_matrix_natural_energy (resourceGramRoot A eps) mu h ho,
    resource_gram_root_matrix_energy]
  ring

/- Paper: Proposition 658 "Linear accessibility of the record" (Section 6.8). -/
theorem duplicate_record_price_identity (a r d eps lam : ℝ)
    (ha : 0≤a) (hr : 0≤r) (hd : 0≤d) (hl : 0<lam) :
    lam⁻¹*Real.sqrt (d^2+lam^2*(a^2+eps^2*r))=
      Real.sqrt (a^2+eps^2*r+d^2/lam^2) := by
  have h1 : 0≤d^2+lam^2*(a^2+eps^2*r) := by positivity
  have h2 : 0≤a^2+eps^2*r+d^2/lam^2 := by positivity
  have he : (lam⁻¹*Real.sqrt (d^2+lam^2*(a^2+eps^2*r)))^2=
      (Real.sqrt (a^2+eps^2*r+d^2/lam^2))^2 := by
    rw [mul_pow,Real.sq_sqrt h1,Real.sq_sqrt h2]
    field_simp [hl.ne']
    ring
  exact (sq_eq_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp he

/- Paper: Proposition 658 "Linear accessibility of the record" (Section 6.8). -/
theorem duplicate_copy_metric {J : Type*} [Fintype J] (lam : ℝ) (x : J→ℝ) :
    Real.sqrt (resourceVectorSq x+resourceVectorSq (lam • x))=
      Real.sqrt (1+lam^2)*resourceVectorNorm x := by
  rw [resource_vector_scale_sq,show resourceVectorSq x+lam^2*resourceVectorSq x=
    (1+lam^2)*resourceVectorSq x by ring,Real.sqrt_mul (by positivity)]
  rfl

/- Paper: Proposition 658 "Linear accessibility of the record" (Section 6.8). -/
theorem duplicate_copy_price_cancel (lam L R : ℝ) :
    (L/Real.sqrt (1+lam^2))*(Real.sqrt (1+lam^2)*R)=L*R := by
  have h : Real.sqrt (1+lam^2)≠0 := (Real.sqrt_pos.2 (by positivity)).ne'
  field_simp [h]
  ring

/- Paper: Proposition 658 "Linear accessibility of the record" (Section 6.8). -/
theorem duplicate_general_old_price_bound (L R gmin grms L' R' : ℝ)
    (hL : 0≤L') (hR : 0≤R) (hmin : 0<gmin) (hgrms : 0≤grms)
    (h1 : L'≤L/gmin) (h2 : R'≤grms*R) :
    L'*R'≤(grms/gmin)*(L*R) := by
  calc
    _≤L'*(grms*R) := mul_le_mul_of_nonneg_left h2 hL
    _≤(L/gmin)*(grms*R) := mul_le_mul_of_nonneg_right h1 (mul_nonneg hgrms hR)
    _=_ := by field_simp [hmin.ne']; ring

-- For one orthonormal direction, the inverse on its nonzero image
-- has slope |a|/|d|, and the RMS of the record is |d|.

/- Paper: Proposition 658 "Linear accessibility of the record" (Section 6.8). -/
theorem duplicate_rank_one_exact_price (a d : ℝ) (hd : d≠0) :
    (|a|/|d|)*|d|=|a| := div_mul_cancel₀ _ (abs_ne_zero.mpr hd)

end

end LTIntRelease.LTInt.P05

