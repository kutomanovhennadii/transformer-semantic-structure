/- Formation and reuse of semantic structures.
In the paper: Section 6.8.
Related paper statements: Proposition 658, Theorem 661. -/
import LTIntRelease.Chapter06.Core.LegacyResourceGram

namespace LTIntRelease.LTInt.P05

open Finset Matrix

open scoped BigOperators Matrix

noncomputable section

variable {I O P X : Type*} [Fintype I] [DecidableEq I]
  [Fintype O] [Fintype P] [Fintype X]

def resourceVectorNorm {J : Type*} [Fintype J] (x : J→ℝ) : ℝ :=
  Real.sqrt (resourceVectorSq x)

def resourceGramEquiv (A : Matrix O I ℝ) (eps : ℝ) (he : 0<eps) :
    (I→ℝ)≃ₗ[ℝ](I→ℝ) :=
  LinearEquiv.ofInjectiveEndo (Matrix.toLin' (resourceGramRoot A eps))
    (resource_gram_root_injective A eps he)

def resourceGramReader (A : Matrix O I ℝ) (eps : ℝ) (he : 0<eps) :
    (I→ℝ)→ₗ[ℝ](O→ℝ) :=
  (Matrix.toLin' A).comp (resourceGramEquiv A eps he).symm.toLinearMap

theorem resource_gram_reader_exact (A : Matrix O I ℝ) (eps : ℝ) (he : 0<eps)
    (h : I→ℝ) :
    resourceGramReader A eps he ((resourceGramRoot A eps).mulVec h)=A.mulVec h := by
  change A.mulVec ((resourceGramEquiv A eps he).symm
    (resourceGramEquiv A eps he h))=A.mulVec h
  rw [LinearEquiv.symm_apply_apply]

/- Paper: Proposition 658 "Linear accessibility of the record" (Section 6.8). -/
theorem resource_gram_reader_contraction (A : Matrix O I ℝ) (eps : ℝ)
    (he : 0<eps) (z : I→ℝ) :
    resourceVectorNorm (resourceGramReader A eps he z)≤resourceVectorNorm z := by
  let h := (resourceGramEquiv A eps he).symm z
  have hz : (resourceGramRoot A eps).mulVec h=z :=
    (resourceGramEquiv A eps he).apply_symm_apply z
  have H := resource_gram_root_energy A eps h
  rw [hz] at H
  have hread := resource_gram_reader_exact A eps he h
  rw [hz] at hread
  unfold resourceVectorNorm
  apply Real.sqrt_le_sqrt
  rw [hread,H]
  exact le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (resource_vector_sq_nonnegative _))

/- Paper: Proposition 658 "Linear accessibility of the record" (Section 6.8). -/
theorem resource_gram_reader_lipschitz (A : Matrix O I ℝ) (eps : ℝ)
    (he : 0<eps) (z z' : I→ℝ) :
    resourceVectorNorm (resourceGramReader A eps he z-resourceGramReader A eps he z')≤
      resourceVectorNorm (z-z') := by
  rw [← map_sub]
  exact resource_gram_reader_contraction A eps he _

-- Orthogonality of the independently declared h coordinates,
-- with the actual positive natural measure. The RMS of a matrix
-- applied to h is its Hilbert-Schmidt norm, not a fitted statistic.

theorem resource_matrix_natural_energy {J : Type*} [Fintype J]
    (W : Matrix J I ℝ) (mu : X→ℝ) (h : X→I→ℝ)
    (hortho : ∀ i j,∑ x,mu x*h x i*h x j=if i=j then 1 else 0) :
    ∑ x,mu x*resourceVectorSq (W.mulVec (h x))=resourceMatrixEnergy W := by
  classical
  unfold resourceVectorSq resourceMatrixEnergy Matrix.mulVec dotProduct
  have hexpand (x : X) (o : J) :
      (∑ i,W o i*h x i)^2=
        ∑ i,∑ j,W o i*W o j*(h x i*h x j) := by
    rw [pow_two,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  simp_rw [hexpand,Finset.mul_sum]
  rw [Finset.sum_comm (s:=univ) (t:=univ)]
  have hrow (o : J) : (∑ x,∑ i,∑ j,mu x*(W o i*W o j*(h x i*h x j)))=
      ∑ i,(W o i)^2 := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_comm]
    calc
      _=∑ j,W o i*W o j*(∑ x,mu x*h x i*h x j) := by
        apply Finset.sum_congr rfl
        intro j _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro x _
        ring
      _=_ := by simp [hortho,pow_two]
  simp_rw [hrow]
  rw [Finset.sum_comm]

/- Paper: Theorem 661 "Sufficient reserve for positive participation" (Section 6.8). -/
theorem resource_regularized_record_rms (A : Matrix O I ℝ) (eps : ℝ)
    (mu : X→ℝ) (h : X→I→ℝ)
    (hortho : ∀ i j,∑ x,mu x*h x i*h x j=if i=j then 1 else 0) :
    Real.sqrt (∑ x,mu x*resourceVectorSq ((resourceGramRoot A eps).mulVec (h x)))=
      Real.sqrt (resourceMatrixEnergy A+eps^2*(Fintype.card I:ℝ)) := by
  rw [resource_matrix_natural_energy _ mu h hortho,resource_gram_root_matrix_energy]

-- One independent record is enough in the exact abstract slot
-- contract. This strict gap does not require eps to be zero.

/- Paper: Theorem 661 "Sufficient reserve for positive participation" (Section 6.8). -/
theorem resource_regularization_arbitrary_gap (a r eta : ℝ)
    (ha : 0≤a) (hr : 0≤r) (he : 0<eta) :
    ∃ eps:ℝ,0<eps ∧ Real.sqrt (a^2+eps^2*r)<a+eta := by
  let eps := min 1 (eta/(2*(1+r)))
  have hp : 0<eps := lt_min zero_lt_one (by positivity)
  have h1 : eps≤1 := min_le_left _ _
  have h2 : eps≤eta/(2*(1+r)) := min_le_right _ _
  have h3 := (le_div_iff₀ (show 0<2*(1+r) by positivity)).mp h2
  -- Choose a tighter epsilon proportional to min(eta,1)
  -- so the added squared energy is at most eta²/4.
  let e := min 1 eta/(2*(1+r))
  have he0 : 0<e := div_pos (lt_min zero_lt_one he) (by positivity)
  have he1 : e*(2*(1+r))=min 1 eta := by
    dsimp [e]
    field_simp
  have h4 : e*(1+r)≤eta/2 := by linarith [min_le_right (1:ℝ) eta]
  have h5 : e≤eta/2 := by nlinarith [mul_nonneg he0.le hr]
  have h6 : e*r≤eta/2 := by nlinarith
  have he2 : e^2*r≤eta^2/4 := by
    have H := mul_le_mul h5 h6 (mul_nonneg he0.le hr) (by positivity : 0≤eta/2)
    nlinarith
  refine ⟨e,he0,?_⟩
  have hn := Real.sqrt_nonneg (a^2+e^2*r)
  have hs := Real.sq_sqrt (show 0≤a^2+e^2*r by positivity)
  nlinarith [mul_nonneg ha he.le,sq_pos_of_pos he]

/- Paper: Theorem 661 "Sufficient reserve for positive participation" (Section 6.8). -/
theorem resource_regularized_below_nonpositive_threshold (a r rho : ℝ)
    (ha : 0<a) (hr : 0≤r) (h0 : 0<rho) (h1 : rho<1) :
    ∃ eps:ℝ,0<eps ∧ Real.sqrt (a^2+eps^2*r)<a/rho := by
  have hgap : 0<a/rho-a := by
    have H : a<a/rho := (lt_div_iff₀ h0).mpr (by nlinarith)
    linarith
  obtain ⟨eps,he,hh⟩ := resource_regularization_arbitrary_gap a r (a/rho-a) ha.le hr hgap
  exact ⟨eps,he,by linarith⟩

-- Conditional on exact permitted write/read and preservation
-- of the entire other resource vector in the SAME class.

/- Paper: Theorem 661 "Sufficient reserve for positive participation" (Section 6.8). -/
theorem resource_ideal_forces_positive_reaction {Theta F R : Type*} [Preorder R]
    (allowed : Theta→Prop) (mastered : Theta→F) (other : Theta→R)
    (cost : Theta→ℝ) (theta : Theta) (a rho j : ℝ)
    (ha : 0<a) (h0 : 0≤rho) (h1 : rho<1)
    (hi : economicNoStrictImprovement allowed mastered other cost theta)
    (hreact : (a-rho*cost theta)/(1-rho)≤j)
    (hexchange : 0<rho→∃ phi,economicCompetitor allowed mastered other theta phi ∧
      cost phi<a/rho) :
    0<j := by
  by_cases hz : rho=0
  · rw [hz,zero_mul,sub_zero,sub_zero,div_one] at hreact
    exact ha.trans_le hreact
  · have hp : 0<rho := lt_of_le_of_ne h0 (Ne.symm hz)
    obtain ⟨phi,hphi,hc⟩ := hexchange hp
    have ht := (hi phi hphi).trans_lt hc
    have H : rho*cost theta<a := by
      have H' := (lt_div_iff₀ hp).mp ht
      simpa [mul_comm] using H'
    exact (div_pos (sub_pos.mpr H) (sub_pos.mpr h1)).trans_le hreact

end

end LTIntRelease.LTInt.P05

