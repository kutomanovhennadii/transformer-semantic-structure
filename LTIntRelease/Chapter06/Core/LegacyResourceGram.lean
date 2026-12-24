/- Formation and reuse of semantic structures.
In the paper: Section 6.8.
Related paper statements: Theorem 652, Proposition 658. -/
import LTIntRelease.Chapter06.Core.LegacyGeneralResource

import LTIntRelease.Chapter06.Core.LegacyLinearResource

import Mathlib.LinearAlgebra.Matrix.PosDef

namespace LTIntRelease.LTInt.P05

open Finset Matrix

open scoped BigOperators Matrix

noncomputable section

section Quotient

variable {H V T : Type*}
  [AddCommGroup H] [Module ℝ H]
  [AddCommGroup V] [Module ℝ V]
  [AddCommGroup T] [Module ℝ T]

-- The reader is on the actual mixed code. An ambient
-- continuation is available, but its physical realizability is a
-- separate slot contract.

/- Paper: Theorem 652 "Price of the residual path" (Section 6.8). -/
theorem residual_quotient_reader_iff (D : H→ₗ[ℝ] V) (A : H→ₗ[ℝ] T)
    (R : Submodule ℝ V) :
    (∃ L : V→ₗ[ℝ] T,L.comp D=A ∧ ∀ r∈R,L r=0) ↔
      (LinearMap.ker (R.mkQ.comp D))≤(LinearMap.ker A) := by
  constructor
  · rintro ⟨L,hL,hR⟩ x hx
    have hDx : D x∈R := by
      have he : R.mkQ (D x)=0 := hx
      simpa using he
    change A x=0
    rw [← hL,LinearMap.comp_apply,hR _ hDx]
  · intro hk
    obtain ⟨L,hL⟩ := (actual_linear_reader_iff (R.mkQ.comp D) A).mpr hk
    refine ⟨L.comp R.mkQ,?_,?_⟩
    · ext x
      exact congrArg (fun f : H→ₗ[ℝ] T=>f x) hL
    · intro r hr
      simp [show R.mkQ r=0 by simpa using hr]

/- Paper: Theorem 652 "Price of the residual path" (Section 6.8). -/
theorem residual_quotient_kernel_iff (D : H→ₗ[ℝ] V) (R : Submodule ℝ V) (x : H) :
    x∈(LinearMap.ker (R.mkQ.comp D)) ↔ D x∈R := by
  change R.mkQ (D x)=0 ↔ _
  simp

/- Paper: Proposition 658 "Linear accessibility of the record" (Section 6.8). -/
theorem residual_quotient_full_rank [FiniteDimensional ℝ H] [FiniteDimensional ℝ V]
    (D : H→ₗ[ℝ] V) (R : Submodule ℝ V) :
    (∃ L : V→ₗ[ℝ] H,L.comp D=LinearMap.id ∧ ∀ r∈R,L r=0) ↔
      Module.finrank ℝ (LinearMap.range (R.mkQ.comp D))=Module.finrank ℝ H := by
  rw [residual_quotient_reader_iff]
  constructor
  · intro h
    have hk : (LinearMap.ker (R.mkQ.comp D))=⊥ := le_antisymm (by simpa using h) bot_le
    exact LinearMap.finrank_range_of_inj (LinearMap.ker_eq_bot.mp hk)
  · intro hr
    have h := LinearMap.finrank_range_add_finrank_ker (R.mkQ.comp D)
    rw [hr] at h
    have hk : Module.finrank ℝ (LinearMap.ker (R.mkQ.comp D))=0 := by omega
    have hz : (LinearMap.ker (R.mkQ.comp D))=⊥ := Submodule.finrank_eq_zero.mp hk
    simp [hz]

-- On a mixed domain which contains small multiples of each
-- independent direction, collision already forbids a nonlinear reader.

/- Paper: Theorem 652 "Price of the residual path" (Section 6.8). -/
theorem residual_nonlinear_collision_necessity
    (D : H→ₗ[ℝ] V) (A : H→ₗ[ℝ] T) (R : Submodule ℝ V)
    (domH : Set H) (domR : Set V) (G : V→T)
    (h0 : (0:H)∈domH ∧ (0:V)∈domR)
    (hlocal : ∀ h:H,∀ r∈R,∃ t:ℝ,t≠0 ∧ t•h∈domH ∧ t•r∈domR)
    (hread : ∀ h∈domH,∀ r∈domR,G (D h+r)=A h) :
    (LinearMap.ker (R.mkQ.comp D))≤(LinearMap.ker A) := by
  intro x hx
  have hd := (residual_quotient_kernel_iff D R x).mp hx
  obtain ⟨t,ht,hth,htr⟩ := hlocal x (D x) hd
  have he := hread (t•x) hth 0 h0.2
  have hf := hread 0 h0.1 (t•D x) htr
  rw [map_smul,add_zero,map_smul] at he
  rw [map_zero,zero_add,map_zero] at hf
  change A x=0
  exact (smul_eq_zero.mp (he.symm.trans hf)).resolve_left ht

end Quotient

section Gram

variable {I O : Type*} [Fintype I] [DecidableEq I] [Fintype O]

def resourceGram (A : Matrix O I ℝ) (eps : ℝ) : Matrix I I ℝ :=
  A.conjTranspose*A+Matrix.diagonal (fun _=>eps^2)

theorem resource_gram_psd (A : Matrix O I ℝ) (eps : ℝ) :
    (resourceGram A eps).PosSemidef :=
  (Matrix.posSemidef_conjTranspose_mul_self A).add
    (Matrix.PosSemidef.diagonal (fun _=>sq_nonneg eps))

def resourceGramRoot (A : Matrix O I ℝ) (eps : ℝ) : Matrix I I ℝ :=
  (resource_gram_psd A eps).sqrt

theorem resource_gram_root_identity (A : Matrix O I ℝ) (eps : ℝ) :
    (resourceGramRoot A eps).conjTranspose*resourceGramRoot A eps=resourceGram A eps := by
  unfold resourceGramRoot
  rw [(resource_gram_psd A eps).posSemidef_sqrt.isHermitian]
  exact (resource_gram_psd A eps).sqrt_mul_self

def resourceVectorSq {J : Type*} [Fintype J] (x : J→ℝ) : ℝ :=
  ∑ i,(x i)^2

theorem resource_vector_sq_nonnegative {J : Type*} [Fintype J] (x : J→ℝ) :
    0≤resourceVectorSq x := Finset.sum_nonneg (fun i _=>sq_nonneg _)

theorem resource_vector_sq_eq_zero {J : Type*} [Fintype J] (x : J→ℝ) :
    resourceVectorSq x=0 ↔ x=0 := by
  constructor
  · intro h
    funext i
    have H := Finset.single_le_sum (s:=univ) (f:=fun i=>(x i)^2)
      (fun j _=>sq_nonneg _) (mem_univ i)
    change (x i)^2≤resourceVectorSq x at H
    rw [h] at H
    change x i=0
    nlinarith
  · rintro rfl
    simp [resourceVectorSq]

theorem resource_gram_quad (A : Matrix O I ℝ) (x : I→ℝ) :
    dotProduct (star x) ((A.conjTranspose*A).mulVec x)=resourceVectorSq (A.mulVec x) := by
  rw [← Matrix.mulVec_mulVec,Matrix.dotProduct_mulVec,Matrix.vecMul_conjTranspose,star_star]
  unfold resourceVectorSq dotProduct
  simp [pow_two]

theorem resource_gram_root_energy (A : Matrix O I ℝ) (eps : ℝ) (x : I→ℝ) :
    resourceVectorSq ((resourceGramRoot A eps).mulVec x)=
      resourceVectorSq (A.mulVec x)+eps^2*resourceVectorSq x := by
  rw [← resource_gram_quad,resource_gram_root_identity]
  unfold resourceGram
  rw [Matrix.add_mulVec,dotProduct_add,resource_gram_quad]
  unfold resourceVectorSq dotProduct
  simp only [Matrix.mulVec_diagonal]
  rw [Finset.mul_sum]
  apply congrArg (fun t=>∑ i:O,((A.mulVec x) i)^2+t)
  apply Finset.sum_congr rfl
  intro i _
  simp
  ring

theorem resource_gram_root_injective (A : Matrix O I ℝ) (eps : ℝ) (he : 0<eps) :
    Function.Injective (resourceGramRoot A eps).mulVec := by
  intro x y h
  have hz : (resourceGramRoot A eps).mulVec (x-y)=0 := by
    rw [Matrix.mulVec_sub,h,sub_self]
  have H := resource_gram_root_energy A eps (x-y)
  rw [hz,show resourceVectorSq (0:I→ℝ)=0 by simp [resourceVectorSq]] at H
  have hnon := resource_vector_sq_nonnegative (A.mulVec (x-y))
  have hn := resource_vector_sq_nonnegative (x-y)
  have he' : 0<eps^2 := sq_pos_of_pos he
  have hzero : resourceVectorSq (x-y)=0 := by
    by_contra hne
    have hp := mul_pos he' (lt_of_le_of_ne hn (Ne.symm hne))
    linarith
  exact sub_eq_zero.mp ((resource_vector_sq_eq_zero _).mp hzero)

-- Hilbert-Schmidt energy is the sum over the independently declared
-- orthonormal coordinate basis (not a maximum norm).

def resourceMatrixEnergy (A : Matrix O I ℝ) : ℝ :=
  ∑ i:I,∑ o:O,(A o i)^2

theorem resource_gram_root_matrix_energy (A : Matrix O I ℝ) (eps : ℝ) :
    resourceMatrixEnergy (resourceGramRoot A eps)=
      resourceMatrixEnergy A+eps^2*(Fintype.card I:ℝ) := by
  classical
  have h (i : I) := resource_gram_root_energy A eps (Pi.single i 1)
  have hi (i : I) : resourceVectorSq (Pi.single i (1:ℝ))=1 := by
    unfold resourceVectorSq
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      simp [Pi.single_eq_of_ne hj]
    · simp
  simp_rw [Matrix.mulVec_single_one,hi] at h
  unfold resourceMatrixEnergy
  have H := Finset.sum_congr (show (univ : Finset I) = univ from rfl) (fun i _=>h i)
  rw [Finset.sum_add_distrib] at H
  simpa [resourceVectorSq,nsmul_eq_mul,mul_comm] using H

end Gram

end

end LTIntRelease.LTInt.P05

