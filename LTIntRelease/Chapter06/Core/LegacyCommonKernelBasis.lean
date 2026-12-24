/- Formation and reuse of semantic structures.
In the paper: Section 6.8.
Related paper statements: Proposition 660. -/
import LTIntRelease.Chapter06.Core.LegacyResourceC1Bridge

import Mathlib.Analysis.InnerProductSpace.PiL2

namespace LTIntRelease.LTInt.P05

open Matrix

open scoped BigOperators RealInnerProductSpace Matrix InnerProductSpace

noncomputable section

variable {V O : Type*} [Fintype V] [Fintype O] [DecidableEq V] [DecidableEq O]

-- O is the complete stacked row index of the unchanged consumers.
-- No choice of a favorable strict subset of their rows is made.

def resourceFullReadKernel (A : Matrix O V ℝ) :
    Submodule ℝ (EuclideanSpace ℝ V) :=
  LinearMap.ker (Matrix.toEuclideanLin A)

theorem resource_full_read_kernel_iff (A : Matrix O V ℝ)
    (v : EuclideanSpace ℝ V) :
    v ∈ resourceFullReadKernel A ↔
      A.mulVec (fun j=>v j)=0 := by
  change Matrix.toEuclideanLin A v=0 ↔ _
  rw [Matrix.toEuclideanLin_apply]
  constructor
  · intro h
    have h' := congrArg (WithLp.equiv 2 (O→ℝ)) h
    simpa using h'
  · intro h
    change (WithLp.equiv 2 (O→ℝ)).symm
      (A.mulVec (fun j=>v j))=0
    rw [h]
    rfl

def resourceKernelBasis (A : Matrix O V ℝ) :
    OrthonormalBasis (Fin (Module.finrank ℝ (resourceFullReadKernel A)))
      ℝ (resourceFullReadKernel A) :=
  stdOrthonormalBasis ℝ (resourceFullReadKernel A)

def resourceKernelColumns (A : Matrix O V ℝ) :
    Matrix V (Fin (Module.finrank ℝ (resourceFullReadKernel A))) ℝ :=
  fun i j=>((resourceKernelBasis A j : resourceFullReadKernel A) :
    EuclideanSpace ℝ V) i

theorem resource_kernel_columns_old_zero (A : Matrix O V ℝ) :
    A * resourceKernelColumns A=0 := by
  ext i j
  have h := (resource_full_read_kernel_iff A
    (resourceKernelBasis A j : EuclideanSpace ℝ V)).mp
    (resourceKernelBasis A j).property
  have hi := congrFun h i
  simpa [resourceKernelColumns,Matrix.mul_apply,Matrix.mulVec,dotProduct] using hi

theorem resource_kernel_columns_orthonormal (A : Matrix O V ℝ) :
    (resourceKernelColumns A).transpose*resourceKernelColumns A=1 := by
  ext i j
  have h := orthonormal_iff_ite.mp (resourceKernelBasis A).orthonormal i j
  change ⟪(resourceKernelBasis A i : EuclideanSpace ℝ V),
    (resourceKernelBasis A j : EuclideanSpace ℝ V)⟫_ℝ =
    (if i=j then 1 else 0) at h
  simpa [resourceKernelColumns,Matrix.mul_apply,Matrix.one_apply,
    PiLp.inner_apply, RCLike.inner_apply',mul_comm] using h

def resourceKernelSelect {n r : ℕ} (h : r≤n) : Matrix (Fin n) (Fin r) ℝ :=
  fun i j=>if i=Fin.castLE h j then 1 else 0

/- Paper: Proposition 660 "Free coordinates of an actual channel" (Section 6.8). -/
theorem resource_kernel_select_orthonormal {n r : ℕ} (h : r≤n) :
    (resourceKernelSelect h).transpose*resourceKernelSelect h=1 := by
  classical
  ext i j
  simp only [Matrix.mul_apply,Matrix.transpose_apply,resourceKernelSelect]
  by_cases hij : i=j
  · subst j
    simp [Matrix.one_apply,← ite_mul]
  · have hcast : Fin.castLE h i≠Fin.castLE h j := by
      intro he
      apply hij
      apply Fin.ext
      exact congrArg (fun z : Fin n => z.val) he
    simp [Matrix.one_apply,hij,Ne.symm hij,← ite_mul,hcast]

-- Instantiate the exact physical replacement of packet 190 from
-- the independent dimension condition, rather than assuming U,C.

/- Paper: Proposition 660 "Free coordinates of an actual channel" (Section 6.8). -/
theorem resource_full_kernel_replacement (A : Matrix O V ℝ) (r : ℕ)
    (hr : r≤Module.finrank ℝ (resourceFullReadKernel A)) :
    ∃ (P : Matrix V V ℝ) (E : Matrix V (Fin r) ℝ),
      P*P=P ∧ P.transpose=P ∧ E.transpose*E=1 ∧
      (∀ v : V→ℝ, ∀ t : Fin r→ℝ,
        A.mulVec (v-P.mulVec v+E.mulVec t)=A.mulVec v ∧
        E.transpose.mulVec (v-P.mulVec v+E.mulVec t)=t) := by
  let U := resourceKernelColumns A
  let C := resourceKernelSelect hr
  let P := U*U.transpose
  let E := U*C
  have H := resource_common_kernel_matrices U C A
    (resource_kernel_columns_orthonormal A)
    (resource_kernel_select_orthonormal hr)
    (resource_kernel_columns_old_zero A)
  change P*P=P ∧ P.transpose=P ∧ E.transpose*E=1 ∧
    E.transpose*P=E.transpose ∧ A*P=0 ∧ A*E=0 at H
  refine ⟨P,E,H.1,H.2.1,H.2.2.1,?_⟩
  intro v t
  exact ⟨resource_common_kernel_old_exact P E A v t H.2.2.2.2.1 H.2.2.2.2.2,
    resource_common_kernel_reader_exact P E v t H.2.2.2.1 H.2.2.1⟩

end

end LTIntRelease.LTInt.P05

