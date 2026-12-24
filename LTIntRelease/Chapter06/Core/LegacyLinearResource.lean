/- Formation and reuse of semantic structures.
In the paper: Section 6.8.
Related paper statements: Proposition 658, Proposition 660, Theorem 661. -/
import LTIntRelease.Chapter06.Core.ActualPortResource

import Mathlib.LinearAlgebra.Isomorphisms

import Mathlib.LinearAlgebra.Projection

import Mathlib.LinearAlgebra.Basis.VectorSpace

import Mathlib.LinearAlgebra.Dimension.Finrank

namespace LTIntRelease.LTInt.P05

open LinearMap Submodule

noncomputable section

section Reader

variable {X Z T : Type*}

variable [AddCommGroup X] [Module ℝ X]

variable [AddCommGroup Z] [Module ℝ Z]

variable [AddCommGroup T] [Module ℝ T]

-- The linear maps are tables on the SAME coefficient space, including
-- every declared position. Extending a reader to a complement is allowed
-- only in the abstract linear contract; it does not allocate a slot.

/- Paper: Proposition 660 "Free coordinates of an actual channel" (Section 6.8). -/
theorem actual_linear_reader_iff (A : X→ₗ[ℝ] Z) (B : X→ₗ[ℝ] T) :
    (∃ L : Z→ₗ[ℝ] T,L.comp A=B) ↔ (LinearMap.ker A)≤LinearMap.ker B := by
  constructor
  · rintro ⟨L,hL⟩ x hx
    change B x=0
    rw [← hL,LinearMap.comp_apply,show A x=0 from hx,map_zero]
  · intro h
    let R : (LinearMap.range A)→ₗ[ℝ] T :=
      ((LinearMap.ker A).liftQ B h).comp A.quotKerEquivRange.symm.toLinearMap
    obtain ⟨C,hC⟩ := (LinearMap.range A).exists_isCompl
    let P := Submodule.linearProjOfIsCompl (LinearMap.range A) C hC
    refine ⟨R.comp P,?_⟩
    ext x
    change R (P (A x))=B x
    let z : (LinearMap.range A) := ⟨A x,⟨x,rfl⟩⟩
    change R (P (z:Z))=B x
    rw [Submodule.linearProjOfIsCompl_apply_left]
    unfold R
    change (LinearMap.ker A).liftQ B h (A.quotKerEquivRange.symm ⟨A x, ⟨x,rfl⟩⟩) = B x
    rw [A.quotKerEquivRange_symm_apply_image]
    rfl

-- Reconstruct the exact independent domain (h,r), not just the
-- natural correlated table. Kleft is a genuine linear left inverse.

/- Paper: Proposition 658 "Linear accessibility of the record" (Section 6.8). -/
theorem independent_interface_reconstruct {H V R : Type*}
    [AddCommGroup H] [Module ℝ H] [AddCommGroup V] [Module ℝ V]
    [AddCommGroup R] [Module ℝ R]
    (D : H→ₗ[ℝ] V) (K : H→ₗ[ℝ] R) (Kleft : R→ₗ[ℝ] H)
    (hK : Kleft.comp K=LinearMap.id) (z0 r : V) (h : H) :
    z0+r+D (Kleft (K h))=z0+D h+r := by
  have he : Kleft (K h)=h := congrArg (fun L : H→ₗ[ℝ] H=>L h) hK
  rw [he]
  abel

/- Paper: Proposition 658 "Linear accessibility of the record" (Section 6.8). -/
theorem independent_interface_deleted {H V R : Type*}
    [AddCommGroup H] [Module ℝ H] [AddCommGroup V] [Module ℝ V]
    [AddCommGroup R] [Module ℝ R]
    (D : H→ₗ[ℝ] V) (Kleft : R→ₗ[ℝ] H) (z0 r : V) :
    z0+r+D (Kleft 0)=z0+r := by simp

/- Paper: Proposition 658 "Linear accessibility of the record" (Section 6.8). -/
theorem independent_interface_dimension {H R Z : Type*}
    [AddCommGroup H] [Module ℝ H] [FiniteDimensional ℝ H]
    [AddCommGroup R] [Module ℝ R] [FiniteDimensional ℝ R]
    [AddCommGroup Z] [Module ℝ Z] [FiniteDimensional ℝ Z]
    (encode : H×R→ₗ[ℝ] Z) (decode : Z→ₗ[ℝ] H×R)
    (h : decode.comp encode=LinearMap.id) :
    Module.finrank ℝ H+Module.finrank ℝ R≤Module.finrank ℝ Z := by
  have hinj : Function.Injective encode := by
    intro a b he
    have ha : decode (encode a)=a := congrArg (fun L : H×R→ₗ[ℝ] H×R=>L a) h
    have hb : decode (encode b)=b := congrArg (fun L : H×R→ₗ[ℝ] H×R=>L b) h
    rw [← ha,← hb,he]
  simpa [Module.finrank_prod] using LinearMap.finrank_le_finrank_of_injective hinj

end Reader

section ValueGroup

variable {X V H O J : Type*}

variable [AddCommGroup X] [Module ℝ X]

variable [AddCommGroup V] [Module ℝ V]

variable [AddCommGroup H] [Module ℝ H]

variable [AddCommGroup O] [Module ℝ O]

-- P is projection onto the joint kernel of ALL old consumers, E is
-- the new r-dimensional code embedding and L reads its producer.
-- read is the left inverse E*, zero on the complement of the kernel.

def sharedValueReplacement (P : V→ₗ[ℝ] V) (Vold : X→ₗ[ℝ] V)
    (E : H→ₗ[ℝ] V) (L : X→ₗ[ℝ] H) : X→ₗ[ℝ] V :=
  (LinearMap.id-P).comp Vold+E.comp L

theorem shared_value_old_consumer (P : V→ₗ[ℝ] V) (Vold : X→ₗ[ℝ] V)
    (E : H→ₗ[ℝ] V) (L : X→ₗ[ℝ] H) (old : J→V→ₗ[ℝ] O)
    (hP : ∀ j v,old j (P v)=0) (hE : ∀ j h,old j (E h)=0) :
    ∀ j, (old j).comp (sharedValueReplacement P Vold E L)=(old j).comp Vold := by
  intro j
  ext x
  simp [sharedValueReplacement,LinearMap.sub_apply,LinearMap.comp_apply,hP,hE]

/- Paper: Proposition 660 "Free coordinates of an actual channel" (Section 6.8). -/
theorem shared_value_attention_preserved {I : Type*} (s : Finset I)
    (w : I→ℝ) (x : I→X)
    (P : V→ₗ[ℝ] V) (Vold : X→ₗ[ℝ] V)
    (E : H→ₗ[ℝ] V) (L : X→ₗ[ℝ] H) (old : J→V→ₗ[ℝ] O)
    (hP : ∀ j v,old j (P v)=0) (hE : ∀ j h,old j (E h)=0) (j : J) :
    old j (∑ i∈s,w i • sharedValueReplacement P Vold E L (x i))=
      old j (∑ i∈s,w i • Vold (x i)) := by
  classical
  simp only [map_sum,map_smul]
  apply Finset.sum_congr rfl
  intro i hi
  have he := shared_value_old_consumer P Vold E L old hP hE j
  rw [show old j (sharedValueReplacement P Vold E L (x i))=old j (Vold (x i)) from
    congrArg (fun f : X→ₗ[ℝ] O=>f (x i)) he]

-- Necessary dimension of the common kernel, independent of the number
-- of consumers. All direct old reads, including grouped heads, enter N.

/- Paper: Proposition 660 "Free coordinates of an actual channel" (Section 6.8). -/
theorem shared_value_kernel_dimension
    [FiniteDimensional ℝ H] [FiniteDimensional ℝ V]
    (N : Submodule ℝ V) (E : H→ₗ[ℝ] N) (read : N→ₗ[ℝ] H)
    (h : read.comp E=LinearMap.id) :
    Module.finrank ℝ H≤Module.finrank ℝ N := by
  apply LinearMap.finrank_le_finrank_of_injective (f := E)
  intro a b he
  have ha : read (E a)=a := congrArg (fun L : H→ₗ[ℝ] H=>L a) h
  have hb : read (E b)=b := congrArg (fun L : H→ₗ[ℝ] H=>L b) h
  rw [← ha,← hb,he]

end ValueGroup

-- Abstract finite products for a bank of already attained one-hot
-- context indicators. The result is not a claim that such indicators
-- have already been learned or are available at every physical slot.

/- Paper: Theorem 661 "Sufficient reserve for positive participation" (Section 6.8). -/
theorem context_bank_exact {I K O : Type*} [Fintype I] [DecidableEq I]
    [Fintype K] [AddCommGroup O] [Module ℝ O]
    (A : I→K→O) (z : K→ℝ) (i : I) :
    ∑ j:I,∑ k:K,((if j=i then 1 else 0)*z k) • A j k=
      ∑ k:K,z k • A i k := by
  classical
  rw [Finset.sum_eq_single i]
  · simp
  · intro j hj hji
    simp [hji]
  · simp

end

end LTIntRelease.LTInt.P05

