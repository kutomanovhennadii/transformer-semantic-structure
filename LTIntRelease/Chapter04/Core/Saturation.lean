/- Operational factorization and semantic capacity.
In the paper: Sections 3.4, 4.2.
Related paper statements: Proposition 274, Theorem 337. -/
import LTIntRelease.Chapter04.Core.Operator

namespace LTIntRelease.LTInt.P03
noncomputable section
open scoped BigOperators

variable {H : Type*} [AddCommGroup H] [Module ℝ H]

def causalCoeff {n : ℕ} (B : Fin n → Fin n → ℝ) : Prop :=
    (∀ i j, i < j → B i j = 0) ∧ ∀ i, B i i ≠ 0

def causalMix {n : ℕ} (B : Fin n → Fin n → ℝ) (x : Fin n → H) :
    Fin n → H := fun i => ∑ j, B i j • x j

def coordinateTransfer {n : ℕ} (i j : Fin n) (x : Fin n → H) :
    Fin n → H := fun k => if k=i then x j else 0

def mixOrbitSpan {n : ℕ} (L : Submodule ℝ (Fin n → H)) :
    Submodule ℝ (Fin n → H) :=
    Submodule.span ℝ {y | ∃ B x, causalCoeff B ∧ x ∈ L ∧ y = causalMix B x}

def transferSpan {n : ℕ} (L : Submodule ℝ (Fin n → H)) :
    Submodule ℝ (Fin n → H) :=
    Submodule.span ℝ {y | ∃ i j x, j ≤ i ∧ x ∈ L ∧ y = coordinateTransfer i j x}

-- Exact saturation via all lower-triangular coefficient matrices
-- with nonzero diagonal, including zero/rank-deficient source families.
/- Paper: Proposition 274 "Saturation under a causal linear action" (Section 3.4);
   Theorem 337 "Orbit factor of an actual reading" (Section 4.2). -/
theorem causal_saturation_eq {n : ℕ} (L : Submodule ℝ (Fin n → H)) :
    mixOrbitSpan L = transferSpan L := by
  classical
  apply le_antisymm
  · apply Submodule.span_le.2
    rintro y ⟨B,x,hB,hx,rfl⟩
    have he : causalMix B x = ∑ i : Fin n, ∑ j : Fin n, B i j • coordinateTransfer i j x := by
      funext k
      simp [causalMix,coordinateTransfer,Finset.sum_apply,Pi.smul_apply]
    rw [he]
    apply Submodule.sum_mem
    intro i hi
    apply Submodule.sum_mem
    intro j hj
    by_cases h : j ≤ i
    · apply Submodule.smul_mem
      exact Submodule.subset_span ⟨i,j,x,h,hx,rfl⟩
    · rw [hB.1 i j (lt_of_not_ge h),zero_smul]
      exact (transferSpan L).zero_mem
  · apply Submodule.span_le.2
    rintro y ⟨i,j,x,hij,hx,rfl⟩
    let I : Fin n → Fin n → ℝ := fun a b => if a=b then 1 else 0
    let B : Fin n → Fin n → ℝ := fun a b => I a b + if a=i ∧ b=j then 1 else 0
    have hI : causalCoeff I := by
      constructor
      · intro a b h; simp [I,ne_of_lt h]
      · intro a; simp [I]
    have hB : causalCoeff B := by
      constructor
      · intro a b h
        have hne : ¬ (a=i ∧ b=j) := by rintro ⟨rfl,rfl⟩; exact (not_lt_of_ge hij) h
        simp [B,I,ne_of_lt h,hne]
      · intro a
        by_cases h : a=i ∧ a=j
        · have hij' : i=j := h.1.symm.trans h.2
          simp [B,I,h,hij']
        · simp [B,I,h]
    have hIx : causalMix I x=x := by
      funext k
      simp [causalMix,I]
    have hBx : causalMix B x=x+coordinateTransfer i j x := by
      funext k
      simp only [causalMix,B,add_smul,Finset.sum_add_distrib,Pi.add_apply,
        coordinateTransfer]
      by_cases h : k=i
      · subst k
        simp [I]
      · simp [I,h]
    have h1 : causalMix B x ∈ mixOrbitSpan L :=
      Submodule.subset_span ⟨B,x,hB,hx,rfl⟩
    have h2 : causalMix I x ∈ mixOrbitSpan L :=
      Submodule.subset_span ⟨I,x,hI,hx,rfl⟩
    have hd := (mixOrbitSpan L).sub_mem h1 h2
    rw [hBx,hIx] at hd
    convert hd using 1 <;> abel

end
end LTIntRelease.LTInt.P03
