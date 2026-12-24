/- Lemmas of Section 3.7 (Chapter 3): the stabilizer of the RMS normalization (Proposition 303) is derived
from `P03R.rmsNorm_stabilizer` of Chapter 4, transferred from `EuclideanSpace ℝ (Fin d)` to `Fin d → ℝ`. -/
import Mathlib
import LTIntRelease.Chapter03.Section07.Definitions
import LTIntRelease.Chapter04.Revised.Stabilizer

namespace LTIntRelease.LTInt.Ch3
open Matrix
noncomputable section

lemma euclid_norm_sq (d : ℕ) (x : Fin d → ℝ) :
    ‖(WithLp.equiv 2 (Fin d → ℝ)).symm x‖ ^ 2 = x ⬝ᵥ x := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)]
  simp [dotProduct, sq, Real.norm_eq_abs, abs_mul_abs_self]

lemma rms_eq (d : ℕ) (ε : ℝ) (x : Fin d → ℝ) :
    (WithLp.equiv 2 (Fin d → ℝ)).symm (rmsNormalization d ε x) =
      LTIntRelease.LTInt.P03R.rmsNorm (d : ℝ) ε ((WithLp.equiv 2 (Fin d → ℝ)).symm x) := by
  simp only [rmsNormalization, LTIntRelease.LTInt.P03R.rmsNorm, euclid_norm_sq]
  rfl

lemma orth_of_norm (d : ℕ) (A : Matrix (Fin d) (Fin d) ℝ)
    (h : ∀ x, (A.mulVec x) ⬝ᵥ (A.mulVec x) = x ⬝ᵥ x) : Aᵀ * A = 1 := by
  have hpol : ∀ x y, (A.mulVec x) ⬝ᵥ (A.mulVec y) = x ⬝ᵥ y := by
    intro x y
    have h1 := h (x + y)
    have h2 := h x
    have h3 := h y
    simp only [Matrix.mulVec_add, dotProduct_add, add_dotProduct] at h1
    rw [dotProduct_comm (A.mulVec y) (A.mulVec x), dotProduct_comm y x] at h1
    linarith
  ext i j
  have := hpol (Pi.single i 1) (Pi.single j 1)
  have h2 : (∑ x, A x i * A x j) = if j = i then (1 : ℝ) else 0 := by
    simpa [Matrix.mul_apply, Matrix.mulVec_single_one, dotProduct, Matrix.one_apply,
      Pi.single_apply] using this
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [Matrix.transpose_apply]
  exact h2.trans (if_congr eq_comm rfl rfl)

lemma norm_of_orth (d : ℕ) (A : Matrix (Fin d) (Fin d) ℝ) (h : Aᵀ * A = 1) (x : Fin d → ℝ) :
    (A.mulVec x) ⬝ᵥ (A.mulVec x) = x ⬝ᵥ x := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, h,
    Matrix.one_mulVec]

lemma rms_pair (d : ℕ) (ε : ℝ) (hε : 0 < ε) (A B : ResGL d)
    (h : ∀ x, rmsNormalization d ε (A.1.mulVec x) = B.1.mulVec (rmsNormalization d ε x)) :
    B = A ∧ A.1 ∈ orthogonalMatrices d := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · refine ⟨Subsingleton.elim _ _, ?_⟩
    show A.1ᵀ * A.1 = 1
    exact Subsingleton.elim _ _
  · set e := (WithLp.equiv 2 (Fin d → ℝ)).symm with he
    have hinj : Function.Injective (Matrix.toEuclideanLin A.1) := by
      intro x y hxy
      have h1 : A.1.mulVec (WithLp.equiv 2 _ x) = A.1.mulVec (WithLp.equiv 2 _ y) := hxy
      have h2 := congrArg (fun v => A⁻¹.1.mulVec v) h1
      simp only [Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec] at h2
      exact (WithLp.equiv 2 (Fin d → ℝ)).injective h2
    have hh : ∀ x : EuclideanSpace ℝ (Fin d),
        LTIntRelease.LTInt.P03R.rmsNorm (d : ℝ) ε (Matrix.toEuclideanLin A.1 x) =
          Matrix.toEuclideanLin B.1 (LTIntRelease.LTInt.P03R.rmsNorm (d : ℝ) ε x) := by
      intro x
      obtain ⟨x', rfl⟩ := (WithLp.equiv 2 (Fin d → ℝ)).symm.surjective x
      rw [Matrix.toEuclideanLin_apply_piLp_equiv_symm, ← rms_eq, ← rms_eq,
        Matrix.toEuclideanLin_apply_piLp_equiv_symm, h]
    have key := LTIntRelease.LTInt.P03R.rmsNorm_stabilizer (by exact_mod_cast hd) hε
      (Matrix.toEuclideanLin A.1) (Matrix.toEuclideanLin B.1) hinj hh
    obtain ⟨hBA, hnorm⟩ := key
    refine ⟨?_, ?_⟩
    · exact Units.ext (Matrix.toEuclideanLin.injective hBA)
    · show A.1ᵀ * A.1 = 1
      apply orth_of_norm
      intro x
      have := hnorm ((WithLp.equiv 2 (Fin d → ℝ)).symm x)
      rw [Matrix.toEuclideanLin_apply_piLp_equiv_symm] at this
      have h2 := congrArg (fun t => t ^ 2) this
      simp only [euclid_norm_sq] at h2
      exact h2

lemma rms_n1 (d : ℕ) (ε : ℝ) (hε : 0 < ε) : NormContractN1 (rmsNormalization d ε) := by
  ext x
  simp only [Set.mem_preimage, Set.mem_singleton_iff, rmsNormalization, smul_eq_zero, inv_eq_zero]
  have hpos : 0 < x ⬝ᵥ x / d + ε := by
    have : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun i _ => mul_self_nonneg _
    positivity
  have := Real.sqrt_pos.2 hpos
  constructor
  · rintro (h | h)
    · exact absurd h this.ne'
    · exact h
  · intro h
    exact Or.inr h

lemma rms_stab_iff (d : ℕ) (ε : ℝ) (hε : 0 < ε) (A : ResGL d) :
    A ∈ normStabilizer d (rmsNormalization d ε) ↔ A.1 ∈ orthogonalMatrices d := by
  constructor
  · intro hA
    exact (rms_pair d ε hε A A (fun x => hA x)).2
  · intro hA
    have hA' : A.1ᵀ * A.1 = 1 := hA
    show ∀ x, rmsNormalization d ε (A.1.mulVec x) = A.1.mulVec (rmsNormalization d ε x)
    intro x
    simp only [rmsNormalization, Matrix.mulVec_smul, norm_of_orth d A.1 hA']

end

end LTIntRelease.LTInt.Ch3
