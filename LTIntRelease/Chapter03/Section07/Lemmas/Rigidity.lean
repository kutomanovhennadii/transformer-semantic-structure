/- Lemmas of Section 3.7 (Chapter 3): rigidity of a recoding that aligns two elementary residual diagrams
(the first item of Theorem 302) and the transfer of a diagram by a map of the stabilizer. -/
import Mathlib
import LTIntRelease.Chapter03.Section07.Lemmas

namespace LTIntRelease.LTInt.Ch3
open Matrix
noncomputable section

lemma mulVec_ext' {d : ℕ} {M N : Matrix (Fin d) (Fin d) ℝ} (h : ∀ x, M.mulVec x = N.mulVec x) :
    M = N :=
  Matrix.toLin'.injective (LinearMap.ext h)

lemma unit_mulVec_eq_zero {d : ℕ} (B : ResGL d) {x : Fin d → ℝ} (h : B.1.mulVec x = 0) : x = 0 := by
  have := congrArg (fun v => B⁻¹.1.mulVec v) h
  simp only [Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec, Matrix.mulVec_zero] at this
  exact this

namespace Recoding
variable {S : ResidualScheme}

/-- One step of the rigidity argument: the addition arrow of the block `ℓ` forces equal linear parts and
equal shifts of the two boundaries and the same linear map of the block output. -/
lemma step_of_aligns {ρ : Recoding S} {G G' : ResidualDiagram S} (h : ρ.Aligns G G')
    (ℓ : Fin S.depth) :
    ρ.bndLin ℓ.succ = ρ.bndLin ℓ.castSucc ∧ ρ.bndShift ℓ.succ = ρ.bndShift ℓ.castSucc ∧
      ρ.blockOut ℓ = ρ.bndLin ℓ.succ := by
  have h1 := h.1 ℓ
  have hs : ρ.bndShift ℓ.succ = ρ.bndShift ℓ.castSucc := by
    have := h1 0 0
    simpa [bnd] using this
  have hl : ρ.bndLin ℓ.succ = ρ.bndLin ℓ.castSucc := by
    apply Units.ext
    apply mulVec_ext'
    intro x
    have := h1 x 0
    simpa [bnd, hs] using this
  refine ⟨hl, hs, ?_⟩
  apply Units.ext
  apply mulVec_ext'
  intro u
  have := h1 0 u
  simp [bnd, hs] at this
  rw [hl] at this ⊢
  exact (add_left_cancel ((add_comm _ _).trans this)).symm

lemma bnd_all {ρ : Recoding S} {G G' : ResidualDiagram S} (h : ρ.Aligns G G') :
    ∀ ℓ : Fin (S.depth + 1), ρ.bndLin ℓ = ρ.bndLin 0 ∧ ρ.bndShift ℓ = ρ.bndShift 0 := by
  intro ℓ
  induction ℓ using Fin.induction with
  | zero => exact ⟨rfl, rfl⟩
  | succ i ih =>
    obtain ⟨h1, h2, -⟩ := step_of_aligns h i
    exact ⟨h1.trans ih.1, h2.trans ih.2⟩

lemma writer_eq_block {ρ : Recoding S} {G G' : ResidualDiagram S} (h : ρ.Aligns G G')
    (k : S.Transport) : ρ.writerOut k = ρ.blockOut (S.blockT k) := by
  apply Units.ext
  apply mulVec_ext'
  intro u
  have h2 := h.2.1 (S.blockT k) (fun j => if j = k then u else 0)
  have hk : k ∈ Finset.univ.filter (fun j => S.blockT j = S.blockT k) := by simp
  rw [Finset.sum_eq_single_of_mem k hk (fun j _ hj => by simp [hj])] at h2
  rw [Finset.sum_eq_single_of_mem k hk (fun j _ hj => by simp [hj])] at h2
  simpa using h2.symm

end Recoding

/-- The first item of Theorem 302, rigidity. -/
theorem rigidity_aux {S : ResidualScheme} (hN1 : NormContractN1 S.nu) (hN2 : NormContractN2 S.nu)
    (hnorm : Nonempty S.Norm) (G G' : ResidualDiagram S) (ρ : Recoding S) (h : ρ.Aligns G G') :
    ∃ A ∈ normStabilizer S.width S.nu, (∀ ℓ, ρ.bndLin ℓ = A) ∧ (∀ ℓ, ρ.bndShift ℓ = 0) ∧
      (∀ ℓ, ρ.blockOut ℓ = A) ∧ (∀ k, ρ.writerOut k = A) ∧ (∀ m, ρ.normOut m = A) := by
  obtain ⟨m0⟩ := hnorm
  have hall := Recoding.bnd_all h
  set A := ρ.bndLin 0 with hA
  set b := ρ.bndShift 0 with hb
  have hblock : ∀ ℓ : Fin S.depth, ρ.blockOut ℓ = A := by
    intro ℓ
    obtain ⟨-, -, h3⟩ := Recoding.step_of_aligns h ℓ
    rw [h3, (hall ℓ.succ).1]
  have hnu : ∀ m x, S.nu (A.1.mulVec x + b) = (ρ.normOut m).1.mulVec (S.nu x) := by
    intro m x
    have := h.2.2.1 m x
    rw [Recoding.bnd, (hall _).1, (hall _).2] at this
    exact this
  have hnu0 : S.nu 0 = 0 := by
    have : (0 : Fin S.width → ℝ) ∈ S.nu ⁻¹' {0} := by rw [hN1]; rfl
    exact this
  have hb0 : b = 0 := by
    set x0 := -(A⁻¹.1.mulVec b) with hx0
    have hx : A.1.mulVec x0 + b = 0 := by
      rw [hx0, Matrix.mulVec_neg, Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec,
        neg_add_cancel]
    have h1 := hnu m0 x0
    rw [hx, hnu0] at h1
    have h2 := unit_mulVec_eq_zero _ h1.symm
    have h3 : x0 = 0 := by
      have : x0 ∈ S.nu ⁻¹' {0} := h2
      rw [hN1] at this
      exact this
    have h4 : A⁻¹.1.mulVec b = 0 := by simpa [hx0] using h3
    exact unit_mulVec_eq_zero _ h4
  have hnorm' : ∀ m, ρ.normOut m = A := by
    intro m
    apply hN2
    intro x
    have := hnu m x
    rwa [hb0, add_zero] at this
  refine ⟨A, ?_, fun ℓ => (hall ℓ).1, fun ℓ => ?_, hblock, fun k => ?_, hnorm'⟩
  · intro x
    have := hnu m0 x
    rw [hb0, add_zero, hnorm' m0] at this
    exact this
  · rw [(hall ℓ).2, hb0]
  · rw [Recoding.writer_eq_block h, hblock]

end

end LTIntRelease.LTInt.Ch3
