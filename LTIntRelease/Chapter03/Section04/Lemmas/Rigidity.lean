/- Helper lemmas of Section 3.4 (Chapter 3), Proposition 267: the Cauchy equation argument for
continuous maps that align addition on independent arguments. -/
import Mathlib

namespace LTIntRelease.LTInt.Ch3
noncomputable section
universe u v

/-- Proposition 267 (the proof). The substitutions `x = 0` and `z = 0` reduce the three maps without
constant terms to one continuous additive function; by the Cauchy equation it is real linear; the
substitution `x = z = 0` gives the relation of the shifts. -/
theorem affineRigidity_aux {E : Type u} {F : Type v}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (Cx Cy Cz : E → F) (hx : Continuous Cx) (hy : Continuous Cy) (hz : Continuous Cz)
    (bx : Function.Bijective Cx) (by' : Function.Bijective Cy) (bz : Function.Bijective Cz)
    (h : ∀ x z, Cy (x + z) = Cx x + Cz z) :
    (∃ (A : E ≃ₗ[ℝ] F) (ax ay az : F),
      (∀ x, Cx x = A x + ax) ∧ (∀ y, Cy y = A y + ay) ∧ (∀ z, Cz z = A z + az)) ∧
    (∀ (Ax Ay Az : E →ₗ[ℝ] F) (ax ay az : F),
      (∀ x, Cx x = Ax x + ax) → (∀ y, Cy y = Ay y + ay) → (∀ z, Cz z = Az z + az) →
        ay = ax + az) := by
  have hx0 : ∀ z, Cy z = Cx 0 + Cz z := fun z => by simpa using h 0 z
  have hz0 : ∀ x, Cy x = Cx x + Cz 0 := fun x => by simpa using h x 0
  have h00 : Cy 0 = Cx 0 + Cz 0 := by simpa using h 0 0
  let g : E →+ F :=
    { toFun := fun x => Cy x - Cy 0
      map_zero' := by simp
      map_add' := by
        intro x z
        show Cy (x + z) - Cy 0 = (Cy x - Cy 0) + (Cy z - Cy 0)
        have e1 := hz0 x
        have e2 := hx0 z
        rw [h x z, e1, e2, h00]
        abel }
  have hg : Continuous g := hy.sub continuous_const
  let L : E →L[ℝ] F := AddMonoidHom.toRealLinearMap g hg
  have hL : ∀ x, L x = Cy x - Cy 0 := fun x => rfl
  have hbij : Function.Bijective (L : E →ₗ[ℝ] F) := by
    constructor
    · intro x x' hxx
      have : Cy x = Cy x' := by
        have h2 : L x = L x' := hxx
        rw [hL, hL] at h2
        exact sub_left_injective h2
      exact by'.1 this
    · intro y
      obtain ⟨x, hxy⟩ := by'.2 (y + Cy 0)
      exact ⟨x, by
        show L x = y
        rw [hL, hxy]
        abel⟩
  let A : E ≃ₗ[ℝ] F := LinearEquiv.ofBijective (L : E →ₗ[ℝ] F) hbij
  have hA : ∀ x, A x = Cy x - Cy 0 := fun x => rfl
  refine ⟨⟨A, Cx 0, Cy 0, Cz 0, ?_, ?_, ?_⟩, ?_⟩
  · intro x
    rw [hA, hz0 x, h00]
    abel
  · intro y
    rw [hA]
    abel
  · intro z
    rw [hA, hx0 z, h00]
    abel
  · intro Ax Ay Az ax ay az hCx hCy hCz
    have e1 : ax = Cx 0 := by simpa using (hCx 0).symm
    have e2 : ay = Cy 0 := by simpa using (hCy 0).symm
    have e3 : az = Cz 0 := by simpa using (hCz 0).symm
    rw [e1, e2, e3, h00]

end

end LTIntRelease.LTInt.Ch3
