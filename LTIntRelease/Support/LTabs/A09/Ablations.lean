/- Shared formal support for the paper results.
Related numbered paper statements: 49, 50, 51. -/
import LTIntRelease.Support.LTabs.A09.Operations
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Map
import Mathlib

namespace LTIntRelease.LTabs.A09
open MeasureTheory

theorem nonlinear_constant_change {X Y : Type*} (C : X ≃ Y) (a x : X) :
    C ((fun _ : X => a) x) = (fun _ : Y => C a) (C x) := rfl

section Algebra
variable {X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
  [Module ℝ X] [Module ℝ Y]

/- Paper statement 49 (full). -/
theorem constant_change (C : X ≃ₗ[ℝ] Y) (a x : X) :
    C ((fun _ : X => a) x) = (fun _ : Y => C a) (C x) := rfl

/- Paper statement 49 (full). -/
theorem zero_change (C : X ≃ₗ[ℝ] Y) (x : X) :
    C ((fun _ : X => 0) x) = (fun _ : Y => 0) (C x) := by simp

/- Paper statement 49 (full). -/
def projectionChange (C : X ≃ₗ[ℝ] Y) (P : X →ₗ[ℝ] X) : Y →ₗ[ℝ] Y :=
  C.toLinearMap.comp (P.comp C.symm.toLinearMap)

theorem projection_change (C : X ≃ₗ[ℝ] Y) (P : X →ₗ[ℝ] X) (x : X) :
    projectionChange C P (C x) = C (P x) := by simp [projectionChange]

/- Paper statement 49 (full). -/
theorem projection_idempotent_change (C : X ≃ₗ[ℝ] Y) (P : X →ₗ[ℝ] X)
    (hP : ∀ x, P (P x) = P x) (y : Y) :
    projectionChange C P (projectionChange C P y) = projectionChange C P y := by
  obtain ⟨x,rfl⟩ := C.surjective y
  simp only [projection_change,hP]

/- Paper statement 49 (full). -/
theorem complement_change (C : X ≃ₗ[ℝ] Y) (P : X →ₗ[ℝ] X) (x : X) :
    C (x-P x) = C x-projectionChange C P (C x) := by
  rw [projection_change,map_sub]

end Algebra

section Measure
variable {Ω X Y : Type*} [MeasurableSpace Ω]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

/- Paper statement 50 (full). -/
/-- Mean replacement is equivariant for an integrable random vector. -/
theorem mean_change (μ : Measure Ω) (C : X ≃L[ℝ] Y)
    (H : Ω → X) (_hH : Integrable H μ) :
    (∫ ω, C (H ω) ∂μ) = C (∫ ω, H ω ∂μ) :=
  C.integral_comp_comm H

/- Paper statement 50 (full). -/
theorem mean_law_change {Ω' : Type*} [MeasurableSpace Ω']
    (μ : Measure Ω) (τ : Ω ≃ᵐ Ω') (C : X ≃L[ℝ] Y)
    (H : Ω → X) (H' : Ω' → Y) (hH : Integrable H μ)
    (h : ∀ ω,H' (τ ω)=C (H ω)) :
    (∫ ω',H' ω' ∂μ.map τ)=C (∫ ω,H ω ∂μ) := by
  rw [integral_map_equiv τ]
  simp_rw [h]
  exact mean_change μ C H hH

end Measure

section JointLaw
variable {Z Z' V : Type*} [MeasurableSpace Z] [MeasurableSpace Z']
  [MeasurableSpace V]

/- Paper statement 51 (partial). -/
/-- Z contains the joint data (e.g. prefix and replacement). No independence premise. -/
theorem joint_observation_law (μ : Measure Z) (C : Z → Z')
    (v : Z → V) (v' : Z' → V)
    (hC : Measurable C) (hv' : Measurable v')
    (h : ∀ z, v' (C z) = v z) :
    (μ.map C).map v' = μ.map v := by
  rw [Measure.map_map hv' hC]
  congr 1
  funext z
  exact h z

/- Paper statement 51 (partial). -/
/-- Transport the complete pair, not only the replacement marginal. -/
theorem paired_observation_law {P P' A A' V : Type*}
    [MeasurableSpace P] [MeasurableSpace P'] [MeasurableSpace A] [MeasurableSpace A']
    [MeasurableSpace V] (μ : Measure (P × A))
    (τ : P → P') (C : A → A') (hτ : Measurable τ) (hC : Measurable C)
    (v : P × A → V) (v' : P' × A' → V) (hv' : Measurable v')
    (h : ∀ p a, v' (τ p,C a) = v (p,a)) :
    (μ.map (fun z => (τ z.1,C z.2))).map v' = μ.map v :=
  joint_observation_law μ _ v v' ((hτ.comp measurable_fst).prod_mk (hC.comp measurable_snd))
    hv' (fun z => h z.1 z.2)

end JointLaw

section Optimization
variable {A A' : Type*}

def minimizes (J : A → EReal) (a : A) : Prop := ∀ b, J a ≤ J b

theorem minimizer_change (C : A ≃ A') (J : A → EReal)
    (J' : A' → EReal) (h : ∀ a, J' (C a) = J a) (a : A) :
    minimizes J' (C a) ↔ minimizes J a := by
  constructor
  · intro hm b
    simpa only [h] using hm (C b)
  · intro hm b
    obtain ⟨x,rfl⟩ := C.surjective b
    simpa only [h] using hm x

theorem objective_range_change (C : A ≃ A') (J : A → EReal)
    (J' : A' → EReal) (h : ∀ a, J' (C a) = J a) :
    Set.range J' = Set.range J := by
  ext t
  constructor
  · rintro ⟨b,rfl⟩
    obtain ⟨a,rfl⟩ := C.surjective b
    exact ⟨a,(h a).symm⟩
  · rintro ⟨a,rfl⟩
    exact ⟨C a,h a⟩

theorem objective_inf_change (C : A ≃ A') (J : A → EReal)
    (J' : A' → EReal) (h : ∀ a, J' (C a) = J a) :
    sInf (Set.range J') = sInf (Set.range J) := by
  rw [objective_range_change C J J' h]

/-- Exact equality of the expected functional losses under a coupling. -/
theorem objective_integral_change {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (C : A ≃ A') (loss : A → Ω → ℝ) (loss' : A' → Ω → ℝ)
    (h : ∀ a ω, loss' (C a) ω = loss a ω) (a : A) :
    (∫ ω, loss' (C a) ω ∂μ) = ∫ ω, loss a ω ∂μ := by
  simp_rw [h]

theorem objective_pushforward_change {Ω Ω' : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] (μ : Measure Ω) (τ : Ω ≃ᵐ Ω')
    (C : A ≃ A') (loss : A → Ω → ℝ) (loss' : A' → Ω' → ℝ)
    (h : ∀ a ω,loss' (C a) (τ ω)=loss a ω) (a : A) :
    (∫ ω',loss' (C a) ω' ∂μ.map τ)=∫ ω,loss a ω ∂μ := by
  rw [integral_map_equiv τ]
  simp_rw [h]

theorem optimal_ablation_transport {Ω Ω' : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] (μ : Measure Ω) (τ : Ω ≃ᵐ Ω')
    (C : A ≃ A') (loss : A → Ω → ℝ) (loss' : A' → Ω' → ℝ)
    (h : ∀ a ω,loss' (C a) (τ ω)=loss a ω) (a : A) :
    let J := fun b : A => ((∫ ω,loss b ω ∂μ : ℝ) : EReal)
    let J' := fun b : A' => ((∫ ω',loss' b ω' ∂μ.map τ : ℝ) : EReal)
    (minimizes J' (C a) ↔ minimizes J a) ∧
      sInf (Set.range J')=sInf (Set.range J) := by
  dsimp only
  have he : ∀ b : A,
      ((∫ ω',loss' (C b) ω' ∂μ.map τ : ℝ) : EReal)=((∫ ω,loss b ω ∂μ : ℝ) : EReal) :=
    fun b => congrArg (fun r : ℝ => (r : EReal)) (objective_pushforward_change μ τ C loss loss' h b)
  exact ⟨minimizer_change C _ _ he a,objective_inf_change C _ _ he⟩

end Optimization
end LTIntRelease.LTabs.A09
