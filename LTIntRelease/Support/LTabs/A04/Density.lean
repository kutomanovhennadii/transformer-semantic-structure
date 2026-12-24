/- Shared formal support for the paper results.
In the paper: Section 1.2.
Related paper statements: Proposition 16. -/
import LTIntRelease.Support.LTabs.A04.ImplementationBridges

namespace LTIntRelease.LTabs.A04
open MeasureTheory Set
open scoped BigOperators ENNReal
noncomputable section
variable {I Y : Type*} [DecidableEq I] [MeasurableSpace Y] [MeasurableSingletonClass Y]

theorem dirac_density (p : Y) (f : Y → ℝ≥0∞) (hf : Measurable f) :
    (Measure.dirac p).withDensity f=f p • Measure.dirac p := by
  classical
  ext B hB
  rw [withDensity_apply f hB,restrict_dirac,Measure.smul_apply]
  by_cases hp : p∈B
  · simp only [hp,if_true]
    rw [Measure.dirac_apply_of_mem hp,smul_eq_mul,mul_one]
    exact lintegral_dirac p f
  · simp [hp,Measure.dirac_apply]

theorem atomic_density (J : Finset I) (p : I → Y) (m : I → ℝ)
    (f : Y → ℝ) (hf : Measurable f)
    (hm : ∀ j∈J,0 ≤ m j) (hp : ∀ j∈J,0≤f (p j)) :
    (atomic J p m).withDensity (fun y => ENNReal.ofReal (f y)) =
      atomic J p (fun j => m j*f (p j)) := by
  induction J using Finset.induction_on with
  | empty => simp [atomic]
  | @insert j J hj ih =>
    have hmf := hm j (Finset.mem_insert_self _ _)
    have hpf := hp j (Finset.mem_insert_self _ _)
    have h1 := ih
      (fun k hk => hm k (Finset.mem_insert_of_mem hk))
      (fun k hk => hp k (Finset.mem_insert_of_mem hk))
    simp only [atomic,Finset.sum_insert hj] at *
    rw [withDensity_add_measure,withDensity_smul_measure,dirac_density _ _ hf.ennreal_ofReal,
      smul_smul,← ENNReal.ofReal_mul hmf,h1]

/- Paper: Proposition 16 "Measure representation" (Section 1.2). -/
theorem normalized_density (J : Finset I) (p : I → Y) (m : I → ℝ)
    (w : Y → ℝ) (hw : Measurable w)
    (hm : ∀ j∈J,0 ≤ m j) (hp : ∀ j∈J,0≤w (p j))
    (hW : 0 < mass J (fun j => m j*w (p j))) :
    (ENNReal.ofReal (mass J (fun j => m j*w (p j)))⁻¹) •
      (atomic J p m).withDensity (fun y => ENNReal.ofReal (w y)) =
      atomic J p (weight J (fun j => m j*w (p j))) := by
  rw [atomic_density J p m w hw hm hp]
  unfold atomic weight
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [smul_smul,← ENNReal.ofReal_mul (inv_nonneg.mpr hW.le)]
  congr 2
  ring

end
end LTIntRelease.LTabs.A04
