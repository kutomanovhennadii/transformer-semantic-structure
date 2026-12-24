/- Formation and reuse of semantic structures.
In the paper: Section 6.9.
Related paper statements: Proposition 669. -/
import LTIntRelease.Chapter06.Core.ClosureReach

namespace LTIntRelease.LTInt.P05

open Set Filter Metric

open scoped Topology RealInnerProductSpace NNReal

noncomputable section

variable {H I : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [FiniteDimensional ℝ H]

/-  K is the orthogonal complement of the fixed denominator D. -/

def candidateSpan (K : Submodule ℝ H) (Z : I → H) :=
  Submodule.span ℝ (range fun i => (K.orthogonalProjection (Z i) : H))

/- Paper: Proposition 669 "Detection of dependence" (Section 6.9). -/
def candidateMoment (K : Submodule ℝ H) (Z : I → H) :
    candidateSpan K Z →L[ℝ] (I → ℝ) :=
  ContinuousLinearMap.pi fun i => (innerSL ℝ (Z i)).comp (candidateSpan K Z).subtypeL

/- Paper: Proposition 669 "Detection of dependence" (Section 6.9). -/
theorem candidate_E115 {X : Type} [Fintype X] (μ : X → ℝ) (e : X → H)
    (measure : ∀ u v : H, ⟪u,v⟫ = ∑ x, μ x * ⟪u,e x⟫ * ⟪v,e x⟫)
    (K : Submodule ℝ H) (Z : I → H) (x : X) (f : candidateSpan K Z) (t : ℝ) (i : I) :
    let b := (candidateSpan K Z).orthogonalProjection (e x)
    ⟪Z i,e x⟫ - candidateMoment K Z (lineShift b f t) i =
      ⟪Z i,e x⟫ + (t-1) * (∑ y, μ y * ⟪Z i,e y⟫ * ⟪(f:H),e y⟫) * ⟪(f:H),e x⟫ := by
  intro b
  rw [lineShift,map_smul,Pi.smul_apply,smul_eq_mul,← measure]
  have e1 : ⟪f,b⟫ = ⟪(f:H),e x⟫ :=
    (candidateSpan K Z).inner_orthogonalProjection_eq_of_mem_left _ _
  have e2 : candidateMoment K Z f i = ⟪Z i,(f:H)⟫ := rfl
  rw [e1,e2]
  ring

/- Paper: Proposition 669 "Detection of dependence" (Section 6.9). -/
theorem candidate_detection [Fintype I] {Y : Type} [TopologicalSpace Y] [T2Space Y]
    (K : Submodule ℝ H) (Z : I → H) (e : H)
    (hb : (candidateSpan K Z).orthogonalProjection e ≠ 0)
    (R : (I → ℝ) → Y)
    (hc : ContinuousOn R (range (fun v => (fun i => ⟪Z i,e⟫) - candidateMoment K Z v))) :
    let z := fun i => ⟪Z i,e⟫
    let b := (candidateSpan K Z).orthogonalProjection e
    (∀ f : candidateSpan K Z, ‖f‖ = 1 → ∀ t,
        R (z - candidateMoment K Z (lineShift b f t)) = R z) ↔
      ∀ v, R (z - candidateMoment K Z v) = R z :=
  lineShift_detect _ hb _ _ R hc

section groups

variable {A G : Type} [DecidableEq A] [AddCommGroup G] [Module ℝ G]

end groups

end

end LTIntRelease.LTInt.P05

