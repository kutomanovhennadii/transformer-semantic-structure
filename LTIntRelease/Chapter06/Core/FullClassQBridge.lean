/- Formation and reuse of semantic structures.
Related numbered paper statements: 347, 349, 351, 391, 477. -/
import LTIntRelease.Chapter06.Core.ActualSuffixUse

import LTIntRelease.Chapter06.Core.FullClassMoment

import Mathlib.Analysis.InnerProductSpace.LinearMap

namespace LTIntRelease.LTInt.P05

open Finset

open scoped Classical

open scoped BigOperators RealInnerProductSpace InnerProductSpace

noncomputable section

section VectorProjection

variable {X S I H K : Type*}
  [Fintype X] [Fintype S] [DecidableEq S] [Fintype I] [DecidableEq I]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K]

/- Paper statement 349 (partial). -/
theorem basisProject_fixed_linear (mu : X→ℝ) (h : I→X→ℝ)
    (F : X→H) (L : H→ₗ[ℝ] K) (x : X) :
    basisProject mu h (fun y=>L (F y)) x=L (basisProject mu h F x) := by
  unfold basisProject basisCoeff
  rw [map_sum]
  simp only [weightedMean,map_sum,map_smul]

/- Paper statements 347 (partial), 349 (partial), 351 (partial), 391 (partial). -/
theorem full_class_vector_projection
    (sigma : X→S) (mu : X→ℝ) (k : I→S→ℝ)
    (hp1 : ∑ s,classMass sigma mu s=1)
    (hm : ∀ s,classMass sigma mu s≠0)
    (hc : ∀ i,∑ s,classMass sigma mu s*k i s=0)
    (ho : ∀ i j,(∑ s,classMass sigma mu s*k i s*k j s)=if i=j then 1 else 0)
    (hspan : ∀ v : S→ℝ,(∑ s,classMass sigma mu s*v s=0)→
      ∃ a : I→ℝ,v=basisSynthesis k a)
    (F : X→H) (x : X) :
    basisProject mu (fun i y=>k i (sigma y)) F x=
      classAverage sigma mu F (sigma x)-weightedMean mu F := by
  let a := basisProject mu (fun i y=>k i (sigma y)) F x
  let b := classAverage sigma mu F (sigma x)-weightedMean mu F
  let L : H→ₗ[ℝ] ℝ := innerₗ H (a-b)
  have hs := full_class_scalar_projection sigma mu k hp1 hm hc ho hspan
    (fun y=>L (F y)) x
  rw [basisProject_fixed_linear, classAverage_linear, weightedMean_linear,
    ← map_sub] at hs
  change L a=L b at hs
  have hz : L (a-b)=0 := by rw [map_sub,hs,sub_self]
  change ⟪a-b,a-b⟫_ℝ=0 at hz
  change a=b
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hz)

end VectorProjection

section FullQ

variable {X S I C H : Type*}
  [Fintype X] [Fintype S] [DecidableEq S] [Fintype I] [DecidableEq I] [Fintype C]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

variable (sigma : X→S) (mu : X→ℝ) (k : I→S→ℝ) (nu : C→ℝ)

variable (hp1 : ∑ s,classMass sigma mu s=1)
  (hm : ∀ s,classMass sigma mu s≠0)
  (hc : ∀ i,∑ s,classMass sigma mu s*k i s=0)
  (ho : ∀ i j,(∑ s,classMass sigma mu s*k i s*k j s)=if i=j then 1 else 0)
  (hspan : ∀ v : S→ℝ,(∑ s,classMass sigma mu s*v s=0)→
    ∃ a : I→ℝ,v=basisSynthesis k a)

include hp1 hm hc ho hspan in
/- Paper statement 349 (partial). -/
theorem full_class_directional_raw (F : X→C→H) (x : X) (c : C) :
    rawDirectionalQ mu (fun i y=>k i (sigma y)) nu F x c=
      rawQ sigma mu nu F (sigma x) c := by
  let G : X→H := fun y=>weightedCenter nu (F y) c
  have hcoeff (i : I) :
      weightedCenter nu (fun d=>basisCoeff mu (fun j y=>k j (sigma y))
        (fun y=>F y d) i) c=
      basisCoeff mu (fun j y=>k j (sigma y)) G i := by
    change centerAtMap nu c
      (fun d=>basisCoeff mu (fun j y=>k j (sigma y)) (fun y=>F y d) i)=_
    unfold basisCoeff
    have he : (fun d=>weightedMean (fun y=>mu y*k i (sigma y))
        (fun y=>F y d))=weightedMean (fun y=>mu y*k i (sigma y)) F :=
      funext (fun d=>(weightedMean_context_eval _ F d).symm)
    rw [he,← weightedMean_linear]
    rfl
  unfold rawDirectionalQ
  simp_rw [hcoeff]
  change basisProject mu (fun i y=>k i (sigma y)) G x=_
  rw [full_class_vector_projection sigma mu k hp1 hm hc ho hspan G x]
  unfold rawQ weightedCenter
  change classAverage sigma mu G (sigma x)-weightedMean mu G=
    classAverage sigma mu G (sigma x)-
      weightedMean (classMass sigma mu) (classAverage sigma mu G)
  rw [average_over_classes sigma mu G hm]

include hp1 hm hc ho hspan in
/- Paper statement 349 (partial). -/
theorem full_class_directional_norm (hmu : ∀ x,0≤ mu x) (F : X→C→H) :
    ‖directionalTable mu (fun i y=>k i (sigma y)) nu F‖=
      ‖projectedTable sigma mu nu F‖ := by
  rw [← physicalQHilbert_norm mu (fun i y=>k i (sigma y)) nu hmu
    (lifted_class_orthonormal sigma mu k ho)]
  rw [physicalQHilbert_coordinates]
  have he : rawDirectionalQ mu (fun i y=>k i (sigma y)) nu F =
      (fun x=>rawQ sigma mu nu F (sigma x)) :=
    funext fun x=>funext (full_class_directional_raw sigma mu k nu hp1 hm hc ho hspan F x)
  rw [he]
  change weightedRMS mu (fun x=>weightedL2 nu (rawQ sigma mu nu F (sigma x)))=_
  rw [class_lift_rms sigma mu hmu (fun s=>weightedL2 nu (rawQ sigma mu nu F s)),
      projectedTable_coordinates]
  rfl

theorem projectedTable_sub (F G : X→C→H) :
    projectedTable sigma mu nu (fun x c=>F x c-G x c)=
      projectedTable sigma mu nu F-projectedTable sigma mu nu G := by
  unfold projectedTable
  simp_rw [contextCentered_sub]
  have ha : classAverage sigma mu (fun x=>contextCentered nu (F x)-
      contextCentered nu (G x))=fun s=>classAverage sigma mu
      (fun x=>contextCentered nu (F x)) s-classAverage sigma mu
      (fun x=>contextCentered nu (G x)) s :=
    funext (classAverage_sub sigma mu _ _)
  rw [ha]
  rw [← weightedL2_sub]
  apply congrArg (weightedL2 (classMass sigma mu))
  funext s
  exact weighted_center_sub _ _ _ s

include hp1 hm hc ho hspan in
theorem full_class_directional_difference (hmu : ∀ x,0≤ mu x) (F G : X→C→H) :
    ‖directionalTable mu (fun i y=>k i (sigma y)) nu F-
        directionalTable mu (fun i y=>k i (sigma y)) nu G‖=
      ‖projectedTable sigma mu nu F-projectedTable sigma mu nu G‖ := by
  rw [← directionalTable_sub,← projectedTable_sub]
  exact full_class_directional_norm sigma mu k nu hp1 hm hc ho hspan hmu _

end FullQ

section MixedBridge

variable {X S I C E H : Type*}
  [Fintype X] [Fintype S] [DecidableEq S] [Fintype I] [DecidableEq I] [Fintype C]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

variable {sigma : X→S} (M : MarkedMix (C:=C) (E:=E) (H:=H) sigma)

def actualValueTable (mu : X→ℝ) (x : X) (c : C) : H :=
  weightedMean mu (fun y=>mixedResponse M (some (sigma x)) y c)

/- Paper statement 349 (partial). -/
theorem actual_value_context_mean (mu : X→ℝ) (nu : C→ℝ) (x : X) :
    contextCentered nu (actualValueTable M mu x)=
      meanResponse M mu nu (some (sigma x)) := by
  let F : X→C→H := mixedResponse M (some (sigma x))
  change contextCenterMap nu (fun c=>weightedMean mu (fun y=>F y c))=
    weightedMean mu (fun y=>contextCenterMap nu (F y))
  rw [weightedMean_linear]
  apply congrArg (contextCenterMap nu)
  funext c
  exact (weightedMean_context_eval mu F c).symm

/- Paper statements 349 (partial), 351 (partial). -/
theorem actual_value_projected_table (mu : X→ℝ) (nu : C→ℝ)
    (hm : ∀ s,classMass sigma mu s≠0) :
    projectedTable sigma mu nu (actualValueTable M mu)=valueContent M mu nu := by
  unfold projectedTable valueContent
  simp_rw [actual_value_context_mean M mu nu]
  apply congrArg (weightedL2 (classMass sigma mu))
  apply congrArg (weightedCenter (classMass sigma mu))
  funext s
  exact classAverage_class_function sigma mu (fun t=>meanResponse M mu nu (some t)) s (hm s)

/- Paper statements 349 (partial), 351 (partial). -/
theorem actual_natural_projected_table (mu : X→ℝ) (nu : C→ℝ) :
    projectedTable sigma mu nu (naturalResponse M)=naturalContent M mu nu := rfl

/- Paper statement 349 (partial). -/
theorem actual_fixed_projected_table (mu : X→ℝ) (nu : C→ℝ) (t : Option S) :
    projectedTable sigma mu nu (mixedResponse M t)=fixedContent M mu nu t := rfl

variable (mu : X→ℝ) (k : I→S→ℝ) (nu : C→ℝ)
  (hmu : ∀ x,0≤ mu x) (hmu1 : ∑ x,mu x=1)
  (hm : ∀ s,0<classMass sigma mu s)
  (hc : ∀ i,∑ s,classMass sigma mu s*k i s=0)
  (ho : ∀ i j,(∑ s,classMass sigma mu s*k i s*k j s)=if i=j then 1 else 0)
  (hspan : ∀ v : S→ℝ,(∑ s,classMass sigma mu s*v s=0)→
    ∃ a : I→ℝ,v=basisSynthesis k a)

include hmu hmu1 hm hc ho hspan

/- Paper statement 349 (partial). -/
theorem actual_sc1_directional_bridge :
    ‖directionalTable mu (fun i y=>k i (sigma y)) nu (naturalResponse M)-
      directionalTable mu (fun i y=>k i (sigma y)) nu (actualValueTable M mu)‖≤
        regenerationHat (classMass sigma mu) (actualClassTable M mu nu) := by
  have hp1 : ∑ s,classMass sigma mu s=1 := by rw [classMass_total sigma mu,hmu1]
  rw [full_class_directional_difference sigma mu k nu hp1 (fun s=>(hm s).ne')
    hc ho hspan hmu,actual_natural_projected_table M mu nu,
    actual_value_projected_table M mu nu (fun s=>(hm s).ne')]
  exact actual_sc1_content_norm M mu nu hmu1 hm

/- Paper statement 477 (partial). -/
theorem actual_fixed_directional_bridge (t : Option S) :
    ‖directionalTable mu (fun i y=>k i (sigma y)) nu (mixedResponse M t)‖=
      actualRegeneration M mu nu t := by
  have hp1 : ∑ s,classMass sigma mu s=1 := by rw [classMass_total sigma mu,hmu1]
  rw [full_class_directional_norm sigma mu k nu hp1 (fun s=>(hm s).ne')
    hc ho hspan hmu,actual_fixed_projected_table M mu nu t]
  exact fixedContent_norm M mu nu t

end MixedBridge

end

end LTIntRelease.LTInt.P05

