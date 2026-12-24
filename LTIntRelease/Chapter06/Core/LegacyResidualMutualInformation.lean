/- Formation and reuse of semantic structures.
In the paper: Appendix G.4.
Related paper statements: Proposition 835. -/
import LTIntRelease.Chapter06.Core.LegacyPosteriorActualRisk

import LTIntRelease.Chapter06.Core.PartialClassTransport

namespace LTIntRelease.LTInt.P05

open Finset LTIntRelease.LTInt.P04

open scoped BigOperators

noncomputable section

section MeanTV

variable {D E : Type*} [Fintype D] [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem bounded_mean_total_variation (p q : D→ℝ) (G : D→E)
    (M : ℝ) (hM : 0≤M) (hG : ∀ d,‖G d‖≤M) :
    ‖weightedMean p G-weightedMean q G‖≤2*totalVariation p q*M := by
  unfold weightedMean
  rw [← Finset.sum_sub_distrib]
  simp_rw [← sub_smul]
  calc
    _≤∑ d,‖(p d-q d) • G d‖ := norm_sum_le _ _
    _≤∑ d,|p d-q d| *M := by
      apply Finset.sum_le_sum
      intro d _
      rw [norm_smul,Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hG d) (abs_nonneg _)
    _=_ := by rw [← Finset.sum_mul]; unfold totalVariation; ring

end MeanTV

section ActualResidual

variable {X S D C E : Type*}
  [Fintype X] [Fintype S] [DecidableEq S] [Fintype D] [DecidableEq D]
  [Fintype C] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

-- Both arguments are actual pushforwards of the same finite law.
-- sigma is the reached joint posterior R; z is the actual residual
-- state (or its exact finite-range enumeration), not a hypothetical
-- independent decoder or a separate set of weights.

def residualMutualInformation (mu : X→ℝ) (sigma : X→S) (z : X→D) : ℝ :=
  ∑ s,classMass sigma mu s*
    finiteKL (residualClassLaw mu sigma z s) (residualLaw mu z)

theorem residual_response_TV (mu : X→ℝ) (sigma : X→S) (z : X→D)
    (s : S) (G : D→E) (M : ℝ) (hM : 0≤M) (hG : ∀ d,‖G d‖≤M) :
    ‖classAverage sigma mu (fun x=>G (z x)) s-
      weightedMean mu (fun x=>G (z x))‖≤
        2*totalVariation (residualClassLaw mu sigma z s) (residualLaw mu z)*M := by
  rw [← residualClassLaw_mean mu sigma z G s,← residualLaw_mean mu z G]
  exact bounded_mean_total_variation _ _ G M hM hG

theorem residual_TV_square_average (mu : X→ℝ) (sigma : X→S) (z : X→D)
    (hm0 : ∀ x,0≤ mu x) (hm1 : ∑ x,mu x=1)
    (hm : ∀ s,0<classMass sigma mu s)
    (hz : ∀ d,0<residualLaw mu z d) :
    (∑ s,classMass sigma mu s*
      (2*totalVariation (residualClassLaw mu sigma z s) (residualLaw mu z))^2)≤
        2*residualMutualInformation mu sigma z := by
  unfold residualMutualInformation
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro s _
  have H := finite_pinsker (residualClassLaw mu sigma z s) (residualLaw mu z)
    (residualClassLaw_nonneg mu sigma z hm0 s (hm s)) hz
    (residualClassLaw_total mu sigma z s (hm s).ne') (residualLaw_total mu z hm1)
  have H' := mul_le_mul_of_nonneg_left H (hm s).le
  nlinarith only [H']

-- TV/Pinsker branch for the complete class/context projector.
-- G is the actual full residual reader on the attained changed
-- support, and the original product law mu×nu is retained.

/- Paper: Proposition 835 "Recovery of the joint distribution" (Appendix G.4). -/
theorem actual_projected_residual_MI_squared (mu : X→ℝ) (sigma : X→S) (z : X→D)
    (nu : C→ℝ) (hm0 : ∀ x,0≤ mu x) (hm1 : ∑ x,mu x=1)
    (hm : ∀ s,0<classMass sigma mu s) (hz : ∀ d,0<residualLaw mu z d)
    (hn : ∀ c,0≤nu c) (hn1 : ∑ c,nu c=1)
    (G : C→D→E) (M : C→ℝ) (hM : ∀ c,0≤M c)
    (hG : ∀ c d,‖G c d‖≤M c) :
    ‖projectedTable sigma mu nu (fun x c=>G c (z x))‖^2≤
      2*(∑ c,nu c*(M c)^2)*residualMutualInformation mu sigma z := by
  let F := fun s c=>classAverage sigma mu (fun x=>G c (z x)) s-
      weightedMean mu (fun x=>G c (z x))
  let w := fun s=>2*totalVariation (residualClassLaw mu sigma z s) (residualLaw mu z)
  let A := ∑ s,classMass sigma mu s*(w s)^2
  let B := ∑ c,nu c*(M c)^2
  have hA : 0≤A := Finset.sum_nonneg (fun s _=>mul_nonneg (hm s).le (sq_nonneg _))
  have hB : 0≤B := Finset.sum_nonneg (fun c _=>mul_nonneg (hn c) (sq_nonneg _))
  have hw (s : S) : 0≤w s := mul_nonneg (by norm_num) (totalVariation_nonneg _ _)
  have hnorm : ‖projectedTable sigma mu nu (fun x c=>G c (z x))‖≤
      Real.sqrt A*Real.sqrt B := by
    rw [projectedTable_coordinates]
    have he : (fun s=>weightedL2 nu (rawQ sigma mu nu (fun x c=>G c (z x)) s))=
        fun s=>contextCentered nu (F s) := by
      funext s
      unfold contextCentered
      apply congrArg (weightedL2 nu)
      funext c
      exact rawQ_conditional_difference sigma mu nu (fun s=>(hm s).ne') (fun x c => G c (z x)) s c
    rw [he]
    exact transport_rms_product (classMass sigma mu) nu (fun s=>(hm s).le)
      hn hn1 F w M hw hM (fun s c=>residual_response_TV mu sigma z s (G c) (M c)
        (hM c) (hG c))
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  rw [mul_pow,Real.sq_sqrt hA,Real.sq_sqrt hB] at hsq
  have hA' : A≤2*residualMutualInformation mu sigma z :=
    residual_TV_square_average mu sigma z hm0 hm1 hm hz
  have H := hsq.trans (mul_le_mul_of_nonneg_right hA' hB)
  simpa only [B,mul_assoc,mul_left_comm,mul_comm] using H

theorem actual_projected_residual_MI_bound (mu : X→ℝ) (sigma : X→S) (z : X→D)
    (nu : C→ℝ) (hm0 : ∀ x,0≤ mu x) (hm1 : ∑ x,mu x=1)
    (hm : ∀ s,0<classMass sigma mu s) (hz : ∀ d,0<residualLaw mu z d)
    (hn : ∀ c,0≤nu c) (hn1 : ∑ c,nu c=1)
    (G : C→D→E) (M : C→ℝ) (hM : ∀ c,0≤M c)
    (hG : ∀ c d,‖G c d‖≤M c) :
    ‖projectedTable sigma mu nu (fun x c=>G c (z x))‖≤
      Real.sqrt (2*(∑ c,nu c*(M c)^2)*residualMutualInformation mu sigma z) := by
  have H := actual_projected_residual_MI_squared mu sigma z nu hm0 hm1 hm hz
    hn hn1 G M hM hG
  exact Real.le_sqrt_of_sq_le H

-- Partial announced H⊆L²_0(sigma), no assumption that all residual
-- class means vanish. Same actual table as the complete projector.

/- Paper: Proposition 835 "Recovery of the joint distribution" (Appendix G.4). -/
theorem actual_partial_residual_MI_bound {I : Type*} [Fintype I] [DecidableEq I]
    (mu : X→ℝ) (sigma : X→S) (z : X→D) (nu : C→ℝ) (k : I→S→ℝ)
    (hm0 : ∀ x,0≤ mu x) (hm1 : ∑ x,mu x=1)
    (hm : ∀ s,0<classMass sigma mu s) (hz : ∀ d,0<residualLaw mu z d)
    (hn : ∀ c,0≤nu c) (hn1 : ∑ c,nu c=1)
    (hc : ∀ i,∑ s,classMass sigma mu s*k i s=0)
    (ho : ∀ i j,(∑ s,classMass sigma mu s*k i s*k j s)=if i=j then 1 else 0)
    (G : C→D→E) (M : C→ℝ) (hM : ∀ c,0≤M c)
    (hG : ∀ c d,‖G c d‖≤M c) :
    weightedRMS mu (directionalProjection mu (fun i x=>k i (sigma x)) nu
      (fun x c=>G c (z x)))≤
      Real.sqrt (2*(∑ c,nu c*(M c)^2)*residualMutualInformation mu sigma z) := by
  have H := partial_class_projection_bound sigma mu k hm0 hm hc ho
    (fun x=>contextCentered nu (fun c=>G c (z x)))
  change weightedRMS mu (directionalProjection mu (fun i x=>k i (sigma x)) nu
    (fun x c=>G c (z x)))≤‖projectedTable sigma mu nu (fun x c=>G c (z x))‖ at H
  exact H.trans (actual_projected_residual_MI_bound mu sigma z nu hm0 hm1 hm hz hn hn1 G M hM hG)

end ActualResidual

end

end LTIntRelease.LTInt.P05

