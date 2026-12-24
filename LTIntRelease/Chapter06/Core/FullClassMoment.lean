/- Formation and reuse of semantic structures.
In the paper: Section 6.7; Appendix G.4.
Related paper statements: Theorem 639, Proposition 642, Proposition 835, Remark 836. -/
import LTIntRelease.Chapter06.Core.MomentRegeneration

namespace LTIntRelease.LTInt.P05
open Finset Set
open scoped BigOperators RealInnerProductSpace
noncomputable section

section FullClassMoments
variable {X S I J E : Type*} [Fintype X] [Fintype S] [DecidableEq S]
  [Fintype I] [DecidableEq I] [Fintype J]

-- The full centered class space is not merely any subspace of it.
-- hspan is the defining completeness of the chosen centered basis.
theorem full_class_scalar_projection
    (sigma : X→S) (mu : X→ℝ) (k : I→S→ℝ)
    (hp1 : ∑ s,classMass sigma mu s=1)
    (hm : ∀ s,classMass sigma mu s≠0)
    (hc : ∀ i,∑ s,classMass sigma mu s*k i s=0)
    (ho : ∀ i j,(∑ s,classMass sigma mu s*k i s*k j s)=if i=j then 1 else 0)
    (hspan : ∀ v : S→ℝ,(∑ s,classMass sigma mu s*v s=0)→
      ∃ a : I→ℝ,v=basisSynthesis k a)
    (F : X→ℝ) (x : X) :
    basisProject mu (fun i y=>k i (sigma y)) F x=
      classAverage sigma mu F (sigma x)-weightedMean mu F := by
  let p := classMass sigma mu
  let g := classAverage sigma mu F
  let v := weightedCenter p g
  have hv : ∑ s,p s*v s=0 := by
    simpa [weightedMean,smul_eq_mul,v] using weighted_mean_center_zero p hp1 g
  have he := scalar_span_expansion p k ho v (hspan v hv)
  have hcoeff : basisCoeff p k v=basisCoeff p k g := by
    funext i
    unfold basisCoeff
    change weightedMean (fun s=>p s*k i s) (fun s=>g s-weightedMean p g)=
      weightedMean (fun s=>p s*k i s) g
    unfold weightedMean
    simp only [smul_sub,Finset.sum_sub_distrib,← Finset.sum_smul,p,hc i,zero_smul,sub_zero]
  calc
    _ = basisSynthesis k (basisCoeff p k g) (sigma x) := by
      unfold basisProject basisSynthesis
      apply Finset.sum_congr rfl
      intro i hi
      rw [lifted_class_coefficient sigma mu k hm F i]
    _ = v (sigma x) := by
      rw [← hcoeff]
      exact (congrFun he (sigma x)).symm
    _ = _ := by
      change g (sigma x)-weightedMean p g=_
      rw [average_over_classes sigma mu F hm]

theorem projectedSecondMoment_full_class
    (sigma : X→S) (mu : X→ℝ) (k : I→S→ℝ)
    (hp1 : ∑ s,classMass sigma mu s=1)
    (hm : ∀ s,classMass sigma mu s≠0)
    (hc : ∀ i,∑ s,classMass sigma mu s*k i s=0)
    (ho : ∀ i j,(∑ s,classMass sigma mu s*k i s*k j s)=if i=j then 1 else 0)
    (hspan : ∀ v : S→ℝ,(∑ s,classMass sigma mu s*v s=0)→
      ∃ a : I→ℝ,v=basisSynthesis k a)
    (r : X→E) (coord : E→J→ℝ) (x : X) (j l : J) :
    projectedSecondMoment mu (fun i y=>k i (sigma y)) r coord x j l=
      classAverage sigma mu (fun y=>coord (r y) j*coord (r y) l) (sigma x)-
        weightedMean mu (fun y=>coord (r y) j*coord (r y) l) := by
  have hh := full_class_scalar_projection sigma mu k hp1 hm hc ho hspan
    (fun y=>coord (r y) j*coord (r y) l) x
  simpa only [projectedSecondMoment,basisProject,basisCoeff,weightedMean,
    smul_eq_mul,mul_assoc] using hh

def conditionalCovarianceCoord (sigma : X→S) (mu : X→ℝ)
    (r : X→E) (coord : E→J→ℝ) (s : S) (j l : J) : ℝ :=
  classAverage sigma mu (fun y=>
    (coord (r y) j-classAverage sigma mu (fun z=>coord (r z) j) s)*
    (coord (r y) l-classAverage sigma mu (fun z=>coord (r z) l) s)) s

def globalCovarianceCoord (mu : X→ℝ)
    (r : X→E) (coord : E→J→ℝ) (j l : J) : ℝ :=
  weightedMean mu (fun y=>
    (coord (r y) j-weightedMean mu (fun z=>coord (r z) j))*
    (coord (r y) l-weightedMean mu (fun z=>coord (r z) l)))

/- Paper: Proposition 642 "Which moments are preserved" (Section 6.7). -/
theorem full_class_covariance_identity
    (sigma : X→S) (mu : X→ℝ) (k : I→S→ℝ)
    (hp1 : ∑ s,classMass sigma mu s=1)
    (hm : ∀ s,classMass sigma mu s≠0)
    (hc : ∀ i,∑ s,classMass sigma mu s*k i s=0)
    (ho : ∀ i j,(∑ s,classMass sigma mu s*k i s*k j s)=if i=j then 1 else 0)
    (hspan : ∀ v : S→ℝ,(∑ s,classMass sigma mu s*v s=0)→
      ∃ a : I→ℝ,v=basisSynthesis k a)
    (r : X→E) (coord : E→J→ℝ)
    (hr : ∀ s j,classAverage sigma mu (fun y=>coord (r y) j) s=0)
    (x : X) (j l : J) :
    projectedSecondMoment mu (fun i y=>k i (sigma y)) r coord x j l=
      conditionalCovarianceCoord sigma mu r coord (sigma x) j l-
        globalCovarianceCoord mu r coord j l := by
  have hg : ∀ j,weightedMean mu (fun y=>coord (r y) j)=0 := by
    intro a
    rw [← average_over_classes sigma mu (fun y=>coord (r y) a) hm]
    unfold weightedMean
    simp [hr]
  rw [projectedSecondMoment_full_class sigma mu k hp1 hm hc ho hspan]
  simp [conditionalCovarianceCoord,globalCovarianceCoord,hr,hg]

end FullClassMoments

section T156Table
-- Bool encodes exactly the two signs; independent uniform draws of
-- class s, shape t and context c. This is the original abstract table,
-- not a construction of a physical attention head or transformer.
def t156Sign (s : Bool) : ℝ := if s then 1 else -1
def t156Scale (s : Bool) : ℝ := if s then 2 else 1
def t156Posterior (s : Bool) : ℝ := 1/2+t156Sign s/4
def t156NaturalState (s t : Bool) : ℝ×ℝ :=
  (t156Posterior s,t156Sign t*t156Scale s)
def t156DeletedState (s t : Bool) : ℝ×ℝ :=
  (1/2,t156Sign t*t156Scale s)
def t156Read (a : ℝ) (c : Bool) (z : ℝ×ℝ) : ℝ :=
  t156Sign c*((1-a)*4*(z.1-1/2)+a*(2*z.2^2-5)/3)
def t156Avg (f : Bool→ℝ) : ℝ := (f false+f true)/2
def t156ResidualCoord (s t j : Bool) : ℝ :=
  if j then t156Sign t*t156Scale s else 0
def t156Score (F : Bool→Bool→Bool→ℝ) : ℝ :=
  t156Avg (fun s=>t156Avg (fun t=>t156Avg (fun c=>t156Sign s*t156Sign c*F s t c)))

theorem t156_posterior_positive (s : Bool) :
    0<t156Posterior s ∧ t156Posterior s<1 := by
  cases s <;> norm_num [t156Posterior,t156Sign]

/- Paper: Proposition 835 "Recovery of the joint distribution" (Appendix G.4). -/
theorem t156_deleted_class_mean (s j : Bool) :
    t156Avg (fun t=>t156ResidualCoord s t j)=0 := by
  cases s <;> cases j <;> norm_num [t156Avg,t156ResidualCoord,t156Sign,t156Scale]

/- Paper: Proposition 835 "Recovery of the joint distribution" (Appendix G.4). -/
theorem t156_covariance_contrast (s j l : Bool) :
    t156Avg (fun t=>t156ResidualCoord s t j*t156ResidualCoord s t l)-
      t156Avg (fun u=>t156Avg (fun t=>t156ResidualCoord u t j*t156ResidualCoord u t l))=
        if j && l then (3/2:ℝ)*t156Sign s else 0 := by
  cases s <;> cases j <;> cases l <;>
    norm_num [t156Avg,t156ResidualCoord,t156Sign,t156Scale]

/- Paper: Proposition 835 "Recovery of the joint distribution" (Appendix G.4);
   Remark 836 "Exact prediction with different remainders" (Appendix G.4). -/
theorem t156_natural_response (a : ℝ) (s t c : Bool) :
    t156Read a c (t156NaturalState s t)=t156Sign c*t156Sign s := by
  cases s <;> cases t <;> cases c <;>
    norm_num [t156Read,t156NaturalState,t156Posterior,t156Sign,t156Scale] <;> ring

/- Paper: Proposition 835 "Recovery of the joint distribution" (Appendix G.4);
   Remark 836 "Exact prediction with different remainders" (Appendix G.4). -/
theorem t156_deleted_response (a : ℝ) (s t c : Bool) :
    t156Read a c (t156DeletedState s t)=a*t156Sign c*t156Sign s := by
  cases s <;> cases t <;> cases c <;>
    norm_num [t156Read,t156DeletedState,t156Sign,t156Scale] <;> ring

/- Paper: Proposition 835 "Recovery of the joint distribution" (Appendix G.4). -/
theorem t156_hessian_contraction (a : ℝ) (s c : Bool) :
    (1/2:ℝ)*((4*a/3)*t156Sign c)*((3/2)*t156Sign s)=
      a*t156Sign c*t156Sign s := by ring

/- Paper: Theorem 639 "Repeated recognition after deletion" (Section 6.7);
   Proposition 835 "Recovery of the joint distribution" (Appendix G.4);
   Remark 836 "Exact prediction with different remainders" (Appendix G.4). -/
theorem t156_directional_scores (a : ℝ) :
    t156Score (fun s t c=>t156Read a c (t156NaturalState s t))=1 ∧
    t156Score (fun s t c=>t156Read a c (t156DeletedState s t))=a := by
  constructor
  · simp_rw [t156_natural_response]
    norm_num [t156Score,t156Avg,t156Sign]
  · simp_rw [t156_deleted_response]
    norm_num [t156Score,t156Avg,t156Sign] <;> ring

/- Paper: Theorem 639 "Repeated recognition after deletion" (Section 6.7);
   Proposition 835 "Recovery of the joint distribution" (Appendix G.4);
   Remark 836 "Exact prediction with different remainders" (Appendix G.4). -/
theorem t156_three_signs :
    (0:ℝ)<t156Score (fun s t c=>t156Read 0 c (t156NaturalState s t))-
      t156Score (fun s t c=>t156Read 0 c (t156DeletedState s t)) ∧
    t156Score (fun s t c=>t156Read 1 c (t156NaturalState s t))-
      t156Score (fun s t c=>t156Read 1 c (t156DeletedState s t))=0 ∧
    t156Score (fun s t c=>t156Read 2 c (t156NaturalState s t))-
      t156Score (fun s t c=>t156Read 2 c (t156DeletedState s t))<0 := by
  rw [(t156_directional_scores 0).1,(t156_directional_scores 0).2,
      (t156_directional_scores 1).1,(t156_directional_scores 1).2,
      (t156_directional_scores 2).1,(t156_directional_scores 2).2]
  norm_num

end T156Table
end
end LTIntRelease.LTInt.P05
