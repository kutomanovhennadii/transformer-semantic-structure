/- Formation and reuse of semantic structures.
In the paper: Section 6.7.
Related paper statements: Proposition 642. -/
import LTIntRelease.Chapter06.Core.PolynomialRegeneration
import LTIntRelease.Chapter06.Core.ActualPortResource
import Mathlib.Analysis.NormedSpace.HahnBanach.Extension

namespace LTIntRelease.LTInt.P05
open Finset Set
open scoped BigOperators RealInnerProductSpace
noncomputable section

section StarSegment
variable {E H : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]

-- M only needs radial segments, not convexity of all D.
set_option maxHeartbeats 800000 in
theorem actual_third_on_segment (D : Set E)
    (G : E→H) (DG : E→E→L[ℝ] H)
    (DDG : E→E→L[ℝ] (E→L[ℝ] H))
    (DDDG : E→E→L[ℝ] (E→L[ℝ] (E→L[ℝ] H)))
    (z r : E) (hm : ∀ t∈Icc (0:ℝ) 1,z+t • r∈D)
    (h1 : ∀ u∈D,HasFDerivAt G (DG u) u)
    (h2 : ∀ u∈D,HasFDerivAt DG (DDG u) u)
    (h3 : ∀ u∈D,HasFDerivAt DDG (DDDG u) u)
    (M : ℝ) (hM : 0≤M)
    (hb : ∀ u∈D,∀ v,‖DDDG u v v v‖≤M*‖v‖^3) :
    ‖G (z+r)-G z-DG z r-(1/2:ℝ) • DDG z r r‖≤M*‖r‖^3/6 := by
  have hd1 : ∀ t∈Icc (0:ℝ) 1,
      HasDerivAt (fun u:ℝ=>G (z+u • r)) (DG (z+t • r) r) t :=
    fun t ht=>(h1 _ (hm t ht)).comp_hasDerivAt t (affine_segment_derivative z r t)
  have hd2 : ∀ t∈Icc (0:ℝ) 1,
      HasDerivAt (fun u:ℝ=>DG (z+u • r) r) (DDG (z+t • r) r r) t := by
    intro t ht
    have h := (h2 _ (hm t ht)).comp_hasDerivAt t (affine_segment_derivative z r t)
    exact (ContinuousLinearMap.apply ℝ H r).hasFDerivAt.comp_hasDerivAt t h
  have hd3 : ∀ t∈Icc (0:ℝ) 1,
      HasDerivAt (fun u:ℝ=>DDG (z+u • r) r r) (DDDG (z+t • r) r r r) t := by
    intro t ht
    have line {V : Type _} [NormedAddCommGroup V] [NormedSpace ℝ V]
        (f : E → V) (df : E →L[ℝ] V) (hf : HasFDerivAt f df (z + t • r)) :
        HasDerivAt (fun u : ℝ => f (z + u • r)) (df r) t :=
      hf.comp_hasDerivAt t (affine_segment_derivative z r t)
    have ev {V : Type _} [NormedAddCommGroup V] [NormedSpace ℝ V]
        {f : ℝ → E →L[ℝ] V} {df : E →L[ℝ] V} (hf : HasDerivAt f df t) :
        HasDerivAt (fun u => f u r) (df r) t :=
      (ContinuousLinearMap.apply ℝ V r).hasFDerivAt.comp_hasDerivAt t hf
    have hline := line DDG (DDDG (z+t • r)) (h3 _ (hm t ht))
    have hap := ev (V := E →L[ℝ] H) hline
    exact (ContinuousLinearMap.apply ℝ H r).hasFDerivAt.comp_hasDerivAt t hap
  let y := G (z+r)-G z-DG z r-(1/2:ℝ) • DDG z r r
  obtain ⟨L,hL,hy⟩ := exists_dual_vector'' ℝ y
  have ht := scalar_third_remainder_upper
    (fun t=>L (G (z+t • r))) (fun t=>L (DG (z+t • r) r))
    (fun t=>L (DDG (z+t • r) r r)) (fun t=>L (DDDG (z+t • r) r r r))
    (M*‖r‖^3) 1 zero_le_one
    (fun t h=>L.hasFDerivAt.comp_hasDerivAt t (hd1 t h))
    (fun t h=>L.hasFDerivAt.comp_hasDerivAt t (hd2 t h))
    (fun t h=>L.hasFDerivAt.comp_hasDerivAt t (hd3 t h))
    (fun t h=>by
      let v := DDDG (z+t • r) r r r
      have hv : L v ≤ ‖L v‖ := le_abs_self _
      exact hv.trans ((L.le_opNorm v).trans
        ((mul_le_of_le_one_left (norm_nonneg v) hL).trans (hb _ (hm t h) r))))
  change ‖y‖ ≤ _
  change L y = ‖y‖ at hy
  rw [← hy]
  simpa [y,map_sub,map_smul,smul_eq_mul] using ht

end StarSegment

section ProjectionAlgebra
variable {X I C H : Type*} [Fintype X] [Fintype I] [DecidableEq I] [Fintype C]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem directionalProjection_apply (mu : X→ℝ) (h : I→X→ℝ) (nu : C→ℝ)
    (F : X→C→H) (x : X) :
    directionalProjection mu h nu F x=
      ∑ i,h i x • contextCentered nu (fun c=>basisCoeff mu h (fun y=>F y c) i) := by
  unfold directionalProjection basisProject
  simp_rw [basisCoeff_contextCenter]

theorem directionalProjection_eq_of_coefficients
    (mu : X→ℝ) (h : I→X→ℝ) (nu : C→ℝ) (F G : X→C→H)
    (he : directionalTable mu h nu F=directionalTable mu h nu G) :
    directionalProjection mu h nu F=directionalProjection mu h nu G := by
  funext x
  rw [directionalProjection_apply,directionalProjection_apply]
  apply Finset.sum_congr rfl
  intro i hi
  have hh := congrArg (fun t : PiLp 2 (fun _ : I=>PiLp 2 (fun _ : C=>H))=>t i) he
  unfold directionalTable at hh
  simp only [weightedL2_apply,Real.sqrt_one,one_smul] at hh
  rw [hh]

theorem directionalProjection_add (mu : X→ℝ) (h : I→X→ℝ) (nu : C→ℝ)
    (F G : X→C→H) :
    directionalProjection mu h nu (fun x c=>F x c+G x c)=
      fun x=>directionalProjection mu h nu F x+directionalProjection mu h nu G x := by
  funext x
  simp_rw [directionalProjection_apply]
  have hcoeff : ∀ i c,basisCoeff mu h (fun y=>F y c+G y c) i=
      basisCoeff mu h (fun y=>F y c) i+basisCoeff mu h (fun y=>G y c) i := by
    intro i c
    simp [basisCoeff,weightedMean,smul_add,Finset.sum_add_distrib]
  simp_rw [hcoeff]
  have hctx : ∀ i,contextCentered nu
      (fun c=>basisCoeff mu h (fun y=>F y c) i+basisCoeff mu h (fun y=>G y c) i)=
      contextCentered nu (fun c=>basisCoeff mu h (fun y=>F y c) i)+
        contextCentered nu (fun c=>basisCoeff mu h (fun y=>G y c) i) := by
    intro i
    exact (contextCenterMap nu).map_add _ _
  simp_rw [hctx,smul_add,Finset.sum_add_distrib]

theorem directionalProjection_smul (mu : X→ℝ) (h : I→X→ℝ) (nu : C→ℝ)
    (a : ℝ) (F : X→C→H) :
    directionalProjection mu h nu (fun x c=>a • F x c)=
      fun x=>a • directionalProjection mu h nu F x := by
  funext x
  simp_rw [directionalProjection_apply]
  have hcoeff : ∀ i c,basisCoeff mu h (fun y=>a • F y c) i=
      a • basisCoeff mu h (fun y=>F y c) i := by
    intro i c
    unfold basisCoeff weightedMean
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro y hy
    rw [smul_comm]
  simp_rw [hcoeff]
  have hctx : ∀ i,contextCentered nu (fun c=>a • basisCoeff mu h (fun y=>F y c) i)=
      a • contextCentered nu (fun c=>basisCoeff mu h (fun y=>F y c) i) :=
    fun i=>(contextCenterMap nu).map_smul a _
  simp_rw [hctx]
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [smul_comm]

theorem directionalProjection_context_contraction (mu : X→ℝ) (h : I→X→ℝ)
    (nu : C→ℝ) (hmu : ∀ x,0≤ mu x)
    (ho : ∀ i j,(∑ x,mu x*h i x*h j x)=if i=j then 1 else 0)
    (F : X→C→H) :
    weightedRMS mu (directionalProjection mu h nu F)≤
      weightedRMS mu (fun x=>contextCentered nu (F x)) := by
  let G := fun x=>contextCentered nu (F x)
  unfold directionalProjection
  rw [basisProject_norm_isometry mu h hmu ho]
  have hb := basis_energy_le_second_moment mu h hmu ho G
  change (∑ i,‖basisCoeff mu h G i‖^2)≤_ at hb
  have hs : weightedRMS (fun _ : I=>1) (basisCoeff mu h G)^2≤weightedRMS mu G^2 := by
    rw [weightedRMS_sq _ _ (fun _=>zero_le_one),weightedRMS_sq _ _ hmu]
    simpa using hb
  nlinarith [weightedRMS_nonneg (fun _ : I=>1) (basisCoeff mu h G),
    weightedRMS_nonneg mu G]

end ProjectionAlgebra

section MomentCoordinates
variable {X I C J E H : Type*} [Fintype X] [Fintype I] [DecidableEq I]
  [Fintype C] [Fintype J]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

def projectedSecondMoment (mu : X→ℝ) (h : I→X→ℝ) (r : X→E)
    (coord : E→J→ℝ) (x : X) (j k : J) : ℝ :=
  ∑ i,h i x*(∑ y,mu y*h i y*coord (r y) j*coord (r y) k)

def secondMomentRead (mu : X→ℝ) (h : I→X→ℝ) (r : X→E)
    (coord : E→J→ℝ) (b : J→E)
    (B : C→E→L[ℝ] (E→L[ℝ] H)) (x : X) (c : C) : H :=
  ∑ j,∑ k,projectedSecondMoment mu h r coord x j k • B c (b j) (b k)

theorem bilinear_coordinate_expansion (coord : E→J→ℝ) (b : J→E)
    (he : ∀ u:E,u=∑ j,coord u j • b j)
    (B : E→L[ℝ] (E→L[ℝ] H)) (r : E) :
    B r r=∑ j,∑ k,(coord r j*coord r k) • B (b j) (b k) := by
  conv_lhs => rw [he r]
  simp only [map_sum,map_smul,ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.smul_apply,Finset.smul_sum,smul_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _=> Finset.sum_congr rfl fun k _=>by rw [mul_comm]

theorem quadratic_coefficient (mu : X→ℝ) (h : I→X→ℝ) (r : X→E)
    (coord : E→J→ℝ) (b : J→E)
    (he : ∀ u:E,u=∑ j,coord u j • b j)
    (B : E→L[ℝ] (E→L[ℝ] H)) (i : I) :
    basisCoeff mu h (fun x=>B (r x) (r x)) i=
      ∑ j,∑ k,(∑ x,mu x*h i x*coord (r x) j*coord (r x) k) • B (b j) (b k) := by
  unfold basisCoeff weightedMean
  simp_rw [bilinear_coordinate_expansion coord b he B,Finset.smul_sum,smul_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k hk
  rw [Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro x hx
  congr 1
  ring

-- P_U commutes with the fixed context-dependent bilinear contraction
-- of the projected second moment. No norm on a plain Pi is used.
/- Paper: Proposition 642 "Which moments are preserved" (Section 6.7). -/
theorem quadratic_projected_moment_identity (mu : X→ℝ) (h : I→X→ℝ)
    (nu : C→ℝ) (r : X→E) (coord : E→J→ℝ) (b : J→E)
    (he : ∀ u:E,u=∑ j,coord u j • b j)
    (B : C→E→L[ℝ] (E→L[ℝ] H)) :
    directionalProjection mu h nu (fun x c=>B c (r x) (r x))=
      fun x=>contextCentered nu (secondMomentRead mu h r coord b B x) := by
  funext x
  rw [directionalProjection_apply]
  simp_rw [quadratic_coefficient mu h r coord b he]
  change (∑ i,h i x • contextCenterMap nu
    (fun c=>∑ j,∑ k,(∑ y,mu y*h i y*coord (r y) j*coord (r y) k) •
      B c (b j) (b k)))=contextCenterMap nu (secondMomentRead mu h r coord b B x)
  simp_rw [← (contextCenterMap nu).map_smul]
  rw [← map_sum (contextCenterMap nu)]
  apply congrArg (contextCenterMap nu)
  funext c
  simp only [Finset.sum_apply,Pi.smul_apply,Finset.smul_sum,smul_smul,
    secondMomentRead,projectedSecondMoment]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k hk
  rw [Finset.sum_smul]

end MomentCoordinates

section PropositionM
variable {X I C J E H : Type*}
  [Fintype X] [Fintype I] [DecidableEq I] [Fintype C] [Fintype J]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/- Paper: Proposition 642 "Which moments are preserved" (Section 6.7). -/
theorem proposition_M_projected_taylor
    (mu : X→ℝ) (h : I→X→ℝ) (nu : C→ℝ)
    (hmu : ∀ x,0≤ mu x) (hn : ∀ c,0≤nu c) (hn1 : ∑ c,nu c=1)
    (hc : ∀ i,∑ x,mu x*h i x=0)
    (ho : ∀ i j,(∑ x,mu x*h i x*h j x)=if i=j then 1 else 0)
    (r : X→E) (hr : ∀ i,weightedMean (fun x=>mu x*h i x) r=0)
    (coord : E→J→ℝ) (b : J→E) (he : ∀ u:E,u=∑ j,coord u j • b j)
    (D : Set E) (z : E) (hseg : ∀ x t,t∈Icc (0:ℝ) 1→z+t • r x∈D)
    (G : C→E→H) (DG : C→E→E→L[ℝ] H)
    (DDG : C→E→E→L[ℝ] (E→L[ℝ] H))
    (DDDG : C→E→E→L[ℝ] (E→L[ℝ] (E→L[ℝ] H)))
    (h1 : ∀ c u,u∈D→HasFDerivAt (G c) (DG c u) u)
    (h2 : ∀ c u,u∈D→HasFDerivAt (DG c) (DDG c u) u)
    (h3 : ∀ c u,u∈D→HasFDerivAt (DDG c) (DDDG c u) u)
    (K : C→ℝ) (hK : ∀ c,0≤K c)
    (hbound : ∀ c u,u∈D→∀ v,‖DDDG c u v v v‖≤K c*‖v‖^3)
    (F : X→C→H) (hF : ∀ x c,F x c=G c (z+r x)) :
    ∃ rem : X→C→H,
      (∀ x c,‖rem x c‖≤K c*‖r x‖^3/6) ∧
      (∀ x,directionalProjection mu h nu F x=
        (1/2:ℝ) • contextCentered nu (secondMomentRead mu h r coord b
          (fun c=>DDG c z) x)+directionalProjection mu h nu rem x) ∧
      weightedRMS mu (directionalProjection mu h nu F)≤
        (1/2:ℝ)*weightedRMS mu (fun x=>contextCentered nu
          (secondMomentRead mu h r coord b (fun c=>DDG c z) x))+
        Real.sqrt (∑ c,nu c*(K c)^2)*Real.sqrt (∑ x,mu x*‖r x‖^6)/6 := by
  classical
  let Q := fun x c=>DDG c z (r x) (r x)
  let rem := fun x c=>F x c-G c z-DG c z (r x)-(1/2:ℝ) • Q x c
  have hrem : ∀ x c,‖rem x c‖≤K c*‖r x‖^3/6 := by
    intro x c
    dsimp [rem,Q]
    rw [hF x c]
    exact actual_third_on_segment D (G c) (DG c) (DDG c) (DDDG c)
      z (r x) (hseg x) (h1 c) (h2 c) (h3 c) (K c) (hK c) (hbound c)
  let R := fun x c=>(1/2:ℝ) • Q x c+rem x c
  have hcancel : directionalTable mu h nu F=directionalTable mu h nu R :=
    directional_affine_common_cancel mu h nu hn1 hc r hr (fun c=>G c z)
      (fun c=>(DG c z).toLinearMap) (fun _=>0) F R
      (fun x c=>by dsimp [R,rem,Q]; abel)
  have hproj := directionalProjection_eq_of_coefficients mu h nu F R hcancel
  have heq : directionalProjection mu h nu F=
      fun x=>(1/2:ℝ) • contextCentered nu (secondMomentRead mu h r coord b
        (fun c=>DDG c z) x)+directionalProjection mu h nu rem x := by
    rw [hproj]
    change directionalProjection mu h nu (fun x c=>(1/2:ℝ) • Q x c+rem x c)=_
    rw [directionalProjection_add,directionalProjection_smul]
    rw [show directionalProjection mu h nu Q=fun x=>contextCentered nu
      (secondMomentRead mu h r coord b (fun c=>DDG c z) x) from
      quadratic_projected_moment_identity mu h nu r coord b he (fun c=>DDG c z)]
  refine ⟨rem,hrem,fun x=>congrFun heq x,?_⟩
  rw [heq]
  apply (weightedRMS_triangle mu _ _).trans
  rw [weightedRMS_const_smul,abs_of_nonneg (by norm_num : 0≤(1/2:ℝ))]
  apply add_le_add_left
  apply (directionalProjection_context_contraction mu h nu hmu ho rem).trans
  have hb := transport_rms_product mu nu hmu hn hn1 rem
    (fun x=>‖r x‖^3/6) K (fun x=>by positivity) hK
    (fun x c=>by have hh := hrem x c; convert hh using 1 <;> ring)
  have hfactor : Real.sqrt (∑ x,mu x*(‖r x‖^3/6)^2)=
      Real.sqrt (∑ x,mu x*‖r x‖^6)/6 := by
    have hh : (∑ x,mu x*(‖r x‖^3/6)^2)=(∑ x,mu x*‖r x‖^6)/36 := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro x hx
      ring
    rw [hh,Real.sqrt_div (Finset.sum_nonneg (fun x _=>mul_nonneg (hmu x) (by positivity)))]
    norm_num
  rw [hfactor] at hb
  convert hb using 1 <;> ring

end PropositionM
end
end LTIntRelease.LTInt.P05
