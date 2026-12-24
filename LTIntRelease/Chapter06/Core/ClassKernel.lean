/- Formation and reuse of semantic structures.
In the paper: Section 6.8.
Related paper statements: Definition 650, Proposition 654. -/
import LTIntRelease.Chapter06.Core.PhysicalKernel

namespace LTIntRelease.LTInt.P05
open Finset
open scoped BigOperators RealInnerProductSpace
noncomputable section

section KernelSlack
variable {X I H K : Type*} [Fintype X] [DecidableEq X]
  [Fintype I] [DecidableEq I]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K]

-- The signed-kernel proof uses Bessel, but not linear independence.
-- This version also applies to an exact Parseval frame of class contrasts.
theorem kernel_slack_frame_bound
    (mu : X→ℝ) (h : I→X→ℝ) (hmu : ∀ x,0≤ mu x) (hmu1 : ∑ x,mu x=1)
    (hc : ∀ i,∑ x,mu x*h i x=0)
    (f : X→H) (D : X→K) (B M : ℝ) (hB : 0≤B) (hM : 0≤M)
    (hD0 : weightedMean mu D=0)
    (hD : ∑ x,mu x*‖D x‖^2=B^2)
    (hDorth : ∀ i,basisCoeff mu h D i=0)
    (hLip : ∀ x y,‖f x-f y‖≤‖D x-D y‖)
    (hK : ∀ x y,x≠y→basisKernel h x y≤M)
    (hvar : coeffEnergy mu h f≤∑ x,mu x*‖weightedCenter mu f x‖^2) :
    Real.sqrt (coeffEnergy mu h f)≤Real.sqrt (M/(1+M))*B := by
  let slack := fun x y=>‖D x-D y‖^2-‖f x-f y‖^2
  let V := ∑ x,mu x*‖weightedCenter mu f x‖^2
  let A := Real.sqrt (coeffEnergy mu h f)
  have hA0 : 0≤coeffEnergy mu h f := Finset.sum_nonneg (fun i _=>sq_nonneg _)
  have hA : A^2=coeffEnergy mu h f := Real.sq_sqrt hA0
  have hslack : ∀ x y,0≤slack x y := by
    intro x y
    dsimp [slack]
    nlinarith [hLip x y,norm_nonneg (f x-f y),norm_nonneg (D x-D y)]
  have hdiag : ∀ x,slack x x=0 := by intro x; simp [slack]
  have hcoeffD : coeffEnergy mu h D=0 := by
    unfold coeffEnergy
    change (∑ i,‖basisCoeff mu h D i‖^2)=0
    simp [hDorth]
  have hkernel : (∑ x,∑ y,mu x*mu y*basisKernel h x y*slack x y)=
      2*coeffEnergy mu h f := by
    simp only [slack,mul_sub,Finset.sum_sub_distrib]
    rw [kernel_pair_identity mu h D hc,kernel_pair_identity mu h f hc,hcoeffD]
    ring
  have hpair : (∑ x,∑ y,mu x*mu y*slack x y)=2*(B^2-V) := by
    simp only [slack,mul_sub,Finset.sum_sub_distrib]
    change pairEnergy mu D-pairEnergy mu f=_
    rw [centered_pair_variance mu D hmu1 hD0,hD,pair_energy_variance mu hmu hmu1 f]
  have hineq : (∑ x,∑ y,mu x*mu y*basisKernel h x y*slack x y)≤
      M*(∑ x,∑ y,mu x*mu y*slack x y) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro x hx
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro y hy
    by_cases he : x=y
    · subst y
      rw [hdiag]
      simp
    · have hb := mul_le_mul_of_nonneg_right (hK x y he)
        (mul_nonneg (mul_nonneg (hmu x) (hmu y)) (hslack x y))
      calc
        _ = basisKernel h x y*(mu x*mu y*slack x y) := by ring
        _ ≤ M*(mu x*mu y*slack x y) := hb
  rw [hkernel,hpair] at hineq
  have hV : A^2≤V := by
    rw [hA]
    exact hvar
  have hb : A^2≤M*(B^2-V) := by rw [hA]; linarith
  exact kernel_residual_budget A V B M (Real.sqrt_nonneg _) hB hM hV hb

end KernelSlack

section ClassFrame
variable {X S H : Type*} [Fintype X] [Fintype S] [DecidableEq S]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

def classRatio (sigma : X→S) (mu : X→ℝ) (s : S) (x : X) : ℝ :=
  if sigma x=s then (classMass sigma mu s)⁻¹ else 0

def classFrame (sigma : X→S) (mu : X→ℝ) (s : S) (x : X) : ℝ :=
  Real.sqrt (classMass sigma mu s)*(classRatio sigma mu s x-1)

theorem classRatio_expectation (sigma : X→S) (mu : X→ℝ) (s : S)
    (hm : classMass sigma mu s≠0) (f : X→H) :
    weightedMean (fun x=>mu x*classRatio sigma mu s x) f=
      classAverage sigma mu f s := by
  unfold weightedMean classAverage classSum
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro x hx
  by_cases he : sigma x=s
  · simp [classRatio,he,smul_smul,mul_comm]
  · simp [classRatio,he]

theorem classFrame_coeff (sigma : X→S) (mu : X→ℝ) (s : S)
    (hm : classMass sigma mu s≠0) (f : X→H) :
    basisCoeff mu (classFrame sigma mu) f s=
      Real.sqrt (classMass sigma mu s) •
        (classAverage sigma mu f s-weightedMean mu f) := by
  unfold basisCoeff
  calc
    _ = Real.sqrt (classMass sigma mu s) •
        (weightedMean (fun x=>mu x*classRatio sigma mu s x) f-weightedMean mu f) := by
      unfold weightedMean
      rw [smul_sub,Finset.smul_sum,Finset.smul_sum,← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro x hx
      rw [smul_smul,smul_smul,← sub_smul]
      congr 1
      unfold classFrame
      ring
    _ = _ := by rw [classRatio_expectation sigma mu s hm f]

theorem classFrame_centered (sigma : X→S) (mu : X→ℝ)
    (hmu1 : ∑ x,mu x=1) (hm : ∀ s,classMass sigma mu s≠0) :
    ∀ s,∑ x,mu x*classFrame sigma mu s x=0 := by
  intro s
  have hh := classFrame_coeff (H:=ℝ) sigma mu s (hm s) (fun _=>1)
  have ha : classAverage sigma mu (fun _ : X=>(1:ℝ)) s=1 :=
    classAverage_class_function sigma mu (fun _ : S=>(1:ℝ)) s (hm s)
  have hb : weightedMean mu (fun _ : X=>(1:ℝ))=1 := by
    simpa [weightedMean,smul_eq_mul] using hmu1
  rw [ha,hb,sub_self,smul_zero] at hh
  simpa [basisCoeff,weightedMean,smul_eq_mul] using hh

theorem classFrame_energy (sigma : X→S) (mu : X→ℝ)
    (hm : ∀ s,0<classMass sigma mu s) (f : X→H) :
    coeffEnergy mu (classFrame sigma mu) f=
      weightedRMS (classMass sigma mu)
        (weightedCenter (classMass sigma mu) (classAverage sigma mu f))^2 := by
  unfold coeffEnergy
  rw [weightedRMS_sq _ _ (fun s=>(hm s).le)]
  apply Finset.sum_congr rfl
  intro s hs
  change ‖basisCoeff mu (classFrame sigma mu) f s‖^2=_
  rw [classFrame_coeff sigma mu s (hm s).ne' f,norm_smul,Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _),mul_pow,Real.sq_sqrt (hm s).le]
  unfold weightedCenter
  rw [average_over_classes sigma mu f (fun s=>(hm s).ne')]

theorem classFrame_energy_le_variance (sigma : X→S) (mu : X→ℝ)
    (hmu : ∀ x,0≤ mu x) (hmu1 : ∑ x,mu x=1)
    (hm : ∀ s,0<classMass sigma mu s) (f : X→H) :
    coeffEnergy mu (classFrame sigma mu) f≤
      ∑ x,mu x*‖weightedCenter mu f x‖^2 := by
  let g := weightedCenter mu f
  have hzero : weightedMean mu g=0 := weighted_mean_center_zero mu hmu1 f
  have hcoeff : coeffEnergy mu (classFrame sigma mu) g=
      coeffEnergy mu (classFrame sigma mu) f := by
    unfold coeffEnergy
    apply Finset.sum_congr rfl
    intro s hs
    exact congrArg (fun z : H=>‖z‖^2) (basisCoeff_center mu
      (classFrame sigma mu) (classFrame_centered sigma mu hmu1 (fun s=>(hm s).ne')) f s)
  have hc := conditional_average_contraction sigma mu g hmu hm
  have hp := weighted_center_contraction (classMass sigma mu) (fun s=>(hm s).le)
    (by rw [classMass_total sigma mu,hmu1]) (classAverage sigma mu g)
  have he := hp.trans hc
  have hs : weightedRMS (classMass sigma mu)
      (weightedCenter (classMass sigma mu) (classAverage sigma mu g))^2≤
      weightedRMS mu g^2 := by
    nlinarith [weightedRMS_nonneg mu g,weightedRMS_nonneg (classMass sigma mu)
      (weightedCenter (classMass sigma mu) (classAverage sigma mu g))]
  rw [← classFrame_energy sigma mu hm g,hcoeff,weightedRMS_sq mu g hmu] at hs
  exact hs

theorem classRatio_class_sum (sigma : X→S) (mu : X→ℝ)
    (hm : ∀ s,classMass sigma mu s≠0) (x : X) :
    ∑ s,classMass sigma mu s*classRatio sigma mu s x=1 := by
  classical
  rw [Finset.sum_eq_single (sigma x)]
  · simp [classRatio,hm]
  · intro s hs hne
    simp [classRatio,Ne.symm hne]
  · simp

theorem classRatio_pair_sum (sigma : X→S) (mu : X→ℝ)
    (hm : ∀ s,classMass sigma mu s≠0) (x y : X) :
    (∑ s,classMass sigma mu s*classRatio sigma mu s x*classRatio sigma mu s y)=
      if sigma x=sigma y then (classMass sigma mu (sigma x))⁻¹ else 0 := by
  classical
  rw [Finset.sum_eq_single (sigma x)]
  · by_cases he : sigma x=sigma y
    · simp [classRatio,he,hm]
    · simp [classRatio,he,Ne.symm he]
  · intro s hs hne
    simp [classRatio,Ne.symm hne]
  · simp

-- Exact full class projection kernel, calculated from a redundant
-- class frame. Diagonal-only classes do not enter the maximum.
/- Paper: Proposition 654 "Simultaneous payment for two ways of reading" (Section 6.8). -/
theorem full_class_kernel_formula (sigma : X→S) (mu : X→ℝ)
    (hmu1 : ∑ x,mu x=1) (hm : ∀ s,0<classMass sigma mu s) (x y : X) :
    basisKernel (classFrame sigma mu) x y=
      (if sigma x=sigma y then (classMass sigma mu (sigma x))⁻¹ else 0)-1 := by
  classical
  unfold basisKernel
  calc
    _ = ∑ s,classMass sigma mu s*
        (classRatio sigma mu s x-1)*(classRatio sigma mu s y-1) := by
      apply Finset.sum_congr rfl
      intro s hs
      unfold classFrame
      linear_combination (classRatio sigma mu s x - 1) * (classRatio sigma mu s y - 1) * Real.sq_sqrt (hm s).le
    _ = (∑ s,classMass sigma mu s*classRatio sigma mu s x*classRatio sigma mu s y)-
        (∑ s,classMass sigma mu s*classRatio sigma mu s x)-
        (∑ s,classMass sigma mu s*classRatio sigma mu s y)+
        ∑ s,classMass sigma mu s := by
      rw [← Finset.sum_sub_distrib,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro s hs
      ring
    _ = _ := by
      rw [classRatio_pair_sum sigma mu (fun s=>(hm s).ne'),
        classRatio_class_sum sigma mu (fun s=>(hm s).ne'),
        classRatio_class_sum sigma mu (fun s=>(hm s).ne'),classMass_total sigma mu,hmu1]
      ring

theorem full_class_kernel_offdiag (sigma : X→S) (mu : X→ℝ)
    (hmu1 : ∑ x,mu x=1) (hm : ∀ s,0<classMass sigma mu s)
    (pmin : ℝ) (hp : 0<pmin) (hp1 : pmin≤1)
    (hmin : ∀ x y,x≠y→sigma x=sigma y→pmin≤classMass sigma mu (sigma x))
    (x y : X) (hne : x≠y) :
    basisKernel (classFrame sigma mu) x y≤pmin⁻¹-1 := by
  rw [full_class_kernel_formula sigma mu hmu1 hm]
  by_cases he : sigma x=sigma y
  · simp only [he,if_true]
    simpa only [he] using sub_le_sub_right ((inv_le_inv₀ (hm (sigma x)) hp).mpr (hmin x y hne he)) 1
  · simp only [he,if_false]
    have h : 0≤pmin⁻¹ := inv_nonneg.mpr hp.le
    linarith

/- Paper: Proposition 654 "Simultaneous payment for two ways of reading" (Section 6.8). -/
theorem singleton_class_kernel_offdiag (sigma : X→S) (mu : X→ℝ)
    (hmu1 : ∑ x,mu x=1) (hm : ∀ s,0<classMass sigma mu s)
    (hi : Function.Injective sigma) (x y : X) (hne : x≠y) :
    basisKernel (classFrame sigma mu) x y≤0 := by
  rw [full_class_kernel_formula sigma mu hmu1 hm]
  have he : sigma x≠sigma y := fun h=>hne (hi h)
  simp [he]

end ClassFrame

section LiftDistance
variable {X I H : Type*} [Fintype X] [Fintype I]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

-- Weighted Cauchy inequality: for b_i>0 the product of the two square
-- roots is L_i, while zero-priced ports have zero variation.
theorem physicalResidualLift_dominates (mu : X→ℝ) (hmu : ∀ x,0< mu x)
    (L : I→ℝ) (hL : ∀ i,0≤L i) (R : I→X→H)
    (x y : X) :
    (∑ i,L i*‖R i x-R i y‖)≤
      ‖physicalResidualLift mu L R x-physicalResidualLift mu L R y‖ := by
  let B := totalResidualPrice mu L R
  let b := residualPortPrice mu L R
  let w := residualPortScale mu L R
  have hb : ∀ i,0≤b i := fun i=>mul_nonneg (hL i) (weightedRMS_nonneg mu (R i))
  have hB : 0≤B := Finset.sum_nonneg (fun i _=>hb i)
  by_cases hzero : B=0
  · have hz : ∀ i,b i=0 := by
      intro i
      have hh : b i≤B := Finset.single_le_sum (fun j _=>hb j) (mem_univ i)
      rw [hzero] at hh
      exact le_antisymm hh (hb i)
    have he : (∑ i,L i*‖R i x-R i y‖)=0 :=
      Finset.sum_eq_zero (fun i _=>zero_port_price_variation mu hmu L R i (hz i) x y)
    rw [he]
    exact norm_nonneg _
  have hBpos : 0<B := lt_of_le_of_ne hB (Ne.symm hzero)
  have hw : ∀ i,0≤w i := residualPortScale_nonneg mu L R hL
  let u : I→ℝ := fun i=>Real.sqrt (b i/B)
  let v : I→ℝ := fun i=>Real.sqrt (w i)*‖R i x-R i y‖
  have hu : ∑ i,(u i)^2=1 := by
    simp_rw [show ∀ i,(u i)^2=b i/B from
      fun i=>Real.sq_sqrt (div_nonneg (hb i) hB)]
    rw [← Finset.sum_div]
    exact div_self hzero
  have hv : ∑ i,(v i)^2=‖physicalResidualLift mu L R x-physicalResidualLift mu L R y‖^2 := by
    change _=‖weightedL2 w (fun i=>R i x)-weightedL2 w (fun i=>R i y)‖^2
    rw [← weightedL2_sub]
    change _=weightedRMS w (fun i=>R i x-R i y)^2
    rw [weightedRMS_sq _ _ hw]
    apply Finset.sum_congr rfl
    intro i hi
    dsimp [v]
    rw [mul_pow,Real.sq_sqrt (hw i)]
  have huv : ∀ i,u i*v i=L i*‖R i x-R i y‖ := by
    intro i
    by_cases hbi : b i=0
    · have he := zero_port_price_variation mu hmu L R i hbi x y
      simp [u,hbi,he]
    · have hprod : (Real.sqrt (b i/B)*Real.sqrt (w i))^2=(L i)^2 := by
        rw [mul_pow,Real.sq_sqrt (div_nonneg (hb i) hB),Real.sq_sqrt (hw i)]
        change b i/B*(B*(L i)^2/b i)=(L i)^2
        field_simp [hzero,hbi] <;> ring
      have hroot : Real.sqrt (b i/B)*Real.sqrt (w i)=L i := by
        nlinarith [mul_nonneg (Real.sqrt_nonneg (b i/B)) (Real.sqrt_nonneg (w i)),hL i]
      dsimp [u,v]
      rw [← mul_assoc,hroot]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset I) u v
  simp_rw [huv] at hcs
  rw [hu,hv,one_mul] at hcs
  have hn : 0≤∑ i,L i*‖R i x-R i y‖ :=
    Finset.sum_nonneg (fun i _=>mul_nonneg (hL i) (norm_nonneg _))
  nlinarith [norm_nonneg (physicalResidualLift mu L R x-physicalResidualLift mu L R y)]

end LiftDistance

section FullClassResource
variable {X S I H K : Type*} [Fintype X] [DecidableEq X]
  [Fintype S] [DecidableEq S] [Fintype I]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K]

-- Full class-space resource inequality for a fixed value.
-- f is the fixed-value response in context Hilbert space.
/- Paper: Definition 650 "Price on a complete live boundary" (Section 6.8);
   Proposition 654 "Simultaneous payment for two ways of reading" (Section 6.8). -/
theorem full_class_resource_bound
    (sigma : X→S) (mu : X→ℝ) (hmu : ∀ x,0< mu x) (hmu1 : ∑ x,mu x=1)
    (hm : ∀ s,0<classMass sigma mu s)
    (L : I→ℝ) (hL : ∀ i,0≤L i) (R : I→X→K)
    (hR : ∀ i s,classAverage sigma mu (R i) s=0)
    (f : X→H)
    (hLip : ∀ x y,‖f x-f y‖≤∑ i,L i*‖R i x-R i y‖)
    (M : ℝ) (hM : 0≤M)
    (hK : ∀ x y,x≠y→basisKernel (classFrame sigma mu) x y≤M) :
    weightedRMS (classMass sigma mu)
      (weightedCenter (classMass sigma mu) (classAverage sigma mu f))≤
      Real.sqrt (M/(1+M))*totalResidualPrice mu L R := by
  let D := physicalResidualLift mu L R
  let h := classFrame sigma mu
  have hc := classFrame_centered sigma mu hmu1 (fun s=>(hm s).ne')
  have hr0 : ∀ i,weightedMean mu (R i)=0 :=
    fun i=>zero_class_average_mean sigma mu (R i) (fun s=>(hm s).ne') (hR i)
  have horth : ∀ i s,basisCoeff mu h (R i) s=0 := by
    intro i s
    rw [classFrame_coeff sigma mu s (hm s).ne',hR i s,hr0 i,sub_self,smul_zero]
  have hB : 0≤totalResidualPrice mu L R :=
    Finset.sum_nonneg (fun i _=>mul_nonneg (hL i) (weightedRMS_nonneg mu (R i)))
  have hb := kernel_slack_frame_bound mu h (fun x=>(hmu x).le) hmu1 hc f D
    (totalResidualPrice mu L R) M hB hM
    (physicalResidualLift_center mu L R hr0)
    (physicalResidualLift_energy mu (fun x=>(hmu x).le) L hL R)
    (physicalResidualLift_basis_zero mu h L R horth)
    (fun x y=>(hLip x y).trans (physicalResidualLift_dominates mu hmu L hL R x y))
    hK (classFrame_energy_le_variance sigma mu (fun x=>(hmu x).le) hmu1 hm f)
  rw [classFrame_energy sigma mu hm f,Real.sqrt_sq_eq_abs,
    abs_of_nonneg (weightedRMS_nonneg _ _)] at hb
  exact hb

end FullClassResource
end
end LTIntRelease.LTInt.P05
