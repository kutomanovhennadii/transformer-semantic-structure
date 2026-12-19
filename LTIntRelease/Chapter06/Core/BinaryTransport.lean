/- Formation and reuse of semantic structures. -/
/- Formation and reuse of semantic structures. -/
/- Formation and reuse of semantic structures. -/
import LTIntRelease.Chapter06.Core.PartialClassTransport

namespace LTIntRelease.LTInt.P05
open Finset
open scoped BigOperators RealInnerProductSpace
noncomputable section

section KRScale
variable {D E : Type*} [Fintype D] [DecidableEq D] [Nonempty D] [PseudoMetricSpace E]

theorem finite_KR_weak (p q : D→ℝ) (e : D→E)
    (c : FiniteCoupling p q) (phi : D→ℝ)
    (h : ∀ i j,|phi i-phi j|≤dist (e i) (e j)) :
    (∑ i,(p i-q i)*phi i)≤finiteW1 p q e e := by
  have hh := transport_dual_weak p q e e c phi (fun i=>-phi i)
    (fun i j=>by
      simpa only [sub_eq_add_neg] using (le_abs_self (phi i-phi j)).trans (h i j))
  simp only [sub_mul,Finset.sum_sub_distrib]
  simpa [dualObjective,sub_mul,Finset.sum_sub_distrib,mul_neg,
    Finset.sum_neg_distrib,sub_eq_add_neg] using hh

-- The transport distance is determined by the difference of measures.
-- Scale by a≥0, including a=0. No equality of individual masses needed
-- between the first and second transport problems.
theorem finiteW1_scaled_difference
    (p q p' q' : D→ℝ) (e : D→E)
    (hp : ∀ d,0≤p d) (hq : ∀ d,0≤q d)
    (hp' : ∀ d,0≤p' d) (hq' : ∀ d,0≤q' d)
    (c : FiniteCoupling p q) (c' : FiniteCoupling p' q')
    (a : ℝ) (ha : 0≤a) (he : ∀ d,p' d-q' d=a*(p d-q d)) :
    finiteW1 p' q' e e=a*finiteW1 p q e e := by
  obtain ⟨phi,hphi,hv⟩ := finite_KR_attained p q e hp hq c
  obtain ⟨psi,hpsi,hv'⟩ := finite_KR_attained p' q' e hp' hq' c'
  have hsum : ∀ f : D→ℝ,(∑ d,(p' d-q' d)*f d)=a*(∑ d,(p d-q d)*f d) := by
    intro f
    simp_rw [he,mul_assoc]
    rw [Finset.mul_sum]
  apply le_antisymm
  · rw [← hv',hsum]
    exact mul_le_mul_of_nonneg_left (finite_KR_weak p q e c psi hpsi) ha
  · have hh := finite_KR_weak p' q' e c' phi hphi
    rwa [hsum,hv] at hh

theorem finiteW1_symmetric (p q : D→ℝ) (e : D→E)
    (c : FiniteCoupling p q) :
    finiteW1 q p e e=finiteW1 p q e e := by
  let swap : FiniteCoupling q p :=
    { mass := fun j i=>c.mass i j
      nonneg := fun j i=>c.nonneg i j
      left := c.right
      right := c.left }
  have hswap : ∀ (d : FiniteCoupling p q) (d' : FiniteCoupling q p),
      (∀ i j,d.mass i j=d'.mass j i)→couplingCost d e e=couplingCost d' e e := by
    intro d d' hh
    unfold couplingCost
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j hj
    apply Finset.sum_congr rfl
    intro i hi
    rw [hh i j,dist_comm]
  unfold finiteW1
  apply le_antisymm
  · refine le_csInf ?_ ?_
    · exact ⟨_,⟨c,rfl⟩⟩
    rintro _ ⟨d,rfl⟩
    let d' : FiniteCoupling q p :=
      {mass := fun j i=>d.mass i j,nonneg := fun j i=>d.nonneg i j,
        left := d.right,right := d.left}
    dsimp only
    rw [hswap d d' (fun _ _=>rfl)]
    exact coupling_cost_above_inf q p e e d'
  · refine le_csInf ?_ ?_
    · exact ⟨_,⟨swap,rfl⟩⟩
    rintro _ ⟨d',rfl⟩
    let d : FiniteCoupling p q :=
      {mass := fun i j=>d'.mass j i,nonneg := fun i j=>d'.nonneg j i,
        left := d'.right,right := d'.left}
    dsimp only
    rw [← hswap d d' (fun _ _=>rfl)]
    exact coupling_cost_above_inf p q e e d

theorem signedKR_scaled_law_difference
    (p q eta : D→ℝ) (e : D→E)
    (hp : ∀ d,0≤p d) (hq : ∀ d,0≤q d)
    (c : FiniteCoupling p q) (hz : ∑ d,eta d=0)
    (a : ℝ) (ha : 0≤a) (he : ∀ d,eta d=a*(p d-q d)) :
    signedKR eta e=a*finiteW1 p q e e := by
  unfold signedKR
  apply finiteW1_scaled_difference p q (signedPos eta) (signedNeg eta)
    e hp hq (fun _=>le_max_right _ _) (fun _=>le_max_right _ _)
    c (signedCoupling eta hz) a ha
  intro d
  rw [signed_parts_difference,he d]

end KRScale

section Binary
variable {X D E : Type*} [Fintype X] [Fintype D] [DecidableEq D]
  [Nonempty D] [PseudoMetricSpace E]

theorem binary_residual_law (mu : X→ℝ) (sigma : X→Bool) (R : X→D)
    (hm : ∀ s,classMass sigma mu s≠0) (hmu1 : ∑ x,mu x=1) :
    ∀ d,residualLaw mu R d=
      classMass sigma mu true*residualClassLaw mu sigma R true d+
      (1-classMass sigma mu true)*residualClassLaw mu sigma R false d := by
  have hs : classMass sigma mu true+classMass sigma mu false=1 := by
    have ht := (classMass_total sigma mu).trans hmu1
    simpa [Fintype.univ_bool] using ht
  intro d
  have h := residualLaw_mixture mu sigma R hm d
  have h' : classMass sigma mu true*residualClassLaw mu sigma R true d+
      classMass sigma mu false*residualClassLaw mu sigma R false d=
      residualLaw mu R d := by simpa [Fintype.univ_bool] using h
  rw [show 1-classMass sigma mu true=classMass sigma mu false by linarith]
  exact h'.symm

-- X3: the RMS of the two conditional-to-mixture distances is exactly
-- sqrt(p(1-p)) times the distance between the two conditional laws.
theorem binary_conditional_W1_rms (mu : X→ℝ) (sigma : X→Bool) (R : X→D)
    (e : D→E) (hmu : ∀ x,0≤ mu x) (hmu1 : ∑ x,mu x=1)
    (hm : ∀ s,0<classMass sigma mu s) :
    Real.sqrt (∑ s,classMass sigma mu s*(conditionalW1 mu sigma R e s)^2)=
      Real.sqrt (classMass sigma mu true*(1-classMass sigma mu true))*
      finiteW1 (residualClassLaw mu sigma R true) (residualClassLaw mu sigma R false) e e := by
  let p := classMass sigma mu true
  let q := classMass sigma mu false
  let P := residualClassLaw mu sigma R true
  let Q := residualClassLaw mu sigma R false
  let M := residualLaw mu R
  have hs : p+q=1 := by
    simpa [p,q,Fintype.univ_bool] using (classMass_total sigma mu).trans hmu1
  have hp : 0<p := hm true
  have hq : 0<q := hm false
  have hqp : q=1-p := by linarith
  have hP : ∀ d,0≤P d := residualClassLaw_nonneg mu sigma R hmu true hp
  have hQ : ∀ d,0≤Q d := residualClassLaw_nonneg mu sigma R hmu false hq
  have hM : ∀ d,0≤M d := residualLaw_nonneg mu R hmu
  have hP1 : ∑ d,P d=1 := residualClassLaw_total mu sigma R true hp.ne'
  have hQ1 : ∑ d,Q d=1 := residualClassLaw_total mu sigma R false hq.ne'
  have hM1 : ∑ d,M d=1 := residualLaw_total mu R hmu1
  let c := productCoupling P Q hP hQ hP1 hQ1
  let w := finiteW1 P Q e e
  have hw : 0≤w := finiteW1_nonneg P Q e e c
  have hmix : ∀ d,M d=p*P d+q*Q d := by
    intro d
    rw [hqp]
    exact binary_residual_law mu sigma R (fun s=>(hm s).ne') hmu1 d
  have ht : conditionalW1 mu sigma R e true=q*w := by
    change finiteW1 P M e e=q*finiteW1 P Q e e
    apply finiteW1_scaled_difference P Q P M e hP hQ hP hM c
      (productCoupling P M hP hM hP1 hM1) q hq.le
    intro d
    rw [hmix,hqp]
    ring
  have hf : conditionalW1 mu sigma R e false=p*w := by
    change finiteW1 Q M e e=p*finiteW1 P Q e e
    rw [← finiteW1_symmetric P Q e c]
    apply finiteW1_scaled_difference Q P Q M e hQ hP hQ hM
      (productCoupling Q P hQ hP hQ1 hP1)
      (productCoupling Q M hQ hM hQ1 hM1) p hp.le
    intro d
    rw [hmix,hqp]
    ring
  have he : (∑ s,classMass sigma mu s*(conditionalW1 mu sigma R e s)^2)=p*q*w^2 := by
    simp only [Fintype.univ_bool,Finset.sum_insert,Finset.mem_singleton,
      Bool.true_eq_false,not_false_eq_true,Finset.sum_singleton,ht,hf]
    change p*(q*w)^2+q*(p*w)^2=p*q*w^2
    rw [hqp]
    ring
  rw [he,Real.sqrt_mul (mul_nonneg hp.le hq.le),Real.sqrt_sq hw,hqp]

end Binary
end
end LTIntRelease.LTInt.P05
