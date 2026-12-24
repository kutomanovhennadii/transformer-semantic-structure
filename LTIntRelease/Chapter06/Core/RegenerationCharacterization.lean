/- Formation and reuse of semantic structures.
In the paper: Section 6.7.
Related paper statements: Theorem 643. -/
import LTIntRelease.Chapter06.Core.ActualDirectedOmega

namespace LTIntRelease.LTInt.P05
open Finset Set
open scoped BigOperators RealInnerProductSpace
noncomputable section

section ContextContrast
variable {C : Type*} [Fintype C] [DecidableEq C]

def normalizedIndicator (nu : C→ℝ) (c0 : C) (c : C) : ℝ :=
  ((if c=c0 then 1 else 0)-nu c0)/Real.sqrt (nu c0*(1-nu c0))

theorem centered_indicator_mean_zero (nu : C→ℝ) (hn1 : ∑ c,nu c=1)
    (c0 : C) : ∑ c,nu c*((if c=c0 then (1:ℝ) else 0)-nu c0)=0 := by
  simp_rw [mul_sub,Finset.sum_sub_distrib,mul_ite,mul_one,mul_zero]
  rw [Finset.sum_ite_eq',if_pos (Finset.mem_univ c0),← Finset.sum_mul,hn1,one_mul,sub_self]

theorem normalizedIndicator_moments (nu : C→ℝ) (hn1 : ∑ c,nu c=1)
    (c0 : C) (hp : 0<nu c0) (hq : nu c0<1) :
    (∑ c,nu c*normalizedIndicator nu c0 c)=0 ∧
    (∑ c,nu c*(normalizedIndicator nu c0 c)^2)=1 := by
  let v := nu c0*(1-nu c0)
  have hv : 0<v := mul_pos hp (sub_pos.mpr hq)
  constructor
  · unfold normalizedIndicator
    simp_rw [← mul_div_assoc,← Finset.sum_div,centered_indicator_mean_zero nu hn1 c0]
    simp
  · unfold normalizedIndicator
    simp_rw [div_pow,← mul_div_assoc]
    rw [← Finset.sum_div,centered_indicator_norm_sq nu hn1 c0,Real.sq_sqrt hv.le]
    exact div_self hv.ne'

theorem context_unit_contrast_exists (nu : C→ℝ) (hn : ∀ c,0≤nu c)
    (hn1 : ∑ c,nu c=1) (c0 c1 : C) (hd : c0≠c1)
    (h0 : 0<nu c0) (h1 : 0<nu c1) :
    ∃ t : C→ℝ,(∑ c,nu c*t c)=0 ∧ (∑ c,nu c*(t c)^2)=1 := by
  have hh : nu c0+nu c1≤1 := by
    rw [← hn1]
    calc
      _ = ∑ c∈({c0,c1}:Finset C),nu c := by simp [hd]
      _ ≤ ∑ c,nu c := Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.subset_univ _) (fun c _ _=>hn c)
  exact ⟨normalizedIndicator nu c0,normalizedIndicator_moments nu hn1 c0 h0 (by linarith)⟩

end ContextContrast

section ScalarTests
variable {X I C D : Type*} [Fintype X] [Fintype I] [DecidableEq I]
  [Fintype C] [Fintype D] [DecidableEq D]

theorem context_scalar_rank_one_energy (nu t : C→ℝ)
    (hn : ∀ c,0≤nu c) (ht0 : ∑ c,nu c*t c=0)
    (ht1 : ∑ c,nu c*(t c)^2=1) (a : ℝ) :
    ‖contextCentered nu (fun c=>a*t c)‖^2=a^2 := by
  have hm : weightedMean nu (fun c=>a*t c)=0 := by
    unfold weightedMean
    simp only [smul_eq_mul]
    calc
      _ = a*(∑ c,nu c*t c) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro c hc
        ring
      _ = _ := by rw [ht0,mul_zero]
  unfold contextCentered weightedCenter
  rw [hm]
  simp only [sub_zero]
  change weightedRMS nu (fun c=>a*t c)^2=a^2
  rw [weightedRMS_sq _ _ hn]
  calc
    _ = a^2*(∑ c,nu c*(t c)^2) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro c hc
      rw [Real.norm_eq_abs,sq_abs,mul_pow]
      ring
    _ = _ := by rw [ht1,mul_one]

theorem directional_scalar_test_energy (mu : X→ℝ) (h : I→X→ℝ) (nu t : C→ℝ)
    (hn : ∀ c,0≤nu c) (ht0 : ∑ c,nu c*t c=0)
    (ht1 : ∑ c,nu c*(t c)^2=1) (R : X→D) (phi : D→ℝ) :
    ‖directionalTable mu h nu (fun x c=>t c*phi (R x))‖^2=
      ∑ i,(∑ d,residualDirection mu (h i) R d*phi d)^2 := by
  let a := fun i=>∑ d,residualDirection mu (h i) R d*phi d
  have ha : ∀ i c,basisCoeff mu h (fun x=>t c*phi (R x)) i=a i*t c := by
    intro i c
    rw [residualDirection_coefficient mu h R (fun d=>t c*phi d) i]
    unfold weightedMean
    simp only [smul_eq_mul]
    dsimp [a]
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro d hd
    ring
  unfold directionalTable
  change weightedRMS (fun _ : I=>1)
    (fun i=>contextCentered nu (fun c=>basisCoeff mu h (fun x=>t c*phi (R x)) i))^2=_
  rw [weightedRMS_sq _ _ (fun _=>zero_le_one)]
  simp_rw [ha,context_scalar_rank_one_energy nu t hn ht0 ht1,one_mul]
  rfl

-- X for an arbitrary fixed subspace, using an actual nontrivial
-- context contrast. Necessity is not asserted for one fixed reader.
/- Paper: Theorem 643 "When no continuation distinguishes the classes" (Section 6.7). -/
theorem X_directional_characterization
    (mu : X→ℝ) (h : I→X→ℝ) (nu t : C→ℝ)
    (hmu : ∀ x,0≤ mu x)
    (ho : ∀ i j,(∑ x,mu x*h i x*h j x)=if i=j then 1 else 0)
    (hn : ∀ c,0≤nu c) (ht0 : ∑ c,nu c*t c=0)
    (ht1 : ∑ c,nu c*(t c)^2=1) (R : X→D) :
    (∀ G : C→D→ℝ,
      weightedRMS mu (directionalProjection mu h nu (fun x c=>G c (R x)))=0) ↔
      (∀ i,residualDirection mu (h i) R=0) := by
  constructor
  · intro hz i
    funext d
    let phi : D→ℝ := fun u=>if u=d then 1 else 0
    have hh := hz (fun c u=>t c*phi u)
    rw [directionalProjection_norm mu h nu hmu ho] at hh
    have he := directional_scalar_test_energy mu h nu t hn ht0 ht1 R phi
    rw [hh,zero_pow (by decide : (2:ℕ)≠0)] at he
    have hi : (∑ u,residualDirection mu (h i) R u*phi u)^2≤
        ∑ j,(∑ u,residualDirection mu (h j) R u*phi u)^2 :=
      Finset.single_le_sum (fun j _=>sq_nonneg (∑ u,residualDirection mu (h j) R u*phi u)) (Finset.mem_univ i)
    rw [← he] at hi
    have hzero : (∑ u,residualDirection mu (h i) R u*phi u)=0 := by nlinarith
    simpa [phi,mul_ite] using hzero
  · intro hz G
    rw [directionalProjection_norm mu h nu hmu ho]
    have hc : ∀ i c,basisCoeff mu h (fun x=>G c (R x)) i=0 := by
      intro i c
      rw [residualDirection_coefficient,hz i]
      simp [weightedMean]
    unfold directionalTable
    simp_rw [hc]
    have he : (fun i : I=>contextCentered nu (fun _ : C=>(0:ℝ)))=0 := by
      funext i
      ext c
      simp [contextCentered,weightedCenter,weightedMean,weightedL2_apply]
    rw [he]
    rw [norm_eq_zero]
    ext i c
    simp [weightedL2_apply]

end ScalarTests

section FullX
variable {X S D : Type*} [Fintype X] [Fintype S] [DecidableEq S]
  [Fintype D] [DecidableEq D]

theorem residualDirection_class_formula (mu : X→ℝ) (sigma : X→S) (R : X→D)
    (hm : ∀ s,classMass sigma mu s≠0) (f : S→ℝ) (d : D) :
    residualDirection mu (fun x=>f (sigma x)) R d=
      ∑ s,classMass sigma mu s*f s*residualClassLaw mu sigma R s d := by
  calc
    _ = ∑ x,(if R x=d then mu x else 0)*f (sigma x) := by
      unfold residualDirection residualLaw classMass classSum
      apply Finset.sum_congr rfl
      intro x hx
      by_cases he : R x=d <;> simp [he]
    _ = ∑ s,classSum sigma (fun x=>if R x=d then mu x else 0) s*f s :=
      classSum_mul_right sigma _ f
    _ = _ := by
      apply Finset.sum_congr rfl
      intro s hs
      unfold residualClassLaw
      field_simp [hm s]
      ring

theorem centered_class_indicator_signed_law (mu : X→ℝ) (sigma : X→S) (R : X→D)
    (hm : ∀ s,classMass sigma mu s≠0) (s : S) (d : D) :
    residualDirection mu
      (fun x=>(if sigma x=s then 1 else 0)-classMass sigma mu s) R d=
      classMass sigma mu s*(residualClassLaw mu sigma R s d-residualLaw mu R d) := by
  rw [residualDirection_class_formula mu sigma R hm
    (fun t=>(if t=s then 1 else 0)-classMass sigma mu s)]
  simp only [mul_sub,sub_mul,Finset.sum_sub_distrib,mul_ite,mul_one,mul_zero,
    ite_mul,zero_mul]
  rw [Finset.sum_ite_eq',if_pos (Finset.mem_univ s)]
  have he : (∑ t,classMass sigma mu t*classMass sigma mu s*
      residualClassLaw mu sigma R t d)=classMass sigma mu s*residualLaw mu R d := by
    rw [← residualLaw_mixture mu sigma R hm d,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro t ht
    ring
  rw [he]

-- Full-class X: vanishing on every centered scalar class contrast
-- is exactly equality of conditional laws, not just of means.
/- Paper: Theorem 643 "When no continuation distinguishes the classes" (Section 6.7). -/
theorem X_full_class_signed_characterization (mu : X→ℝ) (sigma : X→S) (R : X→D)
    (hmu1 : ∑ x,mu x=1) (hm : ∀ s,classMass sigma mu s≠0) :
    (∀ f : S→ℝ,(∑ s,classMass sigma mu s*f s=0)→
      residualDirection mu (fun x=>f (sigma x)) R=0) ↔
      (∀ s,residualClassLaw mu sigma R s=residualLaw mu R) := by
  constructor
  · intro hz s
    let f : S→ℝ := fun t=>(if t=s then 1 else 0)-classMass sigma mu s
    have hf : ∑ t,classMass sigma mu t*f t=0 := by
      exact centered_indicator_mean_zero (classMass sigma mu)
        ((classMass_total sigma mu).trans hmu1) s
    have hh := hz f hf
    funext d
    have hd := congrFun hh d
    change residualDirection mu (fun x=>f (sigma x)) R d=0 at hd
    rw [centered_class_indicator_signed_law mu sigma R hm s d] at hd
    exact sub_eq_zero.mp ((mul_eq_zero.mp hd).resolve_left (hm s))
  · intro hi f hf
    funext d
    rw [residualDirection_class_formula mu sigma R hm f d]
    simp_rw [hi]
    rw [← Finset.sum_mul,hf,zero_mul]
    rfl

end FullX
end
end LTIntRelease.LTInt.P05
