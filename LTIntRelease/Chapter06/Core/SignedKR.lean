/- Formation and reuse of semantic structures.
In the paper: Section 6.7.
Related paper statements: Proposition 644. -/
import LTIntRelease.Chapter06.Core.FiniteKR
import LTIntRelease.Chapter06.Core.PhysicalKernel

namespace LTIntRelease.LTInt.P05
open Finset Set
open scoped BigOperators RealInnerProductSpace
noncomputable section

section Signed
variable {D E H : Type*} [Fintype D] [DecidableEq D]
  [PseudoMetricSpace E] [NormedAddCommGroup H] [InnerProductSpace ℝ H]

def signedPos (eta : D→ℝ) (d : D) : ℝ := max (eta d) 0
def signedNeg (eta : D→ℝ) (d : D) : ℝ := max (-eta d) 0

theorem signed_parts_difference (eta : D→ℝ) (d : D) :
    signedPos eta d-signedNeg eta d=eta d := by
  unfold signedPos signedNeg
  rcases le_total 0 (eta d) with h|h
  · rw [max_eq_left h,max_eq_right (by linarith)]
    ring
  · rw [max_eq_right h,max_eq_left (by linarith)]
    ring

theorem signed_parts_equal_mass (eta : D→ℝ) (hz : ∑ d,eta d=0) :
    (∑ d,signedPos eta d)=∑ d,signedNeg eta d := by
  apply sub_eq_zero.mp
  rw [← Finset.sum_sub_distrib]
  simp_rw [signed_parts_difference]
  exact hz

-- Equal mass is not assumed to be one. The zero-mass case is explicit.
def equalMassCoupling (p q : D→ℝ)
    (hp : ∀ d,0≤p d) (hq : ∀ d,0≤q d)
    (hm : (∑ d,p d)=∑ d,q d) : FiniteCoupling p q := by
  classical
  let m := ∑ d,p d
  have hm0 : 0≤ m := Finset.sum_nonneg (fun i _=>hp i)
  by_cases hzero : m=0
  · have hp0 : ∀ d,p d=0 := by
      intro d
      have hh : p d≤ m := Finset.single_le_sum (fun i _=>hp i) (Finset.mem_univ d)
      rw [hzero] at hh
      exact le_antisymm hh (hp d)
    have hq0 : ∀ d,q d=0 := by
      intro d
      have hh : q d≤∑ j,q j := Finset.single_le_sum (fun i _=>hq i) (Finset.mem_univ d)
      rw [← hm] at hh
      change q d≤ m at hh
      rw [hzero] at hh
      exact le_antisymm hh (hq d)
    exact { mass := fun _ _ => 0
            nonneg := fun _ _ => le_rfl
            left := fun i => by simp [hp0 i]
            right := fun j => by simp [hq0 j] }
  · have hmpos : 0< m := lt_of_le_of_ne hm0 (Ne.symm hzero)
    have hmq : ∑ j,q j=m := hm.symm
    refine { mass := fun i j => p i*q j/m
             nonneg := fun i j => div_nonneg (mul_nonneg (hp i) (hq j)) hm0
             left := ?_
             right := ?_ }
    · intro i
      rw [← Finset.sum_div,← Finset.mul_sum,hmq]
      field_simp [hzero]
    · intro j
      rw [← Finset.sum_div,← Finset.sum_mul]
      change m*q j/m=q j
      field_simp [hzero]

def signedCoupling (eta : D→ℝ) (hz : ∑ d,eta d=0) :
    FiniteCoupling (signedPos eta) (signedNeg eta) :=
  equalMassCoupling _ _ (fun d=>le_max_right _ _) (fun d=>le_max_right _ _)
    (signed_parts_equal_mass eta hz)

def signedKR (eta : D→ℝ) (e : D→E) : ℝ :=
  finiteW1 (signedPos eta) (signedNeg eta) e e

theorem signedKR_nonneg (eta : D→ℝ) (e : D→E) (hz : ∑ d,eta d=0) :
    0≤signedKR eta e := by
  unfold signedKR
  exact finiteW1_nonneg _ _ e e (signedCoupling eta hz)

theorem signed_integral_parts (eta : D→ℝ) (G : D→H) :
    weightedMean eta G=weightedMean (signedPos eta) G-weightedMean (signedNeg eta) G := by
  unfold weightedMean
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro d hd
  rw [← sub_smul,signed_parts_difference]

theorem signedKR_response_bound (eta : D→ℝ) (e : D→E) (hz : ∑ d,eta d=0)
    (G : D→H) (L : ℝ) (hL : 0≤L)
    (hlip : ∀ i j,‖G i-G j‖≤L*dist (e i) (e j)) :
    ‖weightedMean eta G‖≤L*signedKR eta e := by
  rw [signed_integral_parts]
  exact finiteW1_response_bound _ _ e e G G (signedCoupling eta hz) L hL hlip

/- Paper: Proposition 644 "Estimate by directions" (Section 6.7). -/
theorem signedKR_attained [Nonempty D] (eta : D→ℝ) (e : D→E)
    (hz : ∑ d,eta d=0) :
    ∃ phi : D→ℝ,(∀ i j,|phi i-phi j|≤dist (e i) (e j)) ∧
      (∑ i,eta i*phi i)=signedKR eta e := by
  obtain ⟨phi,hl,he⟩ := finite_KR_attained (signedPos eta) (signedNeg eta) e
    (fun d=>le_max_right _ _) (fun d=>le_max_right _ _) (signedCoupling eta hz)
  simp_rw [signed_parts_difference] at he
  exact ⟨phi,hl,he⟩

end Signed

section Extension
variable {D E : Type*} [Fintype D] [Nonempty D] [PseudoMetricSpace E]

-- Extension to the ambient metric, then restriction to the actual domain.
-- Works for a pseudometric too: zero-distance values must agree by hlip.
def signedKRExtension (e : D→E) (phi : D→ℝ) (z : E) : ℝ := by
  classical
  exact ((Finset.univ : Finset D).image (fun j=>dist z (e j)+phi j)).min'
    ((Finset.univ_nonempty : (Finset.univ : Finset D).Nonempty).image _)

theorem signedKRExtension_le (e : D→E) (phi : D→ℝ) (z : E) (j : D) :
    signedKRExtension e phi z≤dist z (e j)+phi j := by
  classical
  unfold signedKRExtension
  exact Finset.min'_le _ _ (Finset.mem_image.mpr ⟨j,mem_univ _,rfl⟩)

theorem signedKRExtension_attained (e : D→E) (phi : D→ℝ) (z : E) :
    ∃ j,signedKRExtension e phi z=dist z (e j)+phi j := by
  classical
  have hm : signedKRExtension e phi z∈
      (Finset.univ : Finset D).image (fun j=>dist z (e j)+phi j) := by
    unfold signedKRExtension
    exact Finset.min'_mem _ _
  obtain ⟨j,_,hj⟩ := Finset.mem_image.mp hm
  exact ⟨j,hj.symm⟩

theorem signedKRExtension_agrees (e : D→E) (phi : D→ℝ)
    (hlip : ∀ i j,|phi i-phi j|≤dist (e i) (e j)) (i : D) :
    signedKRExtension e phi (e i)=phi i := by
  apply le_antisymm
  · simpa using signedKRExtension_le e phi (e i) i
  · obtain ⟨j,hj⟩ := signedKRExtension_attained e phi (e i)
    rw [hj]
    have hh := (le_abs_self (phi i-phi j)).trans (hlip i j)
    linarith

theorem signedKRExtension_lipschitz (e : D→E) (phi : D→ℝ) (x y : E) :
    |signedKRExtension e phi x-signedKRExtension e phi y|≤dist x y := by
  have h : ∀ u v : E,signedKRExtension e phi u-signedKRExtension e phi v≤dist u v := by
    intro u v
    obtain ⟨j,hj⟩ := signedKRExtension_attained e phi v
    have h1 := signedKRExtension_le e phi u j
    have h2 := dist_triangle u v (e j)
    linarith
  apply abs_le.mpr
  refine ⟨?_,h x y⟩
  have hh := h y x
  rw [dist_comm] at hh
  linarith

end Extension

section Directions
variable {X I C D E H : Type*} [Fintype X] [Fintype I] [Fintype C]
  [Fintype D] [DecidableEq D] [PseudoMetricSpace E]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

def residualDirection (mu : X→ℝ) (f : X→ℝ) (R : X→D) : D→ℝ :=
  residualLaw (fun x=>mu x*f x) R

/- Paper: Proposition 644 "Estimate by directions" (Section 6.7). -/
theorem residualDirection_mass_zero (mu : X→ℝ) (f : X→ℝ) (R : X→D)
    (hf : ∑ x,mu x*f x=0) : ∑ d,residualDirection mu f R d=0 := by
  unfold residualDirection residualLaw
  rw [classMass_total,hf]

theorem residualDirection_coefficient (mu : X→ℝ) (h : I→X→ℝ)
    (R : X→D) (G : D→H) (i : I) :
    basisCoeff mu h (fun x=>G (R x)) i=weightedMean (residualDirection mu (h i) R) G := by
  unfold basisCoeff residualDirection
  rw [residualLaw_mean]

-- The coefficient is the integral of the actual reader against the
-- signed residual law, not an independently fitted direction.
def directionalTable (mu : X→ℝ) (h : I→X→ℝ) (nu : C→ℝ)
    (F : X→C→H) : PiLp 2 (fun _ : I=>PiLp 2 (fun _ : C=>H)) :=
  weightedL2 (fun _ : I=>1)
    (fun i=>contextCentered nu (fun c=>basisCoeff mu h (fun x=>F x c) i))

/- Paper: Proposition 644 "Estimate by directions" (Section 6.7). -/
theorem directed_transport_bound (mu : X→ℝ) (h : I→X→ℝ) (nu : C→ℝ)
    (hc : ∀ i,∑ x,mu x*h i x=0)
    (hn : ∀ c,0≤nu c) (hn1 : ∑ c,nu c=1)
    (R : X→D) (e : D→E) (G : C→D→H)
    (L : C→ℝ) (hL : ∀ c,0≤L c)
    (hlip : ∀ c i j,‖G c i-G c j‖≤L c*dist (e i) (e j)) :
    ‖directionalTable mu h nu (fun x c=>G c (R x))‖≤
      Real.sqrt (∑ i,(signedKR (residualDirection mu (h i) R) e)^2)*
      Real.sqrt (∑ c,nu c*(L c)^2) := by
  let w := fun i=>signedKR (residualDirection mu (h i) R) e
  let F := fun i c=>basisCoeff mu h (fun x=>G c (R x)) i
  have hw : ∀ i,0≤w i := fun i=>signedKR_nonneg _ e
    (residualDirection_mass_zero mu (h i) R (hc i))
  have hb : ∀ i c,‖F i c‖≤w i*L c := by
    intro i c
    dsimp [F,w]
    rw [residualDirection_coefficient,mul_comm]
    exact signedKR_response_bound _ e
      (residualDirection_mass_zero mu (h i) R (hc i)) (G c) (L c) (hL c) (hlip c)
  classical
  simpa [directionalTable,weightedRMS,F,w] using
    transport_rms_product (fun _ : I=>1) nu (fun _=>zero_le_one)
      hn hn1 F w L hw hL hb

-- Partial-U X: coefficient cancellation is equivalent to signed
-- residual laws being zero when all scalar indicator consumers can be tested.
theorem residualDirection_zero_iff_tests (mu : X→ℝ) (h : I→X→ℝ) (R : X→D) :
    (∀ i,residualDirection mu (h i) R=0) ↔
      (∀ i d,basisCoeff mu h (fun x=>if R x=d then (1:ℝ) else 0) i=0) := by
  constructor
  · intro hz i d
    rw [show (fun x=>if R x=d then (1:ℝ) else 0)=
      (fun x=>(fun y : D=>if y=d then (1:ℝ) else 0) (R x)) from rfl]
    rw [residualDirection_coefficient mu h R (fun y => if y = d then (1:ℝ) else 0) i,hz i]
    simp [weightedMean]
  · intro hz i
    funext d
    have hh := hz i d
    rw [show (fun x=>if R x=d then (1:ℝ) else 0)=
      (fun x=>(fun y : D=>if y=d then (1:ℝ) else 0) (R x)) from rfl,
      residualDirection_coefficient mu h R (fun y => if y = d then (1:ℝ) else 0) i] at hh
    simpa [weightedMean,smul_eq_mul,mul_ite] using hh

end Directions

section Sharpness
variable {D E C : Type*} [Fintype D] [DecidableEq D] [Nonempty D]
  [PseudoMetricSpace E] [Fintype C]

-- One mathematical scalar consumer attains the one-direction bound.
-- This is NOT a witness of realizability by a fixed transformer profile.
theorem signedKR_one_direction_attained
    (eta : D→ℝ) (e : D→E) (hz : ∑ d,eta d=0)
    (nu t : C→ℝ) (hn : ∀ c,0≤nu c)
    (ht0 : ∑ c,nu c*t c=0) (ht1 : ∑ c,nu c*(t c)^2=1)
    (omega : ℝ) (ho : 0≤omega) :
    ∃ G : C→E→ℝ,
      (∀ c x y,|G c x-G c y|≤(omega*|t c|)*dist x y) ∧
      (∑ c,nu c*(omega*|t c|)^2)=omega^2 ∧
      ‖contextCentered nu (fun c=>∑ d,eta d*G c (e d))‖=omega*signedKR eta e := by
  obtain ⟨phi,hlip,he⟩ := signedKR_attained eta e hz
  let F := signedKRExtension e phi
  let G := fun c z=>omega*t c*F z
  refine ⟨G,?_,?_,?_⟩
  · intro c x y
    change |omega*t c*F x-omega*t c*F y|≤_
    rw [← mul_sub,abs_mul,abs_mul,abs_of_nonneg ho]
    exact mul_le_mul_of_nonneg_left (signedKRExtension_lipschitz e phi x y)
      (mul_nonneg ho (abs_nonneg _))
  · calc
      _ = omega^2*(∑ c,nu c*(t c)^2) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro c hc
        rw [mul_pow,sq_abs]
        ring
      _ = _ := by rw [ht1,mul_one]
  · have hG : ∀ c,(∑ d,eta d*G c (e d))=omega*signedKR eta e*t c := by
      intro c
      change (∑ d,eta d*(omega*t c*F (e d)))=_
      simp_rw [show ∀ d,F (e d)=phi d from signedKRExtension_agrees e phi hlip]
      calc
        _ = (omega*t c)*(∑ d,eta d*phi d) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro d hd
          ring
        _ = _ := by rw [he]; ring
    simp_rw [hG]
    let k := omega*signedKR eta e
    have hk : 0≤k := mul_nonneg ho (signedKR_nonneg eta e hz)
    have hm : weightedMean nu (fun c=>k*t c)=0 := by
      unfold weightedMean
      simp only [smul_eq_mul]
      calc
        _ = k*(∑ c,nu c*t c) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro c hc
          ring
        _ = _ := by rw [ht0,mul_zero]
    change ‖contextCentered nu (fun c=>k*t c)‖=k
    unfold contextCentered weightedCenter
    rw [hm]
    simp only [sub_zero]
    change weightedRMS nu (fun c=>k*t c)=k
    have hs : weightedRMS nu (fun c=>k*t c)^2=k^2 := by
      rw [weightedRMS_sq nu _ hn]
      calc
        _ = k^2*(∑ c,nu c*(t c)^2) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro c hc
          rw [Real.norm_eq_abs,sq_abs,mul_pow]
          ring
        _ = _ := by rw [ht1,mul_one]
    nlinarith [weightedRMS_nonneg nu (fun c=>k*t c)]

end Sharpness
end
end LTIntRelease.LTInt.P05
