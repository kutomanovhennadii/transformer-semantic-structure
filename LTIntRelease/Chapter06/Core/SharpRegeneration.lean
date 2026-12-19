/- Formation and reuse of semantic structures. -/
/- Formation and reuse of semantic structures. -/
/- Formation and reuse of semantic structures. -/
import LTIntRelease.Chapter06.Core.RegenerationCharacterization

namespace LTIntRelease.LTInt.P05
open Finset Set
open scoped BigOperators RealInnerProductSpace
noncomputable section

section BinaryDirection
variable {X D E : Type*} [Fintype X] [Fintype D] [DecidableEq D]
  [Nonempty D] [PseudoMetricSpace E]

def binaryContrast (sigma : X→Bool) (mu : X→ℝ) (x : X) : ℝ :=
  normalizedIndicator (classMass sigma mu) true (sigma x)

theorem binaryContrast_moments (sigma : X→Bool) (mu : X→ℝ)
    (hmu1 : ∑ x,mu x=1) (hm : ∀ s,0<classMass sigma mu s) :
    (∑ x,mu x*binaryContrast sigma mu x)=0 ∧
    (∑ x,mu x*(binaryContrast sigma mu x)^2)=1 := by
  have hp : classMass sigma mu true+classMass sigma mu false=1 := by
    simpa [Fintype.univ_bool] using (classMass_total sigma mu).trans hmu1
  have h := normalizedIndicator_moments (classMass sigma mu)
    ((classMass_total sigma mu).trans hmu1) true (hm true)
    (by linarith [hm false])
  constructor
  · exact (classSum_mul_right sigma mu
      (normalizedIndicator (classMass sigma mu) true)).trans h.1
  · exact (classSum_mul_right sigma mu
      (fun s=>(normalizedIndicator (classMass sigma mu) true s)^2)).trans h.2

-- Every centered function of a binary class lies in the one
-- dimensional span of the normalized contrast. This is the FULL U.
theorem binaryContrast_spans_full (sigma : X→Bool) (mu : X→ℝ)
    (hmu1 : ∑ x,mu x=1) (hm : ∀ s,0<classMass sigma mu s)
    (f : Bool→ℝ) (hf : ∑ s,classMass sigma mu s*f s=0) :
    ∃ a : ℝ,∀ x,f (sigma x)=a*binaryContrast sigma mu x := by
  let p := classMass sigma mu true
  let q := classMass sigma mu false
  let k := Real.sqrt (p*(1-p))
  have hpq : p+q=1 := by
    simpa [p,q,Fintype.univ_bool] using (classMass_total sigma mu).trans hmu1
  have hp : 0<p := hm true
  have hq : 0<q := hm false
  have hk : 0<k := Real.sqrt_pos.2 (mul_pos hp (by linarith))
  have hfc : p*f true+q*f false=0 := by
    simpa [p,q,Fintype.univ_bool] using hf
  refine ⟨f true*k/q,?_⟩
  intro x
  unfold binaryContrast
  cases he : sigma x with
  | false =>
    change f false=f true*k/q*((0-p)/k)
    have heq : q*f false=-(p*f true) := by linarith
    field_simp [hk.ne',hq.ne']
    linear_combination k * heq
  | true =>
    change f true=f true*k/q*((1-p)/k)
    rw [show 1-p=q by linarith]
    field_simp [hk.ne',hq.ne']
    <;> ring

theorem binaryContrast_signed_law (sigma : X→Bool) (mu : X→ℝ) (R : X→D)
    (hmu1 : ∑ x,mu x=1) (hm : ∀ s,0<classMass sigma mu s) (d : D) :
    residualDirection mu (binaryContrast sigma mu) R d=
      Real.sqrt (classMass sigma mu true*(1-classMass sigma mu true))*
        (residualClassLaw mu sigma R true d-residualClassLaw mu sigma R false d) := by
  let p := classMass sigma mu true
  let q := classMass sigma mu false
  let k := Real.sqrt (p*(1-p))
  have hpq : p+q=1 := by
    simpa [p,q,Fintype.univ_bool] using (classMass_total sigma mu).trans hmu1
  have hp : 0<p := hm true
  have hq : 0<q := hm false
  have hk : 0<k := Real.sqrt_pos.2 (mul_pos hp (by linarith))
  have hk2 : k^2=p*(1-p) := Real.sq_sqrt (mul_nonneg hp.le (by linarith))
  have ht : p*((1-p)/k)=k := by
    field_simp [hk.ne']
    nlinarith
  have hf : q*((-p)/k)=-k := by
    field_simp [hk.ne']
    nlinarith
  unfold binaryContrast
  rw [residualDirection_class_formula mu sigma R (fun s=>(hm s).ne')]
  simp [Fintype.univ_bool,normalizedIndicator]
  change p*((1-p)/k)*residualClassLaw mu sigma R true d+
    q*((-p)/k)*residualClassLaw mu sigma R false d=_
  rw [ht,hf]
  ring

theorem binaryContrast_KR_eq_Wbar (sigma : X→Bool) (mu : X→ℝ)
    (R : X→D) (e : D→E)
    (hmu : ∀ x,0≤ mu x) (hmu1 : ∑ x,mu x=1)
    (hm : ∀ s,0<classMass sigma mu s) :
    signedKR (residualDirection mu (binaryContrast sigma mu) R) e=
      Real.sqrt (∑ s,classMass sigma mu s*(conditionalW1 mu sigma R e s)^2) := by
  let P := residualClassLaw mu sigma R true
  let Q := residualClassLaw mu sigma R false
  have hP := residualClassLaw_nonneg mu sigma R hmu true (hm true)
  have hQ := residualClassLaw_nonneg mu sigma R hmu false (hm false)
  have hP1 := residualClassLaw_total mu sigma R true (hm true).ne'
  have hQ1 := residualClassLaw_total mu sigma R false (hm false).ne'
  have hz := residualDirection_mass_zero mu (binaryContrast sigma mu) R
    (binaryContrast_moments sigma mu hmu1 hm).1
  rw [binary_conditional_W1_rms mu sigma R e hmu hmu1 hm]
  exact signedKR_scaled_law_difference P Q _ e hP hQ
    (productCoupling P Q hP hQ hP1 hQ1) hz _ (Real.sqrt_nonneg _)
    (binaryContrast_signed_law sigma mu R hmu1 hm)

end BinaryDirection

section Sharp
variable {X D E C : Type*} [Fintype X] [Fintype D] [DecidableEq D]
  [Nonempty D] [Fintype C] [PseudoMetricSpace E]

-- One direction: the scalar signed integral is the exact weighted
-- Q_U norm. The witness is a mathematical consumer, not a claim
-- of realizability by an arbitrary fixed transformer.
theorem one_direction_KR_witness
    (mu : X→ℝ) (f : X→ℝ) (hmu : ∀ x,0≤ mu x)
    (hf0 : ∑ x,mu x*f x=0) (hf1 : ∑ x,mu x*(f x)^2=1)
    (R : X→D) (e : D→E)
    (nu t : C→ℝ) (hn : ∀ c,0≤nu c)
    (ht0 : ∑ c,nu c*t c=0) (ht1 : ∑ c,nu c*(t c)^2=1)
    (omega : ℝ) (ho : 0≤omega) :
    ∃ G : C→E→ℝ,
      (∀ c x y,|G c x-G c y|≤(omega*|t c|)*dist x y) ∧
      (∑ c,nu c*(omega*|t c|)^2)=omega^2 ∧
      weightedRMS mu (directionalProjection mu (fun _ : Unit=>f) nu
        (fun x c=>G c (e (R x))))=
        omega*signedKR (residualDirection mu f R) e := by
  let eta := residualDirection mu f R
  have hz := residualDirection_mass_zero mu f R hf0
  obtain ⟨G,hG,hcost,he⟩ := signedKR_one_direction_attained eta e hz
    nu t hn ht0 ht1 omega ho
  refine ⟨G,hG,hcost,?_⟩
  have horth : ∀ i j : Unit,(∑ x,mu x*f x*f x)=if i=j then 1 else 0 := by
    intro i j
    cases i
    cases j
    simpa [pow_two,mul_assoc] using hf1
  rw [directionalProjection_norm mu (fun _ : Unit=>f) nu hmu horth]
  have hc : ∀ c,basisCoeff mu (fun _ : Unit=>f)
      (fun x=>G c (e (R x))) ()=∑ d,eta d*G c (e d) := by
    intro c
    rw [residualDirection_coefficient mu (fun _ : Unit=>f) R (fun d=>G c (e d)) ()]
    simp [eta,weightedMean,smul_eq_mul]
  have hnrm : ‖directionalTable mu (fun _ : Unit=>f) nu
      (fun x c=>G c (e (R x)))‖^2=
      ‖contextCentered nu (fun c=>∑ d,eta d*G c (e d))‖^2 := by
    unfold directionalTable
    change weightedRMS (fun _ : Unit=>1)
      (fun i=>contextCentered nu (fun c=>basisCoeff mu (fun _ : Unit=>f)
        (fun x=>G c (e (R x))) i))^2=_
    rw [weightedRMS_sq _ _ (fun _=>zero_le_one)]
    simp [hc]
  rw [he] at hnrm
  nlinarith [norm_nonneg (directionalTable mu (fun _ : Unit=>f) nu
      (fun x c=>G c (e (R x)))),
    mul_nonneg ho (signedKR_nonneg eta e hz)]

theorem X3_binary_witness (sigma : X→Bool) (mu : X→ℝ) (R : X→D) (e : D→E)
    (hmu : ∀ x,0≤ mu x) (hmu1 : ∑ x,mu x=1)
    (hm : ∀ s,0<classMass sigma mu s)
    (nu t : C→ℝ) (hn : ∀ c,0≤nu c)
    (ht0 : ∑ c,nu c*t c=0) (ht1 : ∑ c,nu c*(t c)^2=1)
    (omega : ℝ) (ho : 0≤omega) :
    ∃ G : C→E→ℝ,
      (∀ c x y,|G c x-G c y|≤(omega*|t c|)*dist x y) ∧
      (∑ c,nu c*(omega*|t c|)^2)=omega^2 ∧
      weightedRMS mu (directionalProjection mu (fun _ : Unit=>binaryContrast sigma mu) nu
        (fun x c=>G c (e (R x))))=
        omega*Real.sqrt (∑ s,classMass sigma mu s*(conditionalW1 mu sigma R e s)^2) := by
  have hf := binaryContrast_moments sigma mu hmu1 hm
  obtain ⟨G,hG,hcost,he⟩ := one_direction_KR_witness mu
    (binaryContrast sigma mu) hmu hf.1 hf.2 R e nu t hn ht0 ht1 omega ho
  rw [binaryContrast_KR_eq_Wbar sigma mu R e hmu hmu1 hm] at he
  exact ⟨G,hG,hcost,he⟩

end Sharp
end
end LTIntRelease.LTInt.P05
