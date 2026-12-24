/- Formation and reuse of semantic structures.
In the paper: Section 6.7.
Related paper statements: Theorem 639, Theorem 643, Proposition 644. -/
import LTIntRelease.Chapter06.Core.SharpRegeneration

namespace LTIntRelease.LTInt.P05
open Finset Set
open scoped BigOperators RealInnerProductSpace
noncomputable section

section DirectBudget
variable {C E H : Type*} [Fintype C]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

-- A directly Lipschitz reader admits the zero affine/common correction.
-- Its exact omega is at most the supplied context RMS of constants.
theorem readerOmega_le_direct_budget (V : Set E) (F : C→V→H) (nu : C→ℝ)
    (hn : ∀ c,0≤nu c) (L : C→ℝ) (hL : ∀ c,0≤L c)
    (hl : ∀ c x y,‖F c x-F c y‖≤L c*dist x y) :
    (correctionBudgetSet V F nu).Nonempty ∧
      readerOmega V F nu≤Real.sqrt (∑ c,nu c*(L c)^2) := by
  classical
  let A : ReaderCorrection (C:=C) (H:=H) V :=
    {intercept := fun _=>0,linear := fun _=>0,common := fun _=>0}
  have hF : ∀ c,correctedReader V F A c=F c := by
    intro c
    funext x
    simp [correctedReader,A]
  have hA : admissibleCorrection V F A := by
    intro c
    refine ⟨L c,hL c,?_⟩
    rw [hF c]
    exact hl c
  have hm : correctionBudget V F nu A∈correctionBudgetSet V F nu :=
    ⟨A,hA,rfl⟩
  refine ⟨⟨_,hm⟩,?_⟩
  have hbdd : BddBelow (correctionBudgetSet V F nu) :=
    ⟨0,correctionBudgetSet_nonneg V F nu⟩
  have hω : readerOmega V F nu≤correctionBudget V F nu A :=
    csInf_le hbdd hm
  apply hω.trans
  unfold correctionBudget
  apply Real.sqrt_le_sqrt
  apply Finset.sum_le_sum
  intro c hc
  have h0 := (correctionSlope_contract V F A hA c).1
  have hle : correctionSlope V F A c≤L c := by
    unfold correctionSlope optimalLip
    apply csInf_le
    · exact ⟨0,fun z hz=>hz.1⟩
    · refine ⟨hL c,?_⟩
      rw [hF c]
      exact hl c
  apply mul_le_mul_of_nonneg_left _ (hn c)
  nlinarith [hL c,h0,hle]

end DirectBudget

section MathematicalConsumers
variable {X I C D E H : Type*} [Fintype X] [Fintype I] [DecidableEq I]
  [Fintype C] [Fintype D] [DecidableEq D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

-- This universal theorem concerns arbitrary mathematical readers on V.
-- The actual-transformer specialization was separately proved in 29.
theorem mathematical_RN_omega
    (mu : X→ℝ) (h : I→X→ℝ) (nu : C→ℝ)
    (hmu : ∀ x,0≤ mu x) (hn : ∀ c,0≤nu c) (hn1 : ∑ c,nu c=1)
    (hc : ∀ i,∑ x,mu x*h i x=0)
    (ho : ∀ i j,(∑ x,mu x*h i x*h j x)=if i=j then 1 else 0)
    (R : X→D) (e : D→E)
    (hr : ∀ i,weightedMean (fun x=>mu x*h i x) (fun x=>e (R x))=0)
    (V : Set E) (he : ∀ d,e d∈V) (F : C→V→H)
    (hne : (correctionBudgetSet V F nu).Nonempty) :
    weightedRMS mu (directionalProjection mu h nu
      (fun x c=>F c ⟨e (R x),he (R x)⟩))≤
      Real.sqrt (∑ i,(signedKR (residualDirection mu (h i) R) e)^2)*
        readerOmega V F nu := by
  classical
  let inc : D→V := fun d=>⟨e d,he d⟩
  unfold readerOmega
  apply transport_infimum _ _ (Real.sqrt_nonneg _) _ hne
  rintro B ⟨A,hA,rfl⟩
  let G := fun c d=>correctedReader V F A c (inc d)
  let L := correctionSlope V F A
  have hL : ∀ c,0≤L c := fun c=>(correctionSlope_contract V F A hA c).1
  have hLip : ∀ c i j,‖G c i-G c j‖≤L c*dist (e i) (e j) :=
    fun c i j=>(correctionSlope_contract V F A hA c).2 (inc i) (inc j)
  have hG : ∀ x c,F c (inc (R x))=
      A.intercept c+A.linear c (e (R x))+A.common (inc (R x))+G c (R x) := by
    intro x c
    unfold G correctedReader
    change F c (inc (R x))=A.intercept c+A.linear c (e (R x))+
      A.common (inc (R x))+(F c (inc (R x))-
        (A.intercept c+A.linear c (e (R x))+A.common (inc (R x))))
    abel
  exact actual_directed_transport_corrected mu h nu hmu ho hn hn1 hc
    (fun x=>e (R x)) hr R e (fun _=>rfl) (fun x c=>F c (inc (R x)))
    G A.intercept A.linear (fun x=>A.common (inc (R x))) hG L hL hLip

end MathematicalConsumers

section ExactOneDimensional
variable {X C D E : Type*} [Fintype X] [Fintype C] [Fintype D]
  [DecidableEq D] [Nonempty D] [NormedAddCommGroup E] [NormedSpace ℝ E]

def oneDirectionResponseSet (mu : X→ℝ) (f : X→ℝ) (nu : C→ℝ)
    (R : X→D) (e : D→E) (V : Set E) (he : ∀ d,e d∈V) (w : ℝ) : Set ℝ :=
  {a | ∃ F : C→V→ℝ, (correctionBudgetSet V F nu).Nonempty ∧
      readerOmega V F nu≤w ∧
      a=weightedRMS mu (directionalProjection mu (fun _ : Unit=>f) nu
        (fun x c=>F c ⟨e (R x),he (R x)⟩))}

-- Exact supremum, in fact maximum, over the agreed mathematical class.
-- The affine cancellation hypothesis is the same P_U R=0 as in the estimate by directions.
/- Paper: Theorem 643 "When no continuation distinguishes the classes" (Section 6.7);
   Proposition 644 "Estimate by directions" (Section 6.7). -/
theorem one_direction_exact_omega_maximum
    (mu : X→ℝ) (f : X→ℝ) (hmu : ∀ x,0≤ mu x)
    (hf0 : ∑ x,mu x*f x=0) (hf1 : ∑ x,mu x*(f x)^2=1)
    (R : X→D) (e : D→E)
    (hr : weightedMean (fun x=>mu x*f x) (fun x=>e (R x))=0)
    (V : Set E) (he : ∀ d,e d∈V)
    (nu t : C→ℝ) (hn : ∀ c,0≤nu c) (hn1 : ∑ c,nu c=1)
    (ht0 : ∑ c,nu c*t c=0) (ht1 : ∑ c,nu c*(t c)^2=1)
    (w : ℝ) (hw : 0≤w) :
    IsGreatest (oneDirectionResponseSet mu f nu R e V he w)
      (w*signedKR (residualDirection mu f R) e) := by
  let K := signedKR (residualDirection mu f R) e
  have hK : 0≤K := signedKR_nonneg _ e (residualDirection_mass_zero mu f R hf0)
  have horth : ∀ i j : Unit,(∑ x,mu x*f x*f x)=if i=j then 1 else 0 := by
    intro i j
    cases i
    cases j
    simpa [pow_two,mul_assoc] using hf1
  constructor
  · obtain ⟨G,hG,hcost,hval⟩ := one_direction_KR_witness
      mu f hmu hf0 hf1 R e nu t hn ht0 ht1 w hw
    let F : C→V→ℝ := fun c r=>G c r.val
    have hbudget := readerOmega_le_direct_budget V F nu hn (fun c=>w*|t c|)
      (fun c=>mul_nonneg hw (abs_nonneg _))
      (fun c x y=>by simpa [F,Real.norm_eq_abs] using hG c x.val y.val)
    refine ⟨F,hbudget.1,?_,?_⟩
    · exact hbudget.2.trans_eq (by rw [hcost,Real.sqrt_sq hw])
    · exact hval.symm
  · intro a ha
    obtain ⟨F,hne,hbudget,rfl⟩ := ha
    have hb := mathematical_RN_omega mu (fun _ : Unit=>f) nu hmu hn hn1
      (fun _=>hf0) horth R e (fun _=>hr) V he F hne
    have heq : Real.sqrt (∑ i : Unit,
        (signedKR (residualDirection mu f R) e)^2)=K := by
      simp [K,Real.sqrt_sq hK]
    rw [heq] at hb
    exact hb.trans (by simpa [mul_comm] using mul_le_mul_of_nonneg_left hbudget hK)

/- Paper: Theorem 639 "Repeated recognition after deletion" (Section 6.7);
   Theorem 643 "When no continuation distinguishes the classes" (Section 6.7). -/
theorem X3_exact_binary_omega_maximum
    (sigma : X→Bool) (mu : X→ℝ) (hmu : ∀ x,0≤ mu x)
    (hmu1 : ∑ x,mu x=1) (hm : ∀ s,0<classMass sigma mu s)
    (R : X→D) (e : D→E)
    (hr : weightedMean (fun x=>mu x*binaryContrast sigma mu x) (fun x=>e (R x))=0)
    (V : Set E) (he : ∀ d,e d∈V)
    (nu t : C→ℝ) (hn : ∀ c,0≤nu c) (hn1 : ∑ c,nu c=1)
    (ht0 : ∑ c,nu c*t c=0) (ht1 : ∑ c,nu c*(t c)^2=1)
    (w : ℝ) (hw : 0≤w) :
    IsGreatest (oneDirectionResponseSet mu (binaryContrast sigma mu) nu R e V he w)
      (w*Real.sqrt (∑ s,classMass sigma mu s*(conditionalW1 mu sigma R e s)^2)) := by
  have hf := binaryContrast_moments sigma mu hmu1 hm
  have h := one_direction_exact_omega_maximum mu (binaryContrast sigma mu)
    hmu hf.1 hf.2 R e hr V he nu t hn hn1 ht0 ht1 w hw
  rw [binaryContrast_KR_eq_Wbar sigma mu R e hmu hmu1 hm] at h
  exact h

end ExactOneDimensional
end
end LTIntRelease.LTInt.P05
