/- Formation and reuse of semantic structures.
In the paper: Section 6.7.
Related paper statements: Proposition 644, Corollary 645. -/
import LTIntRelease.Chapter06.Core.ActualResidualDomain

namespace LTIntRelease.LTInt.P05
open Finset Set
open scoped BigOperators RealInnerProductSpace
noncomputable section

section ActualPartial
variable {X S C I E H : Type*}
  [Fintype X] [Fintype S] [DecidableEq S] [Fintype C] [Fintype I] [DecidableEq I]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

def actualDirectedBudget {sigma : X→S}
    (M : MarkedMix (C:=C) (E:=E) (H:=H) sigma)
    (mu : X→ℝ) (h : I→X→ℝ) : ℝ :=
  Real.sqrt (∑ i,(signedKR (residualDirection mu (h i)
    (residualIndex M.residual)) (fun d=>d.val))^2)

-- Both estimates in the same U, for the same physical readout and omega.
-- The domain and the residual law are fixed before any correction.
/- Paper: Proposition 644 "Estimate by directions" (Section 6.7);
   Corollary 645 "Shift of the reference point" (Section 6.7). -/
theorem actual_partial_R_RN_omega {sigma : X→S}
    (M : MarkedMix (C:=C) (E:=E) (H:=H) sigma)
    (mu : X→ℝ) (nu : C→ℝ) (k : I→S→ℝ)
    (hmu : ∀ x,0≤ mu x) (hmu1 : ∑ x,mu x=1)
    (hn : ∀ c,0≤nu c) (hn1 : ∑ c,nu c=1)
    (hm : ∀ s,0<classMass sigma mu s)
    (hc : ∀ i,∑ s,classMass sigma mu s*k i s=0)
    (ho : ∀ i j,(∑ s,classMass sigma mu s*k i s*k j s)=if i=j then 1 else 0)
    (hr : ∀ i,weightedMean (fun x=>mu x*k i (sigma x)) M.residual=0)
    (t : Option S) (V : Set E)
    (hV : ∀ (r : V) c,(M.z0+M.value t+r.val,c)∈M.D)
    (hv : ∀ x,M.residual x∈V)
    (hne : (correctionBudgetSet V (shiftedActualReader M t V hV) nu).Nonempty) :
    weightedRMS mu (directionalProjection mu (fun i x=>k i (sigma x)) nu
      (mixedResponse M t)) ≤
        min (actualResidualWbar M mu) (actualDirectedBudget M mu (fun i x=>k i (sigma x))) *
          readerOmega V (shiftedActualReader M t V hV) nu := by
  let h := fun i x=>k i (sigma x)
  let F := shiftedActualReader M t V hV
  let R := residualIndex M.residual
  let e := fun d : residualSupport M.residual=>d.val
  let inc := residualDomainPoint M.residual V hv
  let W := actualResidualWbar M mu
  let K := actualDirectedBudget M mu h
  have hW : 0≤W := Real.sqrt_nonneg _
  have hK : 0≤K := Real.sqrt_nonneg _
  have hho := lifted_class_orthonormal sigma mu k ho
  have hhc := lifted_class_centered sigma mu k hc
  unfold readerOmega
  apply transport_infimum _ _ (le_min hW hK) _ hne
  rintro B ⟨A,hA,rfl⟩
  let G := fun c d=>correctedReader V F A c (inc d)
  let L := correctionSlope V F A
  have hL : ∀ c,0≤L c := fun c=>(correctionSlope_contract V F A hA c).1
  have hLip : ∀ c i j,‖G c i-G c j‖≤L c*dist (e i) (e j) :=
    fun c i j=>(correctionSlope_contract V F A hA c).2 (inc i) (inc j)
  let common := fun x=>A.common (inc (R x))
  have hG : ∀ x c,mixedResponse M t x c=
      A.intercept c+A.linear c (M.residual x)+common x+G c (R x) := by
    intro x c
    rw [shifted_reader_on_support M t V hV hv x c]
    change F c (inc (R x))=A.intercept c+A.linear c (M.residual x)+
      A.common (inc (R x))+correctedReader V F A c (inc (R x))
    unfold correctedReader
    change F c (inc (R x))=A.intercept c+A.linear c (M.residual x)+
      A.common (inc (R x))+(F c (inc (R x))-
        (A.intercept c+A.linear c (M.residual x)+A.common (inc (R x))))
    abel
  have hbR := partialU_transport_corrected sigma mu nu k hmu hmu1 hn hn1 hm hc ho
    R e hr (mixedResponse M t) G A.intercept A.linear common hG L hL hLip
  have hbRN := actual_directed_transport_corrected mu h nu hmu hho hn hn1 hhc
    M.residual hr R e (fun x=>rfl) (mixedResponse M t) G A.intercept
    A.linear common hG L hL hLip
  change weightedRMS mu (directionalProjection mu h nu (mixedResponse M t))≤
    W*correctionBudget V F nu A at hbR
  change weightedRMS mu (directionalProjection mu h nu (mixedResponse M t))≤
    K*correctionBudget V F nu A at hbRN
  change weightedRMS mu (directionalProjection mu h nu (mixedResponse M t))≤
    min W K*correctionBudget V F nu A
  rcases le_total W K with hw|hk
  · rwa [min_eq_left hw]
  · rwa [min_eq_right hk]

end ActualPartial

section BasisInf
variable {X I J C H E : Type*} [Fintype X] [Fintype I] [DecidableEq I]
  [Fintype J] [DecidableEq J] [Fintype C]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def sameScalarSpan (h : I→X→ℝ) (g : J→X→ℝ) : Prop :=
  (∀ i,∃ a : J→ℝ,h i=basisSynthesis g a) ∧
  (∀ j,∃ a : I→ℝ,g j=basisSynthesis h a)

theorem basis_unit_expansion (h : I→X→ℝ) (i : I) :
    h i=basisSynthesis h (fun j=>if j=i then 1 else 0) := by
  classical
  funext x
  unfold basisSynthesis
  simp [smul_eq_mul,mul_ite]

theorem sameScalarSpan_refl (h : I→X→ℝ) : sameScalarSpan h h :=
  ⟨fun i=>⟨_,basis_unit_expansion h i⟩,fun i=>⟨_,basis_unit_expansion h i⟩⟩

theorem span_preserves_center (mu : X→ℝ) (h : I→X→ℝ) (g : J→X→ℝ)
    (hc : ∀ i,∑ x,mu x*h i x=0)
    (hs : sameScalarSpan h g) : ∀ j,∑ x,mu x*g j x=0 := by
  intro j
  obtain ⟨a,ha⟩ := hs.2 j
  have hb := basisCoeff_test_expansion mu h (g j) a ha (fun _ : X=>(1:ℝ))
  have hzero : ∀ i,basisCoeff mu h (fun _ : X=>(1:ℝ)) i=0 := by
    intro i
    simpa [basisCoeff,weightedMean,smul_eq_mul] using hc i
  simp_rw [hzero,smul_zero,Finset.sum_const_zero] at hb
  simpa [weightedMean,smul_eq_mul] using hb

theorem span_preserves_residual_orthogonality
    (mu : X→ℝ) (h : I→X→ℝ) (g : J→X→ℝ) (r : X→E)
    (hr : ∀ i,weightedMean (fun x=>mu x*h i x) r=0)
    (hs : sameScalarSpan h g) :
    ∀ j,weightedMean (fun x=>mu x*g j x) r=0 := by
  intro j
  obtain ⟨a,ha⟩ := hs.2 j
  rw [basisCoeff_test_expansion mu h (g j) a ha r]
  have hz : ∀ i,basisCoeff mu h r i=0 := hr
  simp [hz]

theorem directionalProjection_same_span (mu : X→ℝ) (h : I→X→ℝ)
    (g : J→X→ℝ) (nu : C→ℝ) (F : X→C→H)
    (hh : ∀ i k,(∑ x,mu x*h i x*h k x)=if i=k then 1 else 0)
    (hg : ∀ j k,(∑ x,mu x*g j x*g k x)=if j=k then 1 else 0)
    (hs : sameScalarSpan h g) :
    directionalProjection mu h nu F=directionalProjection mu g nu F :=
  basisProject_same_span mu h g hh hg hs.1 hs.2 (fun x=>contextCentered nu (F x))

end BasisInf

section ActualInf
variable {X S C I E H : Type*}
  [Fintype X] [Fintype S] [DecidableEq S] [Fintype C] [Fintype I] [DecidableEq I]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [DecidableEq E]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

-- Enumerate all bases of the fixed finite span using the same finite
-- index set (a relabeling of an orthonormal basis changes no sum).
def basisBudgetSet {sigma : X→S}
    (M : MarkedMix (C:=C) (E:=E) (H:=H) sigma)
    (mu : X→ℝ) (h : I→X→ℝ) : Set ℝ :=
  {b | ∃ g : I→X→ℝ,
    (∀ i j,(∑ x,mu x*g i x*g j x)=if i=j then 1 else 0) ∧
    sameScalarSpan h g ∧ b=actualDirectedBudget M mu g}

theorem basisBudgetSet_nonempty {sigma : X→S}
    (M : MarkedMix (C:=C) (E:=E) (H:=H) sigma)
    (mu : X→ℝ) (h : I→X→ℝ)
    (ho : ∀ i j,(∑ x,mu x*h i x*h j x)=if i=j then 1 else 0) :
    (basisBudgetSet M mu h).Nonempty :=
  ⟨_,⟨h,ho,sameScalarSpan_refl h,rfl⟩⟩

-- Exact infimum over bases and correction budgets for fixed actual
-- response and U. The reference basis only specifies the span.
/- Paper: Proposition 644 "Estimate by directions" (Section 6.7);
   Corollary 645 "Shift of the reference point" (Section 6.7). -/
theorem actual_RN_basis_omega {sigma : X→S}
    (M : MarkedMix (C:=C) (E:=E) (H:=H) sigma)
    (mu : X→ℝ) (nu : C→ℝ) (h : I→X→ℝ)
    (hmu : ∀ x,0≤ mu x) (hn : ∀ c,0≤nu c) (hn1 : ∑ c,nu c=1)
    (hc : ∀ i,∑ x,mu x*h i x=0)
    (ho : ∀ i j,(∑ x,mu x*h i x*h j x)=if i=j then 1 else 0)
    (hr : ∀ i,weightedMean (fun x=>mu x*h i x) M.residual=0)
    (t : Option S) (V : Set E)
    (hV : ∀ (r : V) c,(M.z0+M.value t+r.val,c)∈M.D)
    (hv : ∀ x,M.residual x∈V)
    (hne : (correctionBudgetSet V (shiftedActualReader M t V hV) nu).Nonempty) :
    weightedRMS mu (directionalProjection mu h nu (mixedResponse M t)) ≤
      sInf (basisBudgetSet M mu h)*readerOmega V (shiftedActualReader M t V hV) nu := by
  let F := shiftedActualReader M t V hV
  let R := residualIndex M.residual
  let e := fun d : residualSupport M.residual=>d.val
  let inc := residualDomainPoint M.residual V hv
  unfold readerOmega
  apply directed_two_infima _ _ _ (basisBudgetSet_nonempty M mu h ho) hne
  · rintro w ⟨g,hg,hspan,rfl⟩
    exact Real.sqrt_nonneg _
  · exact correctionBudgetSet_nonneg V F nu
  · rintro w ⟨g,hg,hspan,rfl⟩ B ⟨A,hA,rfl⟩
    rw [directionalProjection_same_span mu h g nu (mixedResponse M t) ho hg hspan]
    let G := fun c d=>correctedReader V F A c (inc d)
    let L := correctionSlope V F A
    have hL : ∀ c,0≤L c := fun c=>(correctionSlope_contract V F A hA c).1
    have hLip : ∀ c i j,‖G c i-G c j‖≤L c*dist (e i) (e j) :=
      fun c i j=>(correctionSlope_contract V F A hA c).2 (inc i) (inc j)
    let common := fun x=>A.common (inc (R x))
    have hG : ∀ x c,mixedResponse M t x c=
      A.intercept c+A.linear c (M.residual x)+common x+G c (R x) := by
      intro x c
      rw [shifted_reader_on_support M t V hV hv x c]
      change F c (inc (R x))=A.intercept c+A.linear c (M.residual x)+
        A.common (inc (R x))+correctedReader V F A c (inc (R x))
      unfold correctedReader
      change F c (inc (R x))=A.intercept c+A.linear c (M.residual x)+
        A.common (inc (R x))+(F c (inc (R x))-
          (A.intercept c+A.linear c (M.residual x)+A.common (inc (R x))))
      abel
    exact actual_directed_transport_corrected mu g nu hmu hg hn hn1
      (span_preserves_center mu h g hc hspan) M.residual
      (span_preserves_residual_orthogonality mu h g M.residual hr hspan)
      R e (fun x=>rfl) (mixedResponse M t) G A.intercept A.linear common hG L hL hLip

end ActualInf
end
end LTIntRelease.LTInt.P05
