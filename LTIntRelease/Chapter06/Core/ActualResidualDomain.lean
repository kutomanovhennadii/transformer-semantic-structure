/- Formation and reuse of semantic structures.
In the paper: Sections 6.7, 6.8.
Related paper statements: Definition 636, Theorem 639, Corollary 645, Proposition 654. -/
import LTIntRelease.Chapter06.Core.BinaryTransport

namespace LTIntRelease.LTInt.P05
open Finset Set
open scoped BigOperators RealInnerProductSpace
noncomputable section

section Lip
variable {V H : Type*} [PseudoMetricSpace V] [NormedAddCommGroup H]

def lipConstants (F : V→H) : Set ℝ :=
  {L | 0≤L ∧ ∀ x y,‖F x-F y‖≤L*dist x y}

def optimalLip (F : V→H) : ℝ := sInf (lipConstants F)

-- On a finite-Lipschitz domain the best real constant itself is
-- admissible. No attainment of the subsequent infimum over corrections
-- is asserted. An empty Lip set does NOT mean zero Lipschitz cost.
theorem optimalLip_mem (F : V→H) (hne : (lipConstants F).Nonempty) :
    optimalLip F∈lipConstants F := by
  have h0 : 0≤optimalLip F := le_csInf hne (fun L hL=>hL.1)
  refine ⟨h0,?_⟩
  intro x y
  by_cases hd : dist x y=0
  · obtain ⟨L,hL⟩ := hne
    have hh := hL.2 x y
    rw [hd,mul_zero] at hh ⊢
    exact hh
  · have hp : 0<dist x y := lt_of_le_of_ne dist_nonneg (Ne.symm hd)
    have hh : ‖F x-F y‖/dist x y≤optimalLip F := by
      apply le_csInf hne
      intro L hL
      exact (div_le_iff₀ hp).mpr (hL.2 x y)
    exact (div_le_iff₀ hp).mp hh

end Lip

section ActualDomain
variable {X S C E H : Type*} [Fintype X] [Fintype S] [DecidableEq S] [Fintype C]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

def residualSupport (r : X→E) : Finset E := Finset.univ.image r

def residualIndex (r : X→E) (x : X) : residualSupport r :=
  ⟨r x,Finset.mem_image.mpr ⟨x,Finset.mem_univ x,rfl⟩⟩

def residualDomainPoint (r : X→E) (V : Set E) (hv : ∀ x,r x∈V)
    (d : residualSupport r) : V :=
  ⟨d.val,by
    obtain ⟨x,_,hx⟩ := Finset.mem_image.mp d.property
    rw [← hx]
    exact hv x⟩

def shiftedActualReader {sigma : X→S}
    (M : MarkedMix (C:=C) (E:=E) (H:=H) sigma) (t : Option S)
    (V : Set E) (hV : ∀ (r : V) c,(M.z0+M.value t+r.val,c)∈M.D)
    (c : C) (r : V) : H :=
  M.comp ⟨(M.z0+M.value t+r.val,c),hV r c⟩

theorem shifted_reader_on_support {sigma : X→S}
    (M : MarkedMix (C:=C) (E:=E) (H:=H) sigma) (t : Option S)
    (V : Set E) (hV : ∀ (r : V) c,(M.z0+M.value t+r.val,c)∈M.D)
    (hv : ∀ x,M.residual x∈V) (x : X) (c : C) :
    mixedResponse M t x c=shiftedActualReader M t V hV c
      (residualDomainPoint M.residual V hv (residualIndex M.residual x)) := by
  unfold mixedResponse shiftedActualReader
  congr 1

theorem residual_shift_isometry (z r r' : E) :
    dist (z+r) (z+r')=dist r r' := by
  simp only [dist_eq_norm]
  congr 1
  abel

-- A correction is one affine map per context and ONE common function.
-- It is defined on the declared actual domain, not a freely fitted table.
structure ReaderCorrection (V : Set E) where
  intercept : C→H
  linear : C→E→ₗ[ℝ] H
  common : V→H

def correctedReader (V : Set E) (F : C→V→H)
    (A : ReaderCorrection (C:=C) (H:=H) V) (c : C) (r : V) : H :=
  F c r-(A.intercept c+A.linear c r.val+A.common r)

def admissibleCorrection (V : Set E) (F : C→V→H)
    (A : ReaderCorrection (C:=C) (H:=H) V) : Prop :=
  ∀ c,(lipConstants (correctedReader V F A c)).Nonempty

def correctionSlope (V : Set E) (F : C→V→H)
    (A : ReaderCorrection (C:=C) (H:=H) V) (c : C) : ℝ :=
  optimalLip (correctedReader V F A c)

def correctionBudget (V : Set E) (F : C→V→H) (nu : C→ℝ)
    (A : ReaderCorrection (C:=C) (H:=H) V) : ℝ :=
  Real.sqrt (∑ c,nu c*(correctionSlope V F A c)^2)

def correctionBudgetSet (V : Set E) (F : C→V→H) (nu : C→ℝ) : Set ℝ :=
  {b | ∃ A : ReaderCorrection (C:=C) (H:=H) V,
    admissibleCorrection V F A ∧ b=correctionBudget V F nu A}

/- Paper: Definition 636 "Difference of the laws of the residual" (Section 6.7). -/
def readerOmega (V : Set E) (F : C→V→H) (nu : C→ℝ) : ℝ :=
  sInf (correctionBudgetSet V F nu)

theorem correctionSlope_contract (V : Set E) (F : C→V→H)
    (A : ReaderCorrection (C:=C) (H:=H) V)
    (ha : admissibleCorrection V F A) (c : C) :
    correctionSlope V F A c∈lipConstants (correctedReader V F A c) :=
  optimalLip_mem _ (ha c)

theorem correctionBudgetSet_nonneg (V : Set E) (F : C→V→H) (nu : C→ℝ)
    (b : ℝ) (hb : b∈correctionBudgetSet V F nu) : 0≤b := by
  obtain ⟨A,ha,rfl⟩ := hb
  exact Real.sqrt_nonneg _

end ActualDomain

section ShiftedR
variable {X S C E H : Type*} [Fintype X] [Fintype S] [DecidableEq S] [Fintype C]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/- Paper: Definition 636 "Difference of the laws of the residual" (Section 6.7). -/
def actualResidualWbar {sigma : X→S}
    (M : MarkedMix (C:=C) (E:=E) (H:=H) sigma) (mu : X→ℝ) : ℝ :=
  Real.sqrt (∑ s,classMass sigma mu s*
    (conditionalW1 mu sigma (residualIndex M.residual)
      (fun d : residualSupport M.residual=>d.val) s)^2)

-- The factorization is obtained from M.comp on its actual
-- domain, not supplied as a separate hG assumption.
/- Paper: Theorem 639 "Repeated recognition after deletion" (Section 6.7);
   Proposition 654 "Simultaneous payment for two ways of reading" (Section 6.8). -/
theorem actual_residual_independence {sigma : X→S}
    (M : MarkedMix (C:=C) (E:=E) (H:=H) sigma) (mu : X→ℝ) (nu : C→ℝ)
    (hm : ∀ s,classMass sigma mu s≠0)
    (hi : ∀ s,residualClassLaw mu sigma (residualIndex M.residual) s=
      residualLaw mu (residualIndex M.residual)) :
    ∀ t,actualRegeneration M mu nu t=0 := by
  let V : Option S→Set E := fun t=>{r | ∀ c,(M.z0+M.value t+r,c)∈M.D}
  have hV : ∀ t (r : V t) c,(M.z0+M.value t+r.val,c)∈M.D :=
    fun t r c=>r.property c
  have hv : ∀ t x,M.residual x∈V t := fun t x c=>M.valid t x c
  let G := fun t c d=>shiftedActualReader M t (V t) (hV t) c
    (residualDomainPoint M.residual (V t) (hv t) d)
  exact actual_independent_residual_all_values M mu nu hm
    (residualIndex M.residual) (fun d=>d.val) (fun x=>rfl) G
    (fun t x c=>shifted_reader_on_support M t (V t) (hV t) (hv t) x c) hi

-- Take the actual infimum over all finite admissible
-- affine/common corrections on the declared shifted domain V.
/- Paper: Theorem 639 "Repeated recognition after deletion" (Section 6.7);
   Corollary 645 "Shift of the reference point" (Section 6.7). -/
theorem actual_shifted_R_omega {sigma : X→S}
    (M : MarkedMix (C:=C) (E:=E) (H:=H) sigma) (mu : X→ℝ) (nu : C→ℝ)
    (hmu : ∀ x,0≤ mu x) (hmu1 : ∑ x,mu x=1)
    (hn : ∀ c,0≤nu c) (hn1 : ∑ c,nu c=1)
    (hm : ∀ s,0<classMass sigma mu s)
    (hR : ∀ s,classAverage sigma mu M.residual s=0)
    (t : Option S) (V : Set E)
    (hV : ∀ (r : V) c,(M.z0+M.value t+r.val,c)∈M.D)
    (hv : ∀ x,M.residual x∈V)
    (hne : (correctionBudgetSet V (shiftedActualReader M t V hV) nu).Nonempty) :
    actualRegeneration M mu nu t≤actualResidualWbar M mu*
      readerOmega V (shiftedActualReader M t V hV) nu := by
  let F := shiftedActualReader M t V hV
  let R := residualIndex M.residual
  let e := fun d : residualSupport M.residual=>d.val
  let inc := residualDomainPoint M.residual V hv
  unfold readerOmega
  apply transport_infimum _ _ (Real.sqrt_nonneg _) _ hne
  rintro b ⟨A,hA,rfl⟩
  let G := fun c d=>correctedReader V F A c (inc d)
  let L := correctionSlope V F A
  have hL : ∀ c,0≤L c := fun c=>(correctionSlope_contract V F A hA c).1
  have hLip : ∀ c i j,‖G c i-G c j‖≤L c*dist (e i) (e j) :=
    fun c i j=>(correctionSlope_contract V F A hA c).2 (inc i) (inc j)
  have hG : ∀ x c,mixedResponse M t x c=
      A.intercept c+A.linear c (M.residual x)+A.common (inc (R x))+G c (R x) := by
    intro x c
    rw [shifted_reader_on_support M t V hV hv x c]
    change F c (inc (R x))=A.intercept c+A.linear c (M.residual x)+
      A.common (inc (R x))+correctedReader V F A c (inc (R x))
    unfold correctedReader
    change F c (inc (R x))=A.intercept c+A.linear c (M.residual x)+
      A.common (inc (R x))+(F c (inc (R x))-
        (A.intercept c+A.linear c (M.residual x)+A.common (inc (R x))))
    abel
  exact actual_transport_corrected M mu nu hmu hmu1 hn hn1 hm hR
    R e (fun x=>rfl) G A.intercept A.linear (fun d=>A.common (inc d))
    t hG L hL hLip

end ShiftedR
end
end LTIntRelease.LTInt.P05
