/- Formation and reuse of semantic structures.
Related numbered paper statements: 356. -/
import LTIntRelease.Chapter06.Core.PhysicalQ

namespace LTIntRelease.LTInt.P05

open Finset Set

open scoped BigOperators RealInnerProductSpace

noncomputable section

section ActualCut

variable {X I C E V H : Type*} [Fintype X] [Fintype I] [Fintype C]
  [DecidableEq I]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

variable (mu : X→ℝ) (h : I→X→ℝ) (nu : C→ℝ)

structure EarlyCut (E C : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  Z : X→E
  domain : Set (E×C)
  natural_mem : ∀ x c,(Z x,c)∈domain
  deleted_mem : ∀ x c,(Z x-basisProject mu h Z x,c)∈domain

variable (A : EarlyCut mu h E C)

def earlyArg (deleted : Bool) (x : X) (c : C) : A.domain :=
  if deleted then ⟨(A.Z x-basisProject mu h A.Z x,c),A.deleted_mem x c⟩
  else ⟨(A.Z x,c),A.natural_mem x c⟩

structure ActualCut (V H : Type*)
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] where
  read : A.domain→V
  domain : Set V
  suffix : domain→H
  natural_mem : ∀ x c,read (earlyArg mu h A false x c)∈domain
  qdeleted_mem : ∀ x c,
    read (earlyArg mu h A false x c) -
      rawDirectionalQ mu h nu (fun y d=>read (earlyArg mu h A false y d)) x c∈domain

variable (B : ActualCut mu h nu A V H)

def cutNatural : X→C→V := fun x c=>B.read (earlyArg mu h A false x c)

def cutEarlyDeleted : X→C→V := fun x c=>B.read (earlyArg mu h A true x c)

def cutLateDeleted : X→C→V :=
  fun x c=>cutNatural mu h nu A B x c-
    rawDirectionalQ mu h nu (cutNatural mu h nu A B) x c

def cutY : X→C→H :=
  fun x c=>B.suffix ⟨cutNatural mu h nu A B x c,B.natural_mem x c⟩

def cutYLateDeleted : X→C→H :=
  fun x c=>B.suffix ⟨cutLateDeleted mu h nu A B x c,B.qdeleted_mem x c⟩

def cutVQ := directionalTable mu h nu (cutNatural mu h nu A B)

def cutVMinusQ := directionalTable mu h nu (cutEarlyDeleted mu h nu A B)

def cutYQ := directionalTable mu h nu (cutY mu h nu A B)

def cutR := directionalTable mu h nu (cutYLateDeleted mu h nu A B)

def cutLambda := actualSecant (cutVQ mu h nu A B)
  (cutYQ mu h nu A B) (cutR mu h nu A B)

def cutGamma := ‖cutR mu h nu A B‖

theorem cut_zero_same_response (hn : ∀ c,0<nu c)
    (hz : cutVQ mu h nu A B=0) :
    cutYQ mu h nu A B=cutR mu h nu A B := by
  have hz' := rawDirectionalQ_zero_of_table_zero mu h nu hn
    (cutNatural mu h nu A B) hz
  have he : cutY mu h nu A B=cutYLateDeleted mu h nu A B := by
    funext x c
    apply congrArg B.suffix
    apply Subtype.ext
    change cutNatural mu h nu A B x c=cutLateDeleted mu h nu A B x c
    simp [cutLateDeleted,hz']
  unfold cutYQ cutR
  rw [he]

theorem cut_output_projected_error
    (hm : ∀ x,0≤ mu x) (hn : ∀ c,0≤nu c)
    (hn1 : ∑ c,nu c=1)
    (ho : ∀ i j,(∑ x,mu x*h i x*h j x)=if i=j then 1 else 0)
    (target : X→C→H) (e : ℝ)
    (he : weightedRMS mu (fun x=>weightedL2 nu
      (fun c=>cutY mu h nu A B x c-target x c))≤e) :
    ‖cutYQ mu h nu A B-directionalTable mu h nu target‖≤e := by
  unfold cutYQ
  rw [← directionalTable_sub]
  exact (directionalTable_contraction mu h nu hm hn hn1 ho _).trans he

/- Paper statement 356 (partial). -/
theorem actual_cut_nonlinear_use
    (hm : ∀ x,0≤ mu x) (hn : ∀ c,0<nu c)
    (hn1 : ∑ c,nu c=1)
    (ho : ∀ i j,(∑ x,mu x*h i x*h j x)=if i=j then 1 else 0)
    (target : X→C→H) (e beta : ℝ)
    (he : weightedRMS mu (fun x=>weightedL2 nu
      (fun c=>cutY mu h nu A B x c-target x c))≤e)
    (hb : ‖cutVMinusQ mu h nu A B‖≤beta)
    (hg : cutLambda mu h nu A B*beta+cutGamma mu h nu A B<
      ‖directionalTable mu h nu target‖-e) :
    let v := cutVQ mu h nu A B
    let vminus := cutVMinusQ mu h nu A B
    let y := cutYQ mu h nu A B
    let r := cutR mu h nu A B
    let t := directionalTable mu h nu target
    let l := cutLambda mu h nu A B
    let g := cutGamma mu h nu A B
    0<l ∧ 0<‖v‖ ∧ (‖t‖-e-g)/l≤‖v‖ ∧
      (‖t‖-e-g)/l-beta≤directedUse v vminus ∧
      0<directedUse v vminus ∧ ‖t‖-e-g≤directedUse y r ∧
      0<directedUse y r ∧ ‖y-r-t‖≤e+g :=
  nonlinear_suffix_use _ _ _ _ (directionalTable mu h nu target) e beta
    (cut_zero_same_response mu h nu A B hn)
    (cut_output_projected_error mu h nu A B hm (fun c=>(hn c).le) hn1 ho target e he)
    hb hg

/- Paper statement 356 (partial). -/
theorem actual_cut_half_gap
    (hm : ∀ x,0≤ mu x) (hn : ∀ c,0<nu c)
    (hn1 : ∑ c,nu c=1)
    (ho : ∀ i j,(∑ x,mu x*h i x*h j x)=if i=j then 1 else 0)
    (target : X→C→H) (e beta : ℝ)
    (he : weightedRMS mu (fun x=>weightedL2 nu
      (fun c=>cutY mu h nu A B x c-target x c))≤e)
    (hb : ‖cutVMinusQ mu h nu A B‖≤beta)
    (hg : cutLambda mu h nu A B*(2*beta)+cutGamma mu h nu A B<
      ‖directionalTable mu h nu target‖-e) :
    ‖cutVQ mu h nu A B‖/2<
      directedUse (cutVQ mu h nu A B) (cutVMinusQ mu h nu A B) :=
  nonlinear_suffix_half_gap _ _ _ _ (directionalTable mu h nu target) e beta
    (cut_zero_same_response mu h nu A B hn)
    (cut_output_projected_error mu h nu A B hm (fun c=>(hn c).le) hn1 ho target e he)
    hb hg

end ActualCut

section FirstCertificate

variable {N : ℕ}

end FirstCertificate

end

end LTIntRelease.LTInt.P05

