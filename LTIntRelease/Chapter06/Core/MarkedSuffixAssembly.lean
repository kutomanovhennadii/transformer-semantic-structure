/- Formation and reuse of semantic structures.
Related numbered paper statements: 349, 357, 390, 391, 394. -/
import LTIntRelease.Chapter06.Core.FullClassQBridge

import LTIntRelease.Chapter06.Core.PhysicalGraph

namespace LTIntRelease.LTInt.P05

open Finset Set

open scoped BigOperators RealInnerProductSpace

noncomputable section

section MarkedEarly

variable {X S I C E V H : Type*}
  [Fintype X] [Fintype S] [DecidableEq S] [Fintype I] [DecidableEq I]
  [Fintype C] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

variable {sigma : X→S} (M : MarkedMix (C:=C) (E:=E) (H:=V) sigma)

variable (mu : X→ℝ) (k : I→S→ℝ)

/- Paper statement 349 (partial). -/
theorem marked_class_average (hm : ∀ s,classMass sigma mu s≠0)
    (hR : ∀ s,classAverage sigma mu M.residual s=0) (s : S) :
    classAverage sigma mu M.actual s=M.z0+M.value (some s) := by
  have he : M.actual=(fun x=>M.z0+M.value (some (sigma x))+M.residual x) :=
    funext M.natural_eq
  rw [he,classAverage_add,classAverage_class_function sigma mu
    (fun t=>M.z0+M.value (some t)) s (hm s),hR s,add_zero]

/- Paper statement 349 (partial). -/
theorem marked_mean_center (hm : ∀ s,classMass sigma mu s≠0)
    (hp1 : ∑ s,classMass sigma mu s=1)
    (hR : ∀ s,classAverage sigma mu M.residual s=0)
    (hJ : weightedMean (classMass sigma mu) (fun s=>M.value (some s))=0) :
    weightedMean mu M.actual=M.z0 := by
  rw [← average_over_classes sigma mu M.actual hm]
  rw [funext (marked_class_average M mu hm hR)]
  unfold weightedMean at hJ ⊢
  simp only [smul_add,Finset.sum_add_distrib,← Finset.sum_smul,hp1,one_smul,hJ,add_zero]

/- Paper statements 349 (partial), 391 (partial), 394 (partial). -/
theorem marked_projection_is_value
    (hp1 : ∑ s,classMass sigma mu s=1)
    (hm : ∀ s,classMass sigma mu s≠0)
    (hc : ∀ i,∑ s,classMass sigma mu s*k i s=0)
    (ho : ∀ i j,(∑ s,classMass sigma mu s*k i s*k j s)=if i=j then 1 else 0)
    (hspan : ∀ v : S→ℝ,(∑ s,classMass sigma mu s*v s=0)→
      ∃ a : I→ℝ,v=basisSynthesis k a)
    (hR : ∀ s,classAverage sigma mu M.residual s=0)
    (hJ : weightedMean (classMass sigma mu) (fun s=>M.value (some s))=0)
    (x : X) :
    basisProject mu (fun i y=>k i (sigma y)) M.actual x=M.value (some (sigma x)) := by
  rw [full_class_vector_projection sigma mu k hp1 hm hc ho hspan,
    marked_class_average M mu hm hR,marked_mean_center M mu hm hp1 hR hJ]
  abel

variable (h : I→X→ℝ)

variable (hproj : ∀ x,basisProject mu h M.actual x=M.value (some (sigma x)))

def markedEarlyCut : EarlyCut mu h E C where
  Z := M.actual
  domain := M.D
  natural_mem := fun x c=>by rw [M.natural_eq]; exact M.valid _ x c
  deleted_mem := fun x c=>by
    have he : M.actual x-basisProject mu h M.actual x=
        M.z0+M.value none+M.residual x := by
      rw [hproj,M.natural_eq,M.neutral]
      abel
    rw [he]
    exact M.valid none x c

/- Paper statement 357 (partial). -/
theorem marked_early_natural_argument (x : X) (c : C) :
    (earlyArg mu h (markedEarlyCut M mu h hproj) false x c).val=(M.actual x,c) := rfl

/- Paper statement 357 (partial). -/
theorem marked_early_neutral_argument (x : X) (c : C) :
    (earlyArg mu h (markedEarlyCut M mu h hproj) true x c).val=
      (M.z0+M.value none+M.residual x,c) := by
  change (M.actual x-basisProject mu h M.actual x,c)=_
  congr 1
  rw [hproj,M.natural_eq,M.neutral]
  abel

variable (nu : C→ℝ) (D : Set V) (K : D→H)

variable (hD : ∀ x c,naturalResponse M x c∈D)
  (hQ : ∀ x c,naturalResponse M x c-
    rawDirectionalQ mu h nu (naturalResponse M) x c∈D)

def markedActualCut :
    ActualCut mu h nu (markedEarlyCut M mu h hproj) V H where
  read := M.comp
  domain := D
  suffix := K
  natural_mem := hD
  qdeleted_mem := hQ

/- Paper statements 357 (partial), 390 (partial). -/
theorem marked_cut_natural :
    cutNatural mu h nu (markedEarlyCut M mu h hproj)
      (markedActualCut M mu h hproj nu D K hD hQ)=naturalResponse M := rfl

/- Paper statements 357 (partial), 390 (partial). -/
theorem marked_cut_neutral :
    cutEarlyDeleted mu h nu (markedEarlyCut M mu h hproj)
      (markedActualCut M mu h hproj nu D K hD hQ)=mixedResponse M none := by
  funext x c
  change M.comp (earlyArg mu h (markedEarlyCut M mu h hproj) true x c)=
    M.comp ⟨(M.z0+M.value none+M.residual x,c),M.valid none x c⟩
  apply congrArg M.comp
  apply Subtype.ext
  exact marked_early_neutral_argument M mu h hproj x c

end MarkedEarly

section SC3Geometry

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/- Paper statement 357 (partial). -/
theorem sc3_secant_quantitative (v val vm : V) (y r f : H)
    (e rhoHat rho0 : ℝ) (hzero : v=0→y=r)
    (he : ‖y-f‖≤e) (hval : ‖v-val‖≤rhoHat)
    (hminus : ‖vm‖≤rho0) (hl : 0<actualSecant v y r)
    (hg : actualSecant v y r*rhoHat+‖r‖<‖f‖-e) :
    let l := actualSecant v y r
    let lower := (‖f‖-e-‖r‖)/l
    lower≤‖v‖ ∧ ‖v-val‖≤rhoHat ∧ lower-rhoHat≤‖val‖ ∧
      0<‖val‖ ∧ ‖f‖-e-‖r‖≤directedUse y r ∧
      ‖y-r-f‖≤e+‖r‖ ∧
      (l*rho0+‖r‖<‖f‖-e→0<directedUse v vm) := by
  dsimp only
  have hr := (norm_nonneg (v-val)).trans hval
  have hlower := (nonlinear_suffix_lower v y r f e hzero he hl).2
  have hstrict : rhoHat<(‖f‖-e-‖r‖)/actualSecant v y r := by
    apply (lt_div_iff₀ hl).mpr
    rw [mul_comm]
    linarith
  have hv := value_norm_lower v val
  have hvalpos : 0<‖val‖ := by linarith
  have htar := value_norm_lower f y
  rw [norm_sub_rev] at htar
  have hy : 0<‖y‖ := by linarith [mul_nonneg hl.le hr,norm_nonneg r]
  have hj := regeneration_gap y r f hy e ‖r‖ he le_rfl
  have hmatch : ‖y-r-f‖≤e+‖r‖ := by
    have hx : y-r-f=(y-f)+(-r) := by abel
    rw [hx]
    exact (norm_add_le _ _).trans (by rw [norm_neg]; linarith)
  refine ⟨hlower,hval,by linarith,hvalpos,hj,hmatch,?_⟩
  intro hgap
  exact (nonlinear_suffix_use v vm y r f e rho0 hzero he hminus hgap).2.2.2.2.1

end SC3Geometry

section ActualSC3

variable {X S I C E V H : Type*}
  [Fintype X] [Fintype S] [DecidableEq S] [Fintype I] [DecidableEq I]
  [Fintype C] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

variable {sigma : X→S} (M : MarkedMix (C:=C) (E:=E) (H:=V) sigma)

variable (mu : X→ℝ) (k : I→S→ℝ) (nu : C→ℝ)

variable (A : EarlyCut mu (fun i x=>k i (sigma x)) E C) (B : ActualCut mu (fun i x=>k i (sigma x)) nu A V H)

/- Paper statement 357 (partial). -/
theorem actual_sc3_marked
    (hN : cutNatural mu (fun i x=>k i (sigma x)) nu A B=naturalResponse M)
    (h0 : cutEarlyDeleted mu (fun i x=>k i (sigma x)) nu A B=mixedResponse M none)
    (hmu : ∀ x,0≤ mu x) (hmu1 : ∑ x,mu x=1)
    (hm : ∀ s,0<classMass sigma mu s)
    (hc : ∀ i,∑ s,classMass sigma mu s*k i s=0)
    (ho : ∀ i j,(∑ s,classMass sigma mu s*k i s*k j s)=if i=j then 1 else 0)
    (hspan : ∀ v : S→ℝ,(∑ s,classMass sigma mu s*v s=0)→
      ∃ a : I→ℝ,v=basisSynthesis k a)
    (hn : ∀ c,0<nu c) (hn1 : ∑ c,nu c=1)
    (target : X→C→H) (e : ℝ)
    (he : weightedRMS mu (fun x=>weightedL2 nu
      (fun c=>cutY mu (fun i x=>k i (sigma x)) nu A B x c-target x c))≤e)
    (hl : 0<cutLambda mu (fun i x=>k i (sigma x)) nu A B)
    (hg : cutLambda mu (fun i x=>k i (sigma x)) nu A B*
      regenerationHat (classMass sigma mu) (actualClassTable M mu nu)+
      cutGamma mu (fun i x=>k i (sigma x)) nu A B<‖directionalTable mu (fun i x=>k i (sigma x)) nu target‖-e) :
    let v := cutVQ mu (fun i x=>k i (sigma x)) nu A B
    let val := directionalTable mu (fun i x=>k i (sigma x)) nu (actualValueTable M mu)
    let vm := cutVMinusQ mu (fun i x=>k i (sigma x)) nu A B
    let y := cutYQ mu (fun i x=>k i (sigma x)) nu A B
    let r := cutR mu (fun i x=>k i (sigma x)) nu A B
    let f := directionalTable mu (fun i x=>k i (sigma x)) nu target
    let l := cutLambda mu (fun i x=>k i (sigma x)) nu A B
    let g := cutGamma mu (fun i x=>k i (sigma x)) nu A B
    let rhoHat := regenerationHat (classMass sigma mu) (actualClassTable M mu nu)
    let rho0 := actualRegeneration M mu nu none
    let lower := (‖f‖-e-g)/l
    lower≤‖v‖ ∧ ‖v-val‖≤rhoHat ∧ lower-rhoHat≤‖val‖ ∧
      0<‖val‖ ∧ ‖f‖-e-g≤directedUse y r ∧
      ‖y-r-f‖≤e+g ∧ (l*rho0+g<‖f‖-e→0<directedUse v vm) := by
  dsimp only
  have hv : ‖cutVQ mu (fun i x=>k i (sigma x)) nu A B-directionalTable mu (fun i x=>k i (sigma x)) nu (actualValueTable M mu)‖≤
      regenerationHat (classMass sigma mu) (actualClassTable M mu nu) := by
    unfold cutVQ
    rw [hN]
    exact actual_sc1_directional_bridge M mu k nu hmu hmu1 hm hc ho hspan
  have hm0 : ‖cutVMinusQ mu (fun i x=>k i (sigma x)) nu A B‖≤actualRegeneration M mu nu none := by
    unfold cutVMinusQ
    rw [h0,actual_fixed_directional_bridge M mu k nu hmu hmu1 hm hc ho hspan]
  exact sc3_secant_quantitative _ _ _ _ _ _ e _ _
    (cut_zero_same_response mu (fun i x=>k i (sigma x)) nu A B hn)
    (cut_output_projected_error mu (fun i x=>k i (sigma x)) nu A B hmu (fun c=>(hn c).le) hn1
      (lifted_class_orthonormal sigma mu k ho) target e he) hv hm0 hl hg

end ActualSC3

section CommonOutput

variable {X I C E H : Type*} [Fintype X] [Fintype I] [DecidableEq I] [Fintype C]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

variable (mu : X→ℝ) (h : I→X→ℝ) (nu : C→ℝ)
  (A : EarlyCut mu h E C)

variable {N : ℕ} (V : Fin (N+1)→Type*)
  [∀ j,NormedAddCommGroup (V j)] [∀ j,InnerProductSpace ℝ (V j)]

variable (B : ∀ j,ActualCut mu h nu A (V j) H)

/- Paper statement 357 (partial). -/
theorem cut_family_common_output (Y : A.domain→H)
    (hcomp : ∀ j (d : A.domain) (hd : (B j).read d∈(B j).domain),
      (B j).suffix ⟨(B j).read d,hd⟩=Y d) :
    ∀ j,cutY mu h nu A (B j)=fun x c=>Y (earlyArg mu h A false x c) := by
  intro j
  funext x c
  exact hcomp j _ ((B j).natural_mem x c)

/- Paper statement 357 (partial). -/
theorem cut_family_common_projected_output (Y : A.domain→H)
    (hcomp : ∀ j (d : A.domain) (hd : (B j).read d∈(B j).domain),
      (B j).suffix ⟨(B j).read d,hd⟩=Y d) :
    ∀ i j,cutYQ mu h nu A (B i)=cutYQ mu h nu A (B j) := by
  intro i j
  unfold cutYQ
  rw [cut_family_common_output mu h nu A V B Y hcomp i,
    cut_family_common_output mu h nu A V B Y hcomp j]

end CommonOutput

end

end LTIntRelease.LTInt.P05

