/- Formation and reuse of semantic structures.
Related numbered paper statements: 328, 330, 333, 334, 335, 336, 339. -/
import LTIntRelease.Chapter06.Core.ActualNLL

import LTIntRelease.Chapter06.Core.InactiveStep

namespace LTIntRelease.LTInt.P05

open Finset Set Filter

open scoped BigOperators Topology

noncomputable section

section SlotContract

variable {X I J W P : Type*} [Fintype X] [DecidableEq X]
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [TopologicalSpace P]

def slotRisk (R : (X→I→ℝ)→ℝ) (b : X→I→ℝ) (a : W→X→J→ℝ)
    (z : (I→J→ℝ)×W) : ℝ :=
  R (slotTable b z.1 (a z.2))

-- Contract for the actual independent physical parameter slot.
-- It is required only for w in the admitted open parameter set.

/- Paper statement 328 (partial). -/
structure ActualIndependentSlot (Rfull : P→ℝ) (R : (X→I→ℝ)→ℝ)
    (b : X→I→ℝ) (a : W→X→J→ℝ) where
  domain : Set W
  domain_open : IsOpen domain
  embed : ((I→J→ℝ)×W)→P
  risk_eq : ∀ A w,w∈domain→Rfull (embed (A,w))=slotRisk R b a (A,w)

/- Paper statement 328 (partial). -/
theorem full_inactive_risk_invariant (Rfull : P→ℝ)
    (R : (X→I→ℝ)→ℝ) (b : X→I→ℝ) (a : W→X→J→ℝ)
    (C : ActualIndependentSlot Rfull R b a) (w : W) (hw : w∈C.domain) :
    Rfull (C.embed (0,w))=R b := by
  rw [C.risk_eq 0 w hw]
  change R (slotTable b 0 (a w))=R b
  exact congrArg R (slot_zero_table b (a w))

/- Paper statement 339 (partial). -/
theorem actual_slot_local_min (Rfull : P→ℝ)
    (R : (X→I→ℝ)→ℝ) (b : X→I→ℝ) (a : W→X→J→ℝ)
    (C : ActualIndependentSlot Rfull R b a) (A : I→J→ℝ) (w : W)
    (hw : w∈C.domain) (hcont : ContinuousAt C.embed (A,w))
    (hmin : IsLocalMin Rfull (C.embed (A,w))) :
    IsLocalMin (slotRisk R b a) (A,w) := by
  have hh := hmin.comp_continuous hcont
  change ∀ᶠ q in 𝓝 (A,w),
    Rfull (C.embed (A,w))≤Rfull (C.embed q) at hh
  have hd : ∀ᶠ q : (I→J→ℝ)×W in 𝓝 (A,w),q.2∈C.domain :=
    continuous_snd.continuousAt.eventually (C.domain_open.mem_nhds hw)
  change ∀ᶠ q in 𝓝 (A,w),slotRisk R b a (A,w)≤slotRisk R b a q
  filter_upwards [hh,hd] with q hq hqd
  rw [C.risk_eq A w hw,C.risk_eq q.1 q.2 hqd] at hq
  exact hq

/- Paper statement 339 (partial). -/
theorem actual_full_slot_matrix_balance (Rfull : P→ℝ)
    (R : (X→I→ℝ)→ℝ) (b : X→I→ℝ) (a : W→X→J→ℝ)
    (C : ActualIndependentSlot Rfull R b a) (A : I→J→ℝ) (w : W)
    (hw : w∈C.domain) (hcont : ContinuousAt C.embed (A,w))
    (hmin : IsLocalMin Rfull (C.embed (A,w)))
    (L : (X→I→ℝ)→L[ℝ] ℝ)
    (hR : HasFDerivAt R L (slotTable b A (a w))) :
    ∀ i j,matrixSignal L (a w) i j=0 := by
  have hm := actual_slot_local_min Rfull R b a C A w hw hcont hmin
  have hc : ContinuousAt (fun Q : I→J→ℝ=>(Q,w)) A :=
    continuousAt_id.prodMk continuous_const.continuousAt
  apply slot_matrix_local_balance R b A (a w) L hR
  exact hc.eventually hm

/- Paper statement 339 (partial). -/
theorem actual_full_slot_setting_balance (Rfull : P→ℝ)
    (R : (X→I→ℝ)→ℝ) (b : X→I→ℝ) (a : W→X→J→ℝ)
    (C : ActualIndependentSlot Rfull R b a) (A : I→J→ℝ) (w : W)
    (hw : w∈C.domain) (hcont : ContinuousAt C.embed (A,w))
    (hmin : IsLocalMin Rfull (C.embed (A,w)))
    (L : (X→I→ℝ)→L[ℝ] ℝ)
    (hR : HasFDerivAt R L (slotTable b A (a w)))
    (path : ℝ→W) (hp0 : path 0=w) (hp : ContinuousAt path 0)
    (da : X→J→ℝ) (ha : ∀ x j,HasDerivAt (fun t=>a (path t) x j) (da x j) 0) :
    (∑ x,∑ i,boundarySensitivity L x i*∑ j,A i j*da x j)=0 := by
  have hm := actual_slot_local_min Rfull R b a C A w hw hcont hmin
  have hc : ContinuousAt (fun v : W=>(A,v)) w :=
    continuous_const.continuousAt.prodMk continuousAt_id
  exact slot_setting_local_balance R b A a w path hp0 hp da L ha hR
    (hm.comp_continuous hc)

-- The actual whole-Xi indicator uses all the feature coordinates of
-- the independently trainable elements, which may have different sizes.

/- Paper statement 339 (partial). -/
theorem actual_whole_boundary_indicator {E S : Type*} [Fintype E]
    [Fintype S] [DecidableEq S]
    (J' : E→Type*) [∀ e,Fintype (J' e)]
    (L : (X→I→ℝ)→L[ℝ] ℝ) (feature : (e : E)→X→J' e→ℝ)
    (tag : X→Option S) (s : S) (c : (e : E)→J' e→ℝ)
    (hrep : ∀ x,(if tag x=some s then (1:ℝ) else 0)=
      ∑ e,∑ j,c e j*feature e x j)
    (hbal : ∀ e i j,matrixSignal L (feature e) i j=0) :
    ∀ i,classSum tag (fun x=>boundarySensitivity L x i) (some s)=0 := by
  classical
  apply whole_zone_indicator_balance tag s (boundarySensitivity L)
    (fun f : Sigma J'=>fun x=>feature f.1 x f.2) (fun f=>c f.1 f.2)
  · intro x
    rw [Fintype.sum_sigma]
    exact hrep x
  · intro f i
    exact hbal f.1 i f.2

end SlotContract

section InactiveImprovements

variable {X I J U W P : Type*} [Fintype X] [DecidableEq X]
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype U] [DecidableEq U] [NormedAddCommGroup W] [NormedSpace ℝ W]
  [TopologicalSpace P]

def inactiveFrobeniusCurve (R : (X→I→ℝ)→ℝ) (b : X→I→ℝ)
    (a : X→J→ℝ) (L : (X→I→ℝ)→L[ℝ] ℝ) (t : ℝ) : ℝ :=
  let M := matrixSignal L a
  R (slotTable b (t • (fun i j=>-M i j/frobeniusNorm M)) a)

/- Paper statement 330 (full). -/
theorem inactive_frobenius_curve_zero (R : (X→I→ℝ)→ℝ) (b : X→I→ℝ)
    (a : X→J→ℝ) (L : (X→I→ℝ)→L[ℝ] ℝ) :
    inactiveFrobeniusCurve R b a L 0=R b := by
  unfold inactiveFrobeniusCurve
  simp only [zero_smul]
  exact congrArg R (slot_zero_table b a)

/- Paper statement 330 (full). -/
theorem inactive_frobenius_descent (R : (X→I→ℝ)→ℝ) (b : X→I→ℝ)
    (a : X→J→ℝ) (L : (X→I→ℝ)→L[ℝ] ℝ)
    (hR : HasFDerivAt R L b) (hm : ∃ i j,matrixSignal L a i j≠0) :
    ∃ t>0,inactiveFrobeniusCurve R b a L t<R b := by
  have hd := actual_inactive_matrix_variation R b a L hR hm
  have he := negative_derivative_eventual_descent (inactiveFrobeniusCurve R b a L)
    (frobeniusNorm (matrixSignal L a)) (frobeniusNorm_pos _ hm) hd
  have hp : ∀ᶠ t in 𝓝[>] (0:ℝ),0<t := self_mem_nhdsWithin
  have hh : ∀ᶠ t in 𝓝[>] (0:ℝ),0<t ∧ inactiveFrobeniusCurve R b a L t<R b := by
    filter_upwards [hp,he] with t ht hh
    exact ⟨ht,by simpa [inactive_frobenius_curve_zero] using hh⟩
  exact hh.exists

/- Paper statements 333 (full), 335 (partial). -/
theorem actual_H1_visible (Rfull : P→ℝ)
    (R : (X→I→ℝ)→ℝ) (b : X→I→ℝ) (a : W→X→J→ℝ)
    (C : ActualIndependentSlot Rfull R b a) (w0 : W) (hw0 : w0∈C.domain)
    (L : (X→I→ℝ)→L[ℝ] ℝ) (hR : HasFDerivAt R L b)
    (hvisible : ∃ w∈C.domain,∃ i j,matrixSignal L (a w) i j≠0) :
    ∃ A w,w∈C.domain ∧ Rfull (C.embed (A,w))<Rfull (C.embed (0,w0)) := by
  obtain ⟨w,hw,hm⟩ := hvisible
  obtain ⟨t,ht,hd⟩ := inactive_frobenius_descent R b (a w) L hR hm
  let M := matrixSignal L (a w)
  let A := t • (fun i j=>-M i j/frobeniusNorm M)
  refine ⟨A,w,hw,?_⟩
  rw [C.risk_eq A w hw,full_inactive_risk_invariant Rfull R b a C w0 hw0]
  exact hd

/- Paper statements 334 (partial), 335 (partial). -/
theorem actual_H1_working (Rfull : P→ℝ)
    (R : (X→I→ℝ)→ℝ) (b : X→I→ℝ) (u : X→U)
    (feature : W→U→J→ℝ)
    (C : ActualIndependentSlot Rfull R b (fun w x=>feature w (u x)))
    (w0 : W) (hw0 : w0∈C.domain)
    (L : (X→I→ℝ)→L[ℝ] ℝ) (hR : HasFDerivAt R L b)
    (hu : Function.Injective u)
    (hspan : Submodule.span ℝ
      (Set.range (fun wj : C.domain×J=>fun v=>feature wj.1.val v wj.2))=⊤)
    (hn : ∃ x i,boundarySensitivity L x i≠0) :
    ∃ A w,w∈C.domain ∧ Rfull (C.embed (A,w))<Rfull (C.embed (0,w0)) := by
  obtain ⟨w,i,j,hm⟩ := visible_of_nonzero_sensitivity u hu (boundarySensitivity L)
    (fun v : C.domain=>feature v.val) hspan hn
  exact actual_H1_visible Rfull R b (fun w x=>feature w (u x)) C w0 hw0 L hR
    ⟨w.val,w.property,i,j,hm⟩

-- H2 is a separate conditional global statement. A realization of the
-- same full predictions has the same global risk, so its unused slot
-- cannot have a nonzero visible gradient at any admissible setting.

/- Paper statement 335 (partial). -/
theorem actual_H2_no_visible_free_slot (Rfull : P→ℝ)
    (R : (X→I→ℝ)→ℝ) (b : X→I→ℝ) (a : W→X→J→ℝ)
    (C : ActualIndependentSlot Rfull R b a) (w0 : W) (hw0 : w0∈C.domain)
    (L : (X→I→ℝ)→L[ℝ] ℝ) (hR : HasFDerivAt R L b)
    (hglobal : ∀ A w,w∈C.domain→Rfull (C.embed (0,w0))≤Rfull (C.embed (A,w))) :
    ∀ w∈C.domain,∀ i j,matrixSignal L (a w) i j=0 := by
  intro w hw i j
  by_contra hn
  obtain ⟨A,v,hv,hd⟩ := actual_H1_visible Rfull R b a C w0 hw0 L hR
    ⟨w,hw,i,j,hn⟩
  exact (not_lt_of_ge (hglobal A v hv)) hd

/- Paper statement 335 (partial). -/
theorem actual_H3_inf_gap (Rfull : P→ℝ)
    (R : (X→I→ℝ)→ℝ) (b : X→I→ℝ) (a : W→X→J→ℝ)
    (C : ActualIndependentSlot Rfull R b a) (w0 w : W)
    (hw0 : w0∈C.domain) (hw : w∈C.domain)
    (L : (X→I→ℝ)→L[ℝ] ℝ) (hR : HasFDerivAt R L b)
    (c Λ Rinf : ℝ) (hc : 0<c) (hΛ : 0<Λ)
    (hm : c≤frobeniusNorm (matrixSignal L (a w)))
    (hvis : ∃ i j,matrixSignal L (a w) i j≠0)
    (f' : ℝ→ℝ)
    (hd : ∀ t∈Icc (0:ℝ) (c/Λ),
      HasDerivAt (inactiveFrobeniusCurve R b (a w) L) (f' t) t)
    (hlip : ∀ t∈Icc (0:ℝ) (c/Λ),|f' t-f' 0|≤Λ*t)
    (hinf : ∀ A v,v∈C.domain→Rinf≤Rfull (C.embed (A,v))) :
    Rinf≤Rfull (C.embed (0,w0))-c^2/(2*Λ) := by
  have hd0 := actual_inactive_matrix_variation R b (a w) L hR hvis
  have ht0 : (0:ℝ)∈Icc (0:ℝ) (c/Λ) := ⟨le_rfl,div_nonneg hc.le hΛ.le⟩
  have hf0 : f' 0= -frobeniusNorm (matrixSignal L (a w)) :=
    (hd 0 ht0).deriv.symm.trans hd0.deriv
  let M := matrixSignal L (a w)
  let A := (c/Λ) • (fun i j=>-M i j/frobeniusNorm M)
  have hlow : Rinf≤ inactiveFrobeniusCurve R b (a w) L (c/Λ) := by
    have he := hinf A w hw
    rw [C.risk_eq A w hw] at he
    exact he
  have hg := inactive_inf_gap (inactiveFrobeniusCurve R b (a w) L) f'
    Rinf (frobeniusNorm M) c Λ hc hm hΛ hf0 hd hlip hlow
  rw [inactive_frobenius_curve_zero,
    ← full_inactive_risk_invariant Rfull R b a C w0 hw0] at hg
  exact hg

/- Paper statements 334 (partial), 336 (partial), 339 (partial). -/
theorem actual_H4_full_local_min_active (Rfull : P→ℝ)
    (R : (X→I→ℝ)→ℝ) (b : X→I→ℝ) (u : X→U) (feature : W→U→J→ℝ)
    (C : ActualIndependentSlot Rfull R b (fun w x=>feature w (u x)))
    (A : I→J→ℝ) (w0 : W) (hw0 : w0∈C.domain)
    (hcont : ContinuousAt C.embed (A,w0))
    (hmin : IsLocalMin Rfull (C.embed (A,w0)))
    (L : (X→I→ℝ)→L[ℝ] ℝ) (hR : HasFDerivAt R L b)
    (hu : Function.Injective u) (hconn : IsPreconnected C.domain)
    (hana : ∀ v j,AnalyticOnNhd ℝ (fun w=>feature w v j) C.domain)
    (hspan : Submodule.span ℝ
      (Set.range (fun wj : C.domain×J=>fun v=>feature wj.1.val v wj.2))=⊤)
    (hn : ∃ x i,boundarySensitivity L x i≠0) :
    A≠0 := by
  intro hz
  subst A
  have hm := actual_slot_local_min Rfull R b (fun w x=>feature w (u x))
    C 0 w0 hw0 hcont hmin
  exact (working_inactive_excluded R b L hR u hu feature C.domain w0 hw0
    C.domain_open hconn hana hspan hn) hm

end InactiveImprovements

end

end LTIntRelease.LTInt.P05

