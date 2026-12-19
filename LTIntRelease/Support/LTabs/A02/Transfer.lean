/- Shared formal support for the paper results. -/
import LTIntRelease.Support.LTabs.A02.Differential
namespace LTIntRelease.LTabs.A02
open Set Function Filter MeasureTheory
open LTIntRelease.LTabs.A01
open scoped Topology Interval
noncomputable section
variable {X X' Y Y' : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup X'] [NormedSpace ℝ X']
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Y'] [NormedSpace ℝ Y']

theorem increment_change (c : X ≃L[ℝ] X') (d : Y ≃L[ℝ] Y')
    (f : X → Y) (x y : X) :
    linChange c d f (c y)-linChange c d f (c x) = d (f y-f x) := by simp [map_sub]

theorem defect_change (c : X ≃L[ℝ] X') (d : Y ≃L[ℝ] Y')
    (f g : X → Y) (x : X) :
    linChange c d g (c x)-linChange c d f (c x) = d (g x-f x) := by simp [map_sub]

theorem bridge_defect_change {A A' B B' C C' D D' : Type*}
    [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup D'] [NormedSpace ℝ D']
    (a : A ≃ A') (b : B ≃ B') (c : C ≃ C') (d : D ≃L[ℝ] D')
    (f : A → B) (g : C → D) (u : A → C) (v : B → D) (x : A) :
    diagramDefect (changeStep a b f) (changeStep c d.toEquiv g)
      (changeStep a c u) (changeStep b d.toEquiv v) (a x) =
      d (diagramDefect f g u v x) := by
  simp [diagramDefect,map_sub]

def conjugateOperator (c : X ≃L[ℝ] X') (d : Y ≃L[ℝ] Y') :
    (X →L[ℝ] Y) →L[ℝ] (X' →L[ℝ] Y') :=
  ((ContinuousLinearMap.compL ℝ X' Y Y') (d : Y →L[ℝ] Y')).comp
    ((ContinuousLinearMap.compL ℝ X' X Y).flip (c.symm : X' →L[ℝ] X))

theorem segment_change (c : X ≃L[ℝ] X') (x h : X) (t : ℝ) :
    segment (c x) (c h) t = c (segment x h t) := by simp [A01.segment,map_add,map_smul]

variable [CompleteSpace X] [CompleteSpace X'] [CompleteSpace Y] [CompleteSpace Y']
theorem averageDerivative_change (c : X ≃L[ℝ] X') (d : Y ≃L[ℝ] Y')
    (f : X → Y) (U : Set X) (ho : IsOpen U) (hf : ContDiffOn ℝ 1 f U)
    (x h : X) (hs : MapsTo (segment x h) (Icc (0:ℝ) 1) U) :
    averageDerivative (linChange c d f) (c x) (c h) =
      conjugateCLM c d (averageDerivative f x h) := by
  have hcont := derivative_on_segment f U ho hf x h hs
  have hi := interval_apply_linear (conjugateOperator c d)
    (fun t => fderiv ℝ f (segment x h t)) hcont
  change (∫ t in (0:ℝ)..1, fderiv ℝ (linChange c d f) (segment (c x) (c h) t)) = _
  change _ = conjugateOperator c d (∫ t in (0:ℝ)..1, fderiv ℝ f (segment x h t))
  rw [hi]
  apply intervalIntegral.integral_congr
  intro t ht
  beta_reduce
  rw [segment_change,fderiv_change c d f]
  · rfl
  · have hmem := hs (show t ∈ Icc (0:ℝ) 1 by simpa [uIcc_of_le (by norm_num : (0:ℝ) ≤ 1)] using ht)
    exact (hf.contDiffAt (ho.mem_nhds hmem)).differentiableAt (by norm_num)
section Path
variable {P P' : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup P'] [NormedSpace ℝ P']

theorem path_state_integrand_change (c : X ≃L[ℝ] X') (d : Y ≃L[ℝ] Y')
    (r : Reparam P P') (f : X × P → Y) (z : X × P)
    (hp : z.2 ∈ r.source) (hf : DifferentiableAt ℝ f z) (u : X) :
    partialState (jointChange c d r f) (c z.1,r.forward z.2) (c u) =
      d (partialState f z u) := by rw [partialState_change c d r f z hp hf,c.symm_apply_apply]

theorem path_param_integrand_change (c : X ≃L[ℝ] X') (d : Y ≃L[ℝ] Y')
    (r : Reparam P P') (f : X × P → Y) (z : X × P)
    (hp : z.2 ∈ r.source) (hf : DifferentiableAt ℝ f z) (u : P) :
    partialParam (jointChange c d r f) (c z.1,r.forward z.2)
      (fderiv ℝ r.forward z.2 u) = d (partialParam f z u) := by
  rw [partialParam_change c d r f z hp hf,tangent_inverse r z.2 u hp]

theorem path_velocity_change (c : X ≃L[ℝ] X') (r : Reparam P P')
    (γ : ℝ → X × P) (t : ℝ) (v : X × P)
    (hg : HasDerivAt γ v t) (hp : (γ t).2 ∈ r.source) :
    HasDerivAt (fun s => (c (γ s).1,r.forward (γ s).2))
      (c v.1,fderiv ℝ r.forward (γ t).2 v.2) t := by
  have hg' := hg.hasFDerivAt
  have hr := (r.forward_C1.contDiffAt (r.source_open.mem_nhds hp)).differentiableAt (by norm_num)
  have hh := (((c : X →L[ℝ] X').hasFDerivAt.comp (γ t)
    hasFDerivAt_fst).prodMk (hr.hasFDerivAt.comp (γ t) hasFDerivAt_snd)).comp t hg'
  simpa using hh.hasDerivAt

theorem path_state_integral_change (c : X ≃L[ℝ] X') (d : Y ≃L[ℝ] Y')
    (r : Reparam P P') (f : X × P → Y) (γ v : ℝ → X × P)
    (hp : ∀ t ∈ Icc (0:ℝ) 1, (γ t).2 ∈ r.source)
    (hf : ∀ t ∈ Icc (0:ℝ) 1, DifferentiableAt ℝ f (γ t))
    (hc : ContinuousOn (fun t => partialState f (γ t) (v t).1) (Icc (0:ℝ) 1)) :
    (∫ t in (0:ℝ)..1, partialState (jointChange c d r f)
      (c (γ t).1,r.forward (γ t).2) (c (v t).1)) =
      d (∫ t in (0:ℝ)..1, partialState f (γ t) (v t).1) := by
  change _ = (d : Y →L[ℝ] Y') (∫ t in (0:ℝ)..1, partialState f (γ t) (v t).1)
  rw [interval_apply_linear (d : Y →L[ℝ] Y') _ hc]
  apply intervalIntegral.integral_congr
  intro t ht
  have ht' : t ∈ Icc (0:ℝ) 1 := by simpa [uIcc_of_le (by norm_num : (0:ℝ) ≤ 1)] using ht
  exact path_state_integrand_change c d r f (γ t) (hp t ht') (hf t ht') (v t).1

theorem path_param_integral_change (c : X ≃L[ℝ] X') (d : Y ≃L[ℝ] Y')
    (r : Reparam P P') (f : X × P → Y) (γ v : ℝ → X × P)
    (hp : ∀ t ∈ Icc (0:ℝ) 1, (γ t).2 ∈ r.source)
    (hf : ∀ t ∈ Icc (0:ℝ) 1, DifferentiableAt ℝ f (γ t))
    (hc : ContinuousOn (fun t => partialParam f (γ t) (v t).2) (Icc (0:ℝ) 1)) :
    (∫ t in (0:ℝ)..1, partialParam (jointChange c d r f)
      (c (γ t).1,r.forward (γ t).2) (fderiv ℝ r.forward (γ t).2 (v t).2)) =
      d (∫ t in (0:ℝ)..1, partialParam f (γ t) (v t).2) := by
  change _ = (d : Y →L[ℝ] Y') (∫ t in (0:ℝ)..1, partialParam f (γ t) (v t).2)
  rw [interval_apply_linear (d : Y →L[ℝ] Y') _ hc]
  apply intervalIntegral.integral_congr
  intro t ht
  have ht' : t ∈ Icc (0:ℝ) 1 := by simpa [uIcc_of_le (by norm_num : (0:ℝ) ≤ 1)] using ht
  exact path_param_integrand_change c d r f (γ t) (hp t ht') (hf t ht') (v t).2
end Path

section Forced
variable {A B : ℕ → Type*}
  [∀ l, NormedAddCommGroup (A l)] [∀ l, NormedSpace ℝ (A l)]
  [∀ l, NormedAddCommGroup (B l)] [∀ l, NormedSpace ℝ (B l)]

theorem forcedRun_change (c : ∀ l, A l ≃L[ℝ] B l)
    (T : ∀ l, A l →L[ℝ] A (l+1)) (r : ∀ l, A (l+1)) (e : A 0) (L : ℕ) :
    forcedRun (fun l => conjugateCLM (c l) (c (l+1)) (T l))
      (fun l => c (l+1) (r l)) (c 0 e) L =
      c L (forcedRun T r e L) := by
  induction L with
  | zero => rfl
  | succ l ih =>
    -- apply the induction hypothesis before conjugateCLM is unfolded
    simp only [forcedRun]
    rw [ih]
    simp [conjugateCLM,map_add]
end Forced

section Source
variable {A B : ℕ → Type*}
  [∀ l, NormedAddCommGroup (A l)] [∀ l, NormedSpace ℝ (A l)]
  [∀ l, NormedAddCommGroup (B l)] [∀ l, NormedSpace ℝ (B l)]

theorem sourceAt_change (c : ∀ l, A l ≃L[ℝ] B l)
    (T : ∀ l, A l →L[ℝ] A (l+1)) (r : ∀ l, A (l+1)) (L : ℕ) (j : Fin L) :
    sourceAt (fun l => conjugateCLM (c l) (c (l+1)) (T l)) (fun l => c (l+1) (r l)) L j =
      c L (sourceAt T r L j) := by
  induction L with
  | zero => exact Fin.elim0 j
  | succ l ih =>
    refine Fin.lastCases ?_ (fun k => ?_) j
    · simp
    · rw [sourceAt_castSucc,sourceAt_castSucc,ih]
      simp [conjugateCLM]
end Source

section AffineJoint
variable {P P' : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup P'] [NormedSpace ℝ P'] [CompleteSpace P] [CompleteSpace P']

def affineReparam (a : P ≃L[ℝ] P') (b : P') : Reparam P P' where
  source := Set.univ
  target := Set.univ
  forward p := a p+b
  backward q := a.symm (q-b)
  source_open := isOpen_univ
  target_open := isOpen_univ
  forward_maps := fun _ _ => Set.mem_univ _
  backward_maps := fun _ _ => Set.mem_univ _
  left_inv := by intro p hp; simp
  right_inv := by intro q hq; simp
  forward_C1 := (a.contDiff.add contDiff_const).contDiffOn
  backward_C1 := (a.symm.contDiff.comp (contDiff_id.sub contDiff_const)).contDiffOn

theorem affine_backward_deriv (a : P ≃L[ℝ] P') (b q : P') :
    fderiv ℝ (affineReparam a b).backward q = (a.symm : P' →L[ℝ] P) := by
  have h : HasFDerivAt (affineReparam a b).backward
      ((a.symm : P' →L[ℝ] P).comp (ContinuousLinearMap.id ℝ P')) q :=
    (a.symm : P' →L[ℝ] P).hasFDerivAt.comp q ((hasFDerivAt_id q).sub_const b)
  rw [h.fderiv,ContinuousLinearMap.comp_id]

theorem affine_forward_deriv (a : P ≃L[ℝ] P') (b : P') (p : P) :
    fderiv ℝ (affineReparam a b).forward p = (a : P →L[ℝ] P') := by
  exact (((a : P →L[ℝ] P').hasFDerivAt (x:=p)).add_const b).fderiv

theorem affine_joint_segment (c : X ≃L[ℝ] X') (a : P ≃L[ℝ] P') (b : P')
    (z w : X × P) (t : ℝ) :
    segment (c z.1,a z.2+b) (c w.1,a w.2) t =
      (c (segment z w t).1,a (segment z w t).2+b) := by
  ext <;> simp [A01.segment,map_add,map_smul] <;> abel

theorem affine_jointAverage_change (c : X ≃L[ℝ] X') (d : Y ≃L[ℝ] Y')
    (a : P ≃L[ℝ] P') (b : P') (f : X × P → Y) (U : Set (X × P))
    (ho : IsOpen U) (hf : ContDiffOn ℝ 1 f U) (z w : X × P)
    (hs : MapsTo (segment z w) (Icc (0:ℝ) 1) U) :
    stateAverage (jointChange c d (affineReparam a b) f) (c z.1,a z.2+b) (c w.1,a w.2) =
      conjugateCLM c d (stateAverage f z w) ∧
    paramAverage (jointChange c d (affineReparam a b) f) (c z.1,a z.2+b) (c w.1,a w.2) =
      conjugateCLM a d (paramAverage f z w) := by
  let r := affineReparam a b
  let F := jointChange c d r f
  let V := jointChangeDomain c r U
  have hV : IsOpen V := jointChange_open c r U ho
  have hF : ContDiffOn ℝ 1 F V := jointChange_C1 c d r f U hf
  have ht : MapsTo (segment (c z.1,a z.2+b) (c w.1,a w.2)) (Icc (0:ℝ) 1) V := by
    intro t ht
    rw [affine_joint_segment]
    exact (jointChangeDomain_iff c r U _ _ (Set.mem_univ _)).2 (hs ht)
  have hD := derivative_on_segment f U ho hf z w hs
  constructor
  · rw [stateAverage_integral F V hV hF _ _ ht,stateAverage_integral f U ho hf z w hs]
    change _ = conjugateOperator c d (∫ t in (0:ℝ)..1,partialState f (segment z w t))
    rw [interval_apply_linear (conjugateOperator c d)
      (fun t => partialState f (A01.segment z w t))
      ((partialStateCLM (X:=X) (Θ:=P) (Y:=Y)).continuous.comp_continuousOn hD)]
    apply intervalIntegral.integral_congr
    intro t ht'
    beta_reduce
    have hm : t ∈ Icc (0:ℝ) 1 := by simpa [uIcc_of_le (by norm_num : (0:ℝ) ≤ 1)] using ht'
    have hdiff := (hf.contDiffAt (ho.mem_nhds (hs hm))).differentiableAt (by norm_num)
    rw [affine_joint_segment]
    ext u
    exact partialState_change c d r f (segment z w t) (Set.mem_univ _) hdiff u
  · rw [paramAverage_integral F V hV hF _ _ ht,paramAverage_integral f U ho hf z w hs]
    change _ = conjugateOperator a d (∫ t in (0:ℝ)..1,partialParam f (segment z w t))
    rw [interval_apply_linear (conjugateOperator a d)
      (fun t => partialParam f (A01.segment z w t))
      ((partialParamCLM (X:=X) (Θ:=P) (Y:=Y)).continuous.comp_continuousOn hD)]
    apply intervalIntegral.integral_congr
    intro t ht'
    beta_reduce
    have hm : t ∈ Icc (0:ℝ) 1 := by simpa [uIcc_of_le (by norm_num : (0:ℝ) ≤ 1)] using ht'
    have hdiff := (hf.contDiffAt (ho.mem_nhds (hs hm))).differentiableAt (by norm_num)
    rw [affine_joint_segment]
    ext u
    have he := partialParam_change c d r f (segment z w t) (Set.mem_univ _) hdiff u
    rw [affine_backward_deriv] at he
    exact he
end AffineJoint

end
end LTIntRelease.LTabs.A02
