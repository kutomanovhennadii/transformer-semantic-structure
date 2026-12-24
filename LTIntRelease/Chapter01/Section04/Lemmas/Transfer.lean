/- Helper lemmas of Section 1.4 for Theorems 50, 51 and 55. -/
import LTIntRelease.Chapter01.Section04.Definitions

namespace LTIntRelease.LTInt.Ch1
open LTIntRelease.LTabs.A01
open Set MeasureTheory Filter
open scoped BigOperators Topology
noncomputable section

/-! ### The mean Jacobian and the mean derivatives of Theorem 51 -/

section Mean
variable {X Θ Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

theorem meanJacobian_eq_joint (F : X × Θ → Y) (x y : X) (θ : Θ) :
    meanJacobian F x y θ = jointMeanState F x y θ θ := by
  unfold meanJacobian jointMeanState
  simp

theorem jointMeanState_eq (f : X × Θ → Y) (U : Set (X × Θ)) (hU : IsOpen U)
    (hf : ContDiffOn ℝ 1 f U) (x y : X) (θ ϑ : Θ)
    (hseg : ∀ t ∈ Icc (0 : ℝ) 1, (x + t • (y - x), θ + t • (ϑ - θ)) ∈ U) :
    jointMeanState f x y θ ϑ = stateAverage f (x, θ) (y - x, ϑ - θ) := by
  have hs : MapsTo (segment (x, θ) (y - x, ϑ - θ)) (Icc (0 : ℝ) 1) U := fun t ht => hseg t ht
  rw [stateAverage_integral f U hU hf _ _ hs]
  rfl

theorem jointMeanParam_eq (f : X × Θ → Y) (U : Set (X × Θ)) (hU : IsOpen U)
    (hf : ContDiffOn ℝ 1 f U) (x y : X) (θ ϑ : Θ)
    (hseg : ∀ t ∈ Icc (0 : ℝ) 1, (x + t • (y - x), θ + t • (ϑ - θ)) ∈ U) :
    jointMeanParam f x y θ ϑ = paramAverage f (x, θ) (y - x, ϑ - θ) := by
  have hs : MapsTo (segment (x, θ) (y - x, ϑ - θ)) (Icc (0 : ℝ) 1) U := fun t ht => hseg t ht
  rw [paramAverage_integral f U hU hf _ _ hs]
  rfl

/-- The joint change decomposes exactly (Theorem 51, item 1). -/
theorem joint_increment_mean (f : X × Θ → Y) (U : Set (X × Θ)) (hU : IsOpen U)
    (hf : ContDiffOn ℝ 1 f U) (x y : X) (θ ϑ : Θ)
    (hseg : ∀ t ∈ Icc (0 : ℝ) 1, (x + t • (y - x), θ + t • (ϑ - θ)) ∈ U) :
    f (y, ϑ) - f (x, θ) =
      jointMeanState f x y θ ϑ (y - x) + jointMeanParam f x y θ ϑ (ϑ - θ) := by
  have hs : MapsTo (segment (x, θ) (y - x, ϑ - θ)) (Icc (0 : ℝ) 1) U := fun t ht => hseg t ht
  have h := joint_increment f U hU hf (x, θ) (y - x, ϑ - θ) hs
  rw [← jointMeanState_eq f U hU hf x y θ ϑ hseg,
    ← jointMeanParam_eq f U hU hf x y θ ϑ hseg] at h
  have e : (x, θ) + (y - x, ϑ - θ) = (y, ϑ) := by
    ext <;> simp
  rw [e] at h
  exact h

theorem partialState_continuousOn (f : X × Θ → Y) (U : Set (X × Θ)) (hU : IsOpen U)
    (hf : ContDiffOn ℝ 1 f U) (x y : X) (θ ϑ : Θ)
    (hseg : ∀ t ∈ Icc (0 : ℝ) 1, (x + t • (y - x), θ + t • (ϑ - θ)) ∈ U) :
    ContinuousOn (fun t : ℝ => partialState f (x + t • (y - x), θ + t • (ϑ - θ)))
      (Icc (0 : ℝ) 1) := by
  have hs : MapsTo (segment (x, θ) (y - x, ϑ - θ)) (Icc (0 : ℝ) 1) U := fun t ht => hseg t ht
  exact (partialStateCLM (X := X) (Θ := Θ) (Y := Y)).continuous.comp_continuousOn
    (derivative_on_segment f U hU hf _ _ hs)

theorem partialParam_continuousOn (f : X × Θ → Y) (U : Set (X × Θ)) (hU : IsOpen U)
    (hf : ContDiffOn ℝ 1 f U) (x y : X) (θ ϑ : Θ)
    (hseg : ∀ t ∈ Icc (0 : ℝ) 1, (x + t • (y - x), θ + t • (ϑ - θ)) ∈ U) :
    ContinuousOn (fun t : ℝ => partialParam f (x + t • (y - x), θ + t • (ϑ - θ)))
      (Icc (0 : ℝ) 1) := by
  have hs : MapsTo (segment (x, θ) (y - x, ϑ - θ)) (Icc (0 : ℝ) 1) U := fun t ht => hseg t ht
  exact (partialParamCLM (X := X) (Θ := Θ) (Y := Y)).continuous.comp_continuousOn
    (derivative_on_segment f U hU hf _ _ hs)

/-- The norm `opNormIn` of the integral of a continuous family of operators is at most `M` if the
norms of the operators are at most `M`. -/
theorem opNormIn_integral_le {Z X' Y' : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup X'] [NormedSpace ℝ X']
    [NormedAddCommGroup Y'] [NormedSpace ℝ Y'] (eX : Z ≃L[ℝ] X') (eY : Y ≃L[ℝ] Y')
    (D : ℝ → Z →L[ℝ] Y) (hD : ContinuousOn D (Icc (0 : ℝ) 1)) (M : ℝ)
    (hM : ∀ t ∈ Icc (0 : ℝ) 1, opNormIn eX eY (D t) ≤ M) :
    opNormIn eX eY (∫ t in (0 : ℝ)..1, D t) ≤ M := by
  haveI : CompleteSpace Y' :=
    (completeSpace_congr (e := eY.toEquiv) eY.isUniformEmbedding).1 inferInstance
  let L : (Z →L[ℝ] Y) →L[ℝ] (X' →L[ℝ] Y') :=
    (ContinuousLinearMap.compL ℝ X' Y Y' (eY : Y →L[ℝ] Y')).comp
      ((ContinuousLinearMap.compL ℝ X' Z Y).flip (eX.symm : X' →L[ℝ] Z))
  have hL : ∀ T : Z →L[ℝ] Y, opNormIn eX eY T = ‖L T‖ := fun T => rfl
  rw [hL, interval_apply_linear L D hD]
  exact integral_norm_bound _ M (L.continuous.comp_continuousOn hD) hM

theorem opNormIn_apply_le {Z X' Y' : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup X'] [NormedSpace ℝ X']
    [NormedAddCommGroup Y'] [NormedSpace ℝ Y'] (eX : Z ≃L[ℝ] X') (eY : Y ≃L[ℝ] Y')
    (T : Z →L[ℝ] Y) (M : ℝ) (hM : opNormIn eX eY T ≤ M) (v : Z) : ‖eY (T v)‖ ≤ M * ‖eX v‖ := by
  have h := ((eY : Y →L[ℝ] Y').comp (T.comp (eX.symm : X' →L[ℝ] Z))).le_of_opNorm_le hM (eX v)
  simpa using h

end Mean

/-! ### Blocks of the mean derivative -/

section MeanBlocks
variable {n : ℕ} {E F : Fin n → Type*}
  [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
  [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)] [∀ i, CompleteSpace (F i)]
  {Θ : Type*} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]

/-- Extraction of the block `(i, j)` as a continuous linear map. -/
def blockCLM (i j : Fin n) : (State E →L[ℝ] State F) →L[ℝ] (E j →L[ℝ] F i) :=
  (ContinuousLinearMap.compL ℝ (E j) (State F) (F i) (coord i)).comp
    ((ContinuousLinearMap.compL ℝ (E j) (State E) (State F)).flip (injectCoord j))

theorem block_integral (D : ℝ → State E →L[ℝ] State F) (hD : ContinuousOn D (Icc (0 : ℝ) 1))
    (i j : Fin n) :
    block (∫ t in (0 : ℝ)..1, D t) i j = ∫ t in (0 : ℝ)..1, block (D t) i j :=
  interval_apply_linear (blockCLM i j) D hD

/-- Forbidden blocks of `B_x` vanish (Theorems 50 and 51, item 2). -/
theorem jointMeanState_block_zero (f : State E × Θ → State F) (U : Set (State E × Θ))
    (hU : IsOpen U) (hf : ContDiffOn ℝ 1 f U) (x y : State E) (θ ϑ : Θ)
    (hseg : ∀ t ∈ Icc (0 : ℝ) 1, (x + t • (y - x), θ + t • (ϑ - θ)) ∈ U)
    (R : Fin n → Fin n → Prop) (V : Set (State E × Θ)) (hV : IsOpen V)
    (hVseg : ∀ t ∈ Icc (0 : ℝ) 1, (x + t • (y - x), θ + t • (ϑ - θ)) ∈ V)
    (hc : DependsOnOn R V f) :
    ∀ i j, ¬R i j → block (jointMeanState f x y θ ϑ) i j = 0 := by
  intro i j hij
  have hW : IsOpen (U ∩ V) := hU.inter hV
  have hcW : DependsOnOn R (U ∩ V) f := fun a b ha hb hp i' h => hc a b ha.2 hb.2 hp i' h
  refine averageDerivative_causal
    (fun t => partialState f (x + t • (y - x), θ + t • (ϑ - θ)))
    (partialState_continuousOn f U hU hf x y θ ϑ hseg) R ?_ i j hij
  intro t ht i' j' hij'
  have hz : (x + t • (y - x), θ + t • (ϑ - θ)) ∈ U ∩ V := ⟨hseg t ht, hVseg t ht⟩
  have hd : DifferentiableAt ℝ f (x + t • (y - x), θ + t • (ϑ - θ)) :=
    (hf.contDiffAt (hU.mem_nhds hz.1)).differentiableAt (by norm_num)
  exact forbidden_block_zero R (U ∩ V) f hW hcW _ hz hd i' j' hij'

/-- The blocks of the mean Jacobian are the integrals of the blocks (Theorem 50, item 2). -/
theorem meanJacobian_block (f : State E × Θ → State F) (U : Set (State E × Θ))
    (hU : IsOpen U) (hf : ContDiffOn ℝ 1 f U) (x y : State E) (θ : Θ)
    (hseg : ∀ t ∈ Icc (0 : ℝ) 1, (x + t • (y - x), θ) ∈ U) (i j : Fin n) :
    block (meanJacobian f x y θ) i j =
      ∫ t in (0 : ℝ)..1, derivativeBlock f (x + t • (y - x), θ) i j := by
  have hseg' : ∀ t ∈ Icc (0 : ℝ) 1, (x + t • (y - x), θ + t • (θ - θ)) ∈ U := by
    intro t ht
    simpa using hseg t ht
  have hD := partialState_continuousOn f U hU hf x y θ θ hseg'
  rw [meanJacobian_eq_joint]
  unfold jointMeanState
  rw [block_integral _ hD i j]
  simp only [sub_self, smul_zero, add_zero]
  rfl

end MeanBlocks

/-! ### Theorem 51: the operator `B_θ` does not preserve the block structure -/

section Bias

/-- The map `(x, θ) ↦ (θ, ..., θ)` on one position with real states. -/
def biasCLM : (State (fun _ : Fin 1 => ℝ) × ℝ) →L[ℝ] State (fun _ : Fin 1 => ℝ) :=
  ContinuousLinearMap.pi fun _ => ContinuousLinearMap.snd ℝ (State (fun _ : Fin 1 => ℝ)) ℝ

theorem bias_example :
    ∃ (g : State (fun _ : Fin 1 => ℝ) × ℝ → State (fun _ : Fin 1 => ℝ))
      (R : Fin 1 → Fin 1 → Prop) (V : Set (State (fun _ : Fin 1 => ℝ) × ℝ))
      (x' y' : State (fun _ : Fin 1 => ℝ)) (θ' ϑ' : ℝ),
      IsOpen V ∧ ContDiffOn ℝ 1 g V ∧
      (∀ t ∈ Icc (0 : ℝ) 1, (x' + t • (y' - x'), θ' + t • (ϑ' - θ')) ∈ V) ∧
      DependsOnOn R V g ∧ (∀ i j, ¬R i j) ∧
      (∀ i j, block (jointMeanState g x' y' θ' ϑ') i j = 0) ∧
      ∃ i, (coord i).comp (jointMeanParam g x' y' θ' ϑ') ≠ 0 := by
  have hg : ∀ z, fderiv ℝ (⇑biasCLM) z = biasCLM := fun z => biasCLM.fderiv
  have hS : ∀ z : State (fun _ : Fin 1 => ℝ) × ℝ,
      partialState (⇑biasCLM) z = 0 := by
    intro z
    simp only [partialState, hg]
    ext v i
    simp [biasCLM]
  have hP : ∀ z : State (fun _ : Fin 1 => ℝ) × ℝ,
      partialParam (⇑biasCLM) z = biasCLM.comp (ContinuousLinearMap.inr ℝ _ ℝ) := by
    intro z
    simp only [partialParam, hg]
  refine ⟨⇑biasCLM, fun _ _ => False, Set.univ, 0, 0, 0, 1, isOpen_univ,
    biasCLM.contDiff.contDiffOn, fun t ht => Set.mem_univ _, ?_, fun _ _ h => h, ?_, ?_⟩
  · intro x y hx hy hp i h
    simpa [biasCLM] using hp
  · intro i j
    have : jointMeanState (⇑biasCLM) (0 : State (fun _ : Fin 1 => ℝ)) 0 (0 : ℝ) 1 = 0 := by
      unfold jointMeanState
      simp [hS]
    rw [this]
    ext v
    simp
  · refine ⟨0, ?_⟩
    have : jointMeanParam (⇑biasCLM) (0 : State (fun _ : Fin 1 => ℝ)) 0 (0 : ℝ) 1 =
        biasCLM.comp (ContinuousLinearMap.inr ℝ _ ℝ) := by
      unfold jointMeanParam
      simp [hP]
    rw [this]
    intro h0
    have h1 := congrArg (fun T : ℝ →L[ℝ] ℝ => T 1) h0
    simp [biasCLM, coord] at h1

end Bias

/-! ### Theorem 55, item 3: two directions of one state -/

section TwoDirection
variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

theorem deriv_line (G : X → Y) (V : Set X) (hV : IsOpen V) (hG : ContDiffOn ℝ 1 G V)
    (x h k : X) (s v : ℝ) (hm : x + s • h + v • k ∈ V) :
    deriv (fun u : ℝ => G (x + u • h + v • k)) s = fderiv ℝ G (x + s • h + v • k) h := by
  have hd : DifferentiableAt ℝ G (x + s • h + v • k) :=
    (hG.contDiffAt (hV.mem_nhds hm)).differentiableAt (by norm_num)
  have hc : HasDerivAt (fun u : ℝ => x + u • h + v • k) h s :=
    (hasDerivAt_segment x h s).add_const (v • k)
  exact (hd.hasFDerivAt.comp_hasDerivAt s hc).deriv

theorem two_direction_literal (G : X → Y) (V : Set X) (hV : IsOpen V)
    (hG : ContDiffOn ℝ 1 G V) (x h k : X)
    (hP : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, x + s • h + t • k ∈ V)
    (hd : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      DifferentiableAt ℝ (fun v => deriv (fun u => G (x + u • h + v • k)) s) t)
    (hc : ContinuousOn (fun p : ℝ × ℝ =>
      deriv (fun v => deriv (fun u => G (x + u • h + v • k)) p.1) p.2)
      (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)) :
    G (x + h + k) - G (x + h) - G (x + k) + G x =
      ∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1,
        deriv (fun v => deriv (fun u => G (x + u • h + v • k)) s) t ∧
    ∀ M : ℝ, (∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
        ‖deriv (fun v => deriv (fun u => G (x + u • h + v • k)) s) t‖ ≤ M * ‖h‖ * ‖k‖) →
      ‖G (x + h + k) - G (x + h) - G (x + k) + G x‖ ≤ M * ‖h‖ * ‖k‖ := by
  have hU' : MapsTo (parallelogram x h k) unitRectangle V := fun p hp => hP p.1 hp.1 p.2 hp.2
  have hev : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      (fun v => deriv (fun u => G (x + u • h + v • k)) s) =ᶠ[𝓝 t]
        (fun v => fderiv ℝ G (parallelogram x h k (s, v)) h) := by
    intro s hs t ht
    have hcont : Continuous (fun v : ℝ => x + s • h + v • k) := by fun_prop
    filter_upwards [(hV.preimage hcont).mem_nhds (hP s hs t ht)] with v hv
    exact deriv_line G V hV hG x h k s v hv
  have hd' : ∀ s ∈ LTIntRelease.LTabs.A01.unitInterval,
      ∀ t ∈ LTIntRelease.LTabs.A01.unitInterval,
      DifferentiableAt ℝ (fun v => fderiv ℝ G (parallelogram x h k (s, v)) h) t :=
    fun s hs t ht => (hd s hs t ht).congr_of_eventuallyEq (hev s hs t ht).symm
  have hB : ∀ p ∈ unitRectangle,
      deriv (fun v => deriv (fun u => G (x + u • h + v • k)) p.1) p.2 =
        deriv (fun v => fderiv ℝ G (parallelogram x h k (p.1, v)) h) p.2 :=
    fun p hp => (hev p.1 hp.1 p.2 hp.2).deriv_eq
  have hc' : ContinuousOn (fun p : ℝ × ℝ =>
      deriv (fun v => fderiv ℝ G (parallelogram x h k (p.1, v)) h) p.2) unitRectangle :=
    hc.congr (fun p hp => (hB p hp).symm)
  obtain ⟨h1, h2⟩ := two_direction_mixed_minimal G V hV hG x h k hU' hd' hc'
  refine ⟨?_, ?_⟩
  · have e : G (x + h + k) - G (x + h) - G (x + k) + G x =
        G (x + h + k) - G (x + k) - G (x + h) + G x := by abel
    rw [e, h1]
    refine intervalIntegral.integral_congr fun s hs => ?_
    have hs' : s ∈ Icc (0 : ℝ) 1 := by simpa [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using hs
    refine intervalIntegral.integral_congr fun t ht => ?_
    have ht' : t ∈ Icc (0 : ℝ) 1 := by simpa [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using ht
    exact (hB (s, t) ⟨hs', ht'⟩).symm
  · intro M hM
    have e : G (x + h + k) - G (x + h) - G (x + k) + G x =
        G (x + h + k) - G (x + k) - G (x + h) + G x := by abel
    rw [e]
    refine h2 (M * ‖h‖ * ‖k‖) fun p hp => ?_
    show ‖deriv (fun v => fderiv ℝ G (parallelogram x h k (p.1, v)) h) p.2‖ ≤ _
    rw [← hB p hp]
    exact hM p.1 hp.1 p.2 hp.2

end TwoDirection

end
end LTIntRelease.LTInt.Ch1
