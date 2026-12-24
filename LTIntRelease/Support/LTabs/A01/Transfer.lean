/- Shared formal support for the paper results.
In the paper: Section 1.4.
Related paper statements: Theorem 47, Definition 49, Theorem 50, Theorem 51, Theorem 55. -/
import LTIntRelease.Support.LTabs.A01.Differential

namespace LTIntRelease.LTabs.A01
open Set Filter MeasureTheory Asymptotics
open scoped Topology Interval
noncomputable section

section Transfer
variable {X Y : Type*}
variable [NormedAddCommGroup X] [NormedSpace ℝ X]
variable [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

/- Paper: Definition 49 "Mean Jacobian" (Section 1.4). -/
def segment (x h : X) (t : ℝ) : X := x + t • h

/- Paper: Definition 49 "Mean Jacobian" (Section 1.4);
   Theorem 50 "Exact transport and preservation of causality" (Section 1.4). -/
def averageDerivative (f : X → Y) (x h : X) : X →L[ℝ] Y :=
  ∫ t in (0:ℝ)..1, fderiv ℝ f (segment x h t)

theorem hasDerivAt_segment (x h : X) (t : ℝ) :
    HasDerivAt (segment x h) h t := by
  have hh := ((hasDerivAt_id t).smul_const h).const_add x
  rw [one_smul] at hh
  exact hh

theorem derivative_on_segment (f : X → Y) (U : Set X)
    (ho : IsOpen U) (hf : ContDiffOn ℝ 1 f U)
    (x h : X) (hs : MapsTo (segment x h) (Icc (0:ℝ) 1) U) :
    ContinuousOn (fun t => fderiv ℝ f (segment x h t)) (Icc (0:ℝ) 1) := by
  have hd : ContinuousOn (fderiv ℝ f) U :=
    (hf.fderiv_of_isOpen ho (m := 0) (by norm_num)).continuousOn
  have hc : Continuous (segment x h) := by unfold segment; fun_prop
  exact hd.comp hc.continuousOn hs

theorem averageDerivative_apply (D : ℝ → X →L[ℝ] Y)
    (hD : ContinuousOn D (Icc (0:ℝ) 1)) (v : X) :
    (∫ t in (0:ℝ)..1, D t) v = ∫ t in (0:ℝ)..1, D t v := by
  have hi : IntervalIntegrable D volume 0 1 :=
    hD.intervalIntegrable_of_Icc (by norm_num)
  rw [intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1),
      intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1)]
  exact ContinuousLinearMap.integral_apply hi.1 v

/- Paper: Theorem 50 "Exact transport and preservation of causality" (Section 1.4). -/
theorem exact_increment (f : X → Y) (U : Set X)
    (ho : IsOpen U) (hf : ContDiffOn ℝ 1 f U)
    (x h : X) (hs : MapsTo (segment x h) (Icc (0:ℝ) 1) U) :
    f (x+h) - f x = averageDerivative f x h h := by
  have hD := derivative_on_segment f U ho hf x h hs
  have hd : ∀ t ∈ uIcc (0:ℝ) 1,
      HasDerivAt (fun s => f (segment x h s))
        (fderiv ℝ f (segment x h t) h) t := by
    intro t ht
    have ht' : t ∈ Icc (0:ℝ) 1 := by simpa [uIcc_of_le (by norm_num : (0:ℝ) ≤ 1)] using ht
    have hdf := (hf.contDiffAt (ho.mem_nhds (hs ht'))).differentiableAt (by norm_num)
    exact hdf.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_segment x h t)
  have hc : ContinuousOn (fun t => fderiv ℝ f (segment x h t) h) (Icc (0:ℝ) 1) :=
    (ContinuousLinearMap.apply ℝ Y h).continuous.comp_continuousOn hD
  have hi := hc.intervalIntegrable_of_Icc (μ := volume) (by norm_num : (0:ℝ) ≤ 1)
  calc
    f (x+h) - f x = ∫ t in (0:ℝ)..1, fderiv ℝ f (segment x h t) h := by
      simpa [segment] using (intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi).symm
    _ = averageDerivative f x h h := (averageDerivative_apply _ hD h).symm

/- Paper: Theorem 50 "Exact transport and preservation of causality" (Section 1.4). -/
theorem averageDerivative_self (f : X → Y) (x : X) :
    averageDerivative f x 0 = fderiv ℝ f x := by
  simp [averageDerivative,segment,intervalIntegral.integral_const]

theorem integral_norm_bound (D : ℝ → X →L[ℝ] Y) (M : ℝ)
    (hD : ContinuousOn D (Icc (0:ℝ) 1))
    (hM : ∀ t ∈ Icc (0:ℝ) 1, ‖D t‖ ≤ M) :
    ‖∫ t in (0:ℝ)..1, D t‖ ≤ M := by
  have hi := hD.norm.intervalIntegrable_of_Icc (μ := volume) (by norm_num : (0:ℝ) ≤ 1)
  have hc : IntervalIntegrable (fun _ : ℝ => M) volume 0 1 :=
    continuous_const.intervalIntegrable _ _
  calc
    ‖∫ t in (0:ℝ)..1, D t‖ ≤ ∫ t in (0:ℝ)..1, ‖D t‖ :=
      intervalIntegral.norm_integral_le_integral_norm (by norm_num)
    _ ≤ ∫ _ in (0:ℝ)..1, M :=
      intervalIntegral.integral_mono_on (by norm_num) hi hc hM
    _ = M := by simp

/- Paper: Theorem 50 "Exact transport and preservation of causality" (Section 1.4). -/
theorem averageDerivative_norm_le (f : X → Y) (U : Set X)
    (ho : IsOpen U) (hf : ContDiffOn ℝ 1 f U) (x h : X)
    (hs : MapsTo (segment x h) (Icc (0:ℝ) 1) U) (M : ℝ)
    (hM : ∀ t ∈ Icc (0:ℝ) 1, ‖fderiv ℝ f (segment x h t)‖ ≤ M) :
    ‖averageDerivative f x h‖ ≤ M :=
  integral_norm_bound _ M (derivative_on_segment f U ho hf x h hs) hM

/- Paper: Theorem 50 "Exact transport and preservation of causality" (Section 1.4). -/
theorem exact_increment_norm_le (f : X → Y) (U : Set X)
    (ho : IsOpen U) (hf : ContDiffOn ℝ 1 f U) (x h : X)
    (hs : MapsTo (segment x h) (Icc (0:ℝ) 1) U) (M : ℝ)
    (hM : ∀ t ∈ Icc (0:ℝ) 1, ‖fderiv ℝ f (segment x h t)‖ ≤ M) :
    ‖f (x+h) - f x‖ ≤ M * ‖h‖ := by
  rw [exact_increment f U ho hf x h hs]
  exact ((averageDerivative f x h).le_opNorm h).trans
    (mul_le_mul_of_nonneg_right (averageDerivative_norm_le f U ho hf x h hs M hM) (norm_nonneg h))

def remainder (f : X → Y) (x h : X) : Y :=
  f (x+h) - f x - fderiv ℝ f x h

theorem remainder_littleO (f : X → Y) (x : X)
    (hf : DifferentiableAt ℝ f x) :
    (fun h => remainder f x h) =o[𝓝 (0:X)] (fun h => h) := by
  exact hasFDerivAt_iff_isLittleO_nhds_zero.mp hf.hasFDerivAt

theorem remainder_integral (f : X → Y) (U : Set X)
    (ho : IsOpen U) (hf : ContDiffOn ℝ 1 f U) (x h : X)
    (hs : MapsTo (segment x h) (Icc (0:ℝ) 1) U) :
    remainder f x h =
      ∫ t in (0:ℝ)..1, (fderiv ℝ f (segment x h t) - fderiv ℝ f x) h := by
  have hD := derivative_on_segment f U ho hf x h hs
  have hc : ContinuousOn (fun t => fderiv ℝ f (segment x h t) h) (Icc (0:ℝ) 1) :=
    (ContinuousLinearMap.apply ℝ Y h).continuous.comp_continuousOn hD
  have hi := hc.intervalIntegrable_of_Icc (μ := volume) (by norm_num : (0:ℝ) ≤ 1)
  have hk : IntervalIntegrable (fun _ : ℝ => fderiv ℝ f x h) volume 0 1 :=
    continuous_const.intervalIntegrable _ _
  rw [remainder, exact_increment f U ho hf x h hs, averageDerivative,
      averageDerivative_apply _ hD h]
  simp only [ContinuousLinearMap.sub_apply, intervalIntegral.integral_sub hi hk,
    intervalIntegral.integral_const, sub_zero, one_smul]

theorem remainder_linear_modulus (f : X → Y) (U : Set X)
    (ho : IsOpen U) (hf : ContDiffOn ℝ 1 f U) (x h : X)
    (hs : MapsTo (segment x h) (Icc (0:ℝ) 1) U) (a b : ℝ)
    (hM : ∀ t ∈ Icc (0:ℝ) 1,
      ‖fderiv ℝ f (segment x h t) - fderiv ℝ f x‖ ≤ a + b*t) :
    ‖remainder f x h‖ ≤ (a+b/2)*‖h‖ := by
  rw [remainder_integral f U ho hf x h hs]
  let d : ℝ → Y := fun t => (fderiv ℝ f (segment x h t) - fderiv ℝ f x) h
  have hD := derivative_on_segment f U ho hf x h hs
  have hd : ContinuousOn d (Icc (0:ℝ) 1) :=
    (ContinuousLinearMap.apply ℝ Y h).continuous.comp_continuousOn
      (hD.sub continuousOn_const)
  have hi := hd.norm.intervalIntegrable_of_Icc (μ := volume) (by norm_num : (0:ℝ) ≤ 1)
  have hb : Continuous (fun t : ℝ => (a+b*t)*‖h‖) := by fun_prop
  have hj := hb.intervalIntegrable (μ := volume) 0 1
  have hm : ∀ t ∈ Icc (0:ℝ) 1, ‖d t‖ ≤ (a+b*t)*‖h‖ := by
    intro t ht
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (hM t ht) (norm_nonneg h))
  calc
    ‖∫ t in (0:ℝ)..1, d t‖ ≤ ∫ t in (0:ℝ)..1, ‖d t‖ :=
      intervalIntegral.norm_integral_le_integral_norm (by norm_num)
    _ ≤ ∫ t in (0:ℝ)..1, (a+b*t)*‖h‖ :=
      intervalIntegral.integral_mono_on (by norm_num) hi hj hm
    _ = (a+b/2)*‖h‖ := by
      simp only [add_mul]
      rw [intervalIntegral.integral_add (continuous_const.intervalIntegrable _ _)
        ((by fun_prop : Continuous (fun t : ℝ => b*t*‖h‖)).intervalIntegrable _ _)]
      simp [intervalIntegral.integral_const, mul_assoc, mul_comm, mul_left_comm,
        intervalIntegral.integral_const_mul, integral_id]
      ring

theorem remainder_modulus (f : X → Y) (U : Set X)
    (ho : IsOpen U) (hf : ContDiffOn ℝ 1 f U) (x h : X)
    (hs : MapsTo (segment x h) (Icc (0:ℝ) 1) U) (ω : ℝ)
    (hM : ∀ t ∈ Icc (0:ℝ) 1,
      ‖fderiv ℝ f (segment x h t) - fderiv ℝ f x‖ ≤ ω) :
    ‖remainder f x h‖ ≤ ω*‖h‖ := by
  simpa using remainder_linear_modulus f U ho hf x h hs ω 0 (by simpa using hM)

theorem remainder_lipschitz_half (f : X → Y) (U : Set X)
    (ho : IsOpen U) (hf : ContDiffOn ℝ 1 f U) (x h : X)
    (hs : MapsTo (segment x h) (Icc (0:ℝ) 1) U) (M : ℝ)
    (hM : ∀ t ∈ Icc (0:ℝ) 1,
      ‖fderiv ℝ f (segment x h t) - fderiv ℝ f x‖ ≤ M*t*‖h‖) :
    ‖remainder f x h‖ ≤ M/2*‖h‖^2 := by
  have hb := remainder_linear_modulus f U ho hf x h hs 0 (M*‖h‖) (by
    intro t ht
    simpa [mul_assoc, mul_comm, mul_left_comm] using hM t ht)
  convert hb using 1 <;> ring
end Transfer

section Joint
variable {X Θ Y : Type*}
variable [NormedAddCommGroup X] [NormedSpace ℝ X]
variable [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
variable [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

/- Paper: Theorem 51 "Joint deviation of the state and the parameters" (Section 1.4). -/
def jointAverage (f : X × Θ → Y) (z : X × Θ) (h : X × Θ) :=
  averageDerivative f z h

/- Paper: Theorem 51 "Joint deviation of the state and the parameters" (Section 1.4). -/
def stateAverage (f : X × Θ → Y) (z : X × Θ) (h : X × Θ) : X →L[ℝ] Y :=
  (jointAverage f z h).comp (ContinuousLinearMap.inl ℝ X Θ)

/- Paper: Theorem 51 "Joint deviation of the state and the parameters" (Section 1.4). -/
def paramAverage (f : X × Θ → Y) (z : X × Θ) (h : X × Θ) : Θ →L[ℝ] Y :=
  (jointAverage f z h).comp (ContinuousLinearMap.inr ℝ X Θ)

/- Paper: Theorem 51 "Joint deviation of the state and the parameters" (Section 1.4). -/
theorem joint_increment (f : X × Θ → Y) (U : Set (X × Θ))
    (ho : IsOpen U) (hf : ContDiffOn ℝ 1 f U) (z h : X × Θ)
    (hs : MapsTo (segment z h) (Icc (0:ℝ) 1) U) :
    f (z+h) - f z = stateAverage f z h h.1 + paramAverage f z h h.2 := by
  rw [exact_increment f U ho hf z h hs]
  change jointAverage f z h h = jointAverage f z h (h.1,0) + jointAverage f z h (0,h.2)
  rw [← map_add]
  congr 1
  ext <;> simp

theorem joint_bound (f : X × Θ → Y) (U : Set (X × Θ))
    (ho : IsOpen U) (hf : ContDiffOn ℝ 1 f U) (z h : X × Θ)
    (hs : MapsTo (segment z h) (Icc (0:ℝ) 1) U) (Mx Mθ : ℝ)
    (hx : ‖stateAverage f z h‖ ≤ Mx) (hθ : ‖paramAverage f z h‖ ≤ Mθ) :
    ‖f (z+h) - f z‖ ≤ Mx*‖h.1‖ + Mθ*‖h.2‖ := by
  rw [joint_increment f U ho hf z h hs]
  exact (norm_add_le _ _).trans (add_le_add
    (((stateAverage f z h).le_opNorm h.1).trans (mul_le_mul_of_nonneg_right hx (norm_nonneg _)))
    (((paramAverage f z h).le_opNorm h.2).trans (mul_le_mul_of_nonneg_right hθ (norm_nonneg _))))
end Joint

section Forced
variable {X : ℕ → Type*}
variable [∀ l, NormedAddCommGroup (X l)] [∀ l, NormedSpace ℝ (X l)]

/-- List of all already propagated source contributions, in layer order. -/
def sourceContributions (B : (l : ℕ) → X l →L[ℝ] X (l+1))
    (r : (l : ℕ) → X (l+1)) : (l : ℕ) → List (X l)
  | 0 => []
  | l+1 => (sourceContributions B r l).map (B l) ++ [r l]

def forcedRun (B : (l : ℕ) → X l →L[ℝ] X (l+1))
    (r : (l : ℕ) → X (l+1)) (e : X 0) : (l : ℕ) → X l
  | 0 => e
  | l+1 => B l (forcedRun B r e l) + r l

@[simp] theorem sourceContributions_length
    (B : (l : ℕ) → X l →L[ℝ] X (l+1))
    (r : (l : ℕ) → X (l+1)) (L : ℕ) :
    (sourceContributions B r L).length = L := by
  induction L with
  | zero => rfl
  | succ l ih => simp [sourceContributions,ih]

def sourceContribution (B : (l : ℕ) → X l →L[ℝ] X (l+1))
    (r : (l : ℕ) → X (l+1)) (L : ℕ) (j : Fin L) : X L :=
  (sourceContributions B r L).get ⟨j.val,by simpa using j.isLt⟩

theorem map_list_sum {A B : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    (T : A →L[ℝ] B) (xs : List A) :
    (xs.map T).sum = T xs.sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih,map_add]

theorem forcedRun_formula (B : (l : ℕ) → X l →L[ℝ] X (l+1))
    (r : (l : ℕ) → X (l+1)) (e : X 0) (L : ℕ) :
    forcedRun B r e L = linProp B L e + (sourceContributions B r L).sum := by
  induction L with
  | zero => simp [forcedRun,linProp,sourceContributions]
  | succ l ih =>
    simp only [forcedRun,linProp_succ,ContinuousLinearMap.comp_apply,
      sourceContributions,List.sum_append,List.sum_cons,List.sum_nil,add_zero]
    rw [ih,map_add,map_list_sum]
    abel

theorem forcedRun_eq_of_recursion (B : (l : ℕ) → X l →L[ℝ] X (l+1))
    (r : (l : ℕ) → X (l+1)) (e : (l : ℕ) → X l)
    (h : ∀ l, e (l+1) = B l (e l) + r l) :
    ∀ L, e L = forcedRun B r (e 0) L := by
  intro L
  induction L with
  | zero => rfl
  | succ l ih => rw [h l,ih]; rfl

end Forced

section CommonParameter
variable {X : ℕ → Type*} {Θ : Type*}
variable [∀ l, NormedAddCommGroup (X l)] [∀ l, NormedSpace ℝ (X l)]
variable [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]

/- Paper: Theorem 47 "Derivative of a multilayer computation" (Section 1.4). -/
def stackJ (f : ParamStep X Θ) (z : X 0 × Θ) (l : ℕ) :
    X l →L[ℝ] X (l+1) :=
  (fderiv ℝ (f l) (runOn f l z)).comp (ContinuousLinearMap.inl ℝ (X l) Θ)

/- Paper: Theorem 47 "Derivative of a multilayer computation" (Section 1.4). -/
def stackK (f : ParamStep X Θ) (z : X 0 × Θ) (l : ℕ) :
    Θ →L[ℝ] X (l+1) :=
  (fderiv ℝ (f l) (runOn f l z)).comp (ContinuousLinearMap.inr ℝ (X l) Θ)

/- Paper: Theorem 47 "Derivative of a multilayer computation" (Section 1.4). -/
theorem common_param_forcing (f : ParamStep X Θ) (z : X 0 × Θ)
    (v : X 0) (η : Θ) (L : ℕ) :
    diffRun f z L (v,η) =
      (forcedRun (stackJ f z) (fun l => stackK f z l η) v L,η) := by
  induction L with
  | zero => rfl
  | succ l ih =>
    simp only [diffRun,ContinuousLinearMap.comp_apply,ih,differentialStep_apply,forcedRun]
    rfl

/- Paper: Theorem 47 "Derivative of a multilayer computation" (Section 1.4). -/
theorem derivative_param_run (f : ParamStep X Θ) (z : X 0 × Θ)
    (v : X 0) (η : Θ) (L : ℕ)
    (h : ∀ l < L, DifferentiableAt ℝ (f l) (runOn f l z)) :
    fderiv ℝ (fun w => (runOn f L w).1) z (v,η) =
      linProp (stackJ f z) L v +
      (sourceContributions (stackJ f z) (fun l => stackK f z l η) L).sum := by
  have hd : HasFDerivAt (fun w => (runOn f L w).1)
      ((ContinuousLinearMap.fst ℝ (X L) Θ).comp (diffRun f z L)) z :=
    (ContinuousLinearMap.fst ℝ (X L) Θ).hasFDerivAt.comp z
      (derivative_run f z L h)
  rw [hd.fderiv]
  change (diffRun f z L (v,η)).1 = _
  rw [common_param_forcing f z v η L,forcedRun_formula]
end CommonParameter

section BlockIntegral
variable {n : ℕ} {E F : Fin n → Type*} {Θ : Type*}
variable [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
variable [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)]
variable [∀ i, CompleteSpace (F i)]
variable [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]

theorem interval_apply_linear {A B : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A] [CompleteSpace A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
    (L : A →L[ℝ] B) (g : ℝ → A)
    (hg : ContinuousOn g (Icc (0:ℝ) 1)) :
    L (∫ t in (0:ℝ)..1, g t) = ∫ t in (0:ℝ)..1, L (g t) := by
  have hi : IntervalIntegrable g volume 0 1 := hg.intervalIntegrable_of_Icc (by norm_num)
  rw [intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1),
      intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1)]
  exact (L.integral_comp_comm hi.1).symm

/- Paper: Definition 49 "Mean Jacobian" (Section 1.4);
   Theorem 50 "Exact transport and preservation of causality" (Section 1.4). -/
theorem averageDerivative_block
    (D : ℝ → State E →L[ℝ] State F)
    (hD : ContinuousOn D (Icc (0:ℝ) 1))
    (i j : Fin n) (v : E j) :
    block (∫ t in (0:ℝ)..1, D t) i j v =
      ∫ t in (0:ℝ)..1, block (D t) i j v := by
  change coord i ((∫ t in (0:ℝ)..1, D t) (injectCoord j v)) = _
  rw [averageDerivative_apply D hD]
  exact interval_apply_linear (coord i) _
    ((ContinuousLinearMap.apply ℝ (State F) (injectCoord j v)).continuous.comp_continuousOn hD)

/- Paper: Theorem 50 "Exact transport and preservation of causality" (Section 1.4). -/
theorem averageDerivative_causal
    (D : ℝ → State E →L[ℝ] State F)
    (hD : ContinuousOn D (Icc (0:ℝ) 1))
    (R : Fin n → Fin n → Prop)
    (h : ∀ t ∈ Icc (0:ℝ) 1, ∀ i j, ¬R i j → block (D t) i j = 0)
    (i j : Fin n) (hij : ¬R i j) :
    block (∫ t in (0:ℝ)..1, D t) i j = 0 := by
  ext v
  rw [averageDerivative_block D hD]
  change (∫ t in (0:ℝ)..1, block (D t) i j v) = 0
  calc
    (∫ t in (0:ℝ)..1, block (D t) i j v) =
        ∫ _ in (0:ℝ)..1, (0 : F i) := by
      apply intervalIntegral.integral_congr
      intro t ht
      have ht' : t ∈ Icc (0:ℝ) 1 := by
        simpa [uIcc_of_le (by norm_num : (0:ℝ) ≤ 1)] using ht
      change block (D t) i j v = (0 : F i)
      rw [h t ht' i j hij]
      rfl
    _ = 0 := by simp

/- Paper: Theorem 50 "Exact transport and preservation of causality" (Section 1.4);
   Theorem 51 "Joint deviation of the state and the parameters" (Section 1.4). -/
theorem joint_state_causal (f : State E × Θ → State F)
    (U : Set (State E × Θ)) (R : Fin n → Fin n → Prop)
    (ho : IsOpen U) (hf : ContDiffOn ℝ 1 f U) (hc : DependsOnOn R U f)
    (z h : State E × Θ) (hs : MapsTo (segment z h) (Icc (0:ℝ) 1) U)
    (i j : Fin n) (hij : ¬R i j) :
    block (stateAverage f z h) i j = 0 := by
  ext v
  have hd := derivative_on_segment f U ho hf z h hs
  change coord i ((averageDerivative f z h) (injectCoord j v,0)) = 0
  rw [averageDerivative,averageDerivative_apply _ hd]
  rw [interval_apply_linear (coord i)
    (fun t => fderiv ℝ f (segment z h t) (injectCoord j v,0))
    ((ContinuousLinearMap.apply ℝ (State F) (injectCoord j v,0)).continuous.comp_continuousOn hd)]
  calc
    (∫ t in (0:ℝ)..1, coord i (fderiv ℝ f (segment z h t) (injectCoord j v,0))) =
      ∫ _ in (0:ℝ)..1, (0 : F i) := by
        apply intervalIntegral.integral_congr
        intro t ht
        have ht' : t ∈ Icc (0:ℝ) 1 := by
          simpa [uIcc_of_le (by norm_num : (0:ℝ) ≤ 1)] using ht
        have hdif := (hf.contDiffAt (ho.mem_nhds (hs ht'))).differentiableAt (by norm_num)
        have hz := forbidden_block_zero R U f ho hc (segment z h t) (hs ht') hdif i j hij
        exact congrArg (fun L : E j →L[ℝ] F i => L v) hz
    _ = 0 := by simp
end BlockIntegral

section SourcePaths
variable {X : ℕ → Type*}
variable [∀ l, NormedAddCommGroup (X l)] [∀ l, NormedSpace ℝ (X l)]

/- Paper: Theorem 47 "Derivative of a multilayer computation" (Section 1.4). -/
def propagate (B : (l : ℕ) → X l →L[ℝ] X (l+1)) (a : ℕ) :
    (k : ℕ) → X a →L[ℝ] X (a+k)
  | 0 => ContinuousLinearMap.id ℝ _
  | k+1 => (B (a+k)).comp (propagate B a k)

def sourceAt (B : (l : ℕ) → X l →L[ℝ] X (l+1))
    (r : (l : ℕ) → X (l+1)) : (L : ℕ) → Fin L → X L
  | 0, j => Fin.elim0 j
  | l+1, j => Fin.lastCases (r l) (fun k => B l (sourceAt B r l k)) j

@[simp] theorem sourceAt_last (B : (l : ℕ) → X l →L[ℝ] X (l+1))
    (r : (l : ℕ) → X (l+1)) (l : ℕ) :
    sourceAt B r (l+1) (Fin.last l) = r l := by simp [sourceAt]

@[simp] theorem sourceAt_castSucc (B : (l : ℕ) → X l →L[ℝ] X (l+1))
    (r : (l : ℕ) → X (l+1)) (l : ℕ) (j : Fin l) :
    sourceAt B r (l+1) j.castSucc = B l (sourceAt B r l j) := by simp [sourceAt]

/- Paper: Theorem 47 "Derivative of a multilayer computation" (Section 1.4). -/
theorem sourceAt_transport (B : (l : ℕ) → X l →L[ℝ] X (l+1))
    (r : (l : ℕ) → X (l+1)) (j k : ℕ) :
    sourceAt B r (j+1+k) ⟨j,by omega⟩ = propagate B (j+1) k (r j) := by
  induction k with
  | zero => exact sourceAt_last B r j
  | succ k ih =>
    change sourceAt B r ((j+1+k)+1) (Fin.castSucc ⟨j,by omega⟩) = _
    rw [sourceAt_castSucc,ih]
    rfl

theorem forcedRun_formula_fin (B : (l : ℕ) → X l →L[ℝ] X (l+1))
    (r : (l : ℕ) → X (l+1)) (e : X 0) (L : ℕ) :
    forcedRun B r e L = linProp B L e + ∑ j : Fin L, sourceAt B r L j := by
  induction L with
  | zero => simp [forcedRun,linProp]
  | succ l ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [forcedRun,linProp_succ,ContinuousLinearMap.comp_apply,
      sourceAt_castSucc,sourceAt_last]
    rw [ih,map_add,map_sum]
    abel

/- Paper: Theorem 47 "Derivative of a multilayer computation" (Section 1.4). -/
theorem sourceContribution_eq_sourceAt (B : (l : ℕ) → X l →L[ℝ] X (l+1))
    (r : (l : ℕ) → X (l+1)) (L : ℕ) (j : Fin L) :
    sourceContribution B r L j = sourceAt B r L j := by
  induction L with
  | zero => exact Fin.elim0 j
  | succ l ih =>
    refine Fin.lastCases ?_ (fun k => ?_) j
    · simp [sourceContribution,sourceContributions,sourceContributions_length]
    · simp [sourceContribution,sourceContributions,sourceContributions_length,
        ← ih k,List.getElem_append_left]

theorem linear_hybrid_telescope_stack (F G : (l : ℕ) → X l →L[ℝ] X (l+1))
    (x : X 0) (L : ℕ) :
    linProp F L x - linProp G L x =
      ∑ j : Fin L, sourceAt G (fun l => (F l-G l) (linProp F l x)) L j := by
  let r : (l : ℕ) → X (l+1) := fun l => (F l-G l) (linProp F l x)
  let e : (l : ℕ) → X l := fun l => linProp F l x - linProp G l x
  have h : ∀ l, e (l+1) = G l (e l) + r l := by
    intro l
    simp only [e,r,linProp_succ,ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.sub_apply,map_sub]
    abel
  have hz : e 0 = 0 := by simp [e,linProp]
  have hh := forcedRun_eq_of_recursion G r e h L
  rw [hz,forcedRun_formula_fin,map_zero,zero_add] at hh
  exact hh
end SourcePaths

section SourcePositionPaths
variable {n : ℕ} {E : ℕ → Fin n → Type*}
variable [∀ l i, NormedAddCommGroup (E l i)] [∀ l i, NormedSpace ℝ (E l i)]

theorem forcedRun_path
    (B : (l : ℕ) → State (E l) →L[ℝ] State (E (l+1)))
    (r : (l : ℕ) → State (E (l+1))) (e : State (E 0)) (L : ℕ) (i : Fin n) :
    forcedRun B r e L i =
      (∑ j : Fin n, pathBlock B L i j (e j)) +
      ∑ l : Fin L, sourceAt B r L l i := by
  have h := congrArg (fun x : State (E L) => x i) (forcedRun_formula_fin B r e L)
  simpa only [Pi.add_apply,Finset.sum_apply,block_apply_sum (linProp B L),
    block_linProp_path_sum] using h

theorem source_transport_path
    (B : (l : ℕ) → State (E l) →L[ℝ] State (E (l+1)))
    (r : (l : ℕ) → State (E (l+1))) (j k : ℕ) (i : Fin n) :
    sourceAt B r (j+1+k) ⟨j,by omega⟩ i =
      ∑ a : Fin n, pathBlock (E := fun l => E (j+1+l))
        (fun l => B (j+1+l)) k i a (r j a) := by
  rw [sourceAt_transport]
  have h : ∀ k, propagate B (j+1) k =
      linProp (X := fun l => State (E (j+1+l))) (fun l => B (j+1+l)) k := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => simp only [propagate,linProp_succ,ih]
  rw [h k,block_apply_sum]
  simp only [block_linProp_path_sum]
end SourcePositionPaths

section JointPartial
variable {X Θ Y : Type*}
variable [NormedAddCommGroup X] [NormedSpace ℝ X]
variable [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
variable [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

def partialState (f : X × Θ → Y) (z : X × Θ) : X →L[ℝ] Y :=
  (fderiv ℝ f z).comp (ContinuousLinearMap.inl ℝ X Θ)

def partialParam (f : X × Θ → Y) (z : X × Θ) : Θ →L[ℝ] Y :=
  (fderiv ℝ f z).comp (ContinuousLinearMap.inr ℝ X Θ)

def partialStateCLM : ((X × Θ) →L[ℝ] Y) →L[ℝ] (X →L[ℝ] Y) :=
  (ContinuousLinearMap.compL ℝ X (X × Θ) Y).flip (ContinuousLinearMap.inl ℝ X Θ)

def partialParamCLM : ((X × Θ) →L[ℝ] Y) →L[ℝ] (Θ →L[ℝ] Y) :=
  (ContinuousLinearMap.compL ℝ Θ (X × Θ) Y).flip (ContinuousLinearMap.inr ℝ X Θ)

/- Paper: Theorem 51 "Joint deviation of the state and the parameters" (Section 1.4). -/
theorem stateAverage_integral (f : X × Θ → Y) (U : Set (X × Θ))
    (ho : IsOpen U) (hf : ContDiffOn ℝ 1 f U) (z h : X × Θ)
    (hs : MapsTo (segment z h) (Icc (0:ℝ) 1) U) :
    stateAverage f z h = ∫ t in (0:ℝ)..1, partialState f (segment z h t) :=
  interval_apply_linear (partialStateCLM (X:=X) (Θ:=Θ) (Y:=Y)) _
    (derivative_on_segment f U ho hf z h hs)

/- Paper: Theorem 51 "Joint deviation of the state and the parameters" (Section 1.4). -/
theorem paramAverage_integral (f : X × Θ → Y) (U : Set (X × Θ))
    (ho : IsOpen U) (hf : ContDiffOn ℝ 1 f U) (z h : X × Θ)
    (hs : MapsTo (segment z h) (Icc (0:ℝ) 1) U) :
    paramAverage f z h = ∫ t in (0:ℝ)..1, partialParam f (segment z h t) :=
  interval_apply_linear (partialParamCLM (X:=X) (Θ:=Θ) (Y:=Y)) _
    (derivative_on_segment f U ho hf z h hs)

/- Paper: Theorem 51 "Joint deviation of the state and the parameters" (Section 1.4). -/
theorem joint_partial_bound (f : X × Θ → Y) (U : Set (X × Θ))
    (ho : IsOpen U) (hf : ContDiffOn ℝ 1 f U) (z h : X × Θ)
    (hs : MapsTo (segment z h) (Icc (0:ℝ) 1) U) (Mx Mθ : ℝ)
    (hx : ∀ t ∈ Icc (0:ℝ) 1, ‖partialState f (segment z h t)‖ ≤ Mx)
    (hθ : ∀ t ∈ Icc (0:ℝ) 1, ‖partialParam f (segment z h t)‖ ≤ Mθ) :
    ‖f (z+h)-f z‖ ≤ Mx*‖h.1‖ + Mθ*‖h.2‖ := by
  have hD := derivative_on_segment f U ho hf z h hs
  apply joint_bound f U ho hf z h hs Mx Mθ
  · rw [stateAverage_integral f U ho hf z h hs]
    exact integral_norm_bound _ Mx
      ((partialStateCLM (X:=X) (Θ:=Θ) (Y:=Y)).continuous.comp_continuousOn hD) hx
  · rw [paramAverage_integral f U ho hf z h hs]
    exact integral_norm_bound _ Mθ
      ((partialParamCLM (X:=X) (Θ:=Θ) (Y:=Y)).continuous.comp_continuousOn hD) hθ

theorem partial_derivative_split (f : X × Θ → Y) (z v : X × Θ) :
    fderiv ℝ f z v = partialState f z v.1 + partialParam f z v.2 := by
  change fderiv ℝ f z v = fderiv ℝ f z (v.1,0) + fderiv ℝ f z (0,v.2)
  rw [← map_add]
  congr 1
  ext <;> simp
end JointPartial

section Paths
variable {X Y : Type*}
variable [NormedAddCommGroup X] [NormedSpace ℝ X]
variable [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

abbrev unitInterval := Icc (0:ℝ) 1

theorem path_derivative_continuous (f : X → Y) (U : Set X)
    (ho : IsOpen U) (hf : ContDiffOn ℝ 1 f U) (γ d : ℝ → X)
    (hg : ∀ t ∈ unitInterval, HasDerivAt γ (d t) t)
    (hd : ContinuousOn d unitInterval) (hU : MapsTo γ unitInterval U) :
    ContinuousOn (fun t => fderiv ℝ f (γ t) (d t)) unitInterval := by
  have hγ : ContinuousOn γ unitInterval := fun t ht => (hg t ht).continuousAt.continuousWithinAt
  have hD : ContinuousOn (fderiv ℝ f) U :=
    (hf.fderiv_of_isOpen ho (m := 0) (by norm_num)).continuousOn
  exact (hD.comp hγ hU).clm_apply hd

theorem path_increment (f : X → Y) (U : Set X)
    (ho : IsOpen U) (hf : ContDiffOn ℝ 1 f U) (γ d : ℝ → X)
    (hg : ∀ t ∈ unitInterval, HasDerivAt γ (d t) t)
    (hd : ContinuousOn d unitInterval) (hU : MapsTo γ unitInterval U) :
    f (γ 1)-f (γ 0) = ∫ t in (0:ℝ)..1, fderiv ℝ f (γ t) (d t) := by
  have hD := path_derivative_continuous f U ho hf γ d hg hd hU
  symm
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => f (γ t)) _
    (hD.intervalIntegrable_of_Icc (by norm_num))
  intro t ht
  have ht' : t ∈ unitInterval := by
    simpa [unitInterval,uIcc_of_le (by norm_num : (0:ℝ) ≤ 1)] using ht
  have hdf := (hf.contDiffAt (ho.mem_nhds (hU ht'))).differentiableAt (by norm_num)
  exact hdf.hasFDerivAt.comp_hasDerivAt t (hg t ht')

theorem piecewise_path_increment (f : X → Y) (U : Set X)
    (ho : IsOpen U) (hf : ContDiffOn ℝ 1 f U) (γ d : ℕ → ℝ → X)
    (p : ℕ → X) (L : ℕ)
    (h0 : ∀ l < L, γ l 0 = p l) (h1 : ∀ l < L, γ l 1 = p (l+1))
    (hg : ∀ l < L, ∀ t ∈ unitInterval, HasDerivAt (γ l) (d l t) t)
    (hd : ∀ l < L, ContinuousOn (d l) unitInterval)
    (hU : ∀ l < L, MapsTo (γ l) unitInterval U) :
    f (p L)-f (p 0) =
      ∑ l ∈ Finset.range L, ∫ t in (0:ℝ)..1, fderiv ℝ f (γ l t) (d l t) := by
  induction L with
  | zero => simp
  | succ l ih =>
    have h := path_increment f U ho hf (γ l) (d l)
      (hg l (by omega)) (hd l (by omega)) (hU l (by omega))
    rw [h0 l (by omega),h1 l (by omega)] at h
    rw [Finset.sum_range_succ,← h,← ih (fun k hk => h0 k (by omega))
      (fun k hk => h1 k (by omega)) (fun k hk => hg k (by omega))
      (fun k hk => hd k (by omega)) (fun k hk => hU k (by omega))]
    abel
end Paths

section JointPath
variable {X Θ Y : Type*}
variable [NormedAddCommGroup X] [NormedSpace ℝ X]
variable [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
variable [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

theorem joint_path_increment (f : X × Θ → Y) (U : Set (X × Θ))
    (ho : IsOpen U) (hf : ContDiffOn ℝ 1 f U) (γ d : ℕ → ℝ → X × Θ)
    (p : ℕ → X × Θ) (L : ℕ)
    (h0 : ∀ l < L, γ l 0 = p l) (h1 : ∀ l < L, γ l 1 = p (l+1))
    (hg : ∀ l < L, ∀ t ∈ unitInterval, HasDerivAt (γ l) (d l t) t)
    (hd : ∀ l < L, ContinuousOn (d l) unitInterval)
    (hU : ∀ l < L, MapsTo (γ l) unitInterval U) :
    f (p L)-f (p 0) =
      ∑ l ∈ Finset.range L, ∫ t in (0:ℝ)..1,
        partialState f (γ l t) (d l t).1 + partialParam f (γ l t) (d l t).2 := by
  simpa only [partial_derivative_split] using
    piecewise_path_increment f U ho hf γ d p L h0 h1 hg hd hU
end JointPath

section SecondOrder
variable {X Y : Type*}
variable [NormedAddCommGroup X] [NormedSpace ℝ X]
variable [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

theorem remainder_hessian_half (f : X → Y) (U : Set X)
    (ho : IsOpen U) (hf : ContDiffOn ℝ 2 f U) (x h : X)
    (hs : MapsTo (segment x h) unitInterval U) (M : ℝ)
    (hM : ∀ t ∈ unitInterval, ‖fderiv ℝ (fderiv ℝ f) (segment x h t)‖ ≤ M) :
    ‖remainder f x h‖ ≤ M/2*‖h‖^2 := by
  have hD : ContDiffOn ℝ 1 (fderiv ℝ f) U :=
    hf.fderiv_of_isOpen ho (by norm_num)
  apply remainder_lipschitz_half f U ho (hf.of_le (by norm_num)) x h hs M
  intro t ht
  have hseg : ∀ s : ℝ, segment x (t • h) s = segment x h (s*t) := by
    intro s
    simp [segment,smul_smul]
  have hm : ∀ s ∈ unitInterval, s*t ∈ unitInterval := by
    intro s hs'
    exact ⟨mul_nonneg hs'.1 ht.1,by nlinarith [mul_nonneg (sub_nonneg.mpr hs'.2) ht.1, ht.2]⟩
  have hv := exact_increment_norm_le (fderiv ℝ f) U ho hD x (t • h)
    (fun s hs' => by rw [hseg]; exact hs (hm s hs')) M
    (fun s hs' => by rw [hseg]; exact hM (s*t) (hm s hs'))
  simpa [segment,norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1,mul_assoc] using hv

theorem remainder_uniform_modulus (f : X → Y) (U : Set X)
    (ho : IsOpen U) (hf : ContDiffOn ℝ 1 f U) (x : X) (hx : x ∈ U) :
    ∀ ε > 0, ∃ δ > 0, ∀ h : X, ‖h‖ < δ →
      MapsTo (segment x h) unitInterval U →
      ‖remainder f x h‖ ≤ ε * ‖h‖ := by
  intro ε hε
  have hd : ContinuousAt (fderiv ℝ f) x :=
    ((hf.fderiv_of_isOpen ho (m:=0) (by norm_num)).continuousOn x hx).continuousAt
      (ho.mem_nhds hx)
  obtain ⟨δ,hδ,hc⟩ := Metric.continuousAt_iff.mp hd ε hε
  refine ⟨δ,hδ,?_⟩
  intro h hh hs
  apply remainder_modulus f U ho hf x h hs ε
  intro t ht
  have hdist : dist (segment x h t) x < δ := by
    rw [dist_eq_norm]
    simp only [segment,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg h) ht.2).trans_lt hh
  exact le_of_lt (by simpa [dist_eq_norm] using hc hdist)
end SecondOrder

section HessianBlocks
variable {n : ℕ} {E F : Fin n → Type*} {Θ : Type*}
variable [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
variable [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)]
variable [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]

theorem forbidden_hessian_block (R : Fin n → Fin n → Prop)
    (U : Set (State E × Θ)) (f : State E × Θ → State F)
    (ho : IsOpen U) (hf : ContDiffOn ℝ 2 f U) (hc : DependsOnOn R U f)
    (z : State E × Θ) (hz : z ∈ U) (i j k : Fin n) (v : E j) (w : E k)
    (hij : ¬R i j ∨ ¬R i k) :
    fderiv ℝ (fderiv ℝ f) z (injectCoord k w,0) (injectCoord j v,0) i = 0 := by
  have hd : ContDiffOn ℝ 1 (fderiv ℝ f) U := hf.fderiv_of_isOpen ho (by norm_num)
  have hD := (hd.contDiffAt (ho.mem_nhds hz)).differentiableAt (by norm_num)
  have hzD : ∀ a (u : E a), ¬R i a → ∀ b (q : E b),
      fderiv ℝ (fderiv ℝ f) z (injectCoord b q,0) (injectCoord a u,0) i = 0 := by
    intro a u ha b q
    let L : ((State E × Θ) →L[ℝ] State F) →L[ℝ] F i :=
      (coord i).comp (ContinuousLinearMap.apply ℝ (State F) (injectCoord a u,0))
    have he : (fun s => L (fderiv ℝ f s)) =ᶠ[𝓝 z] (fun _ => (0 : F i)) := by
      filter_upwards [ho.mem_nhds hz] with s hs
      have hsD := ((hf.of_le (by norm_num : (1:WithTop ℕ∞) ≤ 2)).contDiffAt
        (ho.mem_nhds hs)).differentiableAt (by norm_num)
      have hb := forbidden_block_zero R U f ho hc s hs hsD i a ha
      exact congrArg (fun T : E a →L[ℝ] F i => T u) hb
    have h1 := L.hasFDerivAt.comp z hD.hasFDerivAt
    have h0 := (hasFDerivAt_const (𝕜 := ℝ) (0 : F i) z).congr_of_eventuallyEq he
    have h := h1.unique h0
    exact congrArg (fun T : (State E × Θ) →L[ℝ] F i => T (injectCoord b q,0)) h
  rcases hij with h|h
  · exact hzD j v h k w
  · have hsym := (hf.contDiffAt (ho.mem_nhds hz)).isSymmSndFDerivAt (by norm_num)
    rw [hsym.eq (injectCoord k w,0) (injectCoord j v,0)]
    exact hzD k w h j v
end HessianBlocks

section FixedParam
variable {X Θ Y : Type*}
variable [NormedAddCommGroup X] [NormedSpace ℝ X]
variable [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
variable [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

theorem fixed_parameter_increment (f : X × Θ → Y) (U : Set (X × Θ))
    (ho : IsOpen U) (hf : ContDiffOn ℝ 1 f U) (x h : X) (θ : Θ)
    (hs : MapsTo (segment (x,θ) (h,0)) unitInterval U) :
    f (x+h,θ)-f (x,θ) = stateAverage f (x,θ) (h,0) h := by
  simpa using joint_increment f U ho hf (x,θ) (h,0) hs
end FixedParam

section RectangleKernel
variable {Y : Type*}
variable [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

abbrev unitRectangle : Set (ℝ × ℝ) := unitInterval ×ˢ unitInterval

theorem rectangle_cont_left (A : ℝ × ℝ → Y)
    (hA : ContinuousOn A unitRectangle) (t : ℝ) (ht : t ∈ unitInterval) :
    ContinuousOn (fun s => A (s,t)) unitInterval :=
  hA.comp (continuous_id.prodMk continuous_const).continuousOn (fun s hs => ⟨hs,ht⟩)

theorem rectangle_cont_right (A : ℝ × ℝ → Y)
    (hA : ContinuousOn A unitRectangle) (s : ℝ) (hs : s ∈ unitInterval) :
    ContinuousOn (fun t => A (s,t)) unitInterval :=
  hA.comp (continuous_const.prodMk continuous_id).continuousOn (fun t ht => ⟨hs,ht⟩)

def rectangleDifference (g : ℝ × ℝ → Y) : Y :=
  g (1,1)-g (0,1)-g (1,0)+g (0,0)

theorem rectangle_first_increment (g A : ℝ × ℝ → Y)
    (hA : ContinuousOn A unitRectangle)
    (hder : ∀ s ∈ unitInterval, ∀ t ∈ unitInterval,
      HasDerivAt (fun v => g (v,t)) (A (s,t)) s) :
    rectangleDifference g = ∫ s in (0:ℝ)..1, A (s,1)-A (s,0) := by
  have hzero : (0:ℝ) ∈ unitInterval := by norm_num [unitInterval]
  have hone : (1:ℝ) ∈ unitInterval := by norm_num [unitInterval]
  have hftc (t : ℝ) (ht : t ∈ unitInterval) :
      (∫ s in (0:ℝ)..1, A (s,t)) = g (1,t)-g (0,t) := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s => g (s,t)) _
      ((rectangle_cont_left A hA t ht).intervalIntegrable_of_Icc (by norm_num))
    intro s hs
    exact hder s (by simpa [unitInterval,uIcc_of_le (by norm_num : (0:ℝ) ≤ 1)] using hs) t ht
  rw [intervalIntegral.integral_sub
      ((rectangle_cont_left A hA 1 hone).intervalIntegrable_of_Icc (by norm_num))
      ((rectangle_cont_left A hA 0 hzero).intervalIntegrable_of_Icc (by norm_num)),
    hftc 1 hone,hftc 0 hzero]
  unfold rectangleDifference
  abel

theorem rectangle_second_increment (A B : ℝ × ℝ → Y)
    (hB : ContinuousOn B unitRectangle)
    (hder : ∀ s ∈ unitInterval, ∀ t ∈ unitInterval,
      HasDerivAt (fun v => A (s,v)) (B (s,t)) t)
    (s : ℝ) (hs : s ∈ unitInterval) :
    A (s,1)-A (s,0) = ∫ t in (0:ℝ)..1, B (s,t) := by
  symm
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun v => A (s,v)) _
    ((rectangle_cont_right B hB s hs).intervalIntegrable_of_Icc (by norm_num))
  intro t ht
  exact hder s hs t (by simpa [unitInterval,uIcc_of_le (by norm_num : (0:ℝ) ≤ 1)] using ht)

theorem rectangle_increment_integral (g A B : ℝ × ℝ → Y)
    (hA : ContinuousOn A unitRectangle) (hB : ContinuousOn B unitRectangle)
    (hx : ∀ s ∈ unitInterval, ∀ t ∈ unitInterval,
      HasDerivAt (fun v => g (v,t)) (A (s,t)) s)
    (hxy : ∀ s ∈ unitInterval, ∀ t ∈ unitInterval,
      HasDerivAt (fun v => A (s,v)) (B (s,t)) t) :
    rectangleDifference g = ∫ s in (0:ℝ)..1, ∫ t in (0:ℝ)..1, B (s,t) := by
  rw [rectangle_first_increment g A hA hx]
  apply intervalIntegral.integral_congr
  intro s hs
  exact rectangle_second_increment A B hB hxy s
    (by simpa [unitInterval,uIcc_of_le (by norm_num : (0:ℝ) ≤ 1)] using hs)

theorem unit_integral_norm_le {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [CompleteSpace A] (g : ℝ → A) (hg : ContinuousOn g unitInterval)
    (C : ℝ) (hC : ∀ t ∈ unitInterval, ‖g t‖ ≤ C) :
    ‖∫ t in (0:ℝ)..1, g t‖ ≤ C := by
  calc
    _ ≤ ∫ t in (0:ℝ)..1, ‖g t‖ :=
      intervalIntegral.norm_integral_le_integral_norm (by norm_num)
    _ ≤ ∫ _ in (0:ℝ)..1, C := intervalIntegral.integral_mono_on (by norm_num)
      (hg.norm.intervalIntegrable_of_Icc (by norm_num))
      (continuous_const.intervalIntegrable _ _) hC
    _ = C := by simp

theorem rectangle_increment_bound (g A B : ℝ × ℝ → Y)
    (hA : ContinuousOn A unitRectangle) (hB : ContinuousOn B unitRectangle)
    (hx : ∀ s ∈ unitInterval, ∀ t ∈ unitInterval,
      HasDerivAt (fun v => g (v,t)) (A (s,t)) s)
    (hxy : ∀ s ∈ unitInterval, ∀ t ∈ unitInterval,
      HasDerivAt (fun v => A (s,v)) (B (s,t)) t)
    (C : ℝ) (hC : ∀ p ∈ unitRectangle, ‖B p‖ ≤ C) :
    ‖rectangleDifference g‖ ≤ C := by
  rw [rectangle_first_increment g A hA hx]
  apply unit_integral_norm_le _ ((rectangle_cont_left A hA 1 (by norm_num [unitInterval])).sub
    (rectangle_cont_left A hA 0 (by norm_num [unitInterval]))) C
  intro s hs
  rw [rectangle_second_increment A B hB hxy s hs]
  exact unit_integral_norm_le _ (rectangle_cont_right B hB s hs) C
    (fun t ht => hC (s,t) ⟨hs,ht⟩)
end RectangleKernel

section Mixed
variable {X Θ Y : Type*}
variable [NormedAddCommGroup X] [NormedSpace ℝ X]
variable [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
variable [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

/- Paper: Theorem 55 "Integral formula for the interaction" (Section 1.4). -/
def rectanglePoint (x h : X) (θ η : Θ) (p : ℝ × ℝ) : X × Θ :=
  (segment x h p.1,segment θ η p.2)

/- Paper: Theorem 55 "Integral formula for the interaction" (Section 1.4). -/
/-- D_theta(D_x F) in the indicated order, not an assumed mixed identity. -/
def mixedDerivative (f : X × Θ → Y) (z : X × Θ) : Θ →L[ℝ] (X →L[ℝ] Y) :=
  fderiv ℝ (fun q => partialState f (z.1,q)) z.2

/- Paper: Theorem 55 "Integral formula for the interaction" (Section 1.4). -/
def mixed_increment (f : X × Θ → Y) (x h : X) (θ η : Θ) : Y :=
  f (x+h,θ+η)-f (x,θ+η)-f (x+h,θ)+f (x,θ)

def rectangleA (f : X × Θ → Y) (x h : X) (θ η : Θ) (p : ℝ × ℝ) : Y :=
  partialState f (rectanglePoint x h θ η p) h

def rectangleB (f : X × Θ → Y) (x h : X) (θ η : Θ) (p : ℝ × ℝ) : Y :=
  mixedDerivative f (rectanglePoint x h θ η p) η h

theorem mixed_rectangle_data (f : X × Θ → Y) (U : Set (X × Θ))
    (ho : IsOpen U) (hf : ContDiffOn ℝ 1 f U) (x h : X) (θ η : Θ)
    (hU : MapsTo (rectanglePoint x h θ η) unitRectangle U)
    (hder : ∀ p ∈ unitRectangle, DifferentiableAt ℝ
      (fun q => partialState f (segment x h p.1,q)) (segment θ η p.2))
    (hcont : ContinuousOn (fun p => mixedDerivative f (rectanglePoint x h θ η p)) unitRectangle) :
    ContinuousOn (rectangleA f x h θ η) unitRectangle ∧
    ContinuousOn (rectangleB f x h θ η) unitRectangle ∧
    (∀ s ∈ unitInterval, ∀ t ∈ unitInterval,
      HasDerivAt (fun v => f (rectanglePoint x h θ η (v,t)))
        (rectangleA f x h θ η (s,t)) s) ∧
    (∀ s ∈ unitInterval, ∀ t ∈ unitInterval,
      HasDerivAt (fun v => rectangleA f x h θ η (s,v))
        (rectangleB f x h θ η (s,t)) t) := by
  have hP : Continuous (rectanglePoint x h θ η) := by
    unfold rectanglePoint segment
    fun_prop
  have hD : ContinuousOn (fderiv ℝ f) U :=
    (hf.fderiv_of_isOpen ho (m:=0) (by norm_num)).continuousOn
  refine ⟨?_,?_,?_,?_⟩
  · exact ((ContinuousLinearMap.apply ℝ Y (h,0)).continuous.comp_continuousOn
      (hD.comp hP.continuousOn hU))
  · exact (ContinuousLinearMap.apply ℝ Y h).continuous.comp_continuousOn
      ((ContinuousLinearMap.apply ℝ (X →L[ℝ] Y) η).continuous.comp_continuousOn hcont)
  · intro s hs t ht
    have hcurve : HasDerivAt (fun v => rectanglePoint x h θ η (v,t)) (h,0) s :=
      (hasDerivAt_segment x h s).prod (hasDerivAt_const s (segment θ η t))
    have hd := (hf.contDiffAt (ho.mem_nhds (hU (show (s,t) ∈ unitRectangle from ⟨hs,ht⟩)))).differentiableAt
      (by norm_num)
    exact hd.hasFDerivAt.comp_hasDerivAt s hcurve
  · intro s hs t ht
    have hh := (hder (s,t) ⟨hs,ht⟩).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_segment θ η t)
    exact (ContinuousLinearMap.apply ℝ Y h).hasFDerivAt.comp_hasDerivAt t hh

/- Paper: Theorem 55 "Integral formula for the interaction" (Section 1.4). -/
theorem mixed_increment_integral (f : X × Θ → Y) (U : Set (X × Θ))
    (ho : IsOpen U) (hf : ContDiffOn ℝ 1 f U) (x h : X) (θ η : Θ)
    (hU : MapsTo (rectanglePoint x h θ η) unitRectangle U)
    (hder : ∀ p ∈ unitRectangle, DifferentiableAt ℝ
      (fun q => partialState f (segment x h p.1,q)) (segment θ η p.2))
    (hcont : ContinuousOn (fun p => mixedDerivative f (rectanglePoint x h θ η p)) unitRectangle) :
    mixed_increment f x h θ η = ∫ s in (0:ℝ)..1, ∫ t in (0:ℝ)..1,
      mixedDerivative f (rectanglePoint x h θ η (s,t)) η h := by
  rcases mixed_rectangle_data f U ho hf x h θ η hU hder hcont with ⟨hA,hB,hx,hxy⟩
  simpa [mixed_increment,rectangleDifference,rectanglePoint,segment,rectangleB] using
    rectangle_increment_integral (f ∘ rectanglePoint x h θ η)
      (rectangleA f x h θ η) (rectangleB f x h θ η) hA hB hx hxy

/- Paper: Theorem 55 "Integral formula for the interaction" (Section 1.4). -/
theorem mixed_increment_bound (f : X × Θ → Y) (U : Set (X × Θ))
    (ho : IsOpen U) (hf : ContDiffOn ℝ 1 f U) (x h : X) (θ η : Θ)
    (hU : MapsTo (rectanglePoint x h θ η) unitRectangle U)
    (hder : ∀ p ∈ unitRectangle, DifferentiableAt ℝ
      (fun q => partialState f (segment x h p.1,q)) (segment θ η p.2))
    (hcont : ContinuousOn (fun p => mixedDerivative f (rectanglePoint x h θ η p)) unitRectangle)
    (M : ℝ) (hM : ∀ p ∈ unitRectangle, ‖mixedDerivative f (rectanglePoint x h θ η p)‖ ≤ M) :
    ‖mixed_increment f x h θ η‖ ≤ M*‖h‖*‖η‖ := by
  rcases mixed_rectangle_data f U ho hf x h θ η hU hder hcont with ⟨hA,hB,hx,hxy⟩
  have hbound := rectangle_increment_bound (f ∘ rectanglePoint x h θ η)
      (rectangleA f x h θ η) (rectangleB f x h θ η) hA hB hx hxy (M*‖h‖*‖η‖)
      (fun p hp => by
        unfold rectangleB
        have h0 := (mixedDerivative f (rectanglePoint x h θ η p)).le_opNorm₂ η h
        exact h0.trans (by
          calc
            ‖mixedDerivative f (rectanglePoint x h θ η p)‖*‖η‖*‖h‖
              ≤ M*‖η‖*‖h‖ := mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right (hM p hp) (norm_nonneg η)) (norm_nonneg h)
            _ = _ := by ring))
  simpa [mixed_increment,rectangleDifference,rectanglePoint,segment] using hbound
end Mixed

section SameStateMixed
variable {X Y : Type*}
variable [NormedAddCommGroup X] [NormedSpace ℝ X]
variable [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

/- Paper: Theorem 55 "Integral formula for the interaction" (Section 1.4). -/
def parallelogram (x h k : X) (p : ℝ × ℝ) : X :=
  x + p.1 • h + p.2 • k

theorem two_direction_data (f : X → Y) (U : Set X)
    (ho : IsOpen U) (hf : ContDiffOn ℝ 2 f U) (x h k : X)
    (hU : MapsTo (parallelogram x h k) unitRectangle U) :
    let g := f ∘ parallelogram x h k
    let A := fun p => fderiv ℝ f (parallelogram x h k p) h
    let B := fun p => fderiv ℝ (fderiv ℝ f) (parallelogram x h k p) k h
    ContinuousOn A unitRectangle ∧ ContinuousOn B unitRectangle ∧
      (∀ s ∈ unitInterval, ∀ t ∈ unitInterval, HasDerivAt (fun v => g (v,t)) (A (s,t)) s) ∧
      (∀ s ∈ unitInterval, ∀ t ∈ unitInterval, HasDerivAt (fun v => A (s,v)) (B (s,t)) t) := by
  dsimp
  have hD : ContDiffOn ℝ 1 (fderiv ℝ f) U := hf.fderiv_of_isOpen ho (by norm_num)
  have hDD : ContinuousOn (fderiv ℝ (fderiv ℝ f)) U :=
    (hD.fderiv_of_isOpen ho (m:=0) (by norm_num)).continuousOn
  have hP : Continuous (parallelogram x h k) := by unfold parallelogram; fun_prop
  refine ⟨?_,?_,?_,?_⟩
  · exact (ContinuousLinearMap.apply ℝ Y h).continuous.comp_continuousOn
      (hD.continuousOn.comp hP.continuousOn hU)
  · exact (ContinuousLinearMap.apply ℝ Y h).continuous.comp_continuousOn
      ((ContinuousLinearMap.apply ℝ (X →L[ℝ] Y) k).continuous.comp_continuousOn
        (hDD.comp hP.continuousOn hU))
  · intro s hs t ht
    have hc : HasDerivAt (fun v => parallelogram x h k (v,t)) h s :=
      (hasDerivAt_segment x h s).add_const (t • k)
    exact ((hf.contDiffAt (ho.mem_nhds (hU (show (s,t) ∈ unitRectangle from ⟨hs,ht⟩)))).differentiableAt
      (by norm_num)).hasFDerivAt.comp_hasDerivAt s hc
  · intro s hs t ht
    have hc : HasDerivAt (fun v => parallelogram x h k (s,v)) k t :=
      hasDerivAt_segment (x+s • h) k t
    have hh := ((hD.contDiffAt (ho.mem_nhds (hU (show (s,t) ∈ unitRectangle from ⟨hs,ht⟩)))).differentiableAt
      (by norm_num)).hasFDerivAt.comp_hasDerivAt t hc
    exact (ContinuousLinearMap.apply ℝ Y h).hasFDerivAt.comp_hasDerivAt t hh

/- Paper: Theorem 55 "Integral formula for the interaction" (Section 1.4). -/
theorem two_direction_mixed_integral (f : X → Y) (U : Set X)
    (ho : IsOpen U) (hf : ContDiffOn ℝ 2 f U) (x h k : X)
    (hU : MapsTo (parallelogram x h k) unitRectangle U) :
    f (x+h+k)-f (x+k)-f (x+h)+f x =
      ∫ s in (0:ℝ)..1, ∫ t in (0:ℝ)..1,
        fderiv ℝ (fderiv ℝ f) (parallelogram x h k (s,t)) k h := by
  rcases two_direction_data f U ho hf x h k hU with ⟨hA,hB,hx,hxy⟩
  simpa [rectangleDifference,parallelogram] using rectangle_increment_integral
    (f ∘ parallelogram x h k) (fun p => fderiv ℝ f (parallelogram x h k p) h)
    (fun p => fderiv ℝ (fderiv ℝ f) (parallelogram x h k p) k h) hA hB hx hxy

/- Paper: Theorem 55 "Integral formula for the interaction" (Section 1.4). -/
theorem two_direction_mixed_bound (f : X → Y) (U : Set X)
    (ho : IsOpen U) (hf : ContDiffOn ℝ 2 f U) (x h k : X)
    (hU : MapsTo (parallelogram x h k) unitRectangle U)
    (M : ℝ) (hM : ∀ p ∈ unitRectangle, ‖fderiv ℝ (fderiv ℝ f) (parallelogram x h k p)‖ ≤ M) :
    ‖f (x+h+k)-f (x+k)-f (x+h)+f x‖ ≤ M*‖h‖*‖k‖ := by
  rcases two_direction_data f U ho hf x h k hU with ⟨hA,hB,hx,hxy⟩
  have hh := rectangle_increment_bound (f ∘ parallelogram x h k)
    (fun p => fderiv ℝ f (parallelogram x h k p) h)
    (fun p => fderiv ℝ (fderiv ℝ f) (parallelogram x h k p) k h)
    hA hB hx hxy (M*‖h‖*‖k‖) (fun p hp => by
      calc
        _ ≤ ‖fderiv ℝ (fderiv ℝ f) (parallelogram x h k p)‖*‖k‖*‖h‖ :=
          (fderiv ℝ (fderiv ℝ f) (parallelogram x h k p)).le_opNorm₂ k h
        _ ≤ M*‖k‖*‖h‖ := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (hM p hp) (norm_nonneg k)) (norm_nonneg h)
        _ = _ := by ring)
  simpa [rectangleDifference,parallelogram] using hh
end SameStateMixed

section TransferRestriction
variable {X X' Y Y' : Type*}
variable [NormedAddCommGroup X] [NormedSpace ℝ X]
variable [NormedAddCommGroup X'] [NormedSpace ℝ X']
variable [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
variable [NormedAddCommGroup Y'] [NormedSpace ℝ Y'] [CompleteSpace Y']

/-- Integrating the differentiated prefix identity preserves both state
    and parameter identities, by choosing the corresponding R. -/
theorem integral_restriction_commutes
    (D : ℝ → X →L[ℝ] Y) (D' : ℝ → X' →L[ℝ] Y')
    (R : X →L[ℝ] X') (S : Y →L[ℝ] Y')
    (hd : ContinuousOn D unitInterval) (hd' : ContinuousOn D' unitInterval)
    (h : ∀ t ∈ unitInterval, S.comp (D t) = (D' t).comp R) :
    S.comp (∫ t in (0:ℝ)..1,D t) = (∫ t in (0:ℝ)..1,D' t).comp R := by
  ext v
  change S ((∫ t in (0:ℝ)..1,D t) v) = (∫ t in (0:ℝ)..1,D' t) (R v)
  rw [averageDerivative_apply D hd,averageDerivative_apply D' hd',
    interval_apply_linear S (fun t => D t v)
      ((ContinuousLinearMap.apply ℝ Y v).continuous.comp_continuousOn hd)]
  apply intervalIntegral.integral_congr
  intro t ht
  have ht' : t ∈ unitInterval := by simpa [unitInterval,uIcc_of_le (by norm_num : (0:ℝ) ≤ 1)] using ht
  exact congrArg (fun L : X →L[ℝ] Y' => L v) (h t ht')
end TransferRestriction

section LipschitzDerivative
variable {X Y : Type*}
variable [NormedAddCommGroup X] [NormedSpace ℝ X]
variable [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

theorem remainder_of_lipschitz_derivative (f : X → Y) (U : Set X)
    (ho : IsOpen U) (hf : ContDiffOn ℝ 1 f U) (x h : X)
    (hs : MapsTo (segment x h) unitInterval U) (M : ℝ)
    (hM : ∀ s ∈ unitInterval, ∀ t ∈ unitInterval,
      ‖fderiv ℝ f (segment x h s)-fderiv ℝ f (segment x h t)‖ ≤
        M*‖segment x h s-segment x h t‖) :
    ‖remainder f x h‖ ≤ M/2*‖h‖^2 := by
  apply remainder_lipschitz_half f U ho hf x h hs M
  intro t ht
  have hh := hM t ht 0 (by norm_num [unitInterval])
  simpa [segment,norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1,mul_assoc] using hh

/-- A direction-specific second derivative is sufficient; no joint C²
    assumption is added to the rectangle theorem. -/
theorem two_direction_mixed_minimal (f : X → Y) (U : Set X)
    (ho : IsOpen U) (hf : ContDiffOn ℝ 1 f U) (x h k : X)
    (hU : MapsTo (parallelogram x h k) unitRectangle U)
    (hd : ∀ s ∈ unitInterval, ∀ t ∈ unitInterval,
      DifferentiableAt ℝ (fun v => fderiv ℝ f (parallelogram x h k (s,v)) h) t)
    (hc : ContinuousOn (fun p : ℝ × ℝ =>
      deriv (fun v => fderiv ℝ f (parallelogram x h k (p.1,v)) h) p.2) unitRectangle) :
    let B := fun p : ℝ × ℝ =>
      deriv (fun v => fderiv ℝ f (parallelogram x h k (p.1,v)) h) p.2
    (f (x+h+k)-f (x+k)-f (x+h)+f x =
      ∫ s in (0:ℝ)..1, ∫ t in (0:ℝ)..1,B (s,t)) ∧
    (∀ C : ℝ, (∀ p ∈ unitRectangle, ‖B p‖ ≤ C) →
      ‖f (x+h+k)-f (x+k)-f (x+h)+f x‖ ≤ C) := by
  dsimp
  let A := fun p : ℝ × ℝ => fderiv ℝ f (parallelogram x h k p) h
  let B := fun p : ℝ × ℝ =>
    deriv (fun v => fderiv ℝ f (parallelogram x h k (p.1,v)) h) p.2
  let g := f ∘ parallelogram x h k
  have hP : Continuous (parallelogram x h k) := by unfold parallelogram; fun_prop
  have hD : ContinuousOn (fderiv ℝ f) U :=
    (hf.fderiv_of_isOpen ho (m:=0) (by norm_num)).continuousOn
  have hA : ContinuousOn A unitRectangle :=
    (ContinuousLinearMap.apply ℝ Y h).continuous.comp_continuousOn (hD.comp hP.continuousOn hU)
  have hx : ∀ s ∈ unitInterval, ∀ t ∈ unitInterval,
      HasDerivAt (fun v => g (v,t)) (A (s,t)) s := by
    intro s hs t ht
    have hcurve : HasDerivAt (fun v => parallelogram x h k (v,t)) h s :=
      (hasDerivAt_segment x h s).add_const (t • k)
    exact ((hf.contDiffAt (ho.mem_nhds (hU (show (s,t) ∈ unitRectangle from ⟨hs,ht⟩)))).differentiableAt
      (by norm_num)).hasFDerivAt.comp_hasDerivAt s hcurve
  have hxy : ∀ s ∈ unitInterval, ∀ t ∈ unitInterval,
      HasDerivAt (fun v => A (s,v)) (B (s,t)) t := by
    intro s hs t ht
    exact (hd s hs t ht).hasDerivAt
  constructor
  · simpa [g,B,rectangleDifference,parallelogram] using
      rectangle_increment_integral g A B hA hc hx hxy
  · intro C hC
    simpa [g,rectangleDifference,parallelogram] using
      rectangle_increment_bound g A B hA hc hx hxy C hC
end LipschitzDerivative

section InitialParameter
variable {X : ℕ → Type*} {Θ : Type*}
variable [∀ l, NormedAddCommGroup (X l)] [∀ l, NormedSpace ℝ (X l)]
variable [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]

theorem sourceContributions_zero (B : (l : ℕ) → X l →L[ℝ] X (l+1)) (L : ℕ) :
    (sourceContributions B (fun _ => 0) L).sum = 0 := by
  induction L with
  | zero => rfl
  | succ l ih => simp [sourceContributions,List.sum_append,map_list_sum,ih]

theorem derivative_run_state (f : ParamStep X Θ) (z : X 0 × Θ)
    (v : X 0) (L : ℕ)
    (h : ∀ l < L, DifferentiableAt ℝ (f l) (runOn f l z)) :
    fderiv ℝ (fun w => (runOn f L w).1) z (v,0) =
      linProp (stackJ f z) L v := by
  rw [derivative_param_run f z v 0 L h]
  simp only [map_zero,sourceContributions_zero,add_zero]

theorem derivative_initial_parameter (f : ParamStep X Θ) (init : Θ → X 0)
    (θ η : Θ) (L : ℕ) (hi : DifferentiableAt ℝ init θ)
    (h : ∀ l < L, DifferentiableAt ℝ (f l) (runOn f l (init θ,θ))) :
    fderiv ℝ (fun t => (runOn f L (init t,t)).1) θ η =
      linProp (stackJ f (init θ,θ)) L (fderiv ℝ init θ η) +
      (sourceContributions (stackJ f (init θ,θ))
        (fun l => stackK f (init θ,θ) l η) L).sum := by
  have hp : HasFDerivAt (fun t => (init t,t))
      ((fderiv ℝ init θ).prod (ContinuousLinearMap.id ℝ Θ)) θ :=
    hi.hasFDerivAt.prodMk (hasFDerivAt_id θ)
  have hr := (ContinuousLinearMap.fst ℝ (X L) Θ).hasFDerivAt.comp (init θ,θ)
    (derivative_run f (init θ,θ) L h)
  have hh : HasFDerivAt (fun t => (runOn f L (init t,t)).1)
      (((ContinuousLinearMap.fst ℝ (X L) Θ).comp (diffRun f (init θ,θ) L)).comp
        ((fderiv ℝ init θ).prod (ContinuousLinearMap.id ℝ Θ))) θ :=
    hr.comp (f := fun t => (init t,t)) θ hp
  rw [hh.fderiv]
  change (diffRun f (init θ,θ) L (fderiv ℝ init θ η,η)).1 = _
  rw [common_param_forcing,forcedRun_formula]
end InitialParameter

section ActualModulus
variable {X Y : Type*}
variable [NormedAddCommGroup X] [NormedSpace ℝ X] [ProperSpace X]
variable [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

def derivativeModulus (f : X → Y) (x : X) (r : ℝ) : ℝ :=
  sSup ((fun z => ‖fderiv ℝ f z-fderiv ℝ f x‖) '' Metric.closedBall x r)

theorem derivativeModulus_bound (f : X → Y) (U : Set X)
    (ho : IsOpen U) (hf : ContDiffOn ℝ 1 f U) (x : X) (r : ℝ)
    (hK : Metric.closedBall x r ⊆ U) :
    ∀ z ∈ Metric.closedBall x r, ‖fderiv ℝ f z-fderiv ℝ f x‖ ≤ derivativeModulus f x r := by
  have hc : ContinuousOn (fun z => ‖fderiv ℝ f z-fderiv ℝ f x‖) (Metric.closedBall x r) :=
    (((hf.fderiv_of_isOpen ho (m:=0) (by norm_num)).continuousOn.mono hK).sub
      continuousOn_const).norm
  have hcompact := (isCompact_closedBall x r).image_of_continuousOn hc
  intro z hz
  exact le_csSup hcompact.bddAbove ⟨z,hz,rfl⟩

theorem derivativeModulus_small (f : X → Y) (U : Set X)
    (ho : IsOpen U) (hf : ContDiffOn ℝ 1 f U) (x : X) (hx : x ∈ U) :
    ∀ ε > 0, ∃ δ > 0, ∀ r : ℝ, 0 ≤ r → r < δ → derivativeModulus f x r ≤ ε := by
  intro ε hε
  have hd : ContinuousAt (fderiv ℝ f) x :=
    ((hf.fderiv_of_isOpen ho (m:=0) (by norm_num)).continuousOn x hx).continuousAt
      (ho.mem_nhds hx)
  obtain ⟨δ,hδ,hc⟩ := Metric.continuousAt_iff.mp hd ε hε
  refine ⟨δ,hδ,?_⟩
  intro r hr hrδ
  apply csSup_le
  · exact ⟨‖fderiv ℝ f x-fderiv ℝ f x‖,x,Metric.mem_closedBall_self hr,rfl⟩
  · rintro _ ⟨z,hz,rfl⟩
    have hdist : dist z x < δ := (Metric.mem_closedBall.mp hz).trans_lt hrδ
    exact (by simpa [dist_eq_norm] using hc hdist : ‖fderiv ℝ f z-fderiv ℝ f x‖ < ε).le

theorem remainder_modulus_ball (f : X → Y) (U : Set X)
    (ho : IsOpen U) (hf : ContDiffOn ℝ 1 f U) (x h : X)
    (hK : Metric.closedBall x ‖h‖ ⊆ U) :
    ‖remainder f x h‖ ≤ derivativeModulus f x ‖h‖*‖h‖ := by
  have hseg : ∀ t ∈ unitInterval, segment x h t ∈ Metric.closedBall x ‖h‖ := by
    intro t ht
    rw [Metric.mem_closedBall,dist_eq_norm]
    simp only [segment,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1]
    exact mul_le_of_le_one_left (norm_nonneg _) ht.2
  exact remainder_modulus f U ho hf x h (fun _ ht => hK (hseg _ ht)) _
    (fun t ht => derivativeModulus_bound f U ho hf x ‖h‖ hK _ (hseg t ht))
end ActualModulus

section FiniteJointTrajectory
variable {X : ℕ → Type*} {Θ : Type*}
variable [∀ l, NormedAddCommGroup (X l)] [∀ l, NormedSpace ℝ (X l)]
variable [∀ l, CompleteSpace (X l)]
variable [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]

/-- The actual finite difference of two trajectories with shared parameters.
    Coefficients are the integrated full derivative of the same step along
    the admissible joint segment, not independent per-layer parameters. -/
def finiteTransferB (f : ParamStep X Θ) (z w : X 0 × Θ) (l : ℕ) :
    X l →L[ℝ] X (l+1) :=
  stateAverage (f l) (runOn f l z) (runOn f l w-runOn f l z)

def finiteTransferR (f : ParamStep X Θ) (z w : X 0 × Θ) (l : ℕ) : X (l+1) :=
  paramAverage (f l) (runOn f l z) (runOn f l w-runOn f l z) (w.2-z.2)

theorem finite_joint_step (f : ParamStep X Θ)
    (U : (l : ℕ) → Set (X l × Θ)) (z w : X 0 × Θ) (l : ℕ)
    (ho : IsOpen (U l)) (hf : ContDiffOn ℝ 1 (f l) (U l))
    (hs : MapsTo (segment (runOn f l z) (runOn f l w-runOn f l z))
      unitInterval (U l)) :
    (runOn f (l+1) w).1-(runOn f (l+1) z).1 =
      finiteTransferB f z w l ((runOn f l w).1-(runOn f l z).1) +
        finiteTransferR f z w l := by
  have h := joint_increment (f l) (U l) ho hf
    (runOn f l z) (runOn f l w-runOn f l z) hs
  have he : runOn f l z + (runOn f l w-runOn f l z) = runOn f l w := by abel
  rw [he] at h
  simpa only [finiteTransferB,finiteTransferR,runOn,jointStep,Prod.fst_sub,
    Prod.snd_sub,runOn_param] using h

theorem finite_joint_run (f : ParamStep X Θ)
    (U : (l : ℕ) → Set (X l × Θ)) (z w : X 0 × Θ) (L : ℕ)
    (ho : ∀ l < L, IsOpen (U l)) (hf : ∀ l < L, ContDiffOn ℝ 1 (f l) (U l))
    (hs : ∀ l < L, MapsTo (segment (runOn f l z) (runOn f l w-runOn f l z))
      unitInterval (U l)) :
    (runOn f L w).1-(runOn f L z).1 =
      forcedRun (finiteTransferB f z w) (finiteTransferR f z w) (w.1-z.1) L := by
  induction L with
  | zero => rfl
  | succ l ih =>
    rw [finite_joint_step f U z w l (ho l (by omega)) (hf l (by omega)) (hs l (by omega)),
      ih (fun k hk => ho k (by omega)) (fun k hk => hf k (by omega))
        (fun k hk => hs k (by omega))]
    rfl

theorem finite_joint_run_expanded (f : ParamStep X Θ)
    (U : (l : ℕ) → Set (X l × Θ)) (z w : X 0 × Θ) (L : ℕ)
    (ho : ∀ l < L, IsOpen (U l)) (hf : ∀ l < L, ContDiffOn ℝ 1 (f l) (U l))
    (hs : ∀ l < L, MapsTo (segment (runOn f l z) (runOn f l w-runOn f l z))
      unitInterval (U l)) :
    (runOn f L w).1-(runOn f L z).1 =
      linProp (finiteTransferB f z w) L (w.1-z.1) +
        ∑ j : Fin L, sourceAt (finiteTransferB f z w) (finiteTransferR f z w) L j := by
  rw [finite_joint_run f U z w L ho hf hs,forcedRun_formula_fin]
end FiniteJointTrajectory

end
end LTIntRelease.LTabs.A01
