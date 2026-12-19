/- Shared formal support for the paper results. -/
import LTIntRelease.Support.LTabs.A01

namespace LTIntRelease.LTabs.A01
open scoped BigOperators Topology Interval
open Set Filter MeasureTheory
noncomputable section

/- R01 — heterogeneous coordinates and three independent state spaces. -/
def Heterogeneous : Fin 2 → Type := fun i => if i.val=0 then ℝ else ℝ × ℝ

-- fin_cases cannot eliminate into data; the same case split is written with Fin.cases.
local instance heteroNorm (i : Fin 2) : NormedAddCommGroup (Heterogeneous i) :=
  Fin.cases (motive := fun i => NormedAddCommGroup (Heterogeneous i))
    (inferInstanceAs (NormedAddCommGroup ℝ))
    (fun j => Fin.cases (motive := fun j : Fin 1 => NormedAddCommGroup (Heterogeneous j.succ))
      (inferInstanceAs (NormedAddCommGroup (ℝ × ℝ))) (fun k => k.elim0) j) i

local instance heteroSpace (i : Fin 2) : NormedSpace ℝ (Heterogeneous i) :=
  Fin.cases (motive := fun i => NormedSpace ℝ (Heterogeneous i))
    (inferInstanceAs (NormedSpace ℝ ℝ))
    (fun j => Fin.cases (motive := fun j : Fin 1 => NormedSpace ℝ (Heterogeneous j.succ))
      (inferInstanceAs (NormedSpace ℝ (ℝ × ℝ))) (fun k => k.elim0) j) i

theorem regression_heterogeneous (x : State Heterogeneous)
    (T : State Heterogeneous →L[ℝ] (Fin 2 → ℝ))
    (S : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ × ℝ)) :
    (∑ j : Fin 2, injectCoord j (x j)) = x ∧
      ∀ (i j : Fin 2) (v : Heterogeneous j),
        block (S.comp T) i j v = ∑ k : Fin 2, block S i k (block T k j v) :=
  ⟨sum_inject_coord x,block_comp S T⟩

/- R02 — n=0 algebra, n=1 actual model, zero depth, prefix restriction. -/
theorem regression_empty_state (x : Fin 0 → ℝ) : x = 0 := by
  funext i
  exact Fin.elim0 i

theorem regression_zero_depth (x : ℝ × ℝ)
    (f : ParamStep (fun _ => ℝ) ℝ) : runOn f 0 x = x := rfl

theorem regression_prefix_twice (x : FamilyState (fun _ => ℝ) 3) :
    restrictPrefix (show 1 ≤ 2 by omega) (restrictPrefix (show 2 ≤ 3 by omega) x) =
      restrictPrefix (show 1 ≤ 3 by omega) x := restrict_trans _ _ x

theorem regression_empty_stack_domain (f : ParamStep (fun _ => ℝ) ℝ)
    (U : ℕ → Set (ℝ × ℝ)) : runDomain f U 0 = Set.univ := rfl

/- R03 — inclusive mask and failure of consistency across lengths. -/
theorem regression_prefix_identity :
    PrefixCausalOn (E := fun _ : Fin 1 => ℝ) (F := fun _ => ℝ)
      (Θ := Unit) Set.univ (fun z => z.1) := causal_id _

theorem regression_length_not_consistent :
    (∀ n, PrefixCausalOn Set.univ (lengthScale n)) ∧
      ¬ PrefixConsistentOn 2 (fun _ => Set.univ) lengthScale :=
  ⟨lengthScale_causal,causal_not_consistent⟩

/- R04 — permitted dependency is not actual dependency. -/
theorem regression_reachable_constant :
    reach (fun (_ : ℕ) (i j : Fin 2) => j ≤ i) 1 1 0 ∧
    DependsOnOn (E := fun _ : Fin 2 => ℝ) (F := fun _ => ℝ) (Θ := ℝ)
      (fun i j => j ≤ i) Set.univ (fun _ _ => 0) ∧
    (∀ x y : (Fin 2 → ℝ) × ℝ, (fun (_ : (Fin 2 → ℝ) × ℝ) (_ : Fin 2) => (0:ℝ)) x 1 =
       (fun (_ : (Fin 2 → ℝ) × ℝ) (_ : Fin 2) => (0:ℝ)) y 1) := by
  refine ⟨⟨0,by decide,rfl⟩,?_,?_⟩
  · intro x y hx hy hp i he
    rfl
  · intro x y
    rfl

theorem regression_zero_derivative_not_constant :
    deriv (fun x : ℝ => x^2) 0 = 0 ∧ (1:ℝ)^2 ≠ (0:ℝ)^2 := by
  constructor
  · have h := (hasDerivAt_id (0:ℝ)).pow 2
    simpa using h.deriv
  · norm_num

/- R05 — a thin admissible set and disconnected fibers. -/
abbrev TwoState := Fin 2 → ℝ
abbrev TwoJoint := TwoState × ℝ

def copySecondJoint : TwoJoint →L[ℝ] TwoState :=
  ContinuousLinearMap.pi fun _ => (ContinuousLinearMap.proj (1 : Fin 2)).comp
    (ContinuousLinearMap.fst ℝ TwoState ℝ)

def diagonalDomain : Set TwoJoint := {z | z.1 0 = z.1 1}

theorem diagonal_extension_counterexample :
    PrefixCausalOn diagonalDomain (fun z => copySecondJoint z) ∧
    derivativeBlock (fun z => copySecondJoint z) (0 : TwoJoint) 0 1 ≠ 0 := by
  constructor
  · intro x y hx hy hp i he
    change x.1 1 = y.1 1
    calc
      x.1 1 = x.1 0 := hx.symm
      _ = y.1 0 := he 0 (Fin.zero_le _)
      _ = y.1 1 := hy
  · intro h
    have hv := congrArg (fun T : ℝ →L[ℝ] ℝ => T 1) h
    rw [derivativeBlock,jacobianState,copySecondJoint.hasFDerivAt.fderiv] at hv
    norm_num [block,coord,injectCoord,copySecondJoint] at hv

def separatedSign (x : ℝ) : ℝ := if x < 0 then -1 else 1
def separatedDomain : Set ℝ := Ioo (-2) (-1) ∪ Ioo 1 2

theorem sign_locally_constant (x : ℝ) (hx : x ≠ 0) :
    separatedSign =ᶠ[𝓝 x] (fun _ => separatedSign x) := by
  rcases lt_or_gt_of_ne hx with h|h
  · filter_upwards [isOpen_Iio.mem_nhds (show x ∈ Iio (0:ℝ) from h)] with y hy
    have hy' : y < 0 := hy
    simp [separatedSign,hy',h]
  · filter_upwards [isOpen_Ioi.mem_nhds (show x ∈ Ioi (0:ℝ) from h)] with y hy
    have hy' : 0 < y := hy
    simp [separatedSign,not_lt.mpr (le_of_lt hy'),not_lt.mpr (le_of_lt h)]

theorem separated_domain_nonzero (x : ℝ) (hx : x ∈ separatedDomain) : x ≠ 0 := by
  rcases hx with h|h <;> intro hz <;> subst x <;> norm_num at h

theorem separated_sign_derivative (x : ℝ) (hx : x ∈ separatedDomain) :
    HasFDerivAt separatedSign (0 : ℝ →L[ℝ] ℝ) x :=
  (hasFDerivAt_const (separatedSign x) x).congr_of_eventuallyEq
    (sign_locally_constant x (separated_domain_nonzero x hx))

theorem disconnected_bound_counterexample :
    IsOpen separatedDomain ∧ ContDiffOn ℝ 1 separatedSign separatedDomain ∧
    (∀ x ∈ separatedDomain, fderiv ℝ separatedSign x = 0) ∧
    ¬ (∀ x y, x ∈ separatedDomain → y ∈ separatedDomain →
       ‖separatedSign y-separatedSign x‖ ≤ (0:ℝ)*‖y-x‖) := by
  refine ⟨isOpen_Ioo.union isOpen_Ioo,?_,?_,?_⟩
  · intro x hx
    exact ((contDiffAt_const (c:=separatedSign x)).congr_of_eventuallyEq
      (sign_locally_constant x (separated_domain_nonzero x hx))).contDiffWithinAt
  · exact fun x hx => (separated_sign_derivative x hx).fderiv
  · intro h
    have hh := h (-3/2) (3/2) (by norm_num [separatedDomain]) (by norm_num [separatedDomain])
    norm_num [separatedSign] at hh

def separatedJointDomain : Set TwoJoint := {z | z.1 1 ∈ separatedDomain}
def separatedJointMap (z : TwoJoint) : TwoState := fun _ => separatedSign (z.1 1)

theorem disconnected_fiber_counterexample :
    IsOpen separatedJointDomain ∧
    ContDiffOn ℝ 1 separatedJointMap separatedJointDomain ∧
    (∀ z ∈ separatedJointDomain, fderiv ℝ separatedJointMap z = 0) ∧
    ¬ PrefixCausalOn separatedJointDomain separatedJointMap := by
  have hP : Continuous (fun z : TwoJoint => z.1 1) := by fun_prop
  have hopen : IsOpen separatedJointDomain :=
    disconnected_bound_counterexample.1.preimage hP
  have hl : ∀ z ∈ separatedJointDomain,
      separatedJointMap =ᶠ[𝓝 z] (fun _ => separatedJointMap z) := by
    intro z hz
    have h := (sign_locally_constant (z.1 1) (separated_domain_nonzero _ hz)).comp_tendsto
      hP.continuousAt
    filter_upwards [h] with w hw
    funext i
    exact hw
  refine ⟨hopen,?_,?_,?_⟩
  · intro z hz
    exact (contDiffAt_const.congr_of_eventuallyEq (hl z hz)).contDiffWithinAt
  · intro z hz
    exact ((hasFDerivAt_const (separatedJointMap z) z).congr_of_eventuallyEq (hl z hz)).fderiv
  · intro h
    let x : TwoJoint := (![0,-3/2],0)
    let y : TwoJoint := (![0,3/2],0)
    have hh := h x y (by norm_num [x,separatedJointDomain,separatedDomain])
      (by norm_num [y,separatedJointDomain,separatedDomain]) rfl (0:Fin 2) (by
        intro j hj
        have hj0 : j=0 := le_antisymm hj (Fin.zero_le _)
        subst j
        rfl)
    norm_num [x,y,separatedJointMap,separatedSign] at hh

/- R06 — two actual uses of the same continuous parameter. -/
def multiplyStep : ParamStep (fun _ => ℝ) ℝ := fun _ z => z.2*z.1

theorem shared_parameter_example :
    fderiv ℝ (fun z : ℝ × ℝ => (runOn multiplyStep 2 z).1) (1,1) (0,1) = 2 := by
  change fderiv ℝ (fun z : ℝ × ℝ => z.2*(z.2*z.1)) (1,1) (0,1) = 2
  have h1 : HasFDerivAt (fun z : ℝ × ℝ => z.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) (1,1) :=
    hasFDerivAt_fst
  have h2 : HasFDerivAt (fun z : ℝ × ℝ => z.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) (1,1) :=
    hasFDerivAt_snd
  have h := h2.mul (h2.mul h1)
  rw [h.fderiv]
  norm_num

/- R07 — vector-valued integral and no common intermediate derivative. -/
def vectorCurve (t : ℝ) : ℝ × ℝ := (t^2,t^3)

theorem regression_vector_integral :
    averageDerivative vectorCurve 0 1 1 = (1,1) := by
  have h := exact_increment vectorCurve Set.univ isOpen_univ
    (by unfold vectorCurve; fun_prop) 0 1 (by intro t ht; simp)
  simpa [vectorCurve] using h.symm

theorem regression_no_common_mean_point :
    ¬ ∃ t : ℝ, (2*t,3*t^2) = ((1:ℝ),1) := by
  rintro ⟨t,h⟩
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  have he : t=1/2 := by norm_num at h1; linarith
  rw [he] at h2
  norm_num at h2

theorem regression_zero_increment (f : ℝ → ℝ) (x : ℝ) :
    averageDerivative f x 0 = fderiv ℝ f x := averageDerivative_self f x

theorem regression_nonunique_secant :
    (ContinuousLinearMap.fst ℝ ℝ ℝ) ((1:ℝ),0) =
      (ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ) (1,0) ∧
    ContinuousLinearMap.fst ℝ ℝ ℝ ≠
      ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ := by
  constructor
  · simp
  · intro h
    have hh := congrArg (fun T : (ℝ × ℝ) →L[ℝ] ℝ => T (0,1)) h
    norm_num at hh

/- R08 — joint derivative split and path-dependent attribution. -/
def bilinearExample (z : ℝ × ℝ) : ℝ := z.1*z.2

theorem bilinear_partials (z : ℝ × ℝ) (v : ℝ) :
    partialState bilinearExample z v = z.2*v ∧
    partialParam bilinearExample z v = z.1*v := by
  have h1 : HasFDerivAt (fun z : ℝ × ℝ => z.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) z := hasFDerivAt_fst
  have h2 : HasFDerivAt (fun z : ℝ × ℝ => z.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) z := hasFDerivAt_snd
  have h : HasFDerivAt bilinearExample
      (z.1 • ContinuousLinearMap.snd ℝ ℝ ℝ + z.2 • ContinuousLinearMap.fst ℝ ℝ ℝ) z :=
    h1.mul h2
  constructor
  · rw [partialState,h.fderiv]
    simp [mul_comm]
  · rw [partialParam,h.fderiv]
    simp [mul_comm]

theorem attribution_path_example :
    (∫ t in (0:ℝ)..1, partialState bilinearExample (t,t) 1) = 1/2 ∧
    (∫ t in (0:ℝ)..1, partialParam bilinearExample (t,t) 1) = 1/2 ∧
    (∫ t in (0:ℝ)..1, partialState bilinearExample (t,0) 1) = 0 ∧
    (∫ t in (0:ℝ)..1, partialParam bilinearExample (1,t) 1) = 1 ∧
    (∫ t in (0:ℝ)..1, partialState bilinearExample (t,1) 1) = 1 ∧
    (∫ t in (0:ℝ)..1, partialParam bilinearExample (0,t) 1) = 0 := by
  simp only [(bilinear_partials _ _).1,(bilinear_partials _ _).2,mul_one]
  norm_num [integral_id,intervalIntegral.integral_const]

/- R09 — a nonlinear suffix cannot be applied to a difference. -/
def hybridExample : PairChain ℝ ℝ :=
  .cons (fun x => x+1) id (.cons (fun x => x^2) (fun x => x^2) (.nil ℝ))

theorem regression_hybrid_stack :
    hybridExample.hybrid 1 = [1,4,4] ∧
    hybridExample.hybridTerms 1 = [3,0] ∧
    hybridExample.runF 1-hybridExample.runG 1 = 3 := by
  norm_num [hybridExample,PairChain.hybrid,PairChain.hybridTerms,PairChain.runF,PairChain.runG]

theorem regression_nonlinear_tail :
    (2:ℝ)^2-1^2 ≠ (2-1)^2 := nonlinear_tail_example

/- R10 — C¹ is not a quadratic error estimate; exact mixed difference. -/
def absPower (x : ℝ) : ℝ := |x| ^ (3/2:ℝ)

theorem half_power_negative (x : ℝ) (hx : x < 0) :
    x ^ (3/2:ℝ) = 0 := by
  rw [Real.rpow_def_of_neg hx]
  have hc : Real.cos ((3/2:ℝ)*Real.pi)=0 := by
    rw [show (3/2:ℝ)*Real.pi = Real.pi+Real.pi/2 by ring,Real.cos_add,
      Real.cos_pi,Real.sin_pi,Real.cos_pi_div_two]
    ring
  rw [hc,mul_zero]

theorem absPower_split (x : ℝ) :
    absPower x = x ^ (3/2:ℝ) + (-x) ^ (3/2:ℝ) := by
  rcases lt_trichotomy x 0 with h|h|h
  · rw [absPower,abs_of_neg h,half_power_negative x h,zero_add]
  · subst x
    simp [absPower,Real.zero_rpow (by norm_num : (3/2:ℝ) ≠ 0)]
  · rw [absPower,abs_of_pos h,half_power_negative (-x) (neg_neg_of_pos h),add_zero]

theorem absPower_c1 : ContDiff ℝ 1 absPower := by
  have hr : ContDiff ℝ 1 (fun x : ℝ => x ^ (3/2:ℝ)) :=
    Real.contDiff_rpow_const_of_le (n:=1) (by norm_num)
  have he : absPower = fun x : ℝ => x ^ (3/2:ℝ) + (-x) ^ (3/2:ℝ) :=
    funext absPower_split
  rw [he]
  exact hr.add (hr.comp contDiff_id.neg)

theorem absPower_zero_derivative : fderiv ℝ absPower 0 = 0 := by
  have hr : HasDerivAt (fun x : ℝ => x ^ (3/2:ℝ)) 0 0 := by
    have hh := Real.hasDerivAt_rpow_const (x:=0) (p:=3/2) (Or.inr (by norm_num))
    simpa [Real.zero_rpow (by norm_num : (3/2:ℝ)-1 ≠ 0)] using hh
  have hneg : HasDerivAt (fun x : ℝ => (-x) ^ (3/2:ℝ)) 0 0 := by
    have hr' : HasDerivAt (fun x : ℝ => x ^ (3/2:ℝ)) 0 (-(0:ℝ)) := by
      rw [neg_zero]
      exact hr
    have hc := hr'.comp (0:ℝ) (hasDerivAt_neg (0:ℝ))
    rw [zero_mul] at hc
    exact hc
  have he : absPower = fun x : ℝ => x ^ (3/2:ℝ) + (-x) ^ (3/2:ℝ) := funext absPower_split
  rw [he]
  have hh : HasDerivAt (fun x : ℝ => x ^ (3/2:ℝ) + (-x) ^ (3/2:ℝ)) 0 0 := by
    simpa using hr.add hneg
  ext v
  rw [fderiv_eq_deriv_mul,hh.deriv]
  simp

theorem c1_not_quadratic :
    ContDiff ℝ 1 absPower ∧
      ¬ ∃ M δ : ℝ, 0 < δ ∧ ∀ h : ℝ, ‖h‖ < δ →
        ‖remainder absPower 0 h‖ ≤ M*‖h‖^2 := by
  refine ⟨absPower_c1,?_⟩
  rintro ⟨M,δ,hδ,hM⟩
  obtain ⟨N,hN⟩ := exists_nat_gt (max (max M 1) (1/δ))
  have hN1 : (1:ℝ)<N := lt_of_le_of_lt (le_max_right _ _)
    (lt_of_le_of_lt (le_max_left _ _) hN)
  have hNM : M<(N:ℝ) := lt_of_le_of_lt (le_max_left _ _)
    (lt_of_le_of_lt (le_max_left _ _) hN)
  have hNδ : 1/δ<(N:ℝ) := (le_max_right _ _).trans_lt hN
  let a : ℝ := 1/(N:ℝ)
  have ha : 0<a := one_div_pos.mpr (by linarith)
  have ha1 : a<1 := (div_lt_iff₀ (by linarith : (0:ℝ)<N)).2 (by simpa using hN1)
  have haδ : a<δ := (div_lt_iff₀ (by linarith : (0:ℝ)<N)).2
    (by have := (div_lt_iff₀ hδ).1 hNδ; simpa [mul_comm] using this)
  have hsmall : ‖a^2‖<δ := by rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg a)]; nlinarith
  have hp : (a^2) ^ (3/2:ℝ)=a^3 := by
    rw [← Real.rpow_natCast,← Real.rpow_mul ha.le,
      show ((2:ℕ):ℝ)*(3/2) = ((3:ℕ):ℝ) by norm_num,Real.rpow_natCast]
  have hh := hM (a^2) hsmall
  rw [remainder,zero_add,absPower_zero_derivative] at hh
  have hz : absPower 0=0 := by simp [absPower,Real.zero_rpow (by norm_num : (3/2:ℝ) ≠ 0)]
  rw [hz,ContinuousLinearMap.zero_apply,sub_zero,sub_zero,absPower,abs_of_nonneg (sq_nonneg a),hp,
    Real.norm_eq_abs,abs_of_nonneg (pow_nonneg ha.le _),
    Real.norm_eq_abs,abs_of_nonneg (sq_nonneg a)] at hh
  have he : a^3*1 ≤ a^3*(M*a) := by nlinarith [hh]
  have hm : 1 ≤ M*a := (mul_le_mul_left (pow_pos ha 3)).1 he
  have ht : M*a<1 := by
    change M*(1/(N:ℝ))<1
    rw [mul_one_div,(div_lt_iff₀ (by linarith : (0:ℝ)<N))]
    simpa using hNM
  linarith

theorem regression_mixed_bilinear (x h θ η : ℝ) :
    mixed_increment bilinearExample x h θ η = h*η := by
  simp [mixed_increment,bilinearExample]
  ring

theorem regression_mixed_zero (x θ h : ℝ) :
    mixed_increment bilinearExample x h θ 0 = 0 := by
  rw [regression_mixed_bilinear,mul_zero]

/- R11 — agreement through noninvertible interfaces and hidden defects. -/
theorem regression_bridge_left_inverse :
    Function.LeftInverse (Prod.fst : ℝ × ℝ → ℝ) (fun x : ℝ => (x,(0:ℝ))) :=
  fun _ => rfl

theorem regression_hidden_defect :
    diagramDefect (id : ℝ → ℝ)
      (fun y : ℝ × ℝ => (y.1,y.2+1)) (fun x => (x,0))
      (fun x => (x,0)) 2 = (0,1) ∧
    (fun y : ℝ × ℝ => y.1) ((2:ℝ),1) = (2:ℝ) := hidden_defect_example

theorem regression_scaled_bridge :
    ‖(2:ℝ)*(1:ℝ)‖ ≠ ‖(1:ℝ)‖ := scaled_bridge_not_isometry

/- R12 and R14 — precise operator norm counterexamples with unbounded n. -/
def copyFirstCLM (n : ℕ) : (Fin (n+1) → ℝ) →L[ℝ] (Fin (n+1) → ℝ) :=
  ContinuousLinearMap.pi fun _ => ContinuousLinearMap.proj 0

@[simp] theorem copyFirst_apply (n : ℕ) (x : Fin (n+1) → ℝ) (i : Fin (n+1)) :
    copyFirstCLM n x i = x 0 := rfl

theorem copyFirst_max_norm (n : ℕ) : ‖copyFirstCLM n‖ = 1 := by
  apply le_antisymm
  · apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro x
    apply (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ (1:ℝ)*‖x‖)).2
    intro i
    simpa using norm_le_pi_norm x (0:Fin (n+1))
  · have h := (copyFirstCLM n).le_opNorm (fun _ => (1:ℝ))
    simpa [copyFirstCLM,pi_norm_const,Real.norm_eq_abs] using h

theorem regression_two_token_norms :
    maxPos (fun _ : Fin 2 => (1:ℝ)) = 1 ∧
      twoPos (fun _ : Fin 2 => (1:ℝ)) = Real.sqrt 2 := by
  constructor
  · simp [maxPos,pi_norm_const,Real.norm_eq_abs]
  · norm_num [twoPos_formula,Real.norm_eq_abs]

theorem copy_first_norm_counterexample (n : ℕ) :
    ‖copyFirstCLM n‖ = 1 ∧
      ‖toTwoCLM (copyFirstCLM n)‖ = Real.sqrt (n+1:ℝ) := by
  refine ⟨copyFirst_max_norm n,le_antisymm ?_ ?_⟩
  · apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
    intro v
    let x := (WithLp.equiv 2 (Fin (n+1) → ℝ)) v
    have hv : asTwo x=v := (WithLp.equiv 2 (Fin (n+1) → ℝ)).symm_apply_apply _
    have h := two_le_sqrt_n_max (copyFirstCLM n x)
    have hmax : maxPos (copyFirstCLM n x) ≤ twoPos x := by
      calc
        _ ≤ ‖copyFirstCLM n‖*‖x‖ := (copyFirstCLM n).le_opNorm _
        _ = maxPos x := by rw [copyFirst_max_norm,one_mul,maxPos]
        _ ≤ _ := max_le_two x
    have hh := h.trans (mul_le_mul_of_nonneg_left hmax (Real.sqrt_nonneg _))
    change ‖asTwo (copyFirstCLM n x)‖ ≤ Real.sqrt ((n+1:ℕ):ℝ)*‖asTwo x‖ at hh
    simpa [← toTwoCLM_apply,hv,Nat.cast_add] using hh
  · let x : Fin (n+1) → ℝ := Pi.single 0 1
    have hxn : ‖asTwo x‖=1 := by
      simp [asTwo,x,PiLp.norm_equiv_symm_single]
    have h := (toTwoCLM (copyFirstCLM n)).le_opNorm (asTwo x)
    rw [toTwoCLM_apply,hxn,mul_one] at h
    change twoPos (copyFirstCLM n x) ≤ _ at h
    simpa [twoPos_formula,x,copyFirst_apply,Real.norm_eq_abs,Nat.cast_add] using h

def copyFirstFamily (n : ℕ) (z : FamilyState (fun _ => ℝ) n × Unit) :
    FamilyState (fun _ => ℝ) n := fun i => z.1 ⟨0, Nat.zero_lt_of_lt i.isLt⟩

theorem copyFirst_consistent (cap : ℕ) :
    PrefixConsistentOn cap (fun _ => Set.univ) copyFirstFamily := by
  intro m n hm h hn z hz
  refine ⟨Set.mem_univ _,?_⟩
  funext i
  rfl

theorem no_decay_example (n : ℕ) :
    block (copyFirstCLM n) (Fin.last n) 0 = ContinuousLinearMap.id ℝ ℝ := by
  ext v
  simp [block,injectCoord,coord,copyFirst_apply]

def positionScale (n : ℕ) (z : FamilyState (fun _ => ℝ) n × Unit) :
    FamilyState (fun _ => ℝ) n := fun i => ((i.val:ℝ)+1)*z.1 i

theorem positionScale_consistent (cap : ℕ) :
    PrefixConsistentOn cap (fun _ => Set.univ) positionScale := by
  intro m n hm h hn z hz
  refine ⟨Set.mem_univ _,?_⟩
  funext i
  rfl

def positionScaleCLM (n : ℕ) : (Fin (n+1) → ℝ) →L[ℝ] (Fin (n+1) → ℝ) :=
  ContinuousLinearMap.pi fun i => ((i.val:ℝ)+1) • ContinuousLinearMap.proj i

theorem positionScale_norm (n : ℕ) : ‖positionScaleCLM n‖ = (n:ℝ)+1 := by
  apply le_antisymm
  · apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro x
    apply (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ ((n:ℝ)+1)*‖x‖)).2
    intro i
    have hi : (i.val:ℝ) ≤ n := by exact_mod_cast (Nat.le_of_lt_succ i.isLt)
    change ‖((i.val:ℝ)+1)*x i‖ ≤ ((n:ℝ)+1)*‖x‖
    rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    exact mul_le_mul (by linarith) (norm_le_pi_norm x i) (norm_nonneg _) (by positivity)
  · let x : Fin (n+1) → ℝ := fun _ => 1
    have hx : ‖x‖=1 := by simp [x,pi_norm_const,Real.norm_eq_abs]
    have hi := norm_le_pi_norm (positionScaleCLM n x) (Fin.last n)
    have h := (positionScaleCLM n).le_opNorm x
    rw [hx,mul_one] at h
    have hh := hi.trans h
    simpa [positionScaleCLM,x,Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ (n:ℝ)+1)] using hh

theorem resource_uniform_counterexample :
    (∀ cap, PrefixConsistentOn cap (fun _ => Set.univ) positionScale) ∧
    (∀ n (x : Fin (n+1) → ℝ), ‖fderiv ℝ (fun v => positionScaleCLM n v) x‖=(n:ℝ)+1) ∧
    ¬ ∃ M : ℝ, ∀ n : ℕ, ‖positionScaleCLM n‖ ≤ M := by
  refine ⟨positionScale_consistent,?_,?_⟩
  · intro n x
    rw [(positionScaleCLM n).hasFDerivAt.fderiv,positionScale_norm]
  · rintro ⟨M,hM⟩
    obtain ⟨n,hn⟩ := exists_nat_gt M
    have hh := hM n
    rw [positionScale_norm] at hh
    linarith

theorem norm_uniformity_counterexample :
    (∀ n, ‖copyFirstCLM n‖ ≤ 1) ∧
    ¬ ∃ M : ℝ, ∀ n, ‖toTwoCLM (copyFirstCLM n)‖ ≤ M := by
  refine ⟨fun n => (copyFirst_max_norm n).le,?_⟩
  rintro ⟨M,hM⟩
  have hM0 : 0≤M := (norm_nonneg _).trans (hM 0)
  obtain ⟨n,hn⟩ := exists_nat_gt (M^2)
  have hh := hM n
  rw [(copy_first_norm_counterexample n).2] at hh
  have hs := Real.sq_sqrt (by positivity : 0≤(n:ℝ)+1)
  nlinarith [Real.sqrt_nonneg ((n:ℝ)+1)]

theorem c1_unbounded_derivative :
    ContDiff ℝ 1 (fun x : ℝ => x^2) ∧
      ¬ ∃ M : ℝ, ∀ x : ℝ, ‖fderiv ℝ (fun x : ℝ => x^2) x‖ ≤ M := by
  refine ⟨by fun_prop,?_⟩
  rintro ⟨M,hM⟩
  let x := |M|+1
  have hder : deriv (fun x : ℝ => x^2) x = 2*x := by
    rw [(hasDerivAt_pow 2 x).deriv]
    norm_num
  have h := hM x
  rw [← norm_deriv_eq_norm_fderiv,hder] at h
  simp only [Real.norm_eq_abs] at h
  have hx : 0≤x := by unfold x; positivity
  rw [abs_of_nonneg (by positivity : 0≤2*x)] at h
  dsimp [x] at h
  linarith [le_abs_self M,abs_nonneg M]

/- R13 — actual cancellation and localized exact forcing. -/
theorem cancellation_example :
    let T : (Fin 1 → ℝ) →L[ℝ] (Fin 1 → ℝ) := ContinuousLinearMap.id ℝ _
    blockNormMatrix (T+(-T)) 0 0 = 0 ∧
      blockNormMatrix T 0 0 + blockNormMatrix (-T) 0 0 = 2 := by
  dsimp
  have h : block (ContinuousLinearMap.id ℝ (Fin 1 → ℝ)) 0 0 = ContinuousLinearMap.id ℝ ℝ := by
    ext x
    simp [block,injectCoord,coord]
  have hneg : block (-(ContinuousLinearMap.id ℝ (Fin 1 → ℝ))) 0 0 =
      -ContinuousLinearMap.id ℝ ℝ := by
    ext x
    simp [block,injectCoord,coord]
  constructor
  · simp [blockNormMatrix,block]
  · norm_num [blockNormMatrix,h,hneg,ContinuousLinearMap.norm_id]

theorem regression_localized_source :
    let B : (l : ℕ) → TwoState →L[ℝ] TwoState := fun _ => ContinuousLinearMap.id ℝ _
    let r : ℕ → TwoState := fun _ => ![0,1]
    forcedRun (X:=fun _ => TwoState) B r 0 2 0 = 0 ∧
      forcedRun (X:=fun _ => TwoState) B r 0 2 1 = 2 := by
  norm_num [forcedRun]

/- R15 — actual finite restriction of the already verified old decoder. -/
open LTIntRelease.Literature.ModernCausal.DenseDecoder in
theorem regression_old_decoder {A O : Type*} [Fintype A] [Fintype O]
    {d n : ℕ} (M : Model A O d) (x : Fin n → A) (a b : A) (i : Fin n) :
    finiteLogits (logits M) a x i = finiteLogits (logits M) b x i :=
  finiteLogits_extend_independent (logits M) (model_prefix_causal M) x a b i

/- Additional witnesses required by the accepted statements. -/
theorem vectorCurve_derivative (t : ℝ) :
    fderiv ℝ vectorCurve t 1 = (2*t,3*t^2) := by
  have h := ((hasDerivAt_id t).pow 2).prod ((hasDerivAt_id t).pow 3)
  rw [fderiv_deriv]
  simpa [vectorCurve] using h.deriv

theorem regression_vector_mean_failure :
    ¬ ∃ t : ℝ, fderiv ℝ vectorCurve t 1 = averageDerivative vectorCurve 0 1 1 := by
  simpa only [vectorCurve_derivative,regression_vector_integral] using regression_no_common_mean_point

theorem regression_no_linear_left_inverse (T : (ℝ × ℝ) →L[ℝ] ℝ) :
    ¬ Function.Injective T := by
  intro hi
  let a := T (1,0)
  let b := T (0,1)
  have he (x y : ℝ) : T (x,y) = x*a+y*b := by
    have hp : ((x,y):ℝ×ℝ) = x • ((1:ℝ),0) + y • ((0:ℝ),1) := by ext <;> simp
    rw [hp,map_add,map_smul,map_smul]
    rfl
  by_cases h : a=0 ∧ b=0
  · have hh : T (1,0)=T (0,0) := by simp [a] at h; simpa using h.1
    have h' := congrArg Prod.fst (hi hh)
    norm_num at h'
  · have hz : T (b,-a)=T (0,0) := by rw [he,he]; ring
    have hh := hi hz
    exact h ⟨by have h' := congrArg Prod.snd hh; simpa using h',congrArg Prod.fst hh⟩

theorem regression_upper_not_growth :
    ‖(0 : ℝ →L[ℝ] ℝ)‖ ≤ 2 ∧ ¬ ∃ v : ℝ, ‖v‖ < ‖(0 : ℝ →L[ℝ] ℝ) v‖ := by
  constructor
  · norm_num
  · rintro ⟨v,h⟩
    rw [ContinuousLinearMap.zero_apply,norm_zero] at h
    exact not_lt_of_ge (norm_nonneg v) h

theorem regression_matrix_majorant :
    majorantRun (fun _ => matrixIdentity (n:=2)) (fun _ => (![0,1]:TwoState)) 0 2 =
      (![0,2]:TwoState) := by
  funext i
  fin_cases i <;> norm_num [majorantRun,majorantStep,matrixIdentity,Fin.sum_univ_two]

end
end LTIntRelease.LTabs.A01

#print axioms LTIntRelease.LTabs.A01.coord_inject_same
#print axioms LTIntRelease.LTabs.A01.coord_inject_other
#print axioms LTIntRelease.LTabs.A01.sum_inject_coord
#print axioms LTIntRelease.LTabs.A01.block_apply
#print axioms LTIntRelease.LTabs.A01.block_apply_sum
#print axioms LTIntRelease.LTabs.A01.block_comp
#print axioms LTIntRelease.LTabs.A01.block_ext
#print axioms LTIntRelease.LTabs.A01.restrict_self
#print axioms LTIntRelease.LTabs.A01.restrict_trans
#print axioms LTIntRelease.LTabs.A01.concat_left
#print axioms LTIntRelease.LTabs.A01.concat_right
#print axioms LTIntRelease.LTabs.A01.split_concat
#print axioms LTIntRelease.LTabs.A01.concat_split
#print axioms LTIntRelease.LTabs.A01.wordFold_append
#print axioms LTIntRelease.LTabs.A01.runOn_param
#print axioms LTIntRelease.LTabs.A01.admissibleComp
#print axioms LTIntRelease.LTabs.A01.contDiffOn_jointStep
#print axioms LTIntRelease.LTabs.A01.contDiffOn_run
#print axioms LTIntRelease.LTabs.A01.continuousOn_run
#print axioms LTIntRelease.LTabs.A01.isOpen_runDomain
#print axioms LTIntRelease.LTabs.A01.factor_image
#print axioms LTIntRelease.LTabs.A01.depends_iff_factor
#print axioms LTIntRelease.LTabs.A01.dense_iff_prefix
#print axioms LTIntRelease.LTabs.A01.consistent_implies_causal
#print axioms LTIntRelease.LTabs.A01.reindexLength_apply
#print axioms LTIntRelease.LTabs.A01.concat_assoc
#print axioms LTIntRelease.LTabs.A01.lengthScale_causal
#print axioms LTIntRelease.LTabs.A01.causal_not_consistent
#print axioms LTIntRelease.LTabs.A01.fixed_instance_parameters
#print axioms LTIntRelease.LTabs.A01.contDiffOn_run_finite
#print axioms LTIntRelease.LTabs.A01.continuousOn_run_finite
#print axioms LTIntRelease.LTabs.A01.isOpen_runDomain_finite
#print axioms LTIntRelease.LTabs.A01.causal_id
#print axioms LTIntRelease.LTabs.A01.depends_comp
#print axioms LTIntRelease.LTabs.A01.causal_comp
#print axioms LTIntRelease.LTabs.A01.depends_sum
#print axioms LTIntRelease.LTabs.A01.causal_add
#print axioms LTIntRelease.LTabs.A01.depends_parallel
#print axioms LTIntRelease.LTabs.A01.causal_parallel
#print axioms LTIntRelease.LTabs.A01.no_path_no_dependence
#print axioms LTIntRelease.LTabs.A01.nonlinear_distrib_counterexample
#print axioms LTIntRelease.LTabs.A01.consistent_id
#print axioms LTIntRelease.LTabs.A01.consistent_comp
#print axioms LTIntRelease.LTabs.A01.consistent_add
#print axioms LTIntRelease.LTabs.A01.consistent_parallel
#print axioms LTIntRelease.LTabs.A01.causal_reach_le
#print axioms LTIntRelease.LTabs.A01.depends_run
#print axioms LTIntRelease.LTabs.A01.runFrom_comp
#print axioms LTIntRelease.LTabs.A01.insert_identity
#print axioms LTIntRelease.LTabs.A01.comp_assoc_on
#print axioms LTIntRelease.LTabs.A01.hybrid_telescope
#print axioms LTIntRelease.LTabs.A01.linear_hybrid_telescope
#print axioms LTIntRelease.LTabs.A01.nonlinear_tail_example
#print axioms LTIntRelease.LTabs.A01.leftInverse_injective
#print axioms LTIntRelease.LTabs.A01.leftInverse_surjective
#print axioms LTIntRelease.LTabs.A01.proj_idempotent
#print axioms LTIntRelease.LTabs.A01.proj_range
#print axioms LTIntRelease.LTabs.A01.direct_sum_decomp
#print axioms LTIntRelease.LTabs.A01.bridge_norm_bound
#print axioms LTIntRelease.LTabs.A01.scaled_bridge_not_isometry
#print axioms LTIntRelease.LTabs.A01.commute_run
#print axioms LTIntRelease.LTabs.A01.readout_agreement
#print axioms LTIntRelease.LTabs.A01.commute_comp
#print axioms LTIntRelease.LTabs.A01.aligned_step_defect
#print axioms LTIntRelease.LTabs.A01.groupRun
#print axioms LTIntRelease.LTabs.A01.insert_identity_domain
#print axioms LTIntRelease.LTabs.A01.hybrid_head
#print axioms LTIntRelease.LTabs.A01.hybrid_adjacent
#print axioms LTIntRelease.LTabs.A01.checked_hybrid_telescope
#print axioms LTIntRelease.LTabs.A01.group_causal
#print axioms LTIntRelease.LTabs.A01.pointwise_bridge_causal
#print axioms LTIntRelease.LTabs.A01.group_consistent
#print axioms LTIntRelease.LTabs.A01.postnorm_not_identity
#print axioms LTIntRelease.LTabs.A01.hidden_defect_example
#print axioms LTIntRelease.LTabs.A01.depends_run_finite
#print axioms LTIntRelease.LTabs.A01.group_causal_finite
#print axioms LTIntRelease.LTabs.A01.group_consistent_finite
#print axioms LTIntRelease.LTabs.A01.causalBridge_iff_prefix
#print axioms LTIntRelease.LTabs.A01.causalBridge_pointwise
#print axioms LTIntRelease.LTabs.A01.causalBridge_comp
#print axioms LTIntRelease.LTabs.A01.diagramDefect_zero_iff
#print axioms LTIntRelease.LTabs.A01.commute_run_of_zero_defect
#print axioms LTIntRelease.LTabs.A01.direct_sum_unique_pair
#print axioms LTIntRelease.LTabs.A01.bridge_range_ker_trivial
#print axioms LTIntRelease.LTabs.A01.maxPos_norm
#print axioms LTIntRelease.LTabs.A01.twoPos_formula
#print axioms LTIntRelease.LTabs.A01.asTwo_add
#print axioms LTIntRelease.LTabs.A01.asTwo_smul
#print axioms LTIntRelease.LTabs.A01.twoPos_norm
#print axioms LTIntRelease.LTabs.A01.max_le_two
#print axioms LTIntRelease.LTabs.A01.two_le_sqrt_n_max
#print axioms LTIntRelease.LTabs.A01.weight_add
#print axioms LTIntRelease.LTabs.A01.weight_smul
#print axioms LTIntRelease.LTabs.A01.weight_injective
#print axioms LTIntRelease.LTabs.A01.weightedMax_norm
#print axioms LTIntRelease.LTabs.A01.weightedTwo_norm
#print axioms LTIntRelease.LTabs.A01.weighted_two_comparison
#print axioms LTIntRelease.LTabs.A01.weighted_comparison
#print axioms LTIntRelease.LTabs.A01.norm_change_bound
#print axioms LTIntRelease.LTabs.A01.blockNorm_nonneg
#print axioms LTIntRelease.LTabs.A01.blockNorm_apply_bound
#print axioms LTIntRelease.LTabs.A01.blockNorm_comp_bound
#print axioms LTIntRelease.LTabs.A01.max_row_bound
#print axioms LTIntRelease.LTabs.A01.blockNorm_causal
#print axioms LTIntRelease.LTabs.A01.lipschitz_norm_change
#print axioms LTIntRelease.LTabs.A01.weighted_row_bound
#print axioms LTIntRelease.LTabs.A01.matrixCLM_apply
#print axioms LTIntRelease.LTabs.A01.toTwoCLM_apply
#print axioms LTIntRelease.LTabs.A01.twoPos_mono_nonneg
#print axioms LTIntRelease.LTabs.A01.twoPos_tokenNorms
#print axioms LTIntRelease.LTabs.A01.two_matrix_pointwise
#print axioms LTIntRelease.LTabs.A01.two_matrix_bound
#print axioms LTIntRelease.LTabs.A01.forbidden_block_zero
#print axioms LTIntRelease.LTabs.A01.full_derivative_split
#print axioms LTIntRelease.LTabs.A01.derivative_prefix_commutes
#print axioms LTIntRelease.LTabs.A01.parameter_prefix_commutes
#print axioms LTIntRelease.LTabs.A01.derivative_run
#print axioms LTIntRelease.LTabs.A01.differentialStep_apply
#print axioms LTIntRelease.LTabs.A01.linProp_zero
#print axioms LTIntRelease.LTabs.A01.linProp_succ
#print axioms LTIntRelease.LTabs.A01.block_linProp_path_sum
#print axioms LTIntRelease.LTabs.A01.forbidden_path_block_zero
#print axioms LTIntRelease.LTabs.A01.fillSelected_right
#print axioms LTIntRelease.LTabs.A01.fillSelected_self
#print axioms LTIntRelease.LTabs.A01.fillSelected_contDiff
#print axioms LTIntRelease.LTabs.A01.selected_image_open
#print axioms LTIntRelease.LTabs.A01.causalFactor_eval
#print axioms LTIntRelease.LTabs.A01.causal_factor_contDiffOn
#print axioms LTIntRelease.LTabs.A01.fillForbidden_reconstruct
#print axioms LTIntRelease.LTabs.A01.hasFDerivAt_fillForbidden
#print axioms LTIntRelease.LTabs.A01.zero_blocks_imply_depends_connected
#print axioms LTIntRelease.LTabs.A01.prefixCLM_apply
#print axioms LTIntRelease.LTabs.A01.family_derivative_prefix
#print axioms LTIntRelease.LTabs.A01.hasDerivAt_segment
#print axioms LTIntRelease.LTabs.A01.derivative_on_segment
#print axioms LTIntRelease.LTabs.A01.averageDerivative_apply
#print axioms LTIntRelease.LTabs.A01.exact_increment
#print axioms LTIntRelease.LTabs.A01.averageDerivative_self
#print axioms LTIntRelease.LTabs.A01.integral_norm_bound
#print axioms LTIntRelease.LTabs.A01.averageDerivative_norm_le
#print axioms LTIntRelease.LTabs.A01.exact_increment_norm_le
#print axioms LTIntRelease.LTabs.A01.remainder_littleO
#print axioms LTIntRelease.LTabs.A01.remainder_integral
#print axioms LTIntRelease.LTabs.A01.remainder_linear_modulus
#print axioms LTIntRelease.LTabs.A01.remainder_modulus
#print axioms LTIntRelease.LTabs.A01.remainder_lipschitz_half
#print axioms LTIntRelease.LTabs.A01.joint_increment
#print axioms LTIntRelease.LTabs.A01.joint_bound
#print axioms LTIntRelease.LTabs.A01.sourceContributions_length
#print axioms LTIntRelease.LTabs.A01.map_list_sum
#print axioms LTIntRelease.LTabs.A01.forcedRun_formula
#print axioms LTIntRelease.LTabs.A01.forcedRun_eq_of_recursion
#print axioms LTIntRelease.LTabs.A01.common_param_forcing
#print axioms LTIntRelease.LTabs.A01.derivative_param_run
#print axioms LTIntRelease.LTabs.A01.interval_apply_linear
#print axioms LTIntRelease.LTabs.A01.averageDerivative_block
#print axioms LTIntRelease.LTabs.A01.averageDerivative_causal
#print axioms LTIntRelease.LTabs.A01.joint_state_causal
#print axioms LTIntRelease.LTabs.A01.sourceAt_last
#print axioms LTIntRelease.LTabs.A01.sourceAt_castSucc
#print axioms LTIntRelease.LTabs.A01.sourceAt_transport
#print axioms LTIntRelease.LTabs.A01.forcedRun_formula_fin
#print axioms LTIntRelease.LTabs.A01.sourceContribution_eq_sourceAt
#print axioms LTIntRelease.LTabs.A01.linear_hybrid_telescope_stack
#print axioms LTIntRelease.LTabs.A01.forcedRun_path
#print axioms LTIntRelease.LTabs.A01.source_transport_path
#print axioms LTIntRelease.LTabs.A01.stateAverage_integral
#print axioms LTIntRelease.LTabs.A01.paramAverage_integral
#print axioms LTIntRelease.LTabs.A01.joint_partial_bound
#print axioms LTIntRelease.LTabs.A01.partial_derivative_split
#print axioms LTIntRelease.LTabs.A01.path_derivative_continuous
#print axioms LTIntRelease.LTabs.A01.path_increment
#print axioms LTIntRelease.LTabs.A01.piecewise_path_increment
#print axioms LTIntRelease.LTabs.A01.joint_path_increment
#print axioms LTIntRelease.LTabs.A01.remainder_hessian_half
#print axioms LTIntRelease.LTabs.A01.remainder_uniform_modulus
#print axioms LTIntRelease.LTabs.A01.forbidden_hessian_block
#print axioms LTIntRelease.LTabs.A01.fixed_parameter_increment
#print axioms LTIntRelease.LTabs.A01.rectangle_cont_left
#print axioms LTIntRelease.LTabs.A01.rectangle_cont_right
#print axioms LTIntRelease.LTabs.A01.rectangle_first_increment
#print axioms LTIntRelease.LTabs.A01.rectangle_second_increment
#print axioms LTIntRelease.LTabs.A01.rectangle_increment_integral
#print axioms LTIntRelease.LTabs.A01.unit_integral_norm_le
#print axioms LTIntRelease.LTabs.A01.rectangle_increment_bound
#print axioms LTIntRelease.LTabs.A01.mixed_rectangle_data
#print axioms LTIntRelease.LTabs.A01.mixed_increment_integral
#print axioms LTIntRelease.LTabs.A01.mixed_increment_bound
#print axioms LTIntRelease.LTabs.A01.two_direction_data
#print axioms LTIntRelease.LTabs.A01.two_direction_mixed_integral
#print axioms LTIntRelease.LTabs.A01.two_direction_mixed_bound
#print axioms LTIntRelease.LTabs.A01.integral_restriction_commutes
#print axioms LTIntRelease.LTabs.A01.remainder_of_lipschitz_derivative
#print axioms LTIntRelease.LTabs.A01.two_direction_mixed_minimal
#print axioms LTIntRelease.LTabs.A01.sourceContributions_zero
#print axioms LTIntRelease.LTabs.A01.derivative_run_state
#print axioms LTIntRelease.LTabs.A01.derivative_initial_parameter
#print axioms LTIntRelease.LTabs.A01.derivativeModulus_bound
#print axioms LTIntRelease.LTabs.A01.derivativeModulus_small
#print axioms LTIntRelease.LTabs.A01.remainder_modulus_ball
#print axioms LTIntRelease.LTabs.A01.finite_joint_step
#print axioms LTIntRelease.LTabs.A01.finite_joint_run
#print axioms LTIntRelease.LTabs.A01.finite_joint_run_expanded
#print axioms LTIntRelease.LTabs.A01.majorantStep_mono
#print axioms LTIntRelease.LTabs.A01.forced_majorant
#print axioms LTIntRelease.LTabs.A01.source_prefix_zero
#print axioms LTIntRelease.LTabs.A01.scalar_majorant
#print axioms LTIntRelease.LTabs.A01.contraction_bound
#print axioms LTIntRelease.LTabs.A01.exists_amplified_direction
#print axioms LTIntRelease.LTabs.A01.all_direction_amplification
#print axioms LTIntRelease.LTabs.A01.compact_derivative_bound
#print axioms LTIntRelease.LTabs.A01.segment_bound
#print axioms LTIntRelease.LTabs.A01.convex_bound
#print axioms LTIntRelease.LTabs.A01.finite_family_bound
#print axioms LTIntRelease.LTabs.A01.blockProjectionCLM_apply
#print axioms LTIntRelease.LTabs.A01.integrated_block_bound
#print axioms LTIntRelease.LTabs.A01.matrixCLM_mul
#print axioms LTIntRelease.LTabs.A01.matrixCLM_id
#print axioms LTIntRelease.LTabs.A01.matrixProduct_propagate
#print axioms LTIntRelease.LTabs.A01.majorant_eq_forced
#print axioms LTIntRelease.LTabs.A01.majorant_source_product
#print axioms LTIntRelease.LTabs.A01.majorant_formula
#print axioms LTIntRelease.LTabs.A01.scalar_propagate_product
#print axioms LTIntRelease.LTabs.A01.scalarEnvelope_eq_forced
#print axioms LTIntRelease.LTabs.A01.scalar_majorant_formula
#print axioms LTIntRelease.LTabs.A01.path_length_bound
#print axioms LTIntRelease.LTabs.A01.contraction_segment
#print axioms LTIntRelease.LTabs.A01.finite_family_max
#print axioms LTIntRelease.LTabs.A01.finite_compact_family_bound
#print axioms LTIntRelease.LTabs.A01.blockNorm_comp_majorized
#print axioms LTIntRelease.LTabs.A01.forced_majorant_expanded
#print axioms LTIntRelease.LTabs.A01.scalar_majorant_expanded
#print axioms LTIntRelease.LTabs.A01.extendStream_inside
#print axioms LTIntRelease.LTabs.A01.finiteLogits_extend_independent
#print axioms LTIntRelease.LTabs.A01.finiteLogits_causal
#print axioms LTIntRelease.LTabs.A01.dense_finite_causal
#print axioms LTIntRelease.LTabs.A01.finiteLogits_consistent
#print axioms LTIntRelease.LTabs.A01.dense_finite_consistent
#print axioms LTIntRelease.LTabs.A01.regression_heterogeneous
#print axioms LTIntRelease.LTabs.A01.regression_empty_state
#print axioms LTIntRelease.LTabs.A01.regression_zero_depth
#print axioms LTIntRelease.LTabs.A01.regression_prefix_twice
#print axioms LTIntRelease.LTabs.A01.regression_empty_stack_domain
#print axioms LTIntRelease.LTabs.A01.regression_prefix_identity
#print axioms LTIntRelease.LTabs.A01.regression_length_not_consistent
#print axioms LTIntRelease.LTabs.A01.regression_reachable_constant
#print axioms LTIntRelease.LTabs.A01.regression_zero_derivative_not_constant
#print axioms LTIntRelease.LTabs.A01.diagonal_extension_counterexample
#print axioms LTIntRelease.LTabs.A01.sign_locally_constant
#print axioms LTIntRelease.LTabs.A01.separated_domain_nonzero
#print axioms LTIntRelease.LTabs.A01.separated_sign_derivative
#print axioms LTIntRelease.LTabs.A01.disconnected_bound_counterexample
#print axioms LTIntRelease.LTabs.A01.disconnected_fiber_counterexample
#print axioms LTIntRelease.LTabs.A01.shared_parameter_example
#print axioms LTIntRelease.LTabs.A01.regression_vector_integral
#print axioms LTIntRelease.LTabs.A01.regression_no_common_mean_point
#print axioms LTIntRelease.LTabs.A01.regression_zero_increment
#print axioms LTIntRelease.LTabs.A01.regression_nonunique_secant
#print axioms LTIntRelease.LTabs.A01.bilinear_partials
#print axioms LTIntRelease.LTabs.A01.attribution_path_example
#print axioms LTIntRelease.LTabs.A01.regression_hybrid_stack
#print axioms LTIntRelease.LTabs.A01.regression_nonlinear_tail
#print axioms LTIntRelease.LTabs.A01.half_power_negative
#print axioms LTIntRelease.LTabs.A01.absPower_split
#print axioms LTIntRelease.LTabs.A01.absPower_c1
#print axioms LTIntRelease.LTabs.A01.absPower_zero_derivative
#print axioms LTIntRelease.LTabs.A01.c1_not_quadratic
#print axioms LTIntRelease.LTabs.A01.regression_mixed_bilinear
#print axioms LTIntRelease.LTabs.A01.regression_mixed_zero
#print axioms LTIntRelease.LTabs.A01.regression_bridge_left_inverse
#print axioms LTIntRelease.LTabs.A01.regression_hidden_defect
#print axioms LTIntRelease.LTabs.A01.regression_scaled_bridge
#print axioms LTIntRelease.LTabs.A01.copyFirst_apply
#print axioms LTIntRelease.LTabs.A01.copyFirst_max_norm
#print axioms LTIntRelease.LTabs.A01.regression_two_token_norms
#print axioms LTIntRelease.LTabs.A01.copy_first_norm_counterexample
#print axioms LTIntRelease.LTabs.A01.copyFirst_consistent
#print axioms LTIntRelease.LTabs.A01.no_decay_example
#print axioms LTIntRelease.LTabs.A01.positionScale_consistent
#print axioms LTIntRelease.LTabs.A01.positionScale_norm
#print axioms LTIntRelease.LTabs.A01.resource_uniform_counterexample
#print axioms LTIntRelease.LTabs.A01.norm_uniformity_counterexample
#print axioms LTIntRelease.LTabs.A01.c1_unbounded_derivative
#print axioms LTIntRelease.LTabs.A01.cancellation_example
#print axioms LTIntRelease.LTabs.A01.regression_localized_source
#print axioms LTIntRelease.LTabs.A01.regression_old_decoder
#print axioms LTIntRelease.LTabs.A01.vectorCurve_derivative
#print axioms LTIntRelease.LTabs.A01.regression_vector_mean_failure
#print axioms LTIntRelease.LTabs.A01.regression_no_linear_left_inverse
#print axioms LTIntRelease.LTabs.A01.regression_upper_not_growth
#print axioms LTIntRelease.LTabs.A01.regression_matrix_majorant
