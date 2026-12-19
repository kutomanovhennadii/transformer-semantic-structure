/- Shared formal support for the paper results. -/
import LTIntRelease.Support.LTabs.A02.Modern
import LTIntRelease.Support.LTabs.A01.Audit

namespace LTIntRelease.LTabs.A02.Regression
open Set Function Filter
open LTIntRelease.LTabs.A01 LTIntRelease.LTabs.A02
open scoped BigOperators Topology Interval
noncomputable section

-- R01: an ordinary coordinate change is not an error in the state.
theorem R01_coordinate_not_error :
    (2:ℝ)-1 ≠ 0 ∧ (2:ℝ)-2*1=0 := by norm_num

abbrev PairVec := Fin 2 → ℝ
def swap2 : PairVec ≃ₗ[ℝ] PairVec where
  toFun x := ![x 1,x 0]
  invFun x := ![x 1,x 0]
  left_inv x := by funext i; fin_cases i <;> rfl
  right_inv x := by funext i; fin_cases i <;> rfl
  map_add' x y := by funext i; fin_cases i <;> rfl
  map_smul' a x := by funext i; fin_cases i <;> rfl

def causalCopy (x : PairVec) : PairVec := ![0,x 0]

theorem R02_swap_causal_failure :
    CausalBridgeOn (E:=fun _ : Fin 2 => ℝ) (F:=fun _ : Fin 2 => ℝ) Set.univ causalCopy ∧
    ¬ CausalBridgeOn (E:=fun _ : Fin 2 => ℝ) (F:=fun _ : Fin 2 => ℝ) Set.univ
      (changeStep swap2.toEquiv swap2.toEquiv causalCopy) := by
  constructor
  · intro x y hx hy i he
    fin_cases i
    · rfl
    · exact he 0 (by decide)
  · intro h
    have hh := h ![(0:ℝ),1] ![(0:ℝ),0] (Set.mem_univ _) (Set.mem_univ _) 0
      (by intro j hj; fin_cases j <;> simp_all)
    norm_num [changeStep,swap2,causalCopy] at hh

def Ehet (i : Fin 2) : Type := if i.val=0 then ℝ×ℝ else ℝ
def Fhet (i : Fin 2) : Type := if i.val=0 then ℝ else ℝ×ℝ
local instance en (i : Fin 2) : NormedAddCommGroup (Ehet i) :=
  Fin.cases (motive:=fun i => NormedAddCommGroup (Ehet i))
    (inferInstanceAs (NormedAddCommGroup (ℝ×ℝ)))
    (fun j => Fin.cases (motive:=fun j : Fin 1 => NormedAddCommGroup (Ehet j.succ))
      (inferInstanceAs (NormedAddCommGroup ℝ)) (fun k => k.elim0) j) i
local instance es (i : Fin 2) : NormedSpace ℝ (Ehet i) :=
  Fin.cases (motive:=fun i => NormedSpace ℝ (Ehet i))
    (inferInstanceAs (NormedSpace ℝ (ℝ×ℝ)))
    (fun j => Fin.cases (motive:=fun j : Fin 1 => NormedSpace ℝ (Ehet j.succ))
      (inferInstanceAs (NormedSpace ℝ ℝ)) (fun k => k.elim0) j) i
local instance fn (i : Fin 2) : NormedAddCommGroup (Fhet i) :=
  Fin.cases (motive:=fun i => NormedAddCommGroup (Fhet i))
    (inferInstanceAs (NormedAddCommGroup ℝ))
    (fun j => Fin.cases (motive:=fun j : Fin 1 => NormedAddCommGroup (Fhet j.succ))
      (inferInstanceAs (NormedAddCommGroup (ℝ×ℝ))) (fun k => k.elim0) j) i
local instance fs (i : Fin 2) : NormedSpace ℝ (Fhet i) :=
  Fin.cases (motive:=fun i => NormedSpace ℝ (Fhet i))
    (inferInstanceAs (NormedSpace ℝ ℝ))
    (fun j => Fin.cases (motive:=fun j : Fin 1 => NormedSpace ℝ (Fhet j.succ))
      (inferInstanceAs (NormedSpace ℝ (ℝ×ℝ))) (fun k => k.elim0) j) i

def twoE (a b c : ℝ) : State Ehet :=
  Fin.cases (motive:=Ehet) (a,b)
    (fun j => Fin.cases (motive:=fun j : Fin 1 => Ehet j.succ) c (fun k => k.elim0) j)
def twoF (a b c : ℝ) : State Fhet :=
  Fin.cases (motive:=Fhet) a
    (fun j => Fin.cases (motive:=fun j : Fin 1 => Fhet j.succ) (b,c) (fun k => k.elim0) j)

def heteroIso : State Ehet ≃ₗ[ℝ] State Fhet where
  toFun x := twoF (x 0).1 (x 0).2 (x 1)
  invFun y := twoE (y 0) (y 1).1 (y 1).2
  left_inv x := by funext i; fin_cases i <;> rfl
  right_inv y := by funext i; fin_cases i <;> rfl
  map_add' x y := by funext i; fin_cases i <;> rfl
  map_smul' a x := by funext i; fin_cases i <;> rfl

theorem R02_heterogeneous_inverse_failure :
    CausalBridgeOn Set.univ heteroIso ∧ ¬ CausalBridgeOn Set.univ heteroIso.symm := by
  constructor
  · intro x y hx hy i he
    fin_cases i
    · exact congrArg Prod.fst (he 0 le_rfl)
    · change ((x 0).2,x 1)=((y 0).2,y 1)
      rw [he 0 (by decide),he 1 le_rfl]
  · intro h
    have hh := h (twoF 0 1 0) (twoF 0 0 0) (Set.mem_univ _) (Set.mem_univ _) 0
      (by intro j hj; fin_cases j <;> simp_all [twoF])
    -- the compared second components reduce definitionally to 1 and 0
    have hb : (1:ℝ) = 0 := congrArg Prod.snd hh
    norm_num at hb

def lengthFactor (n : ℕ) : ℝ := (max 1 n : ℕ)
theorem lengthFactor_pos (n : ℕ) : 0 < lengthFactor n := by
  unfold lengthFactor
  exact_mod_cast (show 0 < max 1 n from lt_of_lt_of_le (by decide : 0<1) (le_max_left _ _))
def lengthScaleIso (n : ℕ) : FamilyState (fun _ => ℝ) n ≃ₗ[ℝ] FamilyState (fun _ => ℝ) n where
  toFun x i := lengthFactor n*x i
  invFun x i := (lengthFactor n)⁻¹*x i
  left_inv x := by funext i; simp [← mul_assoc,inv_mul_cancel₀ (ne_of_gt (lengthFactor_pos n))]
  right_inv x := by funext i; simp [← mul_assoc,mul_inv_cancel₀ (ne_of_gt (lengthFactor_pos n))]
  map_add' x y := by
    funext i; change lengthFactor n*(x i+y i)=lengthFactor n*x i+lengthFactor n*y i; ring
  map_smul' a x := by
    funext i; change lengthFactor n*(a*x i)=a*(lengthFactor n*x i); ring

theorem R02_length_causal_not_compatible :
    (∀ n, BiCausal (E:=fun _ : Fin n => ℝ) (F:=fun _ : Fin n => ℝ) (lengthScaleIso n).toEquiv) ∧
    ¬ PrefixCompatible (E:=fun _ => ℝ) (F:=fun _ => ℝ) 2 (fun n => (lengthScaleIso n).toEquiv) := by
  constructor
  · intro n
    constructor <;> intro x y hx hy i he <;> change _ * x i = _ * y i <;> rw [he i le_rfl]
  · intro h
    have hh := h 1 2 (by decide) (by decide) (by decide) (fun _ => (1:ℝ))
    have he := congrFun hh (0:Fin 1)
    norm_num [lengthScaleIso,lengthFactor,restrictPrefix] at he

def shear2 : PairVec ≃ₗ[ℝ] PairVec where
  toFun x := ![x 0,x 0+x 1]
  invFun y := ![y 0,y 1-y 0]
  left_inv x := by funext i; fin_cases i <;> simp <;> ring
  right_inv y := by funext i; fin_cases i <;> simp <;> ring
  map_add' x y := by funext i; fin_cases i <;> simp <;> ring
  map_smul' a x := by funext i; fin_cases i <;> simp <;> ring

theorem R02_shear_bicausal_not_diagonal :
    BiCausal (E:=fun _ : Fin 2 => ℝ) (F:=fun _ : Fin 2 => ℝ) shear2.toEquiv ∧
    shear2 ![(1:ℝ),0] 1 ≠ shear2 ![(0:ℝ),0] 1 := by
  constructor
  · constructor
    · intro x y hx hy i he
      fin_cases i
      · exact he 0 le_rfl
      · change x 0+x 1=y 0+y 1
        rw [he 0 (by decide),he 1 le_rfl]
    · intro x y hx hy i he
      fin_cases i
      · exact he 0 le_rfl
      · change x 1-x 0=y 1-y 0
        rw [he 0 (by decide),he 1 le_rfl]
  · norm_num [shear2]

theorem R03_zero_depth (c : ℕ → ℝ ≃ ℝ) (f : ℕ → ℝ → ℝ) (x : ℝ) :
    simpleRun (X:=fun _=>ℝ) (fun l => changeStep (c l) (c (l+1)) (f l)) 0 (c 0 x)=c 0 x := rfl

theorem R04_affine_domain_roundtrip (x e : ℝ) :
    paramIncrement (affineReparam (ContinuousLinearEquiv.refl ℝ ℝ) (3:ℝ)).forward x e=e := by
  change x+e+3-(x+3)=e
  ring

theorem R05_exp_finite_not_tangent :
    paramIncrement Real.exp 0 1 ≠ fderiv ℝ Real.exp 0 1 := by
  have hd := (Real.hasDerivAt_exp (0:ℝ)).hasFDerivAt.fderiv
  rw [hd]
  have he : (2:ℝ)<Real.exp 1 := by
    linarith [Real.add_one_lt_exp (x:=(1:ℝ)) (by norm_num)]
  simp [paramIncrement,Real.exp_zero]
  linarith

-- The original scalar C¹ remainder counterexample is reused from the accepted
-- audit.  The following shear additionally supplies an explicit C¹
-- diffeomorphism and its exact inverse, without invoking a local inverse theorem.
def c1Shear : Reparam (ℝ×ℝ) (ℝ×ℝ) where
  source := Set.univ
  target := Set.univ
  forward p := (p.1+absPower p.2,p.2)
  backward p := (p.1-absPower p.2,p.2)
  source_open := isOpen_univ
  target_open := isOpen_univ
  forward_maps := fun _ _ => Set.mem_univ _
  backward_maps := fun _ _ => Set.mem_univ _
  left_inv := by intro p hp; ext <;> simp
  right_inv := by intro p hp; ext <;> simp
  forward_C1 := (contDiff_fst.add (absPower_c1.comp contDiff_snd)).prodMk contDiff_snd |>.contDiffOn
  backward_C1 := (contDiff_fst.sub (absPower_c1.comp contDiff_snd)).prodMk contDiff_snd |>.contDiffOn

theorem R05_c1_scalar_remainder :
    ContDiff ℝ 1 (fun x : ℝ => x+absPower x) ∧
      ¬ ∃ M δ : ℝ, 0 < δ ∧ ∀ h : ℝ, ‖h‖ < δ →
        ‖remainder (fun x : ℝ => x+absPower x) 0 h‖ ≤ M*‖h‖^2 := by
  refine ⟨contDiff_id.add absPower_c1,?_⟩
  have hd : fderiv ℝ (fun x : ℝ => x+absPower x) 0=ContinuousLinearMap.id ℝ ℝ := by
    have h := (hasFDerivAt_id (0:ℝ)).add
      ((absPower_c1.differentiable (by norm_num) 0).hasFDerivAt)
    simpa [absPower_zero_derivative] using h.fderiv
  intro H
  apply c1_not_quadratic.2
  obtain ⟨M,δ,hδ,hM⟩ := H
  refine ⟨M,δ,hδ,fun h hh => ?_⟩
  have he : remainder (fun x : ℝ => x+absPower x) 0 h=remainder absPower 0 h := by
    simp [remainder,hd,absPower_zero_derivative]
    ring
  simpa [he] using hM h hh

theorem R05_shear_exact_inverse (p e : ℝ×ℝ) :
    paramIncrement c1Shear.backward (c1Shear.forward p) (paramIncrement c1Shear.forward p e)=e :=
  paramIncrement_inverse c1Shear p e (Set.mem_univ _) (Set.mem_univ _)

theorem R06_readout_same_not_state (x : ℝ) :
    (fun _ : ℝ => (0:ℝ)) (0:ℝ)=(fun _ : ℝ => (0:ℝ)) x := rfl

theorem R07_zero_rank_no_conjugation :
    FunctionalAgreement Set.univ (fun _ : ℝ => (0:ℝ)) (fun _ : ℝ => (0:ℝ)) ∧
    ¬ ∃ c d : ℝ ≃ₗ[ℝ] ℝ, ∀ x, d (0:ℝ)=c x := by
  constructor
  · intro x hx; rfl
  · rintro ⟨c,d,h⟩
    have h1 := h 1
    have h0 := h 0
    have hh : c (1:ℝ)=c 0 := h1.symm.trans h0
    have hn := c.injective hh
    norm_num at hn

theorem R07_dimension_mismatch : ¬ Nonempty (ℝ ≃ₗ[ℝ] (Fin 2 → ℝ)) := by
  rintro ⟨e⟩
  have h := e.finrank_eq
  norm_num [Module.finrank_pi] at h

theorem R07_observation_shift :
    ParameterSymmetry (S:=Set.univ) (D:=Set.univ) (eval:=fun (_ : ℝ) (_ : ℝ) => (0:ℝ))
      (fun p => p+1) (fun p => p-1) := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro p hp; exact Set.mem_univ _
  · intro p hp; exact Set.mem_univ _
  · intro p hp; ring
  · intro p hp; ring
  · intro p hp x hx; rfl

theorem R08_log_hessian_correction :
    secondAt (fun x : ℝ => x) 1 1 1=0 ∧ secondAt Real.log 1 1 1=-1 := by
  constructor
  · have hid : fderiv ℝ (fun x : ℝ => x) = fun _ => ContinuousLinearMap.id ℝ ℝ := by
      funext x; exact fderiv_id'
    simp only [secondAt,hid,fderiv_const,Pi.zero_apply,ContinuousLinearMap.zero_apply]
  · have h₁ : ∀ᶠ x : ℝ in 𝓝 1, x≠0 := (isOpen_ne.mem_nhds (by norm_num : (1:ℝ) ≠ 0))
    have hder : fderiv ℝ Real.log =ᶠ[𝓝 (1:ℝ)]
        fun x => ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) x⁻¹ := by
      filter_upwards [h₁] with x hx
      exact (Real.hasDerivAt_log hx).hasFDerivAt.fderiv
    let L : ℝ →L[ℝ] (ℝ →L[ℝ] ℝ) :=
      ContinuousLinearMap.smulRightL ℝ ℝ ℝ (ContinuousLinearMap.id ℝ ℝ)
    have hi := (hasDerivAt_inv (by norm_num : (1:ℝ) ≠ 0)).hasFDerivAt
    have hL := L.hasFDerivAt.comp (1:ℝ) hi
    have hh := (hL.congr_of_eventuallyEq hder).fderiv
    unfold secondAt
    rw [hh]
    norm_num [L]
    -- smulRightL c f x = c x • f holds definitionally; there is no simp lemma for it here
    change (ContinuousLinearMap.id ℝ ℝ (1:ℝ)) • (1:ℝ) = 1
    simp

theorem R09_exact_nonlinear_increment :
    ((2:ℝ)*3)^2-((2:ℝ)*1)^2=4*(3^2-1^2) := by norm_num

-- The same endpoints but different parameter paths.  Strict concavity
-- of log gives log(1+(exp 1−1)t)>t on the open interval.
def chord (t : ℝ) : ℝ := 1+(Real.exp 1-1)*t

theorem chord_pos (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) : 0 < chord t := by
  have he : 1≤Real.exp 1 := by rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr (by norm_num)
  unfold chord
  nlinarith [mul_nonneg (sub_nonneg.mpr he) ht.1]

theorem chord_log_strict (t : ℝ) (ht : t ∈ Set.Ioo (0:ℝ) 1) : t < Real.log (chord t) := by
  have he : (1:ℝ)<Real.exp 1 := by rw [← Real.exp_zero]; exact Real.exp_lt_exp.mpr (by norm_num)
  have hs := strictConcaveOn_log_Ioi.2
    (show (1:ℝ)∈Set.Ioi 0 by norm_num) (show Real.exp 1∈Set.Ioi 0 from Real.exp_pos _)
    (ne_of_lt he) (show 0<1-t by linarith [ht.2]) ht.1 (by ring : 1-t+t=1)
  have hh : (1-t) • (1:ℝ) + t • Real.exp 1=chord t := by simp [chord]; ring
  rw [hh] at hs
  simpa [Real.log_exp,Real.log_one] using hs

theorem chord_log_ge (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) : t ≤ Real.log (chord t) := by
  rcases eq_or_lt_of_le ht.1 with hz | hp
  · subst t; simp [chord]
  rcases eq_or_lt_of_le ht.2 with ho | hl
  · subst t; have h : chord 1=Real.exp 1 := by unfold chord; ring
    simp [h]
  · exact (chord_log_strict t ⟨hp,hl⟩).le

theorem R10_path_not_straight :
    (∫ t in (0:ℝ)..1, Real.log (chord t)) > (1/2:ℝ) := by
  have hc : ContinuousOn chord (Set.Icc (0:ℝ) 1) := by unfold chord; fun_prop
  have hl : ContinuousOn (fun t => Real.log (chord t)) (Set.Icc (0:ℝ) 1) :=
    hc.log (fun t ht => ne_of_gt (chord_pos t ht))
  have hh := intervalIntegral.integral_pos (by norm_num : (0:ℝ)<1)
    (hl.sub continuousOn_id)
    (fun t ht => sub_nonneg.mpr (chord_log_ge t ⟨ht.1.le,ht.2⟩))
    ⟨1/2,by norm_num,sub_pos.mpr (chord_log_strict (1/2) (by norm_num))⟩
  rw [intervalIntegral.integral_sub (hl.intervalIntegrable_of_Icc (by norm_num))
    (continuous_id.intervalIntegrable _ _)] at hh
  have hi : (∫ t in (0:ℝ)..1,id t)=(1/2:ℝ) := by norm_num [integral_id]
  rw [hi] at hh
  linarith

def turnFactor : ℝ := (Real.sqrt 2)⁻¹
theorem turnFactor_pos : 0 < turnFactor := inv_pos.mpr (Real.sqrt_pos.2 (by norm_num))
theorem turnFactor_square : 2*turnFactor^2=1 := by
  have hs : (Real.sqrt 2)^2=2 := Real.sq_sqrt (by norm_num)
  unfold turnFactor
  field_simp [ne_of_gt (Real.sqrt_pos.2 (by norm_num : (0:ℝ)<2))]
def turn2 : PairVec ≃ₗ[ℝ] PairVec where
  toFun x := ![turnFactor*(x 0-x 1),turnFactor*(x 0+x 1)]
  invFun y := ![turnFactor*(y 0+y 1),turnFactor*(y 1-y 0)]
  -- each coordinate equals 2·turnFactor²·(coordinate); use 2·turnFactor² = 1
  left_inv x := by
    funext i; fin_cases i
    · simp; linear_combination (x 0) * turnFactor_square
    · simp; linear_combination (x 1) * turnFactor_square
  right_inv y := by
    funext i; fin_cases i
    · simp; linear_combination (y 0) * turnFactor_square
    · simp; linear_combination (y 1) * turnFactor_square
  map_add' x y := by funext i; fin_cases i <;> simp <;> ring
  map_smul' a x := by funext i; fin_cases i <;> simp <;> ring

theorem turn2_orthogonal : Modern.Orthogonal turn2 := by
  intro x y
  simp [Modern.dot,Fin.sum_univ_two,turn2]
  linear_combination (x 0*y 0+x 1*y 1)*turnFactor_square

theorem R11_orthogonal_not_max_isometry :
    max |turn2 ![(1:ℝ),1] 0| |turn2 ![(1:ℝ),1] 1| ≠ max |(1:ℝ)| |1| := by
  have h : 1<2*turnFactor := by
    by_contra! hn
    nlinarith [turnFactor_square,turnFactor_pos,
      mul_nonneg (sub_nonneg.mpr hn) (show 0≤2*turnFactor by linarith [turnFactor_pos])]
  norm_num [turn2,abs_of_pos turnFactor_pos]
  -- norm_num already reduces the maxima; the remaining goal is ¬ |turnFactor*2| = 1
  intro h2
  rw [abs_of_pos (by linarith [turnFactor_pos] : (0:ℝ) < turnFactor*2)] at h2
  linarith

theorem R11_one_vector_not_isometry :
    max |(1:ℝ)| |2*0|=1 ∧ max |(0:ℝ)| |2*1|≠1 := by norm_num

def diag12 (x : PairVec) : PairVec := ![x 0,2*x 1]
theorem R12_sparse_mask_expands :
    (∀ x y : PairVec, x 1=y 1 → diag12 x 1=diag12 y 1) ∧
    changeStep shear2.toEquiv shear2.toEquiv diag12 ![(1:ℝ),0] 1 ≠
      changeStep shear2.toEquiv shear2.toEquiv diag12 ![(0:ℝ),0] 1 := by
  constructor
  · intro x y h; change 2*x 1=2*y 1; rw [h]
  · norm_num [changeStep,shear2,diag12]

theorem R12_parameter_count_counterexample :
    (Set.range (fun θ : ℝ => fun x : ℝ => θ*x)) =
      Set.range (fun p : ℝ×ℝ => fun x : ℝ => (p.1+p.2)*x) := by
  ext f
  constructor
  · rintro ⟨θ,rfl⟩
    refine ⟨(θ,0),?_⟩
    funext x; simp
  · rintro ⟨p,rfl⟩
    exact ⟨p.1+p.2,rfl⟩

theorem R12_skip_may_change :
    (2:ℝ)*1 ≠ 1 := by norm_num

theorem R13_nontrivial_permutation :
    Modern.permLinear (Equiv.swap (0:Fin 2) 1) ![(1:ℝ),0] ≠ ![(1:ℝ),0] := by
  intro h
  have hh := congrFun h (0:Fin 2)
  norm_num [Modern.permLinear_apply,Equiv.swap_apply_left,Equiv.symm_swap] at hh

theorem R13_zero_gain_obstruction :
    ¬ ∃ W : PairVec →ₗ[ℝ] ℝ, ∃ b : ℝ, ∀ x : PairVec,
      W (Modern.diagL ![(1:ℝ),0] (swap2 x))+b=x 0 := by
  rintro ⟨W,b,h⟩
  have hz : Modern.diagL ![(1:ℝ),0] (swap2 ![(0:ℝ),0])=0 := by
    funext i; fin_cases i <;> norm_num [Modern.diagL,swap2]
  have ho : Modern.diagL ![(1:ℝ),0] (swap2 ![(1:ℝ),0])=0 := by
    funext i; fin_cases i <;> norm_num [Modern.diagL,swap2]
  have h0 := h ![(0:ℝ),0]
  have h1 := h ![(1:ℝ),0]
  rw [hz,map_zero,zero_add] at h0
  rw [ho,map_zero,zero_add] at h1
  norm_num at h0 h1
  linarith

theorem R13_layer_center_noncommutes :
    Modern.center (turn2 (Modern.ones 2)) ≠ turn2 (Modern.center (Modern.ones 2)) := by
  intro h
  have hh := congrFun h (0:Fin 2)
  norm_num [Modern.center,Modern.mean,Modern.ones,turn2,Fin.sum_univ_two] at hh
  linarith [turnFactor_pos]

theorem R13_gain_not_diagonal :
    ¬ ∃ a : PairVec, ∀ x, Modern.diagL a (turn2 x)=turn2 (Modern.diagL ![(1:ℝ),2] x) := by
  rintro ⟨a,h⟩
  have h0 := congrFun (h ![(1:ℝ),0]) (0:Fin 2)
  have h1 := congrFun (h ![(0:ℝ),1]) (0:Fin 2)
  norm_num [Modern.diagL,turn2] at h0 h1
  have ha : a 0=1 := by
    apply (mul_right_cancel₀ (ne_of_gt turnFactor_pos))
    simpa using h0
  rw [ha] at h1
  linarith [turnFactor_pos]

theorem R13_fusion_not_injective :
    let N : Modern.NormSpec 2 := ⟨.rms,1,by norm_num,![1,1],0⟩
    let M : Modern.NormSpec 2 := ⟨.rms,1,by norm_num,![2,1],0⟩
    N≠M ∧ Modern.normA N=Modern.normA M := by
  dsimp
  constructor
  · intro h
    have hh := congrArg (fun N : Modern.NormSpec 2 => N.gain 0) h
    norm_num at hh
  · rfl

theorem R13_positive_eps_not_scale_equivariance :
    Modern.bareRMS (d:=1) 1 (![2]:Fin 1→ℝ) ≠
      (2:ℝ) • Modern.bareRMS 1 (![1]:Fin 1→ℝ) := by
  intro h
  have hh := congrFun h (0:Fin 1)
  have h2 : 0<Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have h5 : 0<Real.sqrt 5 := Real.sqrt_pos.2 (by norm_num)
  norm_num [Modern.bareRMS,Modern.sqMean,Modern.dot,Fin.sum_univ_one] at hh
  -- norm_num turns 2/√2 into √2; clear denominators and square to reach 4 = 10
  field_simp [ne_of_gt h2,ne_of_gt h5] at hh
  have hs2 := Real.sq_sqrt (by norm_num : (0:ℝ)≤2)
  have hs5 := Real.sq_sqrt (by norm_num : (0:ℝ)≤5)
  nlinarith [hh,hs2,hs5,h2,h5]

theorem R10_corresponding_path_integral :
    (∫ t in (0:ℝ)..1, Real.log (Real.exp t))=(1/2:ℝ) := by
  simp only [Real.log_exp]
  norm_num [integral_id]

theorem R13_full_reader_fusion_not_injective :
    let N : Modern.NormSpec 2 := ⟨.rms,1,by norm_num,![1,1],0⟩
    let M : Modern.NormSpec 2 := ⟨.rms,1,by norm_num,![2,1],0⟩
    let W : Modern.Affine (Modern.Vec 2) ℝ := ⟨0,0⟩
    N≠M ∧ (Modern.normA N,Modern.readA (LinearEquiv.refl ℝ _) N W)=
      (Modern.normA M,Modern.readA (LinearEquiv.refl ℝ _) M W) := by
  dsimp
  constructor
  · intro h
    have hh := congrArg (fun N : Modern.NormSpec 2 => N.gain 0) h
    norm_num at hh
  · congr 1

end
end LTIntRelease.LTabs.A02.Regression
