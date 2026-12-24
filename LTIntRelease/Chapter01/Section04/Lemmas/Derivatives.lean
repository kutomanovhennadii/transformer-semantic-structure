/- Helper lemmas of Section 1.4 for Theorem 46, Theorem 47 and Proposition 48. -/
import LTIntRelease.Chapter01.Section04.Definitions

namespace LTIntRelease.LTInt.Ch1
open LTIntRelease.LTabs.A01
open Set MeasureTheory Filter
open scoped BigOperators Topology
noncomputable section

/-! ### The product of derivatives -/

section Products
variable {X : ℕ → Type*} [∀ l, NormedAddCommGroup (X l)] [∀ l, NormedSpace ℝ (X l)]

theorem derivProduct_self (J : (l : ℕ) → X l →L[ℝ] X (l + 1)) (a : ℕ) :
    derivProduct J a (le_refl a) = ContinuousLinearMap.id ℝ (X a) := by
  unfold derivProduct
  exact Nat.leRec_self _ _

theorem derivProduct_succ (J : (l : ℕ) → X l →L[ℝ] X (l + 1)) (a b : ℕ) (h : a ≤ b)
    (h' : a ≤ b + 1) :
    derivProduct J a h' = (J b).comp (derivProduct J a h) := by
  unfold derivProduct
  exact Nat.leRec_succ _ _ h

/-- The forced recursion `e_{l+1} = J_l e_l + r_l` is solved by the product of derivatives. -/
theorem forcedRun_derivProduct (J : (l : ℕ) → X l →L[ℝ] X (l + 1)) (r : (l : ℕ) → X (l + 1))
    (e : X 0) (L : ℕ) :
    forcedRun J r e L = derivProduct J 0 (Nat.zero_le L) e +
      ∑ l : Fin L, derivProduct J (l.val + 1) (Nat.succ_le_of_lt l.isLt) (r l.val) := by
  induction L with
  | zero => simp [forcedRun, derivProduct_self]
  | succ L ih =>
    have h1 : derivProduct J 0 (Nat.zero_le (L + 1)) =
        (J L).comp (derivProduct J 0 (Nat.zero_le L)) :=
      derivProduct_succ J 0 L (Nat.zero_le L) _
    have h2 : ∀ l : Fin L, derivProduct J ((Fin.castSucc l).val + 1)
        (Nat.succ_le_of_lt (Fin.castSucc l).isLt) (r (Fin.castSucc l).val) =
        J L (derivProduct J (l.val + 1) (Nat.succ_le_of_lt l.isLt) (r l.val)) := by
      intro l
      exact congrArg (fun T => T (r l.val))
        (derivProduct_succ J (l.val + 1) L (Nat.succ_le_of_lt l.isLt) _)
    have h3 : derivProduct J ((Fin.last L).val + 1) (Nat.succ_le_of_lt (Fin.last L).isLt)
        (r (Fin.last L).val) = r L :=
      congrArg (fun T => T (r L)) (derivProduct_self J (L + 1))
    show J L (forcedRun J r e L) + r L = _
    rw [ih, Fin.sum_univ_castSucc, h1]
    simp only [h2, h3, ContinuousLinearMap.comp_apply, map_add, map_sum]
    abel

end Products

/-! ### The trajectory of a multilayer computation -/

section Run
variable {X : ℕ → Type*} [∀ l, NormedAddCommGroup (X l)] [∀ l, NormedSpace ℝ (X l)]
  {Θ : Type*} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]

theorem diffAt_of_mem (f : ParamStep X Θ) (U : (l : ℕ) → Set (X l × Θ)) (L : ℕ)
    (hU : ∀ l < L, IsOpen (U l)) (hf : ∀ l < L, ContDiffOn ℝ 1 (f l) (U l))
    (z : X 0 × Θ) (hz : z ∈ runDomain f U L) :
    ∀ l < L, DifferentiableAt ℝ (f l) (runOn f l z) := by
  intro l hl
  have hm : runOn f l z ∈ U l := (admissibleComp f U z L).mp hz l hl
  exact ((hf l hl).contDiffAt ((hU l hl).mem_nhds hm)).differentiableAt (by norm_num)

/-- The variation of the state at boundary `l` is given by the forced recursion. -/
theorem fderiv_run_fst (f : ParamStep X Θ) (U : (l : ℕ) → Set (X l × Θ)) (L : ℕ)
    (hU : ∀ l < L, IsOpen (U l)) (hf : ∀ l < L, ContDiffOn ℝ 1 (f l) (U l))
    (z : X 0 × Θ) (hz : z ∈ runDomain f U L) (l : ℕ) (hl : l ≤ L) (v : X 0) (η : Θ) :
    fderiv ℝ (fun w => (runOn f l w).1) z (v, η) =
      forcedRun (stackJ f z) (fun k => stackK f z k η) v l := by
  have hdiff := diffAt_of_mem f U L hU hf z hz
  have hd : HasFDerivAt (fun w => (runOn f l w).1)
      ((ContinuousLinearMap.fst ℝ (X l) Θ).comp (diffRun f z l)) z :=
    (ContinuousLinearMap.fst ℝ (X l) Θ).hasFDerivAt.comp z
      (derivative_run f z l (fun k hk => hdiff k (by omega)))
  rw [hd.fderiv]
  change (diffRun f z l (v, η)).1 = _
  rw [common_param_forcing f z v η l]

theorem fderiv_run_state (f : ParamStep X Θ) (U : (l : ℕ) → Set (X l × Θ)) (L : ℕ)
    (hU : ∀ l < L, IsOpen (U l)) (hf : ∀ l < L, ContDiffOn ℝ 1 (f l) (U l))
    (z : X 0 × Θ) (hz : z ∈ runDomain f U L) (v : X 0) :
    fderiv ℝ (fun w => (runOn f L w).1) z (v, 0) =
      derivProduct (stackJ f z) 0 (Nat.zero_le L) v := by
  rw [fderiv_run_fst f U L hU hf z hz L le_rfl v 0, forcedRun_derivProduct]
  simp

theorem fderiv_run_param (f : ParamStep X Θ) (U : (l : ℕ) → Set (X l × Θ)) (L : ℕ)
    (hU : ∀ l < L, IsOpen (U l)) (hf : ∀ l < L, ContDiffOn ℝ 1 (f l) (U l))
    (z : X 0 × Θ) (hz : z ∈ runDomain f U L) (η : Θ) :
    fderiv ℝ (fun w => (runOn f L w).1) z (0, η) =
      ∑ l : Fin L, derivProduct (stackJ f z) (l.val + 1) (Nat.succ_le_of_lt l.isLt)
        (stackK f z l.val η) := by
  rw [fderiv_run_fst f U L hU hf z hz L le_rfl 0 η, forcedRun_derivProduct]
  simp

/-- The input depends on the parameters: the extra term `J_{L:0} D_θ x₀` appears. -/
theorem fderiv_run_initial (f : ParamStep X Θ) (U : (l : ℕ) → Set (X l × Θ)) (L : ℕ)
    (hU : ∀ l < L, IsOpen (U l)) (hf : ∀ l < L, ContDiffOn ℝ 1 (f l) (U l))
    (x₀ : Θ → X 0) (θ : Θ) (hx : DifferentiableAt ℝ x₀ θ) (hz : (x₀ θ, θ) ∈ runDomain f U L)
    (η : Θ) :
    fderiv ℝ (fun t => (runOn f L (x₀ t, t)).1) θ η =
      derivProduct (stackJ f (x₀ θ, θ)) 0 (Nat.zero_le L) (fderiv ℝ x₀ θ η) +
      ∑ l : Fin L, derivProduct (stackJ f (x₀ θ, θ)) (l.val + 1) (Nat.succ_le_of_lt l.isLt)
        (stackK f (x₀ θ, θ) l.val η) := by
  have hdiff := diffAt_of_mem f U L hU hf _ hz
  have hp : HasFDerivAt (fun t => (x₀ t, t))
      ((fderiv ℝ x₀ θ).prod (ContinuousLinearMap.id ℝ Θ)) θ :=
    hx.hasFDerivAt.prodMk (hasFDerivAt_id θ)
  have hr := (ContinuousLinearMap.fst ℝ (X L) Θ).hasFDerivAt.comp (x₀ θ, θ)
    (derivative_run f (x₀ θ, θ) L hdiff)
  have hh : HasFDerivAt (fun t => (runOn f L (x₀ t, t)).1)
      (((ContinuousLinearMap.fst ℝ (X L) Θ).comp (diffRun f (x₀ θ, θ) L)).comp
        ((fderiv ℝ x₀ θ).prod (ContinuousLinearMap.id ℝ Θ))) θ :=
    hr.comp (f := fun t => (x₀ t, t)) θ hp
  rw [hh.fderiv]
  change (diffRun f (x₀ θ, θ) L (fderiv ℝ x₀ θ η, η)).1 = _
  rw [common_param_forcing f (x₀ θ, θ) _ η L, forcedRun_derivProduct]

end Run

/-! ### Decomposition of blocks over paths -/

section PathSum
variable {n : ℕ} {E : ℕ → Fin n → Type*}
  [∀ l i, NormedAddCommGroup (E l i)] [∀ l i, NormedSpace ℝ (E l i)]

/-- One more step of a path, with the last position and the earlier positions as plain data. -/
def pathStep (J : (l : ℕ) → State (E l) →L[ℝ] State (E (l + 1))) (a : ℕ) (j : Fin n) (k : ℕ)
    (i c : Fin n) (m : Fin k → Fin n) : E a j →L[ℝ] E (a + (k + 1) + 1) i :=
  (block (J (a + k + 1)) i c).comp (pathTerm J a j k m c)

theorem pathTerm_succ_eq (J : (l : ℕ) → State (E l) →L[ℝ] State (E (l + 1))) (a : ℕ)
    (j : Fin n) (k : ℕ) (m : Fin (k + 1) → Fin n) (i : Fin n) :
    pathTerm J a j (k + 1) m i =
      pathStep J a j k i (m (Fin.last k)) (fun r => m r.castSucc) := rfl

theorem block_derivProduct_pathSum
    (J : (l : ℕ) → State (E l) →L[ℝ] State (E (l + 1))) (a : ℕ) (j : Fin n) (k : ℕ) :
    ∀ (h : a ≤ a + k + 1) (i : Fin n),
      block (derivProduct (X := fun l => State (E l)) J a h) i j =
        ∑ m : Fin k → Fin n, pathTerm J a j k m i := by
  induction k with
  | zero =>
    intro h i
    have e : derivProduct (X := fun l => State (E l)) J a h = J a := by
      have := derivProduct_succ (X := fun l => State (E l)) J a a (le_refl a) h
      rw [derivProduct_self] at this
      exact this.trans (ContinuousLinearMap.comp_id _)
    rw [e]
    simp [pathTerm]
  | succ k ih =>
    intro h i
    have h1 : a ≤ a + k + 1 := by omega
    have e : derivProduct (X := fun l => State (E l)) J a h =
        (J (a + k + 1)).comp (derivProduct (X := fun l => State (E l)) J a h1) :=
      derivProduct_succ J a (a + k + 1) h1 h
    have ih' : ∀ c : Fin n, block (derivProduct (X := fun l => State (E l)) J a h1) c j =
        ∑ m : Fin k → Fin n, pathTerm J a j k m c := fun c => ih h1 c
    have hre : (∑ m' : Fin (k + 1) → Fin n, pathTerm J a j (k + 1) m' i) =
        ∑ c : Fin n, ∑ m : Fin k → Fin n, pathStep J a j k i c m := by
      refine (Equiv.sum_comp (Fin.snocEquiv fun _ : Fin (k + 1) => Fin n)
        (fun m' => pathTerm J a j (k + 1) m' i)).symm.trans ?_
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun m _ => ?_
      rw [pathTerm_succ_eq]
      simp
    rw [e, hre]
    refine ContinuousLinearMap.ext fun v => ?_
    rw [block_comp]
    simp only [ih', ContinuousLinearMap.sum_apply, pathStep, ContinuousLinearMap.comp_apply,
      map_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    exact (ContinuousLinearMap.sum_apply Finset.univ
      (fun m : Fin k → Fin n => (block (J (a + k + 1)) i c).comp (pathTerm J a j k m c)) v).symm

theorem pathTerm_eq_zero (J : (l : ℕ) → State (E l) →L[ℝ] State (E (l + 1)))
    (R : ℕ → Fin n → Fin n → Prop) (L : ℕ)
    (hJ : ∀ l < L, ∀ i j, ¬R l i j → block (J l) i j = 0) (a : ℕ) (j : Fin n) (k : ℕ) :
    a + k + 1 ≤ L → ∀ (m : Fin k → Fin n) (i : Fin n),
      ¬PermittedVia R a j k m i → pathTerm J a j k m i = 0 := by
  induction k with
  | zero =>
    intro hk m i hp
    exact hJ a (by omega) i j hp
  | succ k ih =>
    intro hk m i hp
    by_cases hP : PermittedVia R a j k (fun r => m r.castSucc) (m (Fin.last k))
    · have hR : ¬R (a + k + 1) i (m (Fin.last k)) := fun hR => hp ⟨hP, hR⟩
      show (block (J (a + k + 1)) i (m (Fin.last k))).comp _ = 0
      rw [hJ (a + k + 1) (by omega) i _ hR]
      exact ContinuousLinearMap.zero_comp _
    · show (block (J (a + k + 1)) i (m (Fin.last k))).comp _ = 0
      rw [ih (by omega) _ _ hP]
      exact ContinuousLinearMap.comp_zero _

end PathSum

section StepBlocks
variable {n : ℕ} {E : ℕ → Fin n → Type*}
  [∀ l i, NormedAddCommGroup (E l i)] [∀ l i, NormedSpace ℝ (E l i)]
  {Θ : Type*} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]

/-- For causal steps the forbidden blocks of the derivatives along the trajectory are zero. -/
theorem stackJ_block_zero (f : ParamStep (fun l => State (E l)) Θ)
    (U : (l : ℕ) → Set (State (E l) × Θ)) (R : ℕ → Fin n → Fin n → Prop) (L : ℕ)
    (hU : ∀ l < L, IsOpen (U l)) (hf : ∀ l < L, ContDiffOn ℝ 1 (f l) (U l))
    (hc : ∀ l < L, DependsOnOn (R l) (U l) (f l))
    (z : State (E 0) × Θ) (hz : z ∈ runDomain f U L) :
    ∀ l < L, ∀ i j, ¬R l i j → block (stackJ f z l) i j = 0 := by
  intro l hl i j hij
  exact forbidden_block_zero (R l) (U l) (f l) (hU l hl) (hc l hl) (runOn f l z)
    ((admissibleComp f U z L).mp hz l hl) (diffAt_of_mem f U L hU hf z hz l hl) i j hij

end StepBlocks

/-! ### Causality of the derivative -/

section Select
attribute [local instance] Classical.propDecidable
variable {n : ℕ} {E F : Fin n → Type*}
  [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
  [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)]
  {Θ : Type*} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]

/-- The projection `P_i` onto the permitted coordinates and the parameters, as a continuous
linear map. -/
def selectInputCLM (R : Fin n → Fin n → Prop) (i : Fin n) :
    (State E × Θ) →L[ℝ] Selected E R i × Θ :=
  (ContinuousLinearMap.pi (φ := fun j : {j : Fin n // R i j} => E j.val) fun j =>
      (ContinuousLinearMap.proj (R := ℝ) (φ := E) j.val).comp
        (ContinuousLinearMap.fst ℝ (State E) Θ)).prod
    (ContinuousLinearMap.snd ℝ (State E) Θ)

/-- The chain rule for the joint factorization of the output of one position. -/
theorem factor_derivative (R : Fin n → Fin n → Prop) (U : Set (State E × Θ))
    (f : State E × Θ → State F) (hU : IsOpen U) (hf : ContDiffOn ℝ 1 f U)
    (hc : DependsOnOn R U f) (i : Fin n) (φ : Selected E R i × Θ → F i)
    (hφ : ∀ z ∈ U, f z i = φ (selectInput R i z)) :
    IsOpen (selectInput R i '' U) ∧ ContDiffOn ℝ 1 φ (selectInput R i '' U) ∧
      ∀ z ∈ U, fderiv ℝ (fun w => f w i) z =
        (fderiv ℝ φ (selectInput R i z)).comp (fderiv ℝ (selectInput R i) z) := by
  have hopen : IsOpen (selectInput R i '' U) := selected_image_open R i U hU
  have hcd : ContDiffOn ℝ 1 φ (selectInput R i '' U) := by
    refine (causal_factor_contDiffOn R i U f hU hc hf).congr ?_
    rintro _ ⟨z, hz, rfl⟩
    rw [causalFactor_eval R i U f hc z hz, hφ z hz]
  refine ⟨hopen, hcd, ?_⟩
  intro z hz
  let P : (State E × Θ) →L[ℝ] Selected E R i × Θ := selectInputCLM R i
  have hP : fderiv ℝ (selectInput R i) z = P := by
    have h : selectInput R i = ⇑P := rfl
    rw [h]
    exact P.fderiv
  have hmem : selectInput R i z ∈ selectInput R i '' U := ⟨z, hz, rfl⟩
  have hφd : DifferentiableAt ℝ φ (selectInput R i z) :=
    (hcd.contDiffAt (hopen.mem_nhds hmem)).differentiableAt (by norm_num)
  have h1 : HasFDerivAt (fun w => φ (P w)) ((fderiv ℝ φ (selectInput R i z)).comp P) z :=
    hφd.hasFDerivAt.comp z P.hasFDerivAt
  have h2 : (fun w => f w i) =ᶠ[𝓝 z] (fun w => φ (P w)) := by
    filter_upwards [hU.mem_nhds hz] with w hw
    exact hφ w hw
  rw [(h1.congr_of_eventuallyEq h2).fderiv, hP]

theorem forbiddenFiber_preconnected (R : Fin n → Fin n → Prop) (U : Set (State E × Θ))
    (i : Fin n)
    (hconn : ∀ (p : Selected E R i) (θ : Θ),
      {x : State E | (x, θ) ∈ U ∧ ∀ (j : Fin n) (hj : R i j), x j = p ⟨j, hj⟩}.Nonempty →
      IsConnected {x : State E | (x, θ) ∈ U ∧ ∀ (j : Fin n) (hj : R i j), x j = p ⟨j, hj⟩})
    (z : State E × Θ) (hz : z ∈ U) : IsPreconnected (forbiddenFiber R i U z) := by
  set S : Set (State E) := {x : State E | (x, z.2) ∈ U ∧ ∀ (j : Fin n) (hj : R i j),
    x j = (fun j : {j : Fin n // R i j} => z.1 j.val) ⟨j, hj⟩} with hS
  have hSc : IsPreconnected S :=
    (hconn (fun j => z.1 j.val) z.2 ⟨z.1, hz, fun j hj => rfl⟩).isPreconnected
  have himg : forbiddenFiber R i U z =
      (fun x : State E => fun j : {j : Fin n // ¬R i j} => x j.val) '' S := by
    ext q
    constructor
    · intro hq
      refine ⟨(fillForbidden R i z q).1, ⟨hq, ?_⟩, ?_⟩
      · intro j hj
        simp [fillForbidden, forbiddenBase, forbiddenInjection, hj]
      · funext j
        simp [fillForbidden, forbiddenBase, forbiddenInjection, j.property]
    · rintro ⟨x, ⟨hx, hxR⟩, rfl⟩
      show fillForbidden R i z (fun j => x j.val) ∈ U
      have := fillForbidden_reconstruct R i z (x, z.2) rfl (fun j hj => (hxR j hj).symm)
      rw [this]
      exact hx
  rw [himg]
  exact hSc.image _ (continuous_pi fun j => continuous_apply j.val).continuousOn

end Select

end
end LTIntRelease.LTInt.Ch1
