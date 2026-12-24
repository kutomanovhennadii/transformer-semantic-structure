/- Chapter 1, Section 1.4 of the paper: "Differential Properties and Transfer of Changes".
Definitions 45, 49, 53; Theorem 46, Theorem 47, Proposition 48, Theorem 50, Theorem 51,
Theorem 55, Theorem 56, Theorem 57, Proposition 58, Theorem 59. -/
import LTIntRelease.Chapter01.Section04.Lemmas.Derivatives
import LTIntRelease.Chapter01.Section04.Lemmas.Transfer
import LTIntRelease.Chapter01.Section04.Lemmas.Attention

namespace LTIntRelease.LTInt.Ch1
open LTIntRelease.LTabs.A01
open Set MeasureTheory
open scoped BigOperators Topology
noncomputable section

/-! ### Definition 45. Partial derivatives -/

/- Definition 45: `A01.jacobianState`, `A01.jacobianParam`, `A01.derivativeBlock` in
`Support/LTabs/A01/Differential.lean`. -/

/-! ### Theorem 46. Causality of the derivative -/

section S46
attribute [local instance] Classical.propDecidable
variable {n : ℕ} {E F : Fin n → Type*}
  [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
  [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)]
  {Θ : Type*} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]

/-- Theorem 46. Let `f` be of class `C¹` on an open set `U` and causal with respect to the
dependence `R` (`R i j` means `j ∈ 𝒥(i)`). Then the blocks of forbidden positions of the
derivative vanish, the derivative is block lower triangular for the full prefix dependence, the
joint factors `φ` with `π_i f = φ ∘ P_i` are `C¹` on the open sets `P_i(U)` and satisfy the chain
rule, and the converse holds when the nonempty sections of `U` at fixed permitted coordinates and
parameters are connected. The inclusion `𝒥(i) ⊆ {1, …, i}` of a dependence is not needed. -/
theorem causal_derivative (R : Fin n → Fin n → Prop) (U : Set (State E × Θ))
    (f : State E × Θ → State F) (hU : IsOpen U) (hf : ContDiffOn ℝ 1 f U) :
    -- 1. on the whole domain the blocks of forbidden positions are zero
    (DependsOnOn R U f → ∀ z ∈ U, ∀ i j, ¬R i j → derivativeBlock f z i j = 0) ∧
    -- 2. for the full prefix dependence the derivative is block lower triangular
    (PrefixCausalOn U f → ∀ z ∈ U, ∀ i j, i < j → derivativeBlock f z i j = 0) ∧
    -- 3. the joint factors are `C¹` on the open sets `P_i(U)`, and the chain rule holds
    (DependsOnOn R U f → ∀ (i : Fin n) (φ : Selected E R i × Θ → F i),
      (∀ z ∈ U, f z i = φ (selectInput R i z)) →
        IsOpen (selectInput R i '' U) ∧ ContDiffOn ℝ 1 φ (selectInput R i '' U) ∧
        ∀ z ∈ U, fderiv ℝ (fun w => f w i) z =
          (fderiv ℝ φ (selectInput R i z)).comp (fderiv ℝ (selectInput R i) z)) ∧
    -- 4. the converse, for connected sections
    ((∀ (i : Fin n) (p : Selected E R i) (θ : Θ),
        {x : State E | (x, θ) ∈ U ∧ ∀ (j : Fin n) (hj : R i j), x j = p ⟨j, hj⟩}.Nonempty →
        IsConnected {x : State E | (x, θ) ∈ U ∧ ∀ (j : Fin n) (hj : R i j), x j = p ⟨j, hj⟩}) →
      (∀ z ∈ U, ∀ i j, ¬R i j → derivativeBlock f z i j = 0) → DependsOnOn R U f) := by
  have hdiff : ∀ z ∈ U, DifferentiableAt ℝ f z := fun z hz =>
    (hf.contDiffAt (hU.mem_nhds hz)).differentiableAt (by norm_num)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hc z hz i j hij
    exact forbidden_block_zero R U f hU hc z hz (hdiff z hz) i j hij
  · intro hc z hz i j hij
    exact forbidden_block_zero (fun i j => j ≤ i) U f hU hc z hz (hdiff z hz) i j
      (not_le.mpr hij)
  · intro hc i φ hφ
    exact factor_derivative R U f hU hf hc i φ hφ
  · intro hconn hzero
    exact zero_blocks_imply_depends_connected R U f hU hf
      (fun i z hz => forbiddenFiber_preconnected R U i (hconn i) z hz) hzero
end S46

/-! ### Theorem 47. Derivative of a multilayer computation -/

section S47
variable {X : ℕ → Type*} [∀ l, NormedAddCommGroup (X l)] [∀ l, NormedSpace ℝ (X l)]
  [∀ l, CompleteSpace (X l)] {Θ : Type*} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]

/-- Theorem 47. For a trajectory of `C¹` steps on open domains (the trajectory of the pair
`z = (x₀, θ)` through `runDomain`), with `J_ℓ = stackJ f z ℓ = D_x F_ℓ(x_ℓ; θ)` and
`K_ℓ = stackK f z ℓ = D_θ F_ℓ(x_ℓ; θ)`: the variations satisfy the recursion
`v_{ℓ+1} = J_ℓ v_ℓ + K_ℓ η`; the derivatives of the whole computation are `J_{L:0}` and
`∑ J_{L:ℓ+1} K_ℓ`; and an input `x₀(θ)` that depends on the parameters adds `J_{L:0} D_θ x₀`. All the
derivatives in the equalities exist.
The product `J_{b:a}` is `derivProduct`. -/
theorem multilayer_derivative (f : ParamStep X Θ) (U : (l : ℕ) → Set (X l × Θ)) (L : ℕ)
    (hU : ∀ l < L, IsOpen (U l)) (hf : ∀ l < L, ContDiffOn ℝ 1 (f l) (U l)) :
    -- 1. the recursion for the variations
    (∀ z ∈ runDomain f U L, ∀ (v : X 0) (η : Θ),
      (∀ l ≤ L, DifferentiableAt ℝ (fun w => (runOn f l w).1) z) ∧
      fderiv ℝ (fun w => (runOn f 0 w).1) z (v, η) = v ∧
      ∀ l < L, fderiv ℝ (fun w => (runOn f (l + 1) w).1) z (v, η) =
        stackJ f z l (fderiv ℝ (fun w => (runOn f l w).1) z (v, η)) + stackK f z l η) ∧
    -- 2. input independent of the parameters
    (∀ z ∈ runDomain f U L,
      partialState (fun w => (runOn f L w).1) z = derivProduct (stackJ f z) 0 (Nat.zero_le L) ∧
      partialParam (fun w => (runOn f L w).1) z =
        ∑ l : Fin L, (derivProduct (stackJ f z) (l.val + 1) (Nat.succ_le_of_lt l.isLt)).comp
          (stackK f z l.val)) ∧
    -- 3. input that depends on the parameters
    (∀ (x₀ : Θ → X 0) (θ : Θ), DifferentiableAt ℝ x₀ θ → (x₀ θ, θ) ∈ runDomain f U L →
      DifferentiableAt ℝ (fun t => (runOn f L (x₀ t, t)).1) θ ∧
      fderiv ℝ (fun t => (runOn f L (x₀ t, t)).1) θ =
        (derivProduct (stackJ f (x₀ θ, θ)) 0 (Nat.zero_le L)).comp (fderiv ℝ x₀ θ) +
        ∑ l : Fin L, (derivProduct (stackJ f (x₀ θ, θ)) (l.val + 1)
          (Nat.succ_le_of_lt l.isLt)).comp (stackK f (x₀ θ, θ) l.val)) := by
  have hdiff : ∀ z ∈ runDomain f U L, ∀ l ≤ L,
      DifferentiableAt ℝ (fun w => (runOn f l w).1) z := by
    intro z hz l hl
    have hd := diffAt_of_mem f U L hU hf z hz
    exact ((ContinuousLinearMap.fst ℝ (X l) Θ).hasFDerivAt.comp z
      (derivative_run f z l (fun k hk => hd k (by omega)))).differentiableAt
  refine ⟨?_, ?_, ?_⟩
  · intro z hz v η
    refine ⟨hdiff z hz, ?_, ?_⟩
    · rw [fderiv_run_fst f U L hU hf z hz 0 (Nat.zero_le L) v η]
      rfl
    · intro l hl
      rw [fderiv_run_fst f U L hU hf z hz (l + 1) hl v η,
        fderiv_run_fst f U L hU hf z hz l hl.le v η]
      rfl
  · intro z hz
    refine ⟨?_, ?_⟩
    · ext v
      exact fderiv_run_state f U L hU hf z hz v
    · ext η
      simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.comp_apply]
      exact fderiv_run_param f U L hU hf z hz η
  · intro x₀ θ hx hz
    refine ⟨DifferentiableAt.comp (g := fun w => (runOn f L w).1) (f := fun t => (x₀ t, t)) θ
      (hdiff _ hz L le_rfl) (hx.prodMk differentiableAt_id), ?_⟩
    ext η
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.sum_apply]
    exact fderiv_run_initial f U L hU hf x₀ θ hx hz η
end S47

/-! ### Proposition 48. Decomposition of blocks over paths -/

section S48
variable {n : ℕ} {E : ℕ → Fin n → Type*}
  [∀ l i, NormedAddCommGroup (E l i)] [∀ l i, NormedSpace ℝ (E l i)]
  {Θ : Type*} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]

open scoped Classical in
/-- Proposition 48. The boundary `b` is written `a + k + 1`, so that the product `J_{b:a}` has `k`
intermediate positions, given by `m : Fin k → Fin n`. The block `(i, j)` of `J_{b:a}` is the sum of
`pathTerm` over all intermediate positions; for causal steps (with `R ℓ i j` for
`j ∈ 𝒥_ℓ(i)`) it is enough to sum over the permitted paths, and without a permitted path the block
is zero. For `a = b` the product is the identity operator. -/
theorem path_decomposition (f : ParamStep (fun l => State (E l)) Θ)
    (U : (l : ℕ) → Set (State (E l) × Θ)) (R : ℕ → Fin n → Fin n → Prop) (L : ℕ)
    (hU : ∀ l < L, IsOpen (U l)) (hf : ∀ l < L, ContDiffOn ℝ 1 (f l) (U l))
    (z : State (E 0) × Θ) (hz : z ∈ runDomain f U L) (a k : ℕ) (hb : a + k + 1 ≤ L) :
    -- 1. the block is the sum over all intermediate positions
    (∀ i j, block (derivProduct (X := fun l => State (E l)) (stackJ f z) a
          (b := a + k + 1) (by omega)) i j =
        ∑ m : Fin k → Fin n, pathTerm (stackJ f z) a j k m i) ∧
    -- 2. for causal steps, it suffices to take the permitted paths
    ((∀ l < L, DependsOnOn (R l) (U l) (f l)) → ∀ i j,
      block (derivProduct (X := fun l => State (E l)) (stackJ f z) a
          (b := a + k + 1) (by omega)) i j =
        ∑ m ∈ Finset.univ.filter (fun m : Fin k → Fin n => PermittedVia R a j k m i),
          pathTerm (stackJ f z) a j k m i) ∧
    -- 3. without a permitted path the block is zero; for `a = b` the identity acts
    ((∀ l < L, DependsOnOn (R l) (U l) (f l)) → ∀ i j,
      (∀ m : Fin k → Fin n, ¬PermittedVia R a j k m i) →
      block (derivProduct (X := fun l => State (E l)) (stackJ f z) a
          (b := a + k + 1) (by omega)) i j = 0) ∧
    (∀ a' : ℕ, derivProduct (X := fun l => State (E l)) (stackJ f z) a' (le_refl a') =
      ContinuousLinearMap.id ℝ (State (E a'))) := by
  have h1 : a ≤ a + k + 1 := by omega
  have hsum : ∀ i j, block (derivProduct (X := fun l => State (E l)) (stackJ f z) a
      (b := a + k + 1) h1) i j = ∑ m : Fin k → Fin n, pathTerm (stackJ f z) a j k m i :=
    fun i j => block_derivProduct_pathSum (stackJ f z) a j k h1 i
  refine ⟨fun i j => hsum i j, ?_, ?_, fun a' => derivProduct_self _ a'⟩
  · intro hc i j
    have hz0 := stackJ_block_zero f U R L hU hf hc z hz
    rw [hsum i j]
    symm
    refine Finset.sum_filter_of_ne fun m _ hne => ?_
    by_contra hP
    exact hne (pathTerm_eq_zero (stackJ f z) R L hz0 a j k hb m i hP)
  · intro hc i j hnp
    have hz0 := stackJ_block_zero f U R L hU hf hc z hz
    rw [hsum i j]
    exact Finset.sum_eq_zero fun m _ =>
      pathTerm_eq_zero (stackJ f z) R L hz0 a j k hb m i (hnp m)
end S48

/-! ### Definition 49. Mean Jacobian -/

/- Definition 49: `meanJacobian` in `Section04/Definitions.lean`. -/

/-! ### Theorem 50 and Theorem 51 -/

section S50
variable {n : ℕ} {E F : Fin n → Type*}
  [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
  [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)] [∀ i, CompleteSpace (F i)]
  {Θ : Type*} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]

/-- Theorem 50. Let `f` be `C¹` on an open set `U` that contains the segment from `(x, θ)` to
`(y, θ)`. The mean Jacobian transports the change exactly; for a map that is causal, with respect
to one dependence, in an open neighborhood `V` of the segment, its forbidden blocks vanish and its
blocks are the integrals of the blocks of the derivative; it satisfies the bounds `M` and `M ‖h‖` for
any norms `‖eX ·‖`, `‖eY ·‖` on the spaces of states; and for `x = y` it equals `D_x f(x; θ)`. -/
theorem exact_transport (f : State E × Θ → State F) (U : Set (State E × Θ))
    (hU : IsOpen U) (hf : ContDiffOn ℝ 1 f U) (x y : State E) (θ : Θ)
    (hseg : ∀ t ∈ Icc (0 : ℝ) 1, (x + t • (y - x), θ) ∈ U) :
    -- 1. the mean Jacobian transports the change exactly
    f (y, θ) - f (x, θ) = meanJacobian f x y θ (y - x) ∧
    -- 2. causality is preserved, and the blocks are integrals of the blocks
    (∀ (R : Fin n → Fin n → Prop) (V : Set (State E × Θ)), IsOpen V →
      (∀ t ∈ Icc (0 : ℝ) 1, (x + t • (y - x), θ) ∈ V) → DependsOnOn R V f →
      (∀ i j, ¬R i j → block (meanJacobian f x y θ) i j = 0) ∧
      ∀ i j, block (meanJacobian f x y θ) i j =
        ∫ t in (0 : ℝ)..1, derivativeBlock f (x + t • (y - x), θ) i j) ∧
    -- 3. bounds, for any norms on the spaces of states
    (∀ (X' Y' : Type*) [NormedAddCommGroup X'] [NormedSpace ℝ X'] [NormedAddCommGroup Y']
        [NormedSpace ℝ Y'] (eX : State E ≃L[ℝ] X') (eY : State F ≃L[ℝ] Y') (M : ℝ),
      (∀ t ∈ Icc (0 : ℝ) 1, opNormIn eX eY (jacobianState f (x + t • (y - x), θ)) ≤ M) →
      opNormIn eX eY (meanJacobian f x y θ) ≤ M ∧
        ‖eY (f (y, θ) - f (x, θ))‖ ≤ M * ‖eX (y - x)‖) ∧
    -- 4. for `x = y`
    meanJacobian f x x θ = jacobianState f (x, θ) := by
  have hseg' : ∀ t ∈ Icc (0 : ℝ) 1, (x + t • (y - x), θ + t • (θ - θ)) ∈ U := by
    intro t ht
    simpa using hseg t ht
  have h1 : f (y, θ) - f (x, θ) = meanJacobian f x y θ (y - x) := by
    have h := joint_increment_mean f U hU hf x y θ θ hseg'
    rw [sub_self, map_zero, add_zero, ← meanJacobian_eq_joint] at h
    exact h
  refine ⟨h1, ?_, ?_, ?_⟩
  · intro R V hV hVseg hc
    refine ⟨?_, fun i j => meanJacobian_block f U hU hf x y θ hseg i j⟩
    have hVseg' : ∀ t ∈ Icc (0 : ℝ) 1, (x + t • (y - x), θ + t • (θ - θ)) ∈ V := by
      intro t ht
      simpa using hVseg t ht
    intro i j hij
    rw [meanJacobian_eq_joint]
    exact jointMeanState_block_zero f U hU hf x y θ θ hseg' R V hV hVseg' hc i j hij
  · intro X' Y' _ _ _ _ eX eY M hM
    have hM' : ∀ t ∈ Icc (0 : ℝ) 1,
        opNormIn eX eY (partialState f (x + t • (y - x), θ + t • (θ - θ))) ≤ M := by
      intro t ht
      rw [sub_self, smul_zero, add_zero]
      exact hM t ht
    have hB : opNormIn eX eY (meanJacobian f x y θ) ≤ M := by
      rw [meanJacobian_eq_joint]
      exact opNormIn_integral_le eX eY _
        (partialState_continuousOn f U hU hf x y θ θ hseg') M hM'
    refine ⟨hB, ?_⟩
    rw [h1]
    exact opNormIn_apply_le eX eY _ M hB (y - x)
  · show (∫ t in (0 : ℝ)..1, partialState f (x + t • (x - x), θ)) = partialState f (x, θ)
    simp

/-- Theorem 51. Let the whole joint segment from `(x, θ)` to `(y, ϑ)` lie in the open domain `U`
of the `C¹` map `f`. The joint change decomposes exactly into `B_x h + B_θ η`; `B_x` preserves the
block structure of a dependence under causality on an open neighborhood of the segment, while the
analogous statement for `B_θ` fails in general (the second part of item 2 is the counterexample
`f(x, θ) = θ` on one position with the empty dependence: all blocks of `B_x` vanish and `B_θ`
does not); and the norms of the partial derivatives bound the change, for any norms `‖eX ·‖`, `‖eY ·‖`
on the spaces of states (the norm on `Θ` is arbitrary already). -/
theorem joint_deviation (f : State E × Θ → State F) (U : Set (State E × Θ))
    (hU : IsOpen U) (hf : ContDiffOn ℝ 1 f U) (x y : State E) (θ ϑ : Θ)
    (hseg : ∀ t ∈ Icc (0 : ℝ) 1, (x + t • (y - x), θ + t • (ϑ - θ)) ∈ U) :
    -- 1. the joint change decomposes exactly
    f (y, ϑ) - f (x, θ) =
      jointMeanState f x y θ ϑ (y - x) + jointMeanParam f x y θ ϑ (ϑ - θ) ∧
    -- 2. `B_x` preserves the block structure; `B_θ` does not in general
    ((∀ (R : Fin n → Fin n → Prop) (V : Set (State E × Θ)), IsOpen V →
      (∀ t ∈ Icc (0 : ℝ) 1, (x + t • (y - x), θ + t • (ϑ - θ)) ∈ V) → DependsOnOn R V f →
      ∀ i j, ¬R i j → block (jointMeanState f x y θ ϑ) i j = 0) ∧
     (∃ (g : State (fun _ : Fin 1 => ℝ) × ℝ → State (fun _ : Fin 1 => ℝ))
        (R : Fin 1 → Fin 1 → Prop) (V : Set (State (fun _ : Fin 1 => ℝ) × ℝ))
        (x' y' : State (fun _ : Fin 1 => ℝ)) (θ' ϑ' : ℝ),
        IsOpen V ∧ ContDiffOn ℝ 1 g V ∧
        (∀ t ∈ Icc (0 : ℝ) 1, (x' + t • (y' - x'), θ' + t • (ϑ' - θ')) ∈ V) ∧
        DependsOnOn R V g ∧ (∀ i j, ¬R i j) ∧
        (∀ i j, block (jointMeanState g x' y' θ' ϑ') i j = 0) ∧
        ∃ i, (coord i).comp (jointMeanParam g x' y' θ' ϑ') ≠ 0)) ∧
    -- 3. bound, for any norms on the spaces of states
    (∀ (X' Y' : Type*) [NormedAddCommGroup X'] [NormedSpace ℝ X'] [NormedAddCommGroup Y']
        [NormedSpace ℝ Y'] (eX : State E ≃L[ℝ] X') (eY : State F ≃L[ℝ] Y') (Mx Mθ : ℝ),
      (∀ t ∈ Icc (0 : ℝ) 1,
        opNormIn eX eY (jacobianState f (x + t • (y - x), θ + t • (ϑ - θ))) ≤ Mx) →
      (∀ t ∈ Icc (0 : ℝ) 1, opNormIn (ContinuousLinearEquiv.refl ℝ Θ) eY
        (jacobianParam f (x + t • (y - x), θ + t • (ϑ - θ))) ≤ Mθ) →
      ‖eY (f (y, ϑ) - f (x, θ))‖ ≤ Mx * ‖eX (y - x)‖ + Mθ * ‖ϑ - θ‖) := by
  refine ⟨joint_increment_mean f U hU hf x y θ ϑ hseg, ⟨?_, bias_example⟩, ?_⟩
  · intro R V hV hVseg hc
    exact jointMeanState_block_zero f U hU hf x y θ ϑ hseg R V hV hVseg hc
  · intro X' Y' _ _ _ _ eX eY Mx Mθ hx hθ
    have hBx : opNormIn eX eY (jointMeanState f x y θ ϑ) ≤ Mx :=
      opNormIn_integral_le eX eY _ (partialState_continuousOn f U hU hf x y θ ϑ hseg) Mx hx
    have hBθ : opNormIn (ContinuousLinearEquiv.refl ℝ Θ) eY (jointMeanParam f x y θ ϑ) ≤ Mθ :=
      opNormIn_integral_le _ eY _ (partialParam_continuousOn f U hU hf x y θ ϑ hseg) Mθ hθ
    rw [joint_increment_mean f U hU hf x y θ ϑ hseg, map_add]
    exact (norm_add_le _ _).trans (add_le_add (opNormIn_apply_le eX eY _ Mx hBx (y - x))
      (opNormIn_apply_le _ eY _ Mθ hBθ (ϑ - θ)))
end S50

/-! ### Definition 53. Mixed finite difference -/

/- Definition 53: `mixedDifference` in `Section04/Definitions.lean`. -/

/-! ### Theorem 55. Integral formula for the interaction -/

section S55
variable {X Θ Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

/-- Theorem 55. Let the rectangle `(x + s h, θ + t η)` lie in the open domain `U` of the `C¹`
map `f`, and let the mixed derivative `D_θ(D_x f)` exist and be continuous in an open neighborhood
`W` of the rectangle. Then the mixed finite difference is the double integral of
`[D_θ(D_x f) η] h`, and is bounded by `M ‖h‖ ‖η‖` when the norm of the mixed derivative on the
rectangle is at most `M`. Item 3 treats two directions `h`, `k` of one state `G : X → Y` on the
parallelogram `x + s h + t k`: it requires that the mixed derivative `∂_t ∂_s g` of
`g(s, t) = G(x + s h + t k)` exist and be continuous on the square, and it bounds the difference
by `M ‖h‖ ‖k‖` when `‖∂_t ∂_s g‖ ≤ M ‖h‖ ‖k‖` there. -/
theorem interaction_integral (f : X × Θ → Y) (U : Set (X × Θ))
    (hU : IsOpen U) (hf : ContDiffOn ℝ 1 f U) (x h : X) (θ η : Θ)
    (hrect : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, (x + s • h, θ + t • η) ∈ U)
    (W : Set (X × Θ)) (hW : IsOpen W)
    (hWrect : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, (x + s • h, θ + t • η) ∈ W)
    (hder : ∀ z ∈ W, DifferentiableAt ℝ (fun q => partialState f (z.1, q)) z.2)
    (hcont : ContinuousOn (mixedDerivative f) W) :
    -- 1. the integral formula
    mixedDifference f x h θ η =
      ∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1, mixedDerivative f (x + s • h, θ + t • η) η h ∧
    -- 2. the bound
    (∀ M : ℝ, (∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
        ‖mixedDerivative f (x + s • h, θ + t • η)‖ ≤ M) →
      ‖mixedDifference f x h θ η‖ ≤ M * ‖h‖ * ‖η‖) ∧
    -- 3. two directions of one state
    (∀ (G : X → Y) (V : Set X), IsOpen V → ContDiffOn ℝ 1 G V → ∀ (x h k : X),
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, x + s • h + t • k ∈ V) →
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
        DifferentiableAt ℝ (fun v => deriv (fun u => G (x + u • h + v • k)) s) t) →
      ContinuousOn (fun p : ℝ × ℝ =>
        deriv (fun v => deriv (fun u => G (x + u • h + v • k)) p.1) p.2)
        (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) →
      G (x + h + k) - G (x + h) - G (x + k) + G x =
        ∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1,
          deriv (fun v => deriv (fun u => G (x + u • h + v • k)) s) t ∧
      ∀ M : ℝ, (∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
          ‖deriv (fun v => deriv (fun u => G (x + u • h + v • k)) s) t‖ ≤ M * ‖h‖ * ‖k‖) →
        ‖G (x + h + k) - G (x + h) - G (x + k) + G x‖ ≤ M * ‖h‖ * ‖k‖) := by
  have hPc : Continuous (rectanglePoint x h θ η) := by
    unfold rectanglePoint LTIntRelease.LTabs.A01.segment
    fun_prop
  have hUm : MapsTo (rectanglePoint x h θ η) unitRectangle U :=
    fun p hp => hrect p.1 hp.1 p.2 hp.2
  have hWm : MapsTo (rectanglePoint x h θ η) unitRectangle W :=
    fun p hp => hWrect p.1 hp.1 p.2 hp.2
  have hder' : ∀ p ∈ unitRectangle, DifferentiableAt ℝ
      (fun q => partialState f (segment x h p.1, q)) (segment θ η p.2) :=
    fun p hp => hder (rectanglePoint x h θ η p) (hWm hp)
  have hcont' : ContinuousOn (fun p => mixedDerivative f (rectanglePoint x h θ η p))
      unitRectangle := hcont.comp hPc.continuousOn hWm
  have e : mixedDifference f x h θ η = mixed_increment f x h θ η := by
    unfold mixedDifference mixed_increment
    abel
  refine ⟨?_, ?_, ?_⟩
  · rw [e]
    exact mixed_increment_integral f U hU hf x h θ η hUm hder' hcont'
  · intro M hM
    rw [e]
    exact mixed_increment_bound f U hU hf x h θ η hUm hder' hcont' M
      (fun p hp => hM p.1 hp.1 p.2 hp.2)
  · intro G V hV hG x h k hP hd hc
    exact two_direction_literal G V hV hG x h k hP hd hc
end S55

/-! ### Theorem 56. Finite difference of aggregates -/

section S56
variable {I : Type*} [DecidableEq I] {F : Type*} [AddCommGroup F] [Module ℝ F]

/-- Theorem 56. Two computations of a head with nonempty masks `J`, `J'`, weights `a`, `a'` in the
simplex (completed by zeros outside the mask), values `v`, `v'` (arbitrary extensions outside the
mask) and aggregates `Z`, `Z'`. On the set of positions `J ∪ J'` the change of the aggregate has
three equivalent forms, the changes of the weights sum to zero, and the values may be centered. -/
theorem aggregate_difference (J J' : Finset I) (_hJ : J.Nonempty) (_hJ' : J'.Nonempty)
    (a a' : I → ℝ) (v v' : I → F)
    (ha : (∀ j ∈ J, 0 ≤ a j) ∧ ∑ j ∈ J, a j = 1) (ha0 : ∀ j ∉ J, a j = 0)
    (ha' : (∀ j ∈ J', 0 ≤ a' j) ∧ ∑ j ∈ J', a' j = 1) (ha0' : ∀ j ∉ J', a' j = 0)
    (Z Z' : F) (hZ : Z = ∑ j ∈ J, a j • v j) (hZ' : Z' = ∑ j ∈ J', a' j • v' j) :
    -- 1. three equivalent forms of the change of the aggregate
    (Z' - Z = ∑ j ∈ J ∪ J', (a j • (v' j - v j) + (a' j - a j) • v j +
        (a' j - a j) • (v' j - v j)) ∧
      Z' - Z = ∑ j ∈ J ∪ J', (a' j • (v' j - v j) + (a' j - a j) • v j) ∧
      Z' - Z = ∑ j ∈ J ∪ J', (a j • (v' j - v j) + (a' j - a j) • v' j)) ∧
    -- 2. the changes of the weights sum to zero
    ∑ j ∈ J ∪ J', (a' j - a j) = 0 ∧
    -- 3. centering
    (∀ c : F, ∑ j ∈ J ∪ J', (a' j - a j) • v j = ∑ j ∈ J ∪ J', (a' j - a j) • (v j - c)) := by
  have hK : J ⊆ J ∪ J' := Finset.subset_union_left
  have hK' : J' ⊆ J ∪ J' := Finset.subset_union_right
  have key : Z' - Z = ∑ j ∈ J ∪ J', (a' j • v' j - a j • v j) := by
    rw [Finset.sum_sub_distrib, hZ, hZ', sum_extend hK a v ha0, sum_extend hK' a' v' ha0']
  have hsum : ∑ j ∈ J ∪ J', (a' j - a j) = 0 := by
    rw [Finset.sum_sub_distrib, ← sum_extend_real hK' a' ha0', ← sum_extend_real hK a ha0,
      ha.2, ha'.2, sub_self]
  refine ⟨⟨?_, ?_, ?_⟩, hsum, ?_⟩
  · rw [key]
    exact Finset.sum_congr rfl fun j _ => aggregate_terms1 _ _ _ _
  · rw [key]
    exact Finset.sum_congr rfl fun j _ => aggregate_terms2 _ _ _ _
  · rw [key]
    exact Finset.sum_congr rfl fun j _ => aggregate_terms3 _ _ _ _
  · intro c
    have h0 : ∑ j ∈ J ∪ J', (a' j - a j) • c = 0 := by
      rw [← Finset.sum_smul, hsum, zero_smul]
    simp only [smul_sub, Finset.sum_sub_distrib, h0, sub_zero]
end S56

/-! ### Theorem 57. Total differential of attention -/

section S57
variable {I : Type*} [DecidableEq I] {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Theorem 57. Let `J` be a nonempty set of positions, `U ⊆ E` open, and let the potentials `w_j`
(positive) and the values `v_j` be of class `C¹` on `U`. The aggregate `Z` is of class `C¹`, with
`h_j = D(log w_j)(x)[ξ] = D w_j(x)[ξ] / w_j(x)`, and its total derivative is
`∑ a_j dv_j + ∑ a_j (v_j - Z) h_j`. For ordinary softmax, `w_j = exp(s_j)`, the potentials satisfy
the same conditions and `h_j = D s_j(x)[ξ]`. -/
theorem attention_differential (J : Finset I) (hJ : J.Nonempty) (U : Set E) (hU : IsOpen U)
    (w : I → E → ℝ) (v : I → E → F)
    (hw : ∀ j ∈ J, ContDiffOn ℝ 1 (w j) U) (hpos : ∀ j ∈ J, ∀ x ∈ U, 0 < w j x)
    (hv : ∀ j ∈ J, ContDiffOn ℝ 1 (v j) U)
    (Z : E → F) (hZ : ∀ x ∈ U, Z x = ∑ j ∈ J, (w j x / ∑ k ∈ J, w k x) • v j x) :
    -- 1. the total derivative of the aggregate
    (ContDiffOn ℝ 1 Z U ∧
      (∀ x ∈ U, ∀ (ξ : E) (j : I), j ∈ J →
        fderiv ℝ (fun y => Real.log (w j y)) x ξ = fderiv ℝ (w j) x ξ / w j x) ∧
      ∀ x ∈ U, ∀ ξ : E, fderiv ℝ Z x ξ =
        ∑ j ∈ J, (w j x / ∑ k ∈ J, w k x) • fderiv ℝ (v j) x ξ +
        ∑ j ∈ J, ((w j x / ∑ k ∈ J, w k x) * fderiv ℝ (fun y => Real.log (w j y)) x ξ) •
          (v j x - Z x)) ∧
    -- 2. ordinary softmax
    (∀ s : I → E → ℝ, (∀ j ∈ J, ContDiffOn ℝ 1 (s j) U) → ∀ j ∈ J,
      ContDiffOn ℝ 1 (fun y => Real.exp (s j y)) U ∧ (∀ y ∈ U, 0 < Real.exp (s j y)) ∧
      ∀ x ∈ U, ∀ ξ : E,
        fderiv ℝ (fun y => Real.log (Real.exp (s j y))) x ξ = fderiv ℝ (s j) x ξ) := by
  have hZc : ContDiffOn ℝ 1 Z U :=
    (aggregate_contDiffOn J hJ U w v hw hpos hv).congr fun x hx => hZ x hx
  refine ⟨⟨hZc, ?_, ?_⟩, ?_⟩
  · intro x hx ξ j hj
    exact fderiv_log_eq (w j) x
      (((hw j hj).contDiffAt (hU.mem_nhds hx)).differentiableAt (by norm_num))
      (hpos j hj x hx).ne' ξ
  · intro x hx ξ
    exact aggregate_fderiv J hJ U hU w v hw hpos hv Z hZ x hx ξ
  · intro s hs j hj
    refine ⟨Real.contDiff_exp.comp_contDiffOn (hs j hj), fun y _ => Real.exp_pos _, ?_⟩
    intro x hx ξ
    simp only [Real.log_exp]
end S57

/-! ### Proposition 58. Difference and differential of the projection -/

section S58
variable {H : Type*} [Fintype H] [DecidableEq H] {F : H → Type*}
  [∀ h, NormedAddCommGroup (F h)] [∀ h, NormedSpace ℝ (F h)]
  {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Proposition 58. The output `O Z + b` of an affine projection of the product of the heads
`Z = (Z h)_h`. Item 1: the difference of two affine computations. Item 2: the differential under a
joint differentiable parameterization of `O`, `Z`, `b` by a point `p` of a normed space (states and
parameters). Item 3: for fixed `O`, `b`, the bound by the sum over heads of
`‖O ι_h‖ ‖ΔZ^(h)‖`, where `ι_h` is `ContinuousLinearMap.single`. Item 4: the full chain rule for a
nonlinear merging operator `M` that depends on the product of the heads and on `p`. -/
theorem projection_difference :
    -- 1. the difference of two affine computations
    (∀ (O O' : (∀ h, F h) →L[ℝ] Y) (Z Z' : ∀ h, F h) (b b' : Y),
      (O' Z' + b') - (O Z + b) =
        O (Z' - Z) + (O' - O) Z + (O' - O) (Z' - Z) + (b' - b)) ∧
    -- 2. the differential under a joint differentiable parameterization
    (∀ (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
        (O : E → (∀ h, F h) →L[ℝ] Y) (Z : E → ∀ h, F h) (b : E → Y) (p : E),
      DifferentiableAt ℝ O p → DifferentiableAt ℝ Z p → DifferentiableAt ℝ b p →
      DifferentiableAt ℝ (fun q => O q (Z q) + b q) p ∧
      ∀ u : E, fderiv ℝ (fun q => O q (Z q) + b q) p u =
        O p (fderiv ℝ Z p u) + fderiv ℝ O p u (Z p) + fderiv ℝ b p u) ∧
    -- 3. the bound for a fixed projection
    (∀ (O : (∀ h, F h) →L[ℝ] Y) (Z Z' : ∀ h, F h) (b : Y),
      ‖(O Z' + b) - (O Z + b)‖ ≤
        ∑ h, ‖O.comp (ContinuousLinearMap.single ℝ F h)‖ * ‖Z' h - Z h‖) ∧
    -- 4. the full chain rule for a nonlinear merging operator
    (∀ (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
        (M : (∀ h, F h) × E → Y) (Z : E → ∀ h, F h) (p : E),
      DifferentiableAt ℝ M (Z p, p) → DifferentiableAt ℝ Z p →
      DifferentiableAt ℝ (fun q => M (Z q, q)) p ∧
      ∀ u : E, fderiv ℝ (fun q => M (Z q, q)) p u =
        fderiv ℝ M (Z p, p) (fderiv ℝ Z p u, u)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro O O' Z Z' b b'
    simp only [map_sub, ContinuousLinearMap.sub_apply]
    abel
  · intro E _ _ O Z b p hO hZ hb
    have hd := (hO.hasFDerivAt.clm_apply hZ.hasFDerivAt).add hb.hasFDerivAt
    refine ⟨hd.differentiableAt, fun u => ?_⟩
    have h1 : fderiv ℝ (fun q => O q (Z q) + b q) p = _ := hd.fderiv
    rw [h1]
    simp
  · intro O Z Z' b
    have e : (O Z' + b) - (O Z + b) = O (Z' - Z) := by
      rw [map_sub]
      abel
    rw [e]
    exact (projection_norm_le O (Z' - Z)).trans (le_of_eq rfl)
  · intro E _ _ M Z p hM hZ
    have hf : HasFDerivAt (fun q => (Z q, q))
        ((fderiv ℝ Z p).prod (ContinuousLinearMap.id ℝ E)) p :=
      hZ.hasFDerivAt.prodMk (hasFDerivAt_id p)
    have hd : HasFDerivAt (fun q => M (Z q, q))
        ((fderiv ℝ M (Z p, p)).comp ((fderiv ℝ Z p).prod (ContinuousLinearMap.id ℝ E))) p :=
      HasFDerivAt.comp p hM.hasFDerivAt hf
    refine ⟨hd.differentiableAt, fun u => ?_⟩
    have h1 := congrArg (fun T => T u) hd.fderiv
    exact h1
end S58

/-! ### Theorem 59. Differential with respect to a shared parameter -/

section S59
variable {H G : Type*} [Fintype H] [Fintype G] [DecidableEq H] [DecidableEq G] {P : G → Type*}
  [∀ p, NormedAddCommGroup (P p)] [∀ p, NormedSpace ℝ (P p)]
  {R : Type*} [NormedAddCommGroup R] [NormedSpace ℝ R]
  {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Theorem 59. The map `g : H → G` assigns to a head its group of shared parameters; `P p` is the
parameter space of the group `p` (the spaces of different groups may differ), `R` holds the
remaining parameters. `cShare g` repeats the parameter of a group at all heads of the group and
includes the remaining parameters identically. For `F = F_ind ∘ cShare g` with `F_ind`
differentiable at `cShare g θ`: the derivative is `DF(θ)[δθ] = DF_ind(Cθ)[C δθ]`; `C ι_p ξ` is the
sum of the embeddings `ι_h` of the copies (`copyAt` reads `ξ` in the space of the copy); and the
derivative with respect to a group is the sum of the blocks of the derivative with respect to the
copies applied to the same `ξ`. -/
theorem shared_differential (g : H → G) (Find : ((∀ h, P (g h)) × R) → Y)
    (F : ((∀ p, P p) × R) → Y) (hF : F = fun θ => Find (cShare g θ))
    (θ : (∀ p, P p) × R) (hd : DifferentiableAt ℝ Find (cShare g θ)) :
    -- 1. the derivative with respect to the shared parameters
    (DifferentiableAt ℝ F θ ∧ ∀ δ, fderiv ℝ F θ δ = fderiv ℝ Find (cShare g θ) (cShare g δ)) ∧
    -- 2. repetition of the parameter of a group at its consumers
    (∀ (p : G) (ξ : P p),
      cShare g (ContinuousLinearMap.single ℝ P p ξ, (0 : R)) =
        (∑ h : {h : H // g h = p},
          ContinuousLinearMap.single ℝ (fun h => P (g h)) h.val (copyAt g ξ h), (0 : R))) ∧
    -- 3. the derivative with respect to a group is the sum of the blocks of the copies
    (∀ (p : G) (ξ : P p),
      fderiv ℝ F θ (ContinuousLinearMap.single ℝ P p ξ, (0 : R)) =
        ∑ h : {h : H // g h = p}, fderiv ℝ Find (cShare g θ)
          (ContinuousLinearMap.single ℝ (fun h => P (g h)) h.val (copyAt g ξ h), (0 : R))) := by
  subst hF
  have hcs : HasFDerivAt (⇑(cShare (P := P) (R := R) g)) (cShare (P := P) (R := R) g) θ :=
    ContinuousLinearMap.hasFDerivAt (cShare (P := P) (R := R) g)
  have hC : HasFDerivAt (fun θ' => Find (cShare g θ'))
      ((fderiv ℝ Find (cShare g θ)).comp (cShare g)) θ :=
    hd.hasFDerivAt.comp θ hcs
  have h1 : ∀ δ, fderiv ℝ (fun θ' => Find (cShare g θ')) θ δ =
      fderiv ℝ Find (cShare g θ) (cShare g δ) := fun δ => by
    rw [hC.fderiv]
    rfl
  refine ⟨⟨hC.differentiableAt, h1⟩, fun p ξ => cShare_single g p ξ, ?_⟩
  intro p ξ
  rw [h1, cShare_single g p ξ]
  have hs : ((∑ h : {h : H // g h = p},
        ContinuousLinearMap.single ℝ (fun h => P (g h)) h.val (copyAt g ξ h), (0 : R))) =
      ∑ h : {h : H // g h = p},
        (ContinuousLinearMap.single ℝ (fun h => P (g h)) h.val (copyAt g ξ h), (0 : R)) := by
    ext <;> simp [Prod.fst_sum, Prod.snd_sum]
  rw [hs, map_sum]
end S59

end
end LTIntRelease.LTInt.Ch1
