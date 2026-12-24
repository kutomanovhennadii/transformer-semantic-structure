/- Auxiliary lemmas for the proofs of Theorem 664 and Propositions 665, 666, 667 of Section 6.8 of the paper. They are not statements of the paper;
the statements are in `Section08.lean`. -/
import LTIntRelease.Chapter06.Section08.Definitions
import LTIntRelease.Chapter06.Section04.Lemmas.Tables

namespace LTIntRelease.LTInt.Ch6
open Finset
noncomputable section
universe u v w

/-! ### Theorem 664. Joint economic gap -/

section JointGapState
variable {X : Type u} [Fintype X] {C : Type u} [Fintype C]
  {V : Type v} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {W : Type w} [NormedAddCommGroup W] [InnerProductSpace ℝ W] (T : JointState X C V W)

/-- The coefficients of the residual vanish. -/
theorem joint_gap_R_coef (j : Fin T.r) : ∑ y, (T.μ y * T.H.h j y) • T.R y = 0 := by
  have h1 : ∑ y, (T.μ y * T.H.h j y) • T.J y = ∑ y, (T.μ y * T.H.h j y) • T.Z y :=
    joint_gap_coef_proj T.H T.Z j
  have h2 : ∑ y, (T.μ y * T.H.h j y) • T.z₀ = 0 := by
    rw [← sum_smul, T.H.centered j, zero_smul]
  have h3 : ∀ y, T.R y = T.Z y - T.z₀ - T.J y := fun y => rfl
  simp only [h3, smul_sub, sum_sub_distrib, h1, h2, sub_zero, sub_self]

/-- The residual is centered. -/
theorem joint_gap_R_center : ∑ x, T.μ x • T.R x = 0 := by
  have h1 : ∑ x, T.μ x • T.J x = 0 := joint_gap_center_proj T.H T.Z
  have h2 : ∑ x, T.μ x • T.z₀ = T.z₀ := by rw [← sum_smul, T.μ_sum, one_smul]
  have h3 : ∑ x, T.μ x • T.Z x = T.z₀ := rfl
  have h4 : ∀ y, T.R y = T.Z y - T.z₀ - T.J y := fun y => rfl
  simp only [h4, smul_sub, sum_sub_distrib, h1, h2, h3, sub_self, sub_zero]

/-- `P_H R = 0`. -/
theorem proj_R_eq_zero : T.H.proj T.R = 0 := by
  funext x
  have h : ∀ j, ∑ y, (T.μ y * T.H.h j y) • T.R y = 0 := joint_gap_R_coef T
  simp [SemanticSpace.proj, h]

/-- The response norm is the norm of the embedded response. -/
theorem joint_gap_ctxNorm_eq (ι : (C → W) →ₗ[ℝ] PiLp 2 (fun _ : C => W))
    (hι : ∀ f, ‖ι f‖ ^ 2 = ∑ c, T.ν c * ‖f c‖ ^ 2) (f : C → W) : T.ctxNorm f = ‖ι f‖ := by
  unfold JointState.ctxNorm
  rw [← hι f, Real.sqrt_sq (norm_nonneg _)]

/-- The response norm satisfies the triangle inequality. -/
theorem joint_gap_ctxNorm_add_le (f g : C → W) :
    T.ctxNorm (f + g) ≤ T.ctxNorm f + T.ctxNorm g := by
  obtain ⟨ι, hι⟩ := joint_gap_lift T.ν (fun c => (T.ν_pos c).le) (W := W)
  rw [joint_gap_ctxNorm_eq T ι hι, joint_gap_ctxNorm_eq T ι hι f,
    joint_gap_ctxNorm_eq T ι hι g, map_add]
  exact norm_add_le _ _

/-- The squared response norm. -/
theorem joint_gap_ctxNorm_sq (f : C → W) :
    T.ctxNorm f ^ 2 = ∑ c, T.ν c * ‖f c‖ ^ 2 :=
  Real.sq_sqrt (sum_nonneg fun c _ => mul_nonneg (T.ν_pos c).le (sq_nonneg _))

/-- A table norm through the squared bounds of its rows. -/
theorem joint_gap_tableNorm_le_sq (Z : X → C → W) (q : X → ℝ)
    (h : ∀ x, T.ctxNorm (Z x) ^ 2 ≤ q x) :
    tableNorm T.μ T.ν Z ≤ Real.sqrt (∑ x, T.μ x * q x) := by
  unfold tableNorm
  apply Real.sqrt_le_sqrt
  refine sum_le_sum fun x _ => ?_
  have h1 : ∑ c, T.μ x * T.ν c * ‖Z x c‖ ^ 2 = T.μ x * T.ctxNorm (Z x) ^ 2 := by
    rw [joint_gap_ctxNorm_sq, mul_sum]
    exact sum_congr rfl fun c _ => by ring
  rw [h1]
  exact mul_le_mul_of_nonneg_left (h x) (T.μ_pos x).le

/-- A table norm through the linear bounds of its rows. -/
theorem joint_gap_tableNorm_le_row {F : Type*} [NormedAddCommGroup F] (Z : X → C → W)
    (L : ℝ) (hL : 0 ≤ L) (G : X → F) (h : ∀ x, T.ctxNorm (Z x) ≤ L * ‖G x‖) :
    tableNorm T.μ T.ν Z ≤ L * rowNorm T.μ G := by
  refine (joint_gap_tableNorm_le_sq T Z (fun x => L ^ 2 * ‖G x‖ ^ 2) fun x => ?_).trans ?_
  · calc T.ctxNorm (Z x) ^ 2 ≤ (L * ‖G x‖) ^ 2 :=
          pow_le_pow_left₀ (Real.sqrt_nonneg _) (h x) 2
      _ = L ^ 2 * ‖G x‖ ^ 2 := by ring
  · have : ∑ x, T.μ x * (L ^ 2 * ‖G x‖ ^ 2) = L ^ 2 * ∑ x, T.μ x * ‖G x‖ ^ 2 := by
      rw [mul_sum]; exact sum_congr rfl fun x _ => by ring
    rw [this, Real.sqrt_mul (sq_nonneg L), Real.sqrt_sq hL]
    exact le_rfl

/-- `Q` does not increase the norm of a table. -/
theorem Q_norm_le (Z : X → C → W) :
    tableNorm T.μ T.ν (T.H.Q T.ν Z) ≤ tableNorm T.μ T.ν Z :=
  (joint_gap_Q_le_proj T.H (fun x => (T.μ_pos x).le) T.ν T.ν_sum Z).trans
    (joint_gap_proj_le_self T.H (fun x => (T.μ_pos x).le) T.ν (fun c => (T.ν_pos c).le) Z)

/-- The bound on the projection of a response with small differences. -/
theorem neutral_projection_bound (g : X → C → W) (L : ℝ) (hL : 0 ≤ L)
    (hg : ∀ x x', T.ctxNorm (g x - g x') ≤ L * ‖T.R x - T.R x'‖) :
    tableNorm T.μ T.ν (T.H.Q T.ν g) ≤ T.H.α * L * rowNorm T.μ T.R := by
  have hμ : ∀ x, 0 ≤ T.μ x := fun x => (T.μ_pos x).le
  have hν : ∀ c, 0 ≤ T.ν c := fun c => (T.ν_pos c).le
  obtain ⟨ι, hι⟩ := joint_gap_lift T.ν hν (W := W)
  refine (joint_gap_Q_le_proj T.H hμ T.ν T.ν_sum g).trans ?_
  rw [joint_gap_tableNorm_eq T.ν ι hι]
  simp only [joint_gap_lift_proj]
  show Real.sqrt (∑ x, T.μ x * ‖T.H.proj (fun y => ι (g y)) x‖ ^ 2) ≤ _
  exact joint_gap_proj_le T.H hμ T.μ_sum (fun y => ι (g y)) T.R L hL (joint_gap_R_coef T)
    (joint_gap_R_center T) (fun x x' => by
      rw [← map_sub, ← joint_gap_ctxNorm_eq T ι hι]; exact hg x x')

end JointGapState

/-! ### Proposition 665. Comparison budget without neutral deletion -/

section BudgetNeutral
variable {X : Type u} [Fintype X] {C : Type u} [Fintype C]
  {V : Type v} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {W : Type w} [NormedAddCommGroup W] [InnerProductSpace ℝ W] (T : JointState X C V W)

/-- The response norm of a weighted sum is at most the weighted sum of the response norms. -/
theorem budget_ctxNorm_sum_le {ι : Type*} [Fintype ι] (a : ι → ℝ) (ha : ∀ i, 0 ≤ a i)
    (f : ι → C → W) : T.ctxNorm (∑ i, a i • f i) ≤ ∑ i, a i * T.ctxNorm (f i) := by
  obtain ⟨e, he⟩ := joint_gap_lift T.ν (fun c => (T.ν_pos c).le) (W := W)
  simp only [joint_gap_ctxNorm_eq T e he, map_sum, map_smul]
  refine (norm_sum_le _ _).trans (le_of_eq (sum_congr rfl fun i _ => ?_))
  rw [norm_smul, Real.norm_of_nonneg (ha i)]

/-- Jensen's inequality for the square, for real weights summing to one. -/
theorem budget_sq_sum_le {ι : Type*} [Fintype ι] (a c : ι → ℝ) (ha : ∀ i, 0 ≤ a i)
    (hs : ∑ i, a i = 1) : (∑ i, a i * c i) ^ 2 ≤ ∑ i, a i * c i ^ 2 := by
  set m : ℝ := ∑ i, a i * c i with hm
  have h : ∀ i, a i * (c i - m) ^ 2 = a i * c i ^ 2 - 2 * m * (a i * c i) + m ^ 2 * a i := by
    intro i; ring
  have h0 : 0 ≤ ∑ i, a i * (c i - m) ^ 2 := sum_nonneg fun i _ => mul_nonneg (ha i) (sq_nonneg _)
  simp only [h, sum_add_distrib, sum_sub_distrib, ← mul_sum, hs] at h0
  nlinarith [h0]

/-- Jensen's inequality for the squared response norm of a weighted mean. -/
theorem budget_ctxNorm_sq_le {ι : Type*} [Fintype ι] (a : ι → ℝ) (ha : ∀ i, 0 ≤ a i)
    (hs : ∑ i, a i = 1) (f : ι → C → W) :
    T.ctxNorm (∑ i, a i • f i) ^ 2 ≤ ∑ i, a i * T.ctxNorm (f i) ^ 2 := by
  refine (pow_le_pow_left₀ (Real.sqrt_nonneg _) (budget_ctxNorm_sum_le T a ha f) 2).trans ?_
  exact budget_sq_sum_le a (fun i => T.ctxNorm (f i)) ha hs

end BudgetNeutral

/-! ### Proposition 666. Spectral budget of dependent donors -/

section Spectral
variable {X : Type u} [Fintype X] [DecidableEq X]

omit [DecidableEq X] in
/-- The response norm is nonnegative. -/
theorem spectral_ctxNorm_nonneg {C : Type u} [Fintype C]
    {V : Type v} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {W : Type w} [NormedAddCommGroup W] [InnerProductSpace ℝ W] (T : JointState X C V W)
    (f : C → W) : 0 ≤ T.ctxNorm f :=
  Real.sqrt_nonneg _

section SpectralHelpers
open scoped Matrix
local notation "⟪" x ", " y "⟫_ℝ" => @inner ℝ _ _ x y
variable {μ : X → ℝ} {S₀ : Type u} {S : X → S₀} {r : ℕ} (H : SemanticSpace μ S r)

/-- The complementary projector is symmetric. -/
theorem spectral_P_symm (x y : X) :
    complementProjector H x y = complementProjector H y x := by
  unfold complementProjector
  simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.of_apply]
  rw [joint_gap_kernel_symm H x y]
  by_cases h : x = y
  · subst h; ring
  · have h' : y ≠ x := fun e => h e.symm
    simp only [h, h', if_false]
    ring

/-- For a symmetric matrix the row-vector product equals the column-vector product. -/
theorem spectral_vecMul_eq (u : X → ℝ) :
    u ᵥ* complementProjector H = complementProjector H *ᵥ u := by
  funext y
  simp only [Matrix.vecMul, Matrix.mulVec, dotProduct]
  exact sum_congr rfl fun x _ => by rw [spectral_P_symm H x y, mul_comm]

/-- The coordinates of a centered family with vanishing projection are fixed by `P_⊥`. -/
theorem spectral_P_fix {V : Type v} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (hμ : ∀ x, 0 < μ x) (F : X → V) (hF0 : ∑ x, μ x • F x = 0)
    (hFc : ∀ j, ∑ y, (μ y * H.h j y) • F y = 0) (e : V) :
    complementProjector H *ᵥ (fun x => ⟪e, Real.sqrt (μ x) • F x⟫_ℝ) =
      fun x => ⟪e, Real.sqrt (μ x) • F x⟫_ℝ := by
  funext x
  have hs : ∀ y, Real.sqrt (μ y) * Real.sqrt (μ y) = μ y := fun y => Real.mul_self_sqrt (hμ y).le
  have h1 : ∑ y, μ y * ⟪e, F y⟫_ℝ = 0 := by
    have := congrArg (fun z => ⟪e, z⟫_ℝ) hF0
    simpa [inner_sum, real_inner_smul_right] using this
  have h2 : ∑ y, μ y * H.kernel x y * ⟪e, F y⟫_ℝ = 0 := by
    have h3 : ∀ j, ∑ y, μ y * H.h j y * ⟪e, F y⟫_ℝ = 0 := by
      intro j
      have := congrArg (fun z => ⟪e, z⟫_ℝ) (hFc j)
      simpa [inner_sum, real_inner_smul_right, mul_assoc] using this
    unfold SemanticSpace.kernel
    calc ∑ y, μ y * (∑ j, H.h j x * H.h j y) * ⟪e, F y⟫_ℝ
        = ∑ j, H.h j x * ∑ y, μ y * H.h j y * ⟪e, F y⟫_ℝ := by
          simp only [mul_sum, sum_mul]
          rw [sum_comm]
          exact sum_congr rfl fun j _ => sum_congr rfl fun y _ => by ring
      _ = 0 := by simp [h3]
  have hP : ∀ y, complementProjector H x y * ⟪e, Real.sqrt (μ y) • F y⟫_ℝ =
      (if x = y then ⟪e, Real.sqrt (μ y) • F y⟫_ℝ else 0) -
        Real.sqrt (μ x) * (μ y * ⟪e, F y⟫_ℝ + μ y * H.kernel x y * ⟪e, F y⟫_ℝ) := by
    intro y
    unfold complementProjector
    simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.of_apply, sub_mul, ite_mul, one_mul,
      zero_mul, real_inner_smul_right]
    linear_combination (-(Real.sqrt (μ x)) * (1 + H.kernel x y) * ⟪e, F y⟫_ℝ) * hs y
  show ∑ y, complementProjector H x y * ⟪e, Real.sqrt (μ y) • F y⟫_ℝ = _
  rw [sum_congr rfl fun y _ => hP y, sum_sub_distrib, ← mul_sum, sum_add_distrib, h1, h2]
  simp

/-- The scalar bound for vectors fixed by `P_⊥`. -/
theorem spectral_scalar_bound (lam : X → X → ℝ) (u : X → ℝ)
    (hu1 : complementProjector H *ᵥ u = u) (hu2 : u ᵥ* complementProjector H = u) :
    ∑ x, ∑ y, u x * weightedLaplacian μ lam x y * u y ≤
      spectralConstant H lam * ∑ x, u x ^ 2 := by
  set P := complementProjector H with hP
  set Lt := weightedLaplacian μ lam with hLt
  have hM : u ⬝ᵥ ((P * Lt * P) *ᵥ u) = ∑ x, ∑ y, u x * Lt x y * u y := by
    calc u ⬝ᵥ ((P * Lt * P) *ᵥ u) = u ⬝ᵥ (P *ᵥ (Lt *ᵥ (P *ᵥ u))) := by
            rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = (u ᵥ* P) ⬝ᵥ (Lt *ᵥ (P *ᵥ u)) := by rw [Matrix.dotProduct_mulVec]
      _ = u ⬝ᵥ (Lt *ᵥ u) := by rw [hu1, hu2]
      _ = _ := by
        simp only [dotProduct, Matrix.mulVec, mul_sum]
        exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring
  rw [← hM]
  set T := Matrix.toEuclideanCLM (𝕜 := ℝ) (P * Lt * P) with hT
  set uu : EuclideanSpace ℝ X := (WithLp.equiv 2 (X → ℝ)).symm u with huu
  have h1 : T uu = (WithLp.equiv 2 (X → ℝ)).symm ((P * Lt * P) *ᵥ u) := by
    simp [hT, huu, Matrix.mul_assoc]
  have h2 : ⟪uu, T uu⟫_ℝ = u ⬝ᵥ ((P * Lt * P) *ᵥ u) := by
    rw [h1]
    simp [PiLp.inner_apply, huu, dotProduct, mul_comm]
  have h3 : ‖uu‖ ^ 2 = ∑ x, u x ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    simp [huu]
  calc u ⬝ᵥ ((P * Lt * P) *ᵥ u) = ⟪uu, T uu⟫_ℝ := h2.symm
    _ ≤ ‖uu‖ * ‖T uu‖ := real_inner_le_norm _ _
    _ ≤ ‖uu‖ * (‖T‖ * ‖uu‖) := mul_le_mul_of_nonneg_left (T.le_opNorm uu) (norm_nonneg _)
    _ = ‖T‖ * ‖uu‖ ^ 2 := by ring
    _ = spectralConstant H lam * ∑ x, u x ^ 2 := by rw [h3]; rfl

end SpectralHelpers
section SpectralVector
open scoped Matrix
local notation "⟪" x ", " y "⟫_ℝ" => @inner ℝ _ _ x y

omit [DecidableEq X] in
/-- A quadratic-form bound on coordinates gives the bound on vector-valued families. -/
theorem spectral_vector_bound {V : Type v} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (N : Matrix X X ℝ) (κ : ℝ) (Pr : (X → ℝ) → Prop)
    (hN : ∀ u, Pr u → ∑ x, ∑ y, u x * N x y * u y ≤ κ * ∑ x, u x ^ 2)
    (v : X → V) (hv : ∀ e : V, Pr (fun x => ⟪e, v x⟫_ℝ)) :
    ∑ x, ∑ y, N x y * ⟪v x, v y⟫_ℝ ≤ κ * ∑ x, ‖v x‖ ^ 2 := by
  let K : Submodule ℝ V := Submodule.span ℝ (Set.range v)
  haveI : FiniteDimensional ℝ K := FiniteDimensional.span_of_finite ℝ (Set.finite_range v)
  let b := stdOrthonormalBasis ℝ K
  have hvK : ∀ x, v x ∈ K := fun x => Submodule.subset_span ⟨x, rfl⟩
  let a : Fin (Module.finrank ℝ K) → X → ℝ := fun i x => ⟪(b i : V), v x⟫_ℝ
  have hb : ∀ i, Pr (a i) := fun i => hv (b i : V)
  have hG : ∀ x y, ⟪v x, v y⟫_ℝ = ∑ i, a i x * a i y := by
    intro x y
    have h : ∑ i, ⟪v x, (b i : V)⟫_ℝ * ⟪(b i : V), v y⟫_ℝ = ⟪v x, v y⟫_ℝ :=
      b.sum_inner_mul_inner (⟨v x, hvK x⟩ : K) ⟨v y, hvK y⟩
    rw [← h]
    exact sum_congr rfl fun i _ => by simp only [a]; rw [real_inner_comm (b i : V) (v x)]
  have hn : ∀ x, ‖v x‖ ^ 2 = ∑ i, a i x ^ 2 := fun x => by
    rw [← real_inner_self_eq_norm_sq, hG]
    exact sum_congr rfl fun i _ => by ring
  calc ∑ x, ∑ y, N x y * ⟪v x, v y⟫_ℝ
      = ∑ x, ∑ y, ∑ i, N x y * (a i x * a i y) := by simp only [hG, mul_sum]
    _ = ∑ i, ∑ x, ∑ y, a i x * N x y * a i y := by
        refine ((sum_congr rfl fun x _ => sum_comm).trans sum_comm).trans ?_
        exact sum_congr rfl fun i _ => sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring
    _ ≤ ∑ i, κ * ∑ x, a i x ^ 2 := sum_le_sum fun i _ => hN _ (hb i)
    _ = κ * ∑ x, ‖v x‖ ^ 2 := by
        simp only [hn]
        rw [← mul_sum, sum_comm]

/-- The quadratic form of the Laplacian of pairs. -/
theorem spectral_pair_form {V : Type v} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (lam : X → X → ℝ) (F : X → V) :
    ∑ x, ∑ y, pairLaplacian lam x y * ⟪F x, F y⟫_ℝ = ∑ x, ∑ y, lam x y * ‖F x - F y‖ ^ 2 := by
  rw [joint_gap_pair_expand lam F]
  have e1 : ∑ x, ∑ y, pairLaplacian lam x y * ⟪F x, F y⟫_ℝ =
      ∑ x, (∑ z, lam x z) * ‖F x‖ ^ 2 + ∑ x, (∑ z, lam z x) * ‖F x‖ ^ 2 -
        (∑ x, ∑ y, lam x y * ⟪F x, F y⟫_ℝ + ∑ x, ∑ y, lam y x * ⟪F x, F y⟫_ℝ) := by
    simp only [pairLaplacian, Matrix.sub_apply, Matrix.diagonal_apply, Matrix.of_apply, sub_mul,
      add_mul, ite_mul, zero_mul, sum_sub_distrib, sum_add_distrib, sum_ite_eq, mem_univ, if_true,
      real_inner_self_eq_norm_sq]
  have e2 : ∑ x, ∑ y, lam y x * ⟪F x, F y⟫_ℝ = ∑ x, ∑ y, lam x y * ⟪F x, F y⟫_ℝ := by
    rw [sum_comm]
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by rw [real_inner_comm]
  linarith

/-- The Laplacian in weighted coordinates, entrywise. -/
theorem spectral_wL_apply {μ : X → ℝ} (lam : X → X → ℝ) (x y : X) :
    weightedLaplacian μ lam x y =
      (Real.sqrt (μ x))⁻¹ * pairLaplacian lam x y * (Real.sqrt (μ y))⁻¹ := by
  simp [weightedLaplacian, Matrix.diagonal_mul, Matrix.mul_diagonal]

/-- The quadratic form of a centered family orthogonal to `H` (for Proposition 666). -/
theorem spectral_form_le {μ : X → ℝ} (hμ : ∀ x, 0 < μ x) {S₀ : Type u} {S : X → S₀} {r : ℕ}
    (H : SemanticSpace μ S r) (lam : X → X → ℝ)
    {V : Type v} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (F : X → V)
    (hF0 : ∑ x, μ x • F x = 0) (hFH : H.proj F = 0) :
    ∑ x, ∑ y, lam x y * ‖F x - F y‖ ^ 2 ≤ spectralConstant H lam * rowNorm μ F ^ 2 := by
  have hFc : ∀ j, ∑ y, (μ y * H.h j y) • F y = 0 := fun j => by
    rw [← joint_gap_coef_proj H F j, hFH]; simp
  rw [← spectral_pair_form]
  have hv := spectral_vector_bound (weightedLaplacian μ lam) (spectralConstant H lam)
    (fun u => complementProjector H *ᵥ u = u ∧ u ᵥ* complementProjector H = u)
    (fun u hu => spectral_scalar_bound H lam u hu.1 hu.2)
    (fun x => Real.sqrt (μ x) • F x)
    (fun e => ⟨spectral_P_fix H hμ F hF0 hFc e, by
      rw [spectral_vecMul_eq]; exact spectral_P_fix H hμ F hF0 hFc e⟩)
  have e1 : ∀ x y, weightedLaplacian μ lam x y *
      ⟪Real.sqrt (μ x) • F x, Real.sqrt (μ y) • F y⟫_ℝ = pairLaplacian lam x y * ⟪F x, F y⟫_ℝ := by
    intro x y
    have hx : Real.sqrt (μ x) ≠ 0 := (Real.sqrt_pos.2 (hμ x)).ne'
    have hy : Real.sqrt (μ y) ≠ 0 := (Real.sqrt_pos.2 (hμ y)).ne'
    rw [spectral_wL_apply, real_inner_smul_left, real_inner_smul_right]
    field_simp
    ring
  have e2 : ∀ x, ‖Real.sqrt (μ x) • F x‖ ^ 2 = μ x * ‖F x‖ ^ 2 := fun x => by
    rw [norm_smul, mul_pow, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (hμ x).le]
  have e3 : rowNorm μ F ^ 2 = ∑ x, μ x * ‖F x‖ ^ 2 :=
    Real.sq_sqrt (sum_nonneg fun x _ => mul_nonneg (hμ x).le (sq_nonneg _))
  simp only [e1, e2] at hv
  rw [e3]
  exact hv

end SpectralVector

/-! ### Proposition 667. Assembly from several donors -/

section AssemblyHelpers
variable {Block : Type u} [Fintype Block] {V : Block → Type v}
    [∀ e, NormedAddCommGroup (V e)] [∀ e, InnerProductSpace ℝ (V e)] {C : Type u} [Fintype C]
    {W : Type w} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

/-- Regrouping of a sum over assemblies by the pair (recipient, donor). -/
theorem assembly_pairMeasure_sum (A : Assembly X Block) (e : Block) (f : X → X → ℝ) :
    ∑ x, ∑ y, A.pairMeasure e x y * f x y =
      ∑ h, A.weight h * f (A.recipient h e) (A.donor h) := by
  have key : ∀ (a b : X) (c : X → X → ℝ),
      ∑ x, ∑ y, (if a = x ∧ b = y then c x y else 0) = c a b := by
    intro a b c
    rw [Finset.sum_eq_single a]
    · simp
    · intro x _ hx
      simp [Ne.symm hx]
    · intro h
      exact absurd (mem_univ a) h
  calc ∑ x, ∑ y, A.pairMeasure e x y * f x y
      = ∑ x, ∑ y, ∑ h, (if A.recipient h e = x ∧ A.donor h = y then A.weight h * f x y else 0) := by
        refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
        unfold Assembly.pairMeasure
        rw [sum_mul, sum_filter]
    _ = ∑ h, ∑ x, ∑ y,
          (if A.recipient h e = x ∧ A.donor h = y then A.weight h * f x y else 0) :=
        (sum_congr rfl fun x _ => sum_comm).trans sum_comm
    _ = ∑ h, A.weight h * f (A.recipient h e) (A.donor h) := by
        refine sum_congr rfl fun h _ => ?_
        exact key (A.recipient h e) (A.donor h) (fun x y => A.weight h * f x y)

/-- The squared norm in a direct sum. -/
theorem assembly_norm_sq (u : PiLp 2 V) : ‖u‖ ^ 2 = ∑ e, ‖u e‖ ^ 2 :=
  PiLp.norm_sq_eq_of_L2 V u

/-- The squared root-mean-square norm of a direct sum is the sum over the blocks. -/
theorem assembly_rowNorm_sq {μ : X → ℝ} (hμ : ∀ x, 0 ≤ μ x) (F : X → PiLp 2 V) :
    rowNorm μ F ^ 2 = ∑ e, rowNorm μ (fun x => F x e) ^ 2 := by
  have h1 : rowNorm μ F ^ 2 = ∑ x, μ x * ‖F x‖ ^ 2 :=
    Real.sq_sqrt (sum_nonneg fun x _ => mul_nonneg (hμ x) (sq_nonneg _))
  have h2 : ∀ e, rowNorm μ (fun x => F x e) ^ 2 = ∑ x, μ x * ‖F x e‖ ^ 2 := fun e =>
    Real.sq_sqrt (sum_nonneg fun x _ => mul_nonneg (hμ x) (sq_nonneg _))
  simp only [h1, h2, assembly_norm_sq, mul_sum]
  exact sum_comm

section Blocks
variable (T : JointState X C (PiLp 2 V) W)

/-- The block `e` of the residual is centered. -/
theorem assembly_R_center (e : Block) : ∑ x, T.μ x • T.R x e = 0 := by
  have h := congrArg (PiLp.proj (𝕜 := ℝ) 2 V e) (joint_gap_R_center T)
  rw [map_sum, map_zero] at h
  refine Eq.trans (sum_congr rfl fun x _ => ?_) h
  exact (map_smul (PiLp.proj (𝕜 := ℝ) 2 V e) (T.μ x) (T.R x)).symm

/-- The coefficients of the block `e` of the residual vanish. -/
theorem assembly_R_coef (e : Block) (j : Fin T.r) :
    ∑ y, (T.μ y * T.H.h j y) • T.R y e = 0 := by
  have h := congrArg (PiLp.proj (𝕜 := ℝ) 2 V e) (joint_gap_R_coef T j)
  rw [map_sum, map_zero] at h
  refine Eq.trans (sum_congr rfl fun x _ => ?_) h
  exact (map_smul (PiLp.proj (𝕜 := ℝ) 2 V e) (T.μ x * T.H.h j x) (T.R x)).symm

/-- `P_H` kills the block `e` of the residual. -/
theorem assembly_R_proj (e : Block) : T.H.proj (fun x => T.R x e) = 0 := by
  funext x
  simp [SemanticSpace.proj, assembly_R_coef T e]

/-- The distance from the assembled residual to the donor residual, block by block. -/
theorem assembly_residual_sq (A : Assembly X Block) (h : A.Idx) :
    ‖A.residual T h - T.R (A.donor h)‖ ^ 2 =
      ∑ e, ‖T.R (A.recipient h e) e - T.R (A.donor h) e‖ ^ 2 := by
  rw [assembly_norm_sq]
  exact sum_congr rfl fun e _ => rfl

/-- The weighted sum over the assemblies is the sum over blocks of the pair forms. -/
theorem assembly_quadratic_sum (A : Assembly X Block) :
    ∑ h, A.weight h * ‖A.residual T h - T.R (A.donor h)‖ ^ 2 =
      ∑ e, ∑ x, ∑ y, A.pairMeasure e x y * ‖T.R x e - T.R y e‖ ^ 2 := by
  simp only [assembly_residual_sq, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun e _ => ?_
  exact (assembly_pairMeasure_sum A e (fun x y => ‖T.R x e - T.R y e‖ ^ 2)).symm

end Blocks
end AssemblyHelpers

/-- Minkowski's inequality for weighted sums of squares of nonnegative sequences. -/
theorem assembly_minkowski {ι : Type u} [Fintype ι] (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (a b c : ι → ℝ) (hc0 : ∀ i, 0 ≤ c i) (hc : ∀ i, c i ≤ a i + b i) :
    Real.sqrt (∑ i, w i * c i ^ 2) ≤
      Real.sqrt (∑ i, w i * a i ^ 2) + Real.sqrt (∑ i, w i * b i ^ 2) := by
  have hr : ∀ p : ι → ℝ, rowNorm w p = Real.sqrt (∑ i, w i * p i ^ 2) := fun p => by
    unfold rowNorm
    simp [Real.norm_eq_abs, sq_abs]
  calc Real.sqrt (∑ i, w i * c i ^ 2)
      ≤ Real.sqrt (∑ i, w i * (a i + b i) ^ 2) :=
        Real.sqrt_le_sqrt (sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hc0 i) (hc i) 2) (hw i))
    _ = rowNorm w (fun i => a i + b i) := (hr _).symm
    _ ≤ rowNorm w a + rowNorm w b := joint_gap_rowNorm_add_le hw a b
    _ = Real.sqrt (∑ i, w i * a i ^ 2) + Real.sqrt (∑ i, w i * b i ^ 2) := by rw [hr, hr]

end Spectral
end
end LTIntRelease.LTInt.Ch6
