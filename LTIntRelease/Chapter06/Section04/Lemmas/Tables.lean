/- Auxiliary lemmas on weighted tables: the projection onto a space of centered functions of the value,
the centering over the contexts, the root-mean-square norm and the scalar product. They are not
statements of the paper. -/
import LTIntRelease.Chapter06.Section04.Definitions

namespace LTIntRelease.LTInt.Ch6
open Finset
noncomputable section
universe u v w

/-! ### Theorem 664. Joint economic gap -/

section JointGap
local notation "⟪" x ", " y "⟫_ℝ" => @inner ℝ _ _ x y

/-- The inner product of two weighted sums of vectors. -/
theorem joint_gap_inner_sums {ι κ : Type*} [Fintype ι] [Fintype κ]
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (a : ι → ℝ) (b : κ → ℝ) (A : ι → F) (B : κ → F) :
    ⟪∑ x, a x • A x, ∑ y, b y • B y⟫_ℝ = ∑ x, ∑ y, a x * b y * ⟪A x, B y⟫_ℝ := by
  rw [sum_inner]
  refine sum_congr rfl fun x _ => ?_
  rw [inner_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [real_inner_smul_left, real_inner_smul_right]
  ring

/-- The inner product of a weighted sum of vectors with a vector. -/
theorem joint_gap_inner_coef {ι : Type*} [Fintype ι]
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (a : ι → ℝ) (A : ι → F) (v : F) :
    ⟪∑ x, a x • A x, v⟫_ℝ = ∑ x, a x * ⟪A x, v⟫_ℝ := by
  rw [sum_inner]
  exact sum_congr rfl fun x _ => real_inner_smul_left _ _ _

/-- Expansion of a weighted sum of squared differences. -/
theorem joint_gap_pair_expand {X : Type u} [Fintype X]
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (w : X → X → ℝ) (A : X → F) :
    ∑ x, ∑ y, w x y * ‖A x - A y‖ ^ 2 =
      ∑ x, (∑ y, w x y) * ‖A x‖ ^ 2 + ∑ y, (∑ x, w x y) * ‖A y‖ ^ 2 -
        2 * ∑ x, ∑ y, w x y * ⟪A x, A y⟫_ℝ := by
  have h : ∀ x y, w x y * ‖A x - A y‖ ^ 2 =
      w x y * ‖A x‖ ^ 2 + w x y * ‖A y‖ ^ 2 - 2 * (w x y * ⟪A x, A y⟫_ℝ) := by
    intro x y; rw [norm_sub_sq_real]; ring
  have h1 : ∑ x, (∑ y, w x y) * ‖A x‖ ^ 2 = ∑ x, ∑ y, w x y * ‖A x‖ ^ 2 := by
    simp only [sum_mul]
  have h2 : ∑ y, (∑ x, w x y) * ‖A y‖ ^ 2 = ∑ x, ∑ y, w x y * ‖A y‖ ^ 2 := by
    simp only [sum_mul]; exact sum_comm
  have h3 : 2 * ∑ x, ∑ y, w x y * ⟪A x, A y⟫_ℝ = ∑ x, ∑ y, 2 * (w x y * ⟪A x, A y⟫_ℝ) := by
    simp only [mul_sum]
  rw [h1, h2, h3, ← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun x _ => ?_
  rw [← sum_add_distrib, ← sum_sub_distrib]
  exact sum_congr rfl fun y _ => h x y

section WithSpace
variable {X : Type u} [Fintype X] {μ : X → ℝ} {S₀ : Type u} {S : X → S₀} {r : ℕ}
  (H : SemanticSpace μ S r)

/-- The kernel is symmetric. -/
theorem joint_gap_kernel_symm (x y : X) : H.kernel x y = H.kernel y x := by
  unfold SemanticSpace.kernel
  exact sum_congr rfl fun j _ => mul_comm _ _

/-- The kernel integrates to zero in its second argument. -/
theorem joint_gap_kernel_sum (x : X) : ∑ y, μ y * H.kernel x y = 0 := by
  unfold SemanticSpace.kernel
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_eq_zero fun j _ => ?_
  calc ∑ y, μ y * (H.h j x * H.h j y) = H.h j x * ∑ y, μ y * H.h j y := by
        rw [mul_sum]; exact sum_congr rfl fun y _ => by ring
    _ = 0 := by rw [H.centered j, mul_zero]

/-- The kernel integrates to zero in its first argument. -/
theorem joint_gap_kernel_sum' (y : X) : ∑ x, μ x * H.kernel x y = 0 := by
  rw [← joint_gap_kernel_sum H y]
  exact sum_congr rfl fun x _ => by rw [joint_gap_kernel_symm H x y]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Orthonormality of `h_j` in the weighted sense. -/
theorem joint_gap_orth_sum (c : Fin r → E) :
    ∑ x, μ x * ‖∑ j, H.h j x • c j‖ ^ 2 = ∑ j, ‖c j‖ ^ 2 := by
  have h1 : ∀ x, μ x * ‖∑ j, H.h j x • c j‖ ^ 2 =
      ∑ i, ∑ j, (μ x * (H.h i x * H.h j x)) * ⟪c i, c j⟫_ℝ := by
    intro x
    rw [← real_inner_self_eq_norm_sq, joint_gap_inner_sums, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun j _ => by ring
  rw [sum_congr rfl fun x _ => h1 x, sum_comm]
  have h2 : ∀ i, ∑ x, ∑ j, (μ x * (H.h i x * H.h j x)) * ⟪c i, c j⟫_ℝ = ‖c i‖ ^ 2 := by
    intro i
    rw [sum_comm]
    have : ∀ j, ∑ x, (μ x * (H.h i x * H.h j x)) * ⟪c i, c j⟫_ℝ =
        (if i = j then 1 else 0) * ⟪c i, c j⟫_ℝ := by
      intro j; rw [← sum_mul, H.orthonormal]
    simp only [this, ite_mul, one_mul, zero_mul, sum_ite_eq, mem_univ, if_true,
      real_inner_self_eq_norm_sq]
  exact sum_congr rfl fun i _ => h2 i

/-- The squared norm of the projection is the sum of squared coefficients. -/
theorem joint_gap_proj_sq (A : X → E) :
    ∑ x, μ x * ‖H.proj A x‖ ^ 2 = ∑ j, ‖∑ y, (μ y * H.h j y) • A y‖ ^ 2 :=
  joint_gap_orth_sum H (fun j => ∑ y, (μ y * H.h j y) • A y)

/-- The pairing of a table with its projection. -/
theorem joint_gap_inner_proj (A : X → E) :
    ∑ x, μ x * ⟪A x, H.proj A x⟫_ℝ = ∑ j, ‖∑ y, (μ y * H.h j y) • A y‖ ^ 2 := by
  have h1 : ∀ x, μ x * ⟪A x, H.proj A x⟫_ℝ =
      ∑ j, (μ x * H.h j x) * ⟪A x, ∑ y, (μ y * H.h j y) • A y⟫_ℝ := by
    intro x
    show μ x * ⟪A x, ∑ j, H.h j x • ∑ y, (μ y * H.h j y) • A y⟫_ℝ = _
    rw [inner_sum, mul_sum]
    exact sum_congr rfl fun j _ => by rw [real_inner_smul_right]; ring
  rw [sum_congr rfl fun x _ => h1 x, sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [← real_inner_self_eq_norm_sq, ← joint_gap_inner_coef (fun x => μ x * H.h j x) A]

/-- Bessel's inequality for the weighted coefficients. -/
theorem joint_gap_bessel (hμ : ∀ x, 0 ≤ μ x) (A : X → E) :
    ∑ j, ‖∑ y, (μ y * H.h j y) • A y‖ ^ 2 ≤ ∑ x, μ x * ‖A x‖ ^ 2 := by
  have h0 : 0 ≤ ∑ x, μ x * ‖A x - H.proj A x‖ ^ 2 :=
    sum_nonneg fun x _ => mul_nonneg (hμ x) (sq_nonneg _)
  have h1 : ∑ x, μ x * ‖A x - H.proj A x‖ ^ 2 =
      ∑ x, μ x * ‖A x‖ ^ 2 - 2 * ∑ x, μ x * ⟪A x, H.proj A x⟫_ℝ +
        ∑ x, μ x * ‖H.proj A x‖ ^ 2 := by
    rw [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    rw [norm_sub_sq_real]; ring
  rw [joint_gap_inner_proj, joint_gap_proj_sq] at h1
  linarith

/-- The kernel form of a table is the sum of squared coefficients. -/
theorem joint_gap_kernel_form (A : X → E) :
    ∑ x, ∑ y, μ x * μ y * H.kernel x y * ⟪A x, A y⟫_ℝ =
      ∑ j, ‖∑ y, (μ y * H.h j y) • A y‖ ^ 2 := by
  have h1 : ∀ j, ‖∑ y, (μ y * H.h j y) • A y‖ ^ 2 =
      ∑ x, ∑ y, (μ x * H.h j x) * (μ y * H.h j y) * ⟪A x, A y⟫_ℝ := by
    intro j; rw [← real_inner_self_eq_norm_sq, joint_gap_inner_sums]
  calc ∑ x, ∑ y, μ x * μ y * H.kernel x y * ⟪A x, A y⟫_ℝ
      = ∑ x, ∑ y, ∑ j, (μ x * H.h j x) * (μ y * H.h j y) * ⟪A x, A y⟫_ℝ := by
        refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
        unfold SemanticSpace.kernel
        rw [mul_sum, sum_mul]
        exact sum_congr rfl fun j _ => by ring
    _ = ∑ j, ∑ x, ∑ y, (μ x * H.h j x) * (μ y * H.h j y) * ⟪A x, A y⟫_ℝ :=
        (sum_congr rfl fun x _ => sum_comm).trans sum_comm
    _ = _ := sum_congr rfl fun j _ => (h1 j).symm

/-- The kernel-weighted sum of squared differences. -/
theorem joint_gap_kernel_pair {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (A : X → F) :
    ∑ x, ∑ y, μ x * μ y * H.kernel x y * ‖A x - A y‖ ^ 2 =
      -(2 * ∑ j, ‖∑ y, (μ y * H.h j y) • A y‖ ^ 2) := by
  have h0 : ∀ x, ∑ y, μ x * μ y * H.kernel x y = 0 := fun x => by
    rw [← mul_zero (μ x), ← joint_gap_kernel_sum H x, mul_sum]
    exact sum_congr rfl fun y _ => by ring
  have h0' : ∀ y, ∑ x, μ x * μ y * H.kernel x y = 0 := fun y => by
    rw [← mul_zero (μ y), ← joint_gap_kernel_sum' H y, mul_sum]
    exact sum_congr rfl fun x _ => by ring
  refine Eq.trans (joint_gap_pair_expand (fun x y => μ x * μ y * H.kernel x y) A) ?_
  simp only [h0, h0', zero_mul, sum_const_zero, zero_add]
  have := joint_gap_kernel_form H A
  linarith

/-- The `μ`-weighted sum of squared differences of a centered table. -/
theorem joint_gap_pair_mu {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (hsum : ∑ x, μ x = 1) (A : X → F) (hA0 : ∑ x, μ x • A x = 0) :
    ∑ x, ∑ y, μ x * μ y * ‖A x - A y‖ ^ 2 = 2 * ∑ x, μ x * ‖A x‖ ^ 2 := by
  refine Eq.trans (joint_gap_pair_expand (fun x y => μ x * μ y) A) ?_
  have h1 : ∀ x, ∑ y, μ x * μ y = μ x := fun x => by rw [← mul_sum, hsum, mul_one]
  have h2 : ∀ y, ∑ x, μ x * μ y = μ y := fun y => by rw [← sum_mul, hsum, one_mul]
  have h3 : ∑ x, ∑ y, μ x * μ y * ⟪A x, A y⟫_ℝ = 0 := by
    rw [← joint_gap_inner_sums, hA0]; simp
  simp only [h1, h2, h3]
  ring

/-- Subtracting the mean does not change the coefficients. -/
theorem joint_gap_coef_sub_const {M : Type*} [AddCommGroup M] [Module ℝ M] (A : X → M) (m : M)
    (j : Fin r) :
    ∑ y, (μ y * H.h j y) • (A y - m) = ∑ y, (μ y * H.h j y) • A y := by
  simp only [smul_sub, sum_sub_distrib, ← sum_smul]
  rw [H.centered j, zero_smul, sub_zero]

/-- The core estimate for a centered table. -/
theorem joint_gap_core_centered {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (hμ : ∀ x, 0 ≤ μ x) (hsum : ∑ x, μ x = 1)
    (A : X → E) (Rr : X → V) (L : ℝ)
    (hRc : ∀ j, ∑ y, (μ y * H.h j y) • Rr y = 0) (hR0 : ∑ x, μ x • Rr x = 0)
    (hA0 : ∑ x, μ x • A x = 0)
    (hA : ∀ x x', ‖A x - A x'‖ ≤ L * ‖Rr x - Rr x'‖) :
    (1 + H.offDiagonal) * ∑ j, ‖∑ y, (μ y * H.h j y) • A y‖ ^ 2 ≤
      H.offDiagonal * (L ^ 2 * ∑ x, μ x * ‖Rr x‖ ^ 2) := by
  have hM0 : 0 ≤ H.offDiagonal := le_max_left _ _
  have hk : ∀ x y, x ≠ y → H.kernel x y ≤ H.offDiagonal := by
    intro x y hxy
    unfold SemanticSpace.offDiagonal
    exact le_max_of_le_right (le_ciSup
      (f := fun p : {p : X × X // p.1 ≠ p.2} => H.kernel p.1.1 p.1.2)
      (Set.finite_range _).bddAbove ⟨(x, y), hxy⟩)
  set N := ∑ j, ‖∑ y, (μ y * H.h j y) • A y‖ ^ 2 with hN
  set M := H.offDiagonal with hM
  have hs : ∀ x y, 0 ≤ L ^ 2 * ‖Rr x - Rr y‖ ^ 2 - ‖A x - A y‖ ^ 2 := by
    intro x y
    have := pow_le_pow_left₀ (norm_nonneg _) (hA x y) 2
    rw [mul_pow] at this
    linarith
  have hNR : ∑ j, ‖∑ y, (μ y * H.h j y) • Rr y‖ ^ 2 = 0 := by
    simp [hRc]
  -- the two weighted sums
  have e1 : ∑ x, ∑ y, μ x * μ y * H.kernel x y *
      (L ^ 2 * ‖Rr x - Rr y‖ ^ 2 - ‖A x - A y‖ ^ 2) = 2 * N := by
    have : ∀ x y, μ x * μ y * H.kernel x y * (L ^ 2 * ‖Rr x - Rr y‖ ^ 2 - ‖A x - A y‖ ^ 2) =
        L ^ 2 * (μ x * μ y * H.kernel x y * ‖Rr x - Rr y‖ ^ 2) -
          μ x * μ y * H.kernel x y * ‖A x - A y‖ ^ 2 := fun x y => by ring
    simp only [this, sum_sub_distrib, ← mul_sum]
    rw [joint_gap_kernel_pair H Rr, joint_gap_kernel_pair H A, hNR]
    ring
  have e2 : ∑ x, ∑ y, μ x * μ y * (L ^ 2 * ‖Rr x - Rr y‖ ^ 2 - ‖A x - A y‖ ^ 2) =
      2 * (L ^ 2 * ∑ x, μ x * ‖Rr x‖ ^ 2) - 2 * ∑ x, μ x * ‖A x‖ ^ 2 := by
    have : ∀ x y, μ x * μ y * (L ^ 2 * ‖Rr x - Rr y‖ ^ 2 - ‖A x - A y‖ ^ 2) =
        L ^ 2 * (μ x * μ y * ‖Rr x - Rr y‖ ^ 2) - μ x * μ y * ‖A x - A y‖ ^ 2 :=
      fun x y => by ring
    simp only [this, sum_sub_distrib, ← mul_sum]
    rw [joint_gap_pair_mu hsum Rr hR0, joint_gap_pair_mu hsum A hA0]
    ring
  have hle : ∑ x, ∑ y, μ x * μ y * H.kernel x y *
      (L ^ 2 * ‖Rr x - Rr y‖ ^ 2 - ‖A x - A y‖ ^ 2) ≤
      M * ∑ x, ∑ y, μ x * μ y * (L ^ 2 * ‖Rr x - Rr y‖ ^ 2 - ‖A x - A y‖ ^ 2) := by
    rw [mul_sum]
    refine sum_le_sum fun x _ => ?_
    rw [mul_sum]
    refine sum_le_sum fun y _ => ?_
    by_cases hxy : x = y
    · subst hxy; simp
    · have h1 := hk x y hxy
      have h2 := mul_nonneg (mul_nonneg (mul_nonneg (hμ x) (hμ y)) (sub_nonneg.2 h1)) (hs x y)
      nlinarith [h2]
  have hb := joint_gap_bessel H hμ A
  rw [e1, e2] at hle
  have := mul_le_mul_of_nonneg_left hb hM0
  nlinarith [this]

/-- The core estimate. -/
theorem joint_gap_core {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (hμ : ∀ x, 0 ≤ μ x) (hsum : ∑ x, μ x = 1)
    (A : X → E) (Rr : X → V) (L : ℝ)
    (hRc : ∀ j, ∑ y, (μ y * H.h j y) • Rr y = 0) (hR0 : ∑ x, μ x • Rr x = 0)
    (hA : ∀ x x', ‖A x - A x'‖ ≤ L * ‖Rr x - Rr x'‖) :
    (1 + H.offDiagonal) * ∑ j, ‖∑ y, (μ y * H.h j y) • A y‖ ^ 2 ≤
      H.offDiagonal * (L ^ 2 * ∑ x, μ x * ‖Rr x‖ ^ 2) := by
  set m : E := ∑ x, μ x • A x with hm
  have h := joint_gap_core_centered H hμ hsum (fun x => A x - m) Rr L hRc hR0
    (by simp only [smul_sub, sum_sub_distrib, ← sum_smul, hsum, one_smul]; exact sub_self _)
    (fun x x' => by rw [sub_sub_sub_cancel_right]; exact hA x x')
  simpa only [joint_gap_coef_sub_const H A m] using h

/-- The bound on the projection of a family of values with small differences. -/
theorem joint_gap_proj_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (hμ : ∀ x, 0 ≤ μ x) (hsum : ∑ x, μ x = 1)
    (A : X → E) (Rr : X → V) (L : ℝ) (hL : 0 ≤ L)
    (hRc : ∀ j, ∑ y, (μ y * H.h j y) • Rr y = 0) (hR0 : ∑ x, μ x • Rr x = 0)
    (hA : ∀ x x', ‖A x - A x'‖ ≤ L * ‖Rr x - Rr x'‖) :
    Real.sqrt (∑ x, μ x * ‖H.proj A x‖ ^ 2) ≤ H.α * L * rowNorm μ Rr := by
  rw [joint_gap_proj_sq]
  have h := joint_gap_core H hμ hsum A Rr L hRc hR0 hA
  have hM0 : 0 ≤ H.offDiagonal := le_max_left _ _
  have hS : 0 ≤ ∑ x, μ x * ‖Rr x‖ ^ 2 := sum_nonneg fun x _ => mul_nonneg (hμ x) (sq_nonneg _)
  rw [Real.sqrt_le_iff]
  refine ⟨mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hL) (Real.sqrt_nonneg _), ?_⟩
  have e : (H.α * L * rowNorm μ Rr) ^ 2 =
      H.offDiagonal / (1 + H.offDiagonal) * (L ^ 2 * ∑ x, μ x * ‖Rr x‖ ^ 2) := by
    unfold SemanticSpace.α rowNorm
    rw [mul_pow, mul_pow, Real.sq_sqrt (div_nonneg hM0 (by linarith)), Real.sq_sqrt hS]
    ring
  rw [e, div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
  linarith

end WithSpace

/-- The semantic constant `α` lies in `[0, 1)`. -/
theorem alpha_lt_one {X : Type u} [Fintype X] {μ : X → ℝ} {S₀ : Type u} {S : X → S₀} {r : ℕ}
    (H : SemanticSpace μ S r) : 0 ≤ H.α ∧ H.α < 1 := by
  have hM : 0 ≤ H.offDiagonal := le_max_left _ _
  refine ⟨Real.sqrt_nonneg _, ?_⟩
  unfold SemanticSpace.α
  rw [Real.sqrt_lt' one_pos, one_pow, div_lt_one (by linarith)]
  linarith

end JointGap
section JointGapTables
variable {X : Type u} [Fintype X] {μ : X → ℝ} {S₀ : Type u} {S : X → S₀} {r : ℕ}
  (H : SemanticSpace μ S r)

/-- The projection reproduces the coefficients. -/
theorem joint_gap_coef_proj {M : Type*} [AddCommGroup M] [Module ℝ M] (A : X → M) (j : Fin r) :
    ∑ y, (μ y * H.h j y) • H.proj A y = ∑ y, (μ y * H.h j y) • A y := by
  have key : ∀ (c : Fin r → M), ∑ y, (μ y * H.h j y) • ∑ i, H.h i y • c i = c j := by
    intro c
    simp only [smul_sum, smul_smul]
    rw [sum_comm]
    have : ∀ i, ∑ y, (μ y * H.h j y * H.h i y) • c i = (if j = i then (1 : ℝ) else 0) • c i := by
      intro i
      rw [← sum_smul, ← H.orthonormal j i]
      congr 1
      exact sum_congr rfl fun y _ => by ring
    simp only [this, ite_smul, one_smul, zero_smul, sum_ite_eq, mem_univ, if_true]
  exact key (fun i => ∑ z, (μ z * H.h i z) • A z)

/-- The projection of a table is centered. -/
theorem joint_gap_center_proj {M : Type*} [AddCommGroup M] [Module ℝ M] (A : X → M) :
    ∑ x, μ x • H.proj A x = 0 := by
  have key : ∀ (c : Fin r → M), ∑ x, μ x • ∑ j, H.h j x • c j = 0 := by
    intro c
    simp only [smul_sum, smul_smul]
    rw [sum_comm]
    refine sum_eq_zero fun j _ => ?_
    rw [← sum_smul, H.centered j, zero_smul]
  exact key (fun i => ∑ z, (μ z * H.h i z) • A z)

/-- The projection is additive. -/
theorem joint_gap_proj_add {M : Type*} [AddCommGroup M] [Module ℝ M] (A B : X → M) (x : X) :
    H.proj (A + B) x = H.proj A x + H.proj B x := by
  simp [SemanticSpace.proj, smul_add, sum_add_distrib]

/-- The root-mean-square norm through the Euclidean norm. -/
theorem joint_gap_rowNorm_eq {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (hμ : ∀ x, 0 ≤ μ x) (A : X → V) :
    rowNorm μ A = ‖((WithLp.equiv 2 (X → V)).symm (fun x => Real.sqrt (μ x) • A x) :
      PiLp 2 (fun _ : X => V))‖ := by
  rw [PiLp.norm_eq_of_L2]
  unfold rowNorm
  congr 1
  refine sum_congr rfl fun x _ => ?_
  simp [norm_smul, mul_pow, Real.sq_sqrt (hμ x)]

/-- The root-mean-square norm of a table is subadditive. -/
theorem joint_gap_rowNorm_add_le {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (hμ : ∀ x, 0 ≤ μ x) (A B : X → V) :
    rowNorm μ (fun x => A x + B x) ≤ rowNorm μ A + rowNorm μ B := by
  rw [joint_gap_rowNorm_eq hμ (fun x => A x + B x), joint_gap_rowNorm_eq hμ A,
    joint_gap_rowNorm_eq hμ B]
  have : ((WithLp.equiv 2 (X → V)).symm (fun x => Real.sqrt (μ x) • (A x + B x)) :
        PiLp 2 (fun _ : X => V)) =
      (WithLp.equiv 2 (X → V)).symm (fun x => Real.sqrt (μ x) • A x) +
      (WithLp.equiv 2 (X → V)).symm (fun x => Real.sqrt (μ x) • B x) := by
    refine PiLp.ext fun x => ?_
    show Real.sqrt (μ x) • (A x + B x) = Real.sqrt (μ x) • A x + Real.sqrt (μ x) • B x
    rw [smul_add]
  rw [this]
  exact norm_add_le _ _

section Ctx
variable {C : Type u} [Fintype C] {W : Type w} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

/-- The contextual projection is additive. -/
theorem joint_gap_Q_add (ν : C → ℝ) (Z Z' : X → C → W) :
    H.Q ν (Z + Z') = H.Q ν Z + H.Q ν Z' := by
  funext x c
  simp only [SemanticSpace.Q, joint_gap_proj_add, Pi.add_apply, smul_add, sum_add_distrib]
  abel

/-- Centering in the contexts does not increase the weighted second moment. -/
theorem joint_gap_center_le (ν : C → ℝ) (hν1 : ∑ c, ν c = 1) (p : C → W) :
    ∑ c, ν c * ‖p c - ∑ c', ν c' • p c'‖ ^ 2 ≤ ∑ c, ν c * ‖p c‖ ^ 2 := by
  set m : W := ∑ c', ν c' • p c' with hm
  have h : ∀ c, ν c * ‖p c - m‖ ^ 2 =
      ν c * ‖p c‖ ^ 2 - 2 * @inner ℝ _ _ (ν c • p c) m + ν c * ‖m‖ ^ 2 := by
    intro c; rw [norm_sub_sq_real, real_inner_smul_left]; ring
  have h2 : ∑ c, ν c * ‖p c - m‖ ^ 2 =
      ∑ c, ν c * ‖p c‖ ^ 2 - 2 * @inner ℝ _ _ m m + ‖m‖ ^ 2 := by
    simp only [h, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_inner, ← sum_mul, hν1,
      one_mul]
    rfl
  rw [h2, real_inner_self_eq_norm_sq]
  nlinarith [sq_nonneg ‖m‖]

variable (hμ : ∀ x, 0 ≤ μ x) (ν : C → ℝ) (hν0 : ∀ c, 0 ≤ ν c)

include hμ in
/-- The contextual centering is a contraction. -/
theorem joint_gap_Q_le_proj (hν1 : ∑ c, ν c = 1) (Z : X → C → W) :
    tableNorm μ ν (H.Q ν Z) ≤ tableNorm μ ν (H.proj Z) := by
  unfold tableNorm
  apply Real.sqrt_le_sqrt
  refine sum_le_sum fun x _ => ?_
  have h1 : ∀ (F : C → W), ∑ c, μ x * ν c * ‖F c‖ ^ 2 = μ x * ∑ c, ν c * ‖F c‖ ^ 2 := by
    intro F; rw [mul_sum]; exact sum_congr rfl fun c _ => by ring
  rw [h1, h1]
  exact mul_le_mul_of_nonneg_left (joint_gap_center_le ν hν1 (H.proj Z x)) (hμ x)

/-- The isometric linear embedding of the `ν`-weighted contexts into a Euclidean space. -/
theorem joint_gap_lift (hν : ∀ c, 0 ≤ ν c) :
    ∃ ι : (C → W) →ₗ[ℝ] PiLp 2 (fun _ : C => W),
      ∀ f, ‖ι f‖ ^ 2 = ∑ c, ν c * ‖f c‖ ^ 2 := by
  refine ⟨{ toFun := fun f => (WithLp.equiv 2 (C → W)).symm (fun c => Real.sqrt (ν c) • f c)
            map_add' := fun f g => ?_
            map_smul' := fun a f => ?_ }, fun f => ?_⟩
  · refine PiLp.ext fun c => ?_
    show Real.sqrt (ν c) • (f c + g c) = Real.sqrt (ν c) • f c + Real.sqrt (ν c) • g c
    rw [smul_add]
  · refine PiLp.ext fun c => ?_
    show Real.sqrt (ν c) • (a • f c) = a • (Real.sqrt (ν c) • f c)
    rw [smul_comm]
  · rw [PiLp.norm_sq_eq_of_L2]
    refine sum_congr rfl fun c _ => ?_
    simp [norm_smul, mul_pow, Real.sq_sqrt (hν c)]

/-- The norm of a table through the embedding. -/
theorem joint_gap_tableNorm_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ι : (C → W) →ₗ[ℝ] E) (hι : ∀ f, ‖ι f‖ ^ 2 = ∑ c, ν c * ‖f c‖ ^ 2) (Z : X → C → W) :
    tableNorm μ ν Z = rowNorm μ (fun x => ι (Z x)) := by
  unfold tableNorm rowNorm
  congr 1
  refine sum_congr rfl fun x _ => ?_
  rw [hι, mul_sum]
  exact sum_congr rfl fun c _ => by ring

omit [Fintype C] in
/-- The embedding commutes with the projection. -/
theorem joint_gap_lift_proj {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ι : (C → W) →ₗ[ℝ] E) (A : X → C → W) (x : X) :
    ι (H.proj A x) = H.proj (fun y => ι (A y)) x := by
  simp [SemanticSpace.proj, map_sum, map_smul]

include hμ hν0 in
/-- The semantic projection is a contraction on tables. -/
theorem joint_gap_proj_le_self (Z : X → C → W) :
    tableNorm μ ν (H.proj Z) ≤ tableNorm μ ν Z := by
  obtain ⟨ι, hι⟩ := joint_gap_lift ν hν0 (W := W)
  rw [joint_gap_tableNorm_eq ν ι hι, joint_gap_tableNorm_eq ν ι hι]
  simp only [joint_gap_lift_proj]
  unfold rowNorm
  apply Real.sqrt_le_sqrt
  rw [joint_gap_proj_sq]
  exact joint_gap_bessel H hμ _

include hμ hν0 in
/-- The norm of a table is subadditive. -/
theorem joint_gap_tableNorm_add_le (Z Z' : X → C → W) :
    tableNorm μ ν (Z + Z') ≤ tableNorm μ ν Z + tableNorm μ ν Z' := by
  obtain ⟨ι, hι⟩ := joint_gap_lift ν hν0 (W := W)
  rw [joint_gap_tableNorm_eq ν ι hι (Z + Z'), joint_gap_tableNorm_eq ν ι hι Z,
    joint_gap_tableNorm_eq ν ι hι Z']
  have : (fun x => ι ((Z + Z') x)) = fun x => ι (Z x) + ι (Z' x) := by
    funext x; simp
  rw [this]
  exact joint_gap_rowNorm_add_le hμ _ _

end Ctx
end JointGapTables
/-- A nonnegative bound follows from a bound on the squares. -/
theorem price_le_of_sq_le {a b : ℝ} (hb : 0 ≤ b) (h : a ^ 2 ≤ b ^ 2) : a ≤ b := by
  by_contra hlt
  push_neg at hlt
  nlinarith

section TableInner
variable {X : Type u} [Fintype X] {C : Type u} [Fintype C]
  {W : Type w} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

/-- The weighted Cauchy-Schwarz inequality. -/
theorem price_weighted_cs {ι : Type*} [Fintype ι] (w u v : ι → ℝ) (hw : ∀ i, 0 ≤ w i) :
    (∑ i, w i * (u i * v i)) ^ 2 ≤ (∑ i, w i * u i ^ 2) * (∑ i, w i * v i ^ 2) := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq univ (fun i => Real.sqrt (w i) * u i)
    (fun i => Real.sqrt (w i) * v i)
  have e1 : ∀ i, Real.sqrt (w i) * u i * (Real.sqrt (w i) * v i) = w i * (u i * v i) := by
    intro i
    calc _ = (Real.sqrt (w i) * Real.sqrt (w i)) * (u i * v i) := by ring
      _ = _ := by rw [Real.mul_self_sqrt (hw i)]
  have e2 : ∀ i, (Real.sqrt (w i) * u i) ^ 2 = w i * u i ^ 2 := fun i => by
    rw [mul_pow, Real.sq_sqrt (hw i)]
  have e3 : ∀ i, (Real.sqrt (w i) * v i) ^ 2 = w i * v i ^ 2 := fun i => by
    rw [mul_pow, Real.sq_sqrt (hw i)]
  simp only [e1, e2, e3] at h
  exact h

/-- The scalar product of a table with itself. -/
theorem price_tableInner_self (μ : X → ℝ) (ν : C → ℝ) (hμ : ∀ x, 0 ≤ μ x) (hν : ∀ c, 0 ≤ ν c)
    (Z : X → C → W) : tableInner μ ν Z Z = tableNorm μ ν Z ^ 2 := by
  unfold tableInner tableNorm
  rw [Real.sq_sqrt (sum_nonneg fun x _ => sum_nonneg fun c _ =>
    mul_nonneg (mul_nonneg (hμ x) (hν c)) (sq_nonneg _))]
  refine sum_congr rfl fun x _ => sum_congr rfl fun c _ => ?_
  rw [real_inner_self_eq_norm_sq]

/-- The scalar product is homogeneous in the first argument. -/
theorem price_tableInner_smul_left (μ : X → ℝ) (ν : C → ℝ) (t : ℝ) (Z Z' : X → C → W) :
    tableInner μ ν (t • Z) Z' = t * tableInner μ ν Z Z' := by
  unfold tableInner
  rw [mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun c _ => ?_
  simp only [Pi.smul_apply, real_inner_smul_left]
  ring

/-- The scalar product is additive in the second argument. -/
theorem price_tableInner_sub_right (μ : X → ℝ) (ν : C → ℝ) (Z Z' Z'' : X → C → W) :
    tableInner μ ν Z (Z' - Z'') = tableInner μ ν Z Z' - tableInner μ ν Z Z'' := by
  unfold tableInner
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun x _ => ?_
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun c _ => ?_
  simp only [Pi.sub_apply, inner_sub_right]
  ring

/-- The Cauchy-Schwarz inequality for tables. -/
theorem price_tableInner_le (μ : X → ℝ) (ν : C → ℝ) (hμ : ∀ x, 0 ≤ μ x) (hν : ∀ c, 0 ≤ ν c)
    (Z Z' : X → C → W) : tableInner μ ν Z Z' ≤ tableNorm μ ν Z * tableNorm μ ν Z' := by
  have h1 : tableInner μ ν Z Z' ≤ ∑ x, ∑ c, μ x * ν c * (‖Z x c‖ * ‖Z' x c‖) := by
    unfold tableInner
    refine sum_le_sum fun x _ => sum_le_sum fun c _ => ?_
    exact mul_le_mul_of_nonneg_left (real_inner_le_norm _ _) (mul_nonneg (hμ x) (hν c))
  have h2 := price_weighted_cs (fun p : X × C => μ p.1 * ν p.2) (fun p => ‖Z p.1 p.2‖)
    (fun p => ‖Z' p.1 p.2‖) (fun p => mul_nonneg (hμ _) (hν _))
  simp only [Fintype.sum_prod_type] at h2
  have h3 : (∑ x, ∑ c, μ x * ν c * (‖Z x c‖ * ‖Z' x c‖)) ^ 2 ≤
      (tableNorm μ ν Z * tableNorm μ ν Z') ^ 2 := by
    rw [mul_pow]
    unfold tableNorm
    rw [Real.sq_sqrt (sum_nonneg fun x _ => sum_nonneg fun c _ =>
        mul_nonneg (mul_nonneg (hμ x) (hν c)) (sq_nonneg _)),
      Real.sq_sqrt (sum_nonneg fun x _ => sum_nonneg fun c _ =>
        mul_nonneg (mul_nonneg (hμ x) (hν c)) (sq_nonneg _))]
    exact h2
  exact h1.trans (price_le_of_sq_le (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) h3)

end TableInner

/-- The mass of a value is positive. -/
theorem price_valueMass_pos {Y : Type u} [Fintype Y] {μ : Y → ℝ} (hμ : ∀ x, 0 < μ x)
    {S₀ : Type u} (S : Y → S₀) (x : Y) : 0 < valueMass μ S (S x) := by
  classical
  unfold valueMass
  exact sum_pos (fun z _ => hμ z) ⟨x, by simp⟩

/-- The mass of a value is at most one. -/
theorem price_valueMass_le_one {Y : Type u} [Fintype Y] {μ : Y → ℝ} (hμ : ∀ x, 0 < μ x)
    (hsum : ∑ x, μ x = 1) {S₀ : Type u} (S : Y → S₀) (s : S₀) : valueMass μ S s ≤ 1 := by
  classical
  unfold valueMass
  rw [← hsum]
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun z _ _ => (hμ z).le)

open Classical in
/-- The kernel of the full space is expressed through the mass of the value. -/
theorem price_kernel_full {Y : Type u} [Fintype Y] {μ : Y → ℝ} (hμ : ∀ x, 0 < μ x)
    (hsum : ∑ x, μ x = 1) {S₀ : Type u} {S : Y → S₀} {r : ℕ}
    (H : SemanticSpace μ S r) (hF : H.Full) (x y : Y) :
    H.kernel x y = (if S x = S y then (valueMass μ S (S x))⁻¹ else 0) - 1 := by
  have hπpos : 0 < valueMass μ S (S y) := price_valueMass_pos hμ S y
  have hfilter : ∑ z ∈ univ.filter (fun z => S z = S y), μ z = valueMass μ S (S y) := rfl
  have hsem : ∀ a b, S a = S b →
      (if S a = S y then (valueMass μ S (S y))⁻¹ else 0) - 1 =
        (if S b = S y then (valueMass μ S (S y))⁻¹ else 0) - 1 := by
    intro a b hab
    simp only [hab]
  have hcent : ∑ z, μ z * ((if S z = S y then (valueMass μ S (S y))⁻¹ else 0) - 1) = 0 := by
    simp only [mul_sub, mul_ite, mul_zero, mul_one, sum_sub_distrib]
    rw [← sum_filter, ← sum_mul, hfilter, hsum, mul_inv_cancel₀ hπpos.ne', sub_self]
  have hcoef : ∀ j, ∑ z, μ z * H.h j z * ((if S z = S y then (valueMass μ S (S y))⁻¹ else 0) - 1) =
      H.h j y := by
    intro j
    have e1 : ∑ z, μ z * H.h j z * (if S z = S y then (valueMass μ S (S y))⁻¹ else 0) =
        H.h j y := by
      simp only [mul_ite, mul_zero]
      rw [← sum_filter]
      have h2 : ∀ z ∈ univ.filter (fun z => S z = S y),
          μ z * H.h j z * (valueMass μ S (S y))⁻¹ =
            μ z * (H.h j y * (valueMass μ S (S y))⁻¹) := by
        intro z hz
        rw [H.semantic j z y (mem_filter.1 hz).2]
        ring
      rw [sum_congr rfl h2, ← sum_mul, hfilter]
      field_simp
    simp only [mul_sub, mul_one, sum_sub_distrib]
    rw [e1, H.centered j, sub_zero]
  have hp := congrFun (hF _ hsem hcent) x
  unfold SemanticSpace.proj at hp
  simp only [smul_eq_mul, hcoef] at hp
  have hk : H.kernel x y = ∑ j, H.h j x * H.h j y := rfl
  rw [hk, hp]
  by_cases hxy : S x = S y
  · simp [hxy]
  · simp [hxy]

end
end LTIntRelease.LTInt.Ch6
