/- Auxiliary lemmas for the proofs of Section 8.13 of the paper. They are not statements of the paper;
the statements are in `Section13.lean`. -/
import LTIntRelease.Chapter08.Section13.Definitions

namespace LTIntRelease.LTInt.Ch8
open Finset P04 Ch5 Ch6 Filter Topology
noncomputable section
universe u v w x y z s

/-! ### Proposition 798. Functional defect along the training trajectory -/

/-- The inner product of two weighted sums of vectors. -/
theorem functional_defect_inner_sums {ι κ : Type*} [Fintype ι] [Fintype κ]
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (a : ι → ℝ) (b : κ → ℝ) (A : ι → F) (B : κ → F) :
    @inner ℝ _ _ (∑ x, a x • A x) (∑ y, b y • B y) =
      ∑ x, ∑ y, a x * b y * @inner ℝ _ _ (A x) (B y) := by
  rw [sum_inner]
  refine sum_congr rfl fun x _ => ?_
  rw [inner_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [real_inner_smul_left, real_inner_smul_right]
  ring

/-- The inner product of a weighted sum of vectors with a vector. -/
theorem functional_defect_inner_coef {ι : Type*} [Fintype ι]
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (a : ι → ℝ) (A : ι → F) (v : F) :
    @inner ℝ _ _ (∑ x, a x • A x) v = ∑ x, a x * @inner ℝ _ _ (A x) v := by
  rw [sum_inner]
  exact sum_congr rfl fun x _ => real_inner_smul_left _ _ _

/-- Orthonormality of the basis of a semantic space in the weighted sense. -/
theorem functional_defect_orth_sum {X : Type u} [Fintype X] {μ : X → ℝ} {S₀ : Type u}
    {S : X → S₀} {r : ℕ} (H : SemanticSpace μ S r)
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (c : Fin r → E) :
    ∑ x, μ x * ‖∑ j, H.h j x • c j‖ ^ 2 = ∑ j, ‖c j‖ ^ 2 := by
  have h1 : ∀ x, μ x * ‖∑ j, H.h j x • c j‖ ^ 2 =
      ∑ i, ∑ j, (μ x * (H.h i x * H.h j x)) * @inner ℝ _ _ (c i) (c j) := by
    intro x
    rw [← real_inner_self_eq_norm_sq, functional_defect_inner_sums, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun j _ => by ring
  rw [sum_congr rfl fun x _ => h1 x, sum_comm]
  have h2 : ∀ i, ∑ x, ∑ j, (μ x * (H.h i x * H.h j x)) * @inner ℝ _ _ (c i) (c j) =
      ‖c i‖ ^ 2 := by
    intro i
    rw [sum_comm]
    have : ∀ j, ∑ x, (μ x * (H.h i x * H.h j x)) * @inner ℝ _ _ (c i) (c j) =
        (if i = j then 1 else 0) * @inner ℝ _ _ (c i) (c j) := by
      intro j; rw [← sum_mul, H.orthonormal]
    simp only [this, ite_mul, one_mul, zero_mul, sum_ite_eq, mem_univ, if_true,
      real_inner_self_eq_norm_sq]
  exact sum_congr rfl fun i _ => h2 i

/-- The squared norm of the projection is the sum of squared coefficients. -/
theorem functional_defect_proj_sq {X : Type u} [Fintype X] {μ : X → ℝ} {S₀ : Type u}
    {S : X → S₀} {r : ℕ} (H : SemanticSpace μ S r)
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (A : X → E) :
    ∑ x, μ x * ‖H.proj A x‖ ^ 2 = ∑ j, ‖∑ y, (μ y * H.h j y) • A y‖ ^ 2 :=
  functional_defect_orth_sum H (fun j => ∑ y, (μ y * H.h j y) • A y)

/-- The pairing of a table with its projection. -/
theorem functional_defect_inner_proj {X : Type u} [Fintype X] {μ : X → ℝ} {S₀ : Type u}
    {S : X → S₀} {r : ℕ} (H : SemanticSpace μ S r)
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (A : X → E) :
    ∑ x, μ x * @inner ℝ _ _ (A x) (H.proj A x) = ∑ j, ‖∑ y, (μ y * H.h j y) • A y‖ ^ 2 := by
  have h1 : ∀ x, μ x * @inner ℝ _ _ (A x) (H.proj A x) =
      ∑ j, (μ x * H.h j x) * @inner ℝ _ _ (A x) (∑ y, (μ y * H.h j y) • A y) := by
    intro x
    show μ x * @inner ℝ _ _ (A x) (∑ j, H.h j x • ∑ y, (μ y * H.h j y) • A y) = _
    rw [inner_sum, mul_sum]
    exact sum_congr rfl fun j _ => by rw [real_inner_smul_right]; ring
  rw [sum_congr rfl fun x _ => h1 x, sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [← real_inner_self_eq_norm_sq, ← functional_defect_inner_coef (fun x => μ x * H.h j x) A]

/-- Bessel's inequality for the weighted coefficients. -/
theorem functional_defect_bessel {X : Type u} [Fintype X] {μ : X → ℝ} {S₀ : Type u}
    {S : X → S₀} {r : ℕ} (H : SemanticSpace μ S r) (hμ : ∀ x, 0 ≤ μ x)
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (A : X → E) :
    ∑ j, ‖∑ y, (μ y * H.h j y) • A y‖ ^ 2 ≤ ∑ x, μ x * ‖A x‖ ^ 2 := by
  have h0 : 0 ≤ ∑ x, μ x * ‖A x - H.proj A x‖ ^ 2 :=
    sum_nonneg fun x _ => mul_nonneg (hμ x) (sq_nonneg _)
  have h1 : ∑ x, μ x * ‖A x - H.proj A x‖ ^ 2 =
      ∑ x, μ x * ‖A x‖ ^ 2 - 2 * ∑ x, μ x * @inner ℝ _ _ (A x) (H.proj A x) +
        ∑ x, μ x * ‖H.proj A x‖ ^ 2 := by
    rw [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    rw [norm_sub_sq_real]; ring
  rw [functional_defect_inner_proj, functional_defect_proj_sq] at h1
  linarith

/-- Subtracting the mean does not change the coefficients. -/
theorem functional_defect_coef_sub_const {X : Type u} [Fintype X] {μ : X → ℝ} {S₀ : Type u}
    {S : X → S₀} {r : ℕ} (H : SemanticSpace μ S r)
    {M : Type*} [AddCommGroup M] [Module ℝ M] (A : X → M) (m : M) (j : Fin r) :
    ∑ y, (μ y * H.h j y) • (A y - m) = ∑ y, (μ y * H.h j y) • A y := by
  simp only [smul_sub, sum_sub_distrib, ← sum_smul]
  rw [H.centered j, zero_smul, sub_zero]

/-- The projection is additive. -/
theorem functional_defect_proj_add {X : Type u} [Fintype X] {μ : X → ℝ} {S₀ : Type u}
    {S : X → S₀} {r : ℕ} (H : SemanticSpace μ S r)
    {M : Type*} [AddCommGroup M] [Module ℝ M] (A B : X → M) (x : X) :
    H.proj (A + B) x = H.proj A x + H.proj B x := by
  simp [SemanticSpace.proj, smul_add, sum_add_distrib]

/-- The root-mean-square norm through the Euclidean norm. -/
theorem functional_defect_rowNorm_eq {X : Type u} [Fintype X] {μ : X → ℝ}
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (hμ : ∀ x, 0 ≤ μ x) (A : X → V) :
    rowNorm μ A = ‖((WithLp.equiv 2 (X → V)).symm (fun x => Real.sqrt (μ x) • A x) :
      PiLp 2 (fun _ : X => V))‖ := by
  rw [PiLp.norm_eq_of_L2]
  unfold rowNorm
  congr 1
  refine sum_congr rfl fun x _ => ?_
  simp [norm_smul, mul_pow, Real.sq_sqrt (hμ x)]

/-- The root-mean-square norm of a table is subadditive. -/
theorem functional_defect_rowNorm_add_le {X : Type u} [Fintype X] {μ : X → ℝ}
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (hμ : ∀ x, 0 ≤ μ x) (A B : X → V) :
    rowNorm μ (fun x => A x + B x) ≤ rowNorm μ A + rowNorm μ B := by
  rw [functional_defect_rowNorm_eq hμ (fun x => A x + B x), functional_defect_rowNorm_eq hμ A,
    functional_defect_rowNorm_eq hμ B]
  have : ((WithLp.equiv 2 (X → V)).symm (fun x => Real.sqrt (μ x) • (A x + B x)) :
        PiLp 2 (fun _ : X => V)) =
      (WithLp.equiv 2 (X → V)).symm (fun x => Real.sqrt (μ x) • A x) +
      (WithLp.equiv 2 (X → V)).symm (fun x => Real.sqrt (μ x) • B x) := by
    refine PiLp.ext fun x => ?_
    show Real.sqrt (μ x) • (A x + B x) = Real.sqrt (μ x) • A x + Real.sqrt (μ x) • B x
    rw [smul_add]
  rw [this]
  exact norm_add_le _ _

/-- The contextual projection is additive. -/
theorem functional_defect_Q_add {X : Type u} [Fintype X] {μ : X → ℝ} {S₀ : Type u}
    {S : X → S₀} {r : ℕ} (H : SemanticSpace μ S r)
    {C : Type u} [Fintype C] {W : Type w} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (ν : C → ℝ) (Z Z' : X → C → W) :
    H.Q ν (Z + Z') = H.Q ν Z + H.Q ν Z' := by
  funext x c
  simp only [SemanticSpace.Q, functional_defect_proj_add, Pi.add_apply, smul_add, sum_add_distrib]
  abel

/-- Centering does not increase the weighted second moment. -/
theorem functional_defect_center_le {C : Type u} [Fintype C]
    {W : Type w} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (ν : C → ℝ) (hν1 : ∑ c, ν c = 1) (p : C → W) :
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

/-- The contextual centering is a contraction. -/
theorem functional_defect_Q_le_proj {X : Type u} [Fintype X] {μ : X → ℝ} {S₀ : Type u}
    {S : X → S₀} {r : ℕ} (H : SemanticSpace μ S r)
    {C : Type u} [Fintype C] {W : Type w} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (hμ : ∀ x, 0 ≤ μ x) (ν : C → ℝ) (hν1 : ∑ c, ν c = 1) (Z : X → C → W) :
    tableNorm μ ν (H.Q ν Z) ≤ tableNorm μ ν (H.proj Z) := by
  unfold tableNorm
  apply Real.sqrt_le_sqrt
  refine sum_le_sum fun x _ => ?_
  have h1 : ∀ (F : C → W), ∑ c, μ x * ν c * ‖F c‖ ^ 2 = μ x * ∑ c, ν c * ‖F c‖ ^ 2 := by
    intro F; rw [mul_sum]; exact sum_congr rfl fun c _ => by ring
  rw [h1, h1]
  exact mul_le_mul_of_nonneg_left (functional_defect_center_le ν hν1 (H.proj Z x)) (hμ x)

/-- The isometric linear embedding of the `ν`-weighted contexts into a Euclidean space. -/
theorem functional_defect_lift {C : Type u} [Fintype C]
    {W : Type w} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (ν : C → ℝ) (hν : ∀ c, 0 ≤ ν c) :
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
theorem functional_defect_tableNorm_eq {X : Type u} [Fintype X] {μ : X → ℝ}
    {C : Type u} [Fintype C] {W : Type w} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (ν : C → ℝ) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ι : (C → W) →ₗ[ℝ] E) (hι : ∀ f, ‖ι f‖ ^ 2 = ∑ c, ν c * ‖f c‖ ^ 2) (Z : X → C → W) :
    tableNorm μ ν Z = rowNorm μ (fun x => ι (Z x)) := by
  unfold tableNorm rowNorm
  congr 1
  refine sum_congr rfl fun x _ => ?_
  rw [hι, mul_sum]
  exact sum_congr rfl fun c _ => by ring

/-- The embedding commutes with the projection. -/
theorem functional_defect_lift_proj {X : Type u} [Fintype X] {μ : X → ℝ} {S₀ : Type u}
    {S : X → S₀} {r : ℕ} (H : SemanticSpace μ S r)
    {C : Type u} {W : Type w} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ι : (C → W) →ₗ[ℝ] E) (A : X → C → W) (x : X) :
    ι (H.proj A x) = H.proj (fun y => ι (A y)) x := by
  simp [SemanticSpace.proj, map_sum, map_smul]

/-- The semantic projection is a contraction on tables. -/
theorem functional_defect_proj_le_self {X : Type u} [Fintype X] {μ : X → ℝ} {S₀ : Type u}
    {S : X → S₀} {r : ℕ} (H : SemanticSpace μ S r)
    {C : Type u} [Fintype C] {W : Type w} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (hμ : ∀ x, 0 ≤ μ x) (ν : C → ℝ) (hν0 : ∀ c, 0 ≤ ν c) (Z : X → C → W) :
    tableNorm μ ν (H.proj Z) ≤ tableNorm μ ν Z := by
  obtain ⟨ι, hι⟩ := functional_defect_lift ν hν0 (W := W)
  rw [functional_defect_tableNorm_eq ν ι hι, functional_defect_tableNorm_eq ν ι hι]
  simp only [functional_defect_lift_proj]
  unfold rowNorm
  apply Real.sqrt_le_sqrt
  rw [functional_defect_proj_sq]
  exact functional_defect_bessel H hμ _

/-- The norm of a table is subadditive. -/
theorem functional_defect_tableNorm_add_le {X : Type u} [Fintype X] {μ : X → ℝ}
    {C : Type u} [Fintype C] {W : Type w} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (hμ : ∀ x, 0 ≤ μ x) (ν : C → ℝ) (hν0 : ∀ c, 0 ≤ ν c) (Z Z' : X → C → W) :
    tableNorm μ ν (Z + Z') ≤ tableNorm μ ν Z + tableNorm μ ν Z' := by
  obtain ⟨ι, hι⟩ := functional_defect_lift ν hν0 (W := W)
  rw [functional_defect_tableNorm_eq ν ι hι (Z + Z'), functional_defect_tableNorm_eq ν ι hι Z,
    functional_defect_tableNorm_eq ν ι hι Z']
  have : (fun x => ι ((Z + Z') x)) = fun x => ι (Z x) + ι (Z' x) := by
    funext x; simp
  rw [this]
  exact functional_defect_rowNorm_add_le hμ _ _

/-- `Q` does not increase the norm of a table. -/
theorem functional_defect_Q_norm_le {X : Type u} [Fintype X] {C : Type u} [Fintype C]
    {V : Type v} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {W : Type w} [NormedAddCommGroup W] [InnerProductSpace ℝ W] (T : JointState X C V W)
    (Z : X → C → W) :
    tableNorm T.μ T.ν (T.H.Q T.ν Z) ≤ tableNorm T.μ T.ν Z :=
  (functional_defect_Q_le_proj T.H (fun x => (T.μ_pos x).le) T.ν T.ν_sum Z).trans
    (functional_defect_proj_le_self T.H (fun x => (T.μ_pos x).le) T.ν
      (fun c => (T.ν_pos c).le) Z)

/-- The semantic projection does not increase the weighted norm of a table. -/
theorem functional_defect_rowNorm_proj_le {X : Type u} [Fintype X] {μ : X → ℝ} {S₀ : Type u}
    {S : X → S₀} {r : ℕ} (H : SemanticSpace μ S r) (hμ : ∀ x, 0 ≤ μ x)
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (A : X → E) :
    rowNorm μ (H.proj A) ≤ rowNorm μ A := by
  unfold rowNorm
  apply Real.sqrt_le_sqrt
  rw [functional_defect_proj_sq]
  exact functional_defect_bessel H hμ A

/-- The squared weighted norm of the part of a table orthogonal to the semantic space. -/
theorem functional_defect_sub_proj_eq {X : Type u} [Fintype X] {μ : X → ℝ} {S₀ : Type u}
    {S : X → S₀} {r : ℕ} (H : SemanticSpace μ S r)
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (A : X → E) :
    ∑ x, μ x * ‖A x - H.proj A x‖ ^ 2 =
      ∑ x, μ x * ‖A x‖ ^ 2 - ∑ j, ‖∑ y, (μ y * H.h j y) • A y‖ ^ 2 := by
  have h1 : ∑ x, μ x * ‖A x - H.proj A x‖ ^ 2 =
      ∑ x, μ x * ‖A x‖ ^ 2 - 2 * ∑ x, μ x * @inner ℝ _ _ (A x) (H.proj A x) +
        ∑ x, μ x * ‖H.proj A x‖ ^ 2 := by
    rw [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    rw [norm_sub_sq_real]; ring
  rw [functional_defect_inner_proj, functional_defect_proj_sq] at h1
  linarith

/-- Removing the mean and the semantic projection does not increase the weighted norm. -/
theorem functional_defect_rowNorm_resid_le {X : Type u} [Fintype X] {μ : X → ℝ} {S₀ : Type u}
    {S : X → S₀} {r : ℕ} (H : SemanticSpace μ S r) (hsum : ∑ x, μ x = 1)
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (A : X → E) :
    rowNorm μ (fun x => A x - ∑ y, μ y • A y - H.proj A x) ≤ rowNorm μ A := by
  set m : E := ∑ y, μ y • A y with hm
  have hP : ∀ x, H.proj A x = H.proj (fun y => A y - m) x := by
    intro x
    simp only [SemanticSpace.proj, functional_defect_coef_sub_const H A m]
  have h1 := functional_defect_sub_proj_eq H (fun y => A y - m)
  have h2 := functional_defect_center_le μ hsum A
  have h3 : 0 ≤ ∑ j, ‖∑ y, (μ y * H.h j y) • (fun y => A y - m) y‖ ^ 2 :=
    sum_nonneg fun j _ => sq_nonneg _
  unfold rowNorm
  apply Real.sqrt_le_sqrt
  calc ∑ x, μ x * ‖A x - m - H.proj A x‖ ^ 2
      = ∑ x, μ x * ‖(A x - m) - H.proj (fun y => A y - m) x‖ ^ 2 := by
        refine sum_congr rfl fun x _ => ?_
        rw [hP x]
    _ ≤ ∑ x, μ x * ‖A x - m‖ ^ 2 := by beta_reduce at h1 h3; linarith
    _ ≤ ∑ x, μ x * ‖A x‖ ^ 2 := h2

/-- One-sided Lipschitz estimate of the excess of the cost under a change of the table of
natural states and of the response. -/
theorem functional_defect_excess_le {X : Type u} [Fintype X] {C : Type u} [Fintype C]
    {V : Type v} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {W : Type w} [NormedAddCommGroup W] [InnerProductSpace ℝ W] (T : JointState X C V W)
    (Z₁ Z₂ : X → V) (G₁ G₂ : V → V → C → W) (LJ LR a b : ℝ) (hLJ : 0 ≤ LJ) (hLR : 0 ≤ LR)
    (hZ : rowNorm T.μ (Z₁ - Z₂) ≤ a)
    (hY : tableNorm T.μ T.ν ((movedState T Z₂ G₂).Y - (movedState T Z₁ G₁).Y) ≤ b) :
    priceExcess (movedState T Z₁ G₁) LJ LR ≤
      priceExcess (movedState T Z₂ G₂) LJ LR + ((LJ + LR) * a + b) := by
  have hμ : ∀ x, 0 ≤ T.μ x := fun x => (T.μ_pos x).le
  have hν : ∀ c, 0 ≤ T.ν c := fun c => (T.ν_pos c).le
  have hp : ∀ x, T.H.proj Z₁ x = T.H.proj Z₂ x + T.H.proj (Z₁ - Z₂) x := by
    intro x
    rw [← functional_defect_proj_add, add_sub_cancel]
  have hJ : rowNorm T.μ (movedState T Z₁ G₁).J ≤ rowNorm T.μ (movedState T Z₂ G₂).J + a := by
    have e : (movedState T Z₁ G₁).J =
        fun x => (movedState T Z₂ G₂).J x + T.H.proj (Z₁ - Z₂) x := by
      funext x
      exact hp x
    rw [e]
    refine (functional_defect_rowNorm_add_le hμ (movedState T Z₂ G₂).J
      (fun x => T.H.proj (Z₁ - Z₂) x)).trans ?_
    have := functional_defect_rowNorm_proj_le T.H hμ (Z₁ - Z₂)
    linarith
  have hR : rowNorm T.μ (movedState T Z₁ G₁).R ≤ rowNorm T.μ (movedState T Z₂ G₂).R + a := by
    have e : (movedState T Z₁ G₁).R = fun x => (movedState T Z₂ G₂).R x +
        ((Z₁ - Z₂) x - ∑ y, T.μ y • (Z₁ - Z₂) y - T.H.proj (Z₁ - Z₂) x) := by
      funext x
      have hs : ∑ y, T.μ y • (Z₁ - Z₂) y = ∑ y, T.μ y • Z₁ y - ∑ y, T.μ y • Z₂ y := by
        simp only [Pi.sub_apply, smul_sub, sum_sub_distrib]
      show Z₁ x - ∑ y, T.μ y • Z₁ y - T.H.proj Z₁ x = (Z₂ x - ∑ y, T.μ y • Z₂ y -
        T.H.proj Z₂ x) + ((Z₁ - Z₂) x - ∑ y, T.μ y • (Z₁ - Z₂) y - T.H.proj (Z₁ - Z₂) x)
      rw [hp x, hs, Pi.sub_apply]
      abel
    rw [e]
    refine (functional_defect_rowNorm_add_le hμ (movedState T Z₂ G₂).R
      (fun x => (Z₁ - Z₂) x - ∑ y, T.μ y • (Z₁ - Z₂) y - T.H.proj (Z₁ - Z₂) x)).trans ?_
    have := functional_defect_rowNorm_resid_le T.H T.μ_sum (Z₁ - Z₂)
    linarith
  have hA : (movedState T Z₂ G₂).a ≤ (movedState T Z₁ G₁).a + b := by
    have hQ : T.H.Q T.ν (movedState T Z₂ G₂).Y =
        T.H.Q T.ν (movedState T Z₁ G₁).Y +
          T.H.Q T.ν ((movedState T Z₂ G₂).Y - (movedState T Z₁ G₁).Y) := by
      rw [← functional_defect_Q_add, add_sub_cancel]
    show tableNorm T.μ T.ν (T.H.Q T.ν (movedState T Z₂ G₂).Y) ≤
      tableNorm T.μ T.ν (T.H.Q T.ν (movedState T Z₁ G₁).Y) + b
    rw [hQ]
    refine (functional_defect_tableNorm_add_le hμ T.ν hν _ _).trans ?_
    have := functional_defect_Q_norm_le T ((movedState T Z₂ G₂).Y - (movedState T Z₁ G₁).Y)
    linarith
  show LJ * rowNorm T.μ (movedState T Z₁ G₁).J + LR * rowNorm T.μ (movedState T Z₁ G₁).R -
      (movedState T Z₁ G₁).a ≤ (LJ * rowNorm T.μ (movedState T Z₂ G₂).J +
        LR * rowNorm T.μ (movedState T Z₂ G₂).R - (movedState T Z₂ G₂).a) +
        ((LJ + LR) * a + b)
  nlinarith [mul_le_mul_of_nonneg_left hJ hLJ, mul_le_mul_of_nonneg_left hR hLR, hA]

/-- Lipschitz estimate of the excess of the cost between two points. -/
theorem functional_defect_excess_abs_le {X : Type u} [Fintype X] {C : Type u} [Fintype C]
    {V : Type v} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {W : Type w} [NormedAddCommGroup W] [InnerProductSpace ℝ W] {E : Type*}
    [NormedAddCommGroup E] (T : JointState X C V W) (Z : E → X → V) (G : E → V → V → C → W)
    (LJ LR MZ MY : ℝ) (hLJ : 0 ≤ LJ) (hLR : 0 ≤ LR) (z z' : E)
    (h1 : rowNorm T.μ (Z z - Z z') ≤ MZ * ‖z - z'‖ ∧
      tableNorm T.μ T.ν ((movedState T (Z z) (G z)).Y - (movedState T (Z z') (G z')).Y) ≤
        MY * ‖z - z'‖)
    (h2 : rowNorm T.μ (Z z' - Z z) ≤ MZ * ‖z' - z‖ ∧
      tableNorm T.μ T.ν ((movedState T (Z z') (G z')).Y - (movedState T (Z z) (G z)).Y) ≤
        MY * ‖z' - z‖) :
    |priceExcess (movedState T (Z z) (G z)) LJ LR - priceExcess (movedState T (Z z') (G z')) LJ LR|
      ≤ ((LJ + LR) * MZ + MY) * ‖z - z'‖ := by
  rw [norm_sub_rev z' z] at h2
  rw [abs_sub_le_iff]
  have e : ((LJ + LR) * MZ + MY) * ‖z - z'‖ = (LJ + LR) * (MZ * ‖z - z'‖) + MY * ‖z - z'‖ := by
    ring
  rw [e]
  constructor
  · have := functional_defect_excess_le T (Z z) (Z z') (G z) (G z') LJ LR _ _ hLJ hLR h1.1 h2.2
    linarith
  · have := functional_defect_excess_le T (Z z') (Z z) (G z') (G z) LJ LR _ _ hLJ hLR h2.1 h1.2
    linarith

end
end LTIntRelease.LTInt.Ch8
