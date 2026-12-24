/- Auxiliary lemmas for the proofs of Section 6.9 of the paper. They are not statements of the paper; the statements
are in `Section09.lean`. -/
import LTIntRelease.Chapter06.Section09.Definitions

namespace LTIntRelease.LTInt.Ch6
open Finset Support
open LTIntRelease.LTabs.A11.ParameterProfile (Theta)
noncomputable section
local notation "⟪" x ", " y "⟫_ℝ" => @inner ℝ _ _ x y

/-! ### Theorem 668. Two signs for one law -/

/-- A linear combination of finitely many functions that vanishes only where all of them vanish. -/
theorem exists_separating_combination {X : Type*} [Fintype X] {r : ℕ} (h : Fin r → X → ℝ) :
    ∃ c : Fin r → ℝ, ∀ x, ∑ i, c i * h i x = 0 → ∀ i, h i x = 0 := by
  classical
  obtain ⟨p, hp⟩ : ∃ p : X → Polynomial ℝ, ∀ x, p x =
      ∑ i : Fin r, Polynomial.C (h i x) * Polynomial.X ^ (i : ℕ) := ⟨_, fun _ => rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : Polynomial ℝ, Q = ∏ x, if p x = 0 then 1 else p x := ⟨_, rfl⟩
  have hQ0 : Q ≠ 0 := by
    rw [hQ]
    refine Finset.prod_ne_zero_iff.2 fun x _ => ?_
    by_cases hx : p x = 0
    · rw [if_pos hx]
      exact one_ne_zero
    · rwa [if_neg hx]
  obtain ⟨t, ht⟩ : ∃ t, Q.eval t ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    exact hQ0 (Polynomial.funext fun t => by rw [hcon t, Polynomial.eval_zero])
  refine ⟨fun i => t ^ (i : ℕ), fun x hx i => ?_⟩
  have h1 : (p x).eval t = 0 := by
    rw [hp, Polynomial.eval_finset_sum, ← hx]
    refine sum_congr rfl fun i _ => ?_
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, mul_comm]
  have h2 : p x = 0 := by
    by_contra hne
    rw [hQ, Polynomial.eval_prod] at ht
    refine Finset.prod_ne_zero_iff.1 ht x (mem_univ x) ?_
    rw [if_neg hne, h1]
  have h3 : (p x).coeff i = h i x := by
    rw [hp, Polynomial.finset_sum_coeff, sum_eq_single i]
    · rw [Polynomial.coeff_C_mul_X_pow, if_pos rfl]
    · intro k _ hk
      rw [Polynomial.coeff_C_mul_X_pow, if_neg fun h => hk (Fin.ext h).symm]
    · exact fun h => absurd (mem_univ _) h
  rw [← h3, h2, Polynomial.coeff_zero]

section Tables
variable {X C S₀ : Type} [Fintype X] [Fintype C] {r : ℕ} {μ : X → ℝ} {S : X → S₀} (H : SemanticSpace μ S r)

theorem proj_smul {V : Type*} [AddCommGroup V] [Module ℝ V] (t : ℝ) (Z : X → V) (x : X) :
    H.proj (t • Z) x = t • H.proj Z x := by
  unfold SemanticSpace.proj
  rw [smul_sum]
  refine sum_congr rfl fun j _ => ?_
  have e : ∑ y, (μ y * H.h j y) • (t • Z) y = t • ∑ y, (μ y * H.h j y) • Z y := by
    rw [smul_sum]
    exact sum_congr rfl fun y _ => by rw [Pi.smul_apply, smul_comm]
  rw [smul_comm t (H.h j x), e]

/-- The coordinates of the projection are the projections of the coordinates. -/
theorem proj_coord {ι : Type*} (f : X → ι → ℝ) (x : X) (i : ι) : H.proj f x i = H.proj (fun y => f y i) x := by
  simp only [SemanticSpace.proj, Finset.sum_apply, Pi.smul_apply]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (ν : C → ℝ)

theorem Q_smul (t : ℝ) (Z : X → C → E) : H.Q ν (t • Z) = t • H.Q ν Z := by
  funext x c
  show H.proj (t • Z) x c - ∑ c', ν c' • H.proj (t • Z) x c' = t • (H.proj Z x c - ∑ c', ν c' • H.proj Z x c')
  rw [proj_smul, smul_sub, smul_sum]
  refine congrArg (t • H.proj Z x c - ·) (sum_congr rfl fun c' _ => ?_)
  rw [Pi.smul_apply, smul_comm]

theorem Q_continuous {F : Type*} [TopologicalSpace F] {Z : F → X → C → E}
    (hZ : ∀ x c, Continuous fun θ => Z θ x c) (x : X) (c : C) : Continuous fun θ => H.Q ν (Z θ) x c := by
  have h1 : ∀ c, Continuous fun θ => H.proj (Z θ) x c := by
    intro c
    simp only [SemanticSpace.proj, Finset.sum_apply, Pi.smul_apply]
    exact continuous_finset_sum _ fun j _ =>
      (continuous_finset_sum _ fun y _ => (hZ y c).const_smul (μ y * H.h j y)).const_smul (H.h j x)
  exact (h1 c).sub (continuous_finset_sum _ fun c' _ => (h1 c').const_smul (ν c'))

theorem tableInner_continuous (μ : X → ℝ) {F : Type*} [TopologicalSpace F] {Z Z' : F → X → C → E}
    (hZ : ∀ x c, Continuous fun θ => Z θ x c) (hZ' : ∀ x c, Continuous fun θ => Z' θ x c) :
    Continuous fun θ => tableInner μ ν (Z θ) (Z' θ) :=
  continuous_finset_sum _ fun x _ => continuous_finset_sum _ fun c _ =>
    continuous_const.mul ((hZ x c).inner (hZ' x c))

theorem tableInner_smul_right (μ : X → ℝ) (t : ℝ) (Z Z' : X → C → E) :
    tableInner μ ν Z (t • Z') = t * tableInner μ ν Z Z' := by
  unfold tableInner
  rw [mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun c _ => ?_
  simp only [Pi.smul_apply, real_inner_smul_right]
  ring

variable {ν}

/-- A table with a nonzero scalar product has a positive norm. -/
theorem tableNorm_pos_of_inner {μ : X → ℝ} (hμ : ∀ x, 0 ≤ μ x) (hν : ∀ c, 0 ≤ ν c) {Z Z' : X → C → E}
    (h : 0 < tableInner μ ν Z Z') : 0 < tableNorm μ ν Z := by
  refine lt_of_le_of_ne (Real.sqrt_nonneg _) fun h0 => ?_
  have h1 := price_tableInner_le μ ν hμ hν Z Z'
  rw [← h0, zero_mul] at h1
  linarith

variable {A O : Type} {d : ℕ}

/-- The participation is the scalar product divided by the norm. -/
theorem recordParticipation_eq (N : Ch5.CausalNet A (Fin (d + 1) → ℝ) (Fin (d + 1) → ℝ) O)
    (𝒬 : Ch5.RowPrefixes A X C) (K : C → (O → ℝ) →ₗ[ℝ] E) : recordParticipation N 𝒬 H ν K =
      (tableNorm μ ν (naturalPart N 𝒬 H ν K))⁻¹ *
        tableInner μ ν (naturalPart N 𝒬 H ν K) (naturalPart N 𝒬 H ν K - neutralPart N 𝒬 H ν K) :=
  price_tableInner_smul_left _ _ _ _ _

/-- The removal of the correction `s Δ` with the observed projection `s Q_H Y` gives the scalar product `s ‖Q_H Y‖²`. -/
theorem participation_of_correction (N : Ch5.CausalNet A (Fin (d + 1) → ℝ) (Fin (d + 1) → ℝ) O)
    (𝒬 : Ch5.RowPrefixes A X C) (K : C → (O → ℝ) →ₗ[ℝ] E) (hμ : ∀ x, 0 ≤ μ x) (hν : ∀ c, 0 ≤ ν c)
    {T Δ : X × C → O → ℝ} (hΔ : H.Q ν (observed K Δ) = H.Q ν (observed K T))
    (hT : ∀ p, N.response (𝒬.x₂ p) = T p) {s : ℝ}
    (hc : ∀ p, N.responseCut 𝒬.m (removedMessages N 𝒬 H p.1) (𝒬.x₂ p) = T p - s • Δ p) :
    naturalPart N 𝒬 H ν K = H.Q ν (observed K T) ∧
      tableInner μ ν (naturalPart N 𝒬 H ν K) (naturalPart N 𝒬 H ν K - neutralPart N 𝒬 H ν K) =
        s * tableNorm μ ν (H.Q ν (observed K T)) ^ 2 := by
  have h1 : naturalPart N 𝒬 H ν K = H.Q ν (observed K T) := by
    unfold naturalPart
    rw [funext hT]
  have h2 : observed K T = (observed K fun p => N.responseCut 𝒬.m (removedMessages N 𝒬 H p.1) (𝒬.x₂ p)) +
      s • observed K Δ := by
    funext x c
    show K c (T (x, c)) = K c (N.responseCut 𝒬.m (removedMessages N 𝒬 H x) (𝒬.x₂ (x, c))) + s • K c (Δ (x, c))
    rw [hc (x, c), map_sub, map_smul, sub_add_cancel]
  have h3 : H.Q ν (observed K T) = neutralPart N 𝒬 H ν K + s • H.Q ν (observed K T) := by
    have h4 := congrArg (H.Q ν) h2
    rw [joint_gap_Q_add, Q_smul, hΔ] at h4
    exact h4
  have h5 : H.Q ν (observed K T) - neutralPart N 𝒬 H ν K = s • H.Q ν (observed K T) := sub_eq_of_eq_add' h3
  refine ⟨h1, ?_⟩
  rw [h1, h5, tableInner_smul_right, price_tableInner_self μ ν hμ hν]

end Tables

section Net
variable {A X C O S₀ : Type} [Fintype X] [Fintype C] {r : ℕ} {μ : X → ℝ} {S : X → S₀} (H : SemanticSpace μ S r)
  {d L : ℕ} {w : Fin L → ℕ} {ε : ℝ}

theorem removedMessages_contDiff {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {n : WithTop ℕ∞}
    {θ : F → Theta A O d L w} (hε : 0 < ε) (hθ : ∀ s, ContDiff ℝ n fun y => θ y s) (𝒬 : Ch5.RowPrefixes A X C)
    (x : X) (k j : ℕ) : ContDiff ℝ n fun y => removedMessages (Ch5.transformer ε (θ y)) 𝒬 H x k j :=
  (Ch5.sent_contDiff hε hθ (𝒬.x₁ x) k j).sub (ContDiff.sum fun i _ => (ContDiff.sum fun y _ =>
    (Ch5.sent_contDiff hε hθ (𝒬.x₁ y) k j).const_smul (μ y * H.h i y)).const_smul (H.h i x))

variable [Fintype A] [Fintype O] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The scalar product that gives the sign of the participation is a continuous function of the parameters. -/
theorem participation_continuous (hε : 0 < ε) (𝒬 : Ch5.RowPrefixes A X C) (ν : C → ℝ)
    (K : C → (O → ℝ) →ₗ[ℝ] E) : Continuous fun θ : Ch5.ParSpace A O d L w =>
      tableInner μ ν (naturalPart (Ch5.transformer ε (Ch5.asTheta θ)) 𝒬 H ν K)
        (naturalPart (Ch5.transformer ε (Ch5.asTheta θ)) 𝒬 H ν K -
          neutralPart (Ch5.transformer ε (Ch5.asTheta θ)) 𝒬 H ν K) := by
  classical
  have hK : ∀ c, Continuous (K c) := fun c => (K c).continuous_of_finiteDimensional
  have h1 : ∀ x c, Continuous fun θ : Ch5.ParSpace A O d L w =>
      naturalPart (Ch5.transformer ε (Ch5.asTheta θ)) 𝒬 H ν K x c := fun x c =>
    Q_continuous H ν (fun x c => (hK c).comp (continuous_pi fun o =>
      (Ch5.response_contDiff (n := 0) hε Ch5.coord_contDiff (𝒬.x₂ (x, c)) o).continuous)) x c
  have h2 : ∀ x c, Continuous fun θ : Ch5.ParSpace A O d L w =>
      neutralPart (Ch5.transformer ε (Ch5.asTheta θ)) 𝒬 H ν K x c := fun x c =>
    Q_continuous H ν (fun x c => (hK c).comp (continuous_pi fun o =>
      (Ch5.readout_contDiff (n := 0) hε Ch5.coord_contDiff (Ch5.stateCut_contDiff hε Ch5.coord_contDiff 𝒬.m
        (fun k j => removedMessages_contDiff H hε Ch5.coord_contDiff 𝒬 x k j) L (𝒬.x₂ (x, c))) o).continuous)) x c
  exact tableInner_continuous ν μ h1 fun x c => (h1 x c).sub (h2 x c)

/-- The cross-entropy differs from the excess risk by the entropy of the laws. -/
theorem crossEntropy_eq [Nonempty O] {P : Finset (List A)} {ω : List A → ℝ} {q : List A → O → ℝ}
    (h1 : ∀ p ∈ P, ∑ o, q p o = 1) (θ : Ch5.ParSpace A O d L w) : crossEntropy ε P ω q θ =
      Ch5.excessRisk ε P ω q θ + ∑ p ∈ P, ω p * -∑ o, q p o * Real.log (q p o) := by
  unfold crossEntropy Ch5.excessRisk logLoss
  rw [← sum_add_distrib]
  refine sum_congr rfl fun p hp => ?_
  rw [P04.finiteKL_eq_log _ _ (Ch5.natcanc_softmax_pos _) (by rw [h1 p hp, Ch5.natcanc_sum_softmax]), ← mul_add]
  simp only [mul_sub, sum_sub_distrib]
  ring

/-- The excess risk of an exact prediction is zero. -/
theorem excessRisk_exact [Nonempty O] {P : Finset (List A)} {ω : List A → ℝ} {q : List A → O → ℝ}
    (hq : ∀ p ∈ P, ∀ o, 0 < q p o) {θ : Ch5.ParSpace A O d L w} (h : Ch5.IsExact ε P q θ) :
    Ch5.excessRisk ε P ω q θ = 0 := by
  refine sum_eq_zero fun p hp => ?_
  rw [h p hp, P04.finiteKL_eq_log _ _ (hq p hp) rfl]
  simp only [sub_self, mul_zero, sum_const_zero]

theorem excessRisk_nonneg [Nonempty O] {P : Finset (List A)} {ω : List A → ℝ} {q : List A → O → ℝ}
    (hω : ∀ p ∈ P, 0 < ω p) (hq : ∀ p ∈ P, ∀ o, 0 < q p o) (θ : Ch5.ParSpace A O d L w) :
    0 ≤ Ch5.excessRisk ε P ω q θ :=
  sum_nonneg fun p hp => mul_nonneg (hω p hp).le (sum_nonneg fun o _ =>
    mul_nonneg (Ch5.natcanc_softmax_pos _ o).le
      (InformationTheory.klFun_nonneg (div_nonneg (hq p hp o).le (Ch5.natcanc_softmax_pos _ o).le)))

end Net

/-- A constant term changes neither the gradient flow nor gradient descent. -/
theorem attains_add_const {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {f : E → ℝ} (c : ℝ) {η₀ : ℝ} {S : Set E} {θ : E} (h : Ch5.Attains f η₀ S θ) :
    Ch5.Attains (fun θ => f θ + c) η₀ S θ := by
  have hg : gradient (fun θ => f θ + c) = gradient f := funext fun x => by
    unfold gradient
    rw [fderiv_add_const]
  have hs : ∀ η, Ch5.gradStep (fun θ => f θ + c) η = Ch5.gradStep f η := fun η => funext fun x => by
    simp only [Ch5.gradStep, hg]
  simp only [Ch5.Attains, Ch5.IsGradientFlow, hg, hs] at h ⊢
  exact h

/-! ### Proposition 669. Detection of dependence -/

section Detection
variable {X I : Type} [Fintype X] [DecidableEq X] (m : Ch5.FinWeight X)

/-- The scalar product with `e_x` is the value in the row `x`. -/
theorem inner_rowRepresentative (u : Ch5.WL2 m ℝ) (x : X) : ⟪u, rowRepresentative m x⟫_ℝ = u x := by
  rw [Ch5.WL2.inner_real, sum_eq_single x]
  · show m.mass x * (u x * (Pi.single x (m.mass x)⁻¹ : X → ℝ) x) = u x
    rw [Pi.single_eq_same, mul_left_comm, mul_inv_cancel₀ (m.pos x).ne', mul_one]
  · intro y _ hy
    show m.mass y * (u y * (Pi.single x (m.mass x)⁻¹ : X → ℝ) y) = 0
    rw [Pi.single_eq_of_ne hy, mul_zero, mul_zero]
  · exact fun h => absurd (mem_univ x) h

theorem stateResponse_eq (Z : X → I → ℝ) (u : Ch5.WL2 m ℝ) (i : I) :
    stateResponse m Z u i = ⟪stateCoord m Z i, u⟫_ℝ := (Ch5.WL2.inner_real _ _).symm

theorem candidateMoment_eq (D : Submodule ℝ (Ch5.WL2 m ℝ)) (Z : X → I → ℝ) (v : dependenceSpace m D Z) :
    P05.candidateMoment Dᗮ (stateCoord m Z) v = stateResponse m Z v :=
  funext fun i => (stateResponse_eq m Z v i).symm

/-- `J` is injective on `B`. -/
theorem stateResponse_injective (D : Submodule ℝ (Ch5.WL2 m ℝ)) (Z : X → I → ℝ) (u : dependenceSpace m D Z)
    (hu : stateResponse m Z u = 0) : u = 0 := by
  have hBK : dependenceSpace m D Z ≤ Dᗮ := Submodule.span_le.2 fun y hy => by
    obtain ⟨i, rfl⟩ := hy
    exact (Dᗮ.orthogonalProjection (stateCoord m Z i)).2
  have h1 : dependenceSpace m D Z ≤ (Submodule.span ℝ {(u : Ch5.WL2 m ℝ)})ᗮ := Submodule.span_le.2 fun y hy => by
    obtain ⟨i, rfl⟩ := hy
    refine Submodule.mem_orthogonal_singleton_iff_inner_left.2 ?_
    have h2 : ⟪(Dᗮ.orthogonalProjection (stateCoord m Z i) : Ch5.WL2 m ℝ), (u : Ch5.WL2 m ℝ)⟫_ℝ =
        ⟪stateCoord m Z i, (u : Ch5.WL2 m ℝ)⟫_ℝ :=
      Dᗮ.inner_orthogonalProjection_eq_of_mem_right ⟨u, hBK u.2⟩ (stateCoord m Z i)
    exact h2.trans ((stateResponse_eq m Z u i).symm.trans (congrFun hu i))
  have h3 := Submodule.mem_orthogonal_singleton_iff_inner_left.1 (h1 u.2)
  exact Subtype.ext (inner_self_eq_zero.1 h3)

/-- The deletion of a subspace `U'` of `B` from the state in the row `x` subtracts `J (P_{U'} b)`. -/
theorem deletion_response (D : Submodule ℝ (Ch5.WL2 m ℝ)) (Z : X → I → ℝ) (x : X)
    (U' : Submodule ℝ (dependenceSpace m D Z)) (i : I) :
    ((U'.orthogonalProjection ((dependenceSpace m D Z).orthogonalProjection (stateCoord m Z i)) :
      dependenceSpace m D Z) : Ch5.WL2 m ℝ) x =
        stateResponse m Z (U'.orthogonalProjection (rowProjection m D Z x) : dependenceSpace m D Z) i := by
  obtain ⟨B, hB⟩ : ∃ B, B = dependenceSpace m D Z := ⟨_, rfl⟩
  have h1 := inner_rowRepresentative m
    ((U'.orthogonalProjection ((dependenceSpace m D Z).orthogonalProjection (stateCoord m Z i)) :
      dependenceSpace m D Z) : Ch5.WL2 m ℝ) x
  have h2 := (dependenceSpace m D Z).inner_orthogonalProjection_eq_of_mem_left
    (U'.orthogonalProjection ((dependenceSpace m D Z).orthogonalProjection (stateCoord m Z i)) :
      dependenceSpace m D Z) (rowRepresentative m x)
  have h3 := U'.inner_orthogonalProjection_left_eq_right
    ((dependenceSpace m D Z).orthogonalProjection (stateCoord m Z i)) (rowProjection m D Z x)
  have h4 := (dependenceSpace m D Z).inner_orthogonalProjection_eq_of_mem_right
    (U'.orthogonalProjection (rowProjection m D Z x) : dependenceSpace m D Z) (stateCoord m Z i)
  rw [stateResponse_eq]
  exact h1.symm.trans (h2.symm.trans (h3.trans h4))

/-- The value of `f ∈ B` in the row `x` is its scalar product with `b`. -/
theorem inner_rowProjection (D : Submodule ℝ (Ch5.WL2 m ℝ)) (Z : X → I → ℝ) (x : X) (f : dependenceSpace m D Z) :
    ⟪f, rowProjection m D Z x⟫_ℝ = (f : Ch5.WL2 m ℝ) x :=
  ((dependenceSpace m D Z).inner_orthogonalProjection_eq_of_mem_left f (rowRepresentative m x)).trans
    (inner_rowRepresentative m _ x)

end Detection

/-! ### Proposition 671. Exact update of an affine reader -/

section Norms
variable {m n k : Type*} [Fintype m] [Fintype n] [Fintype k]

theorem frobNorm_transpose (A : Matrix m n ℝ) : frobNorm A.transpose = frobNorm A :=
  congrArg Real.sqrt sum_comm

/-- `‖A B‖_F ≤ ‖A‖_op ‖B‖_F`. -/
theorem frobNorm_mul_le_left [DecidableEq n] (A : Matrix m n ℝ) (B : Matrix n k ℝ) :
    frobNorm (A * B) ≤ opNorm A * frobNorm B := by
  have hop : 0 ≤ opNorm A := norm_nonneg _
  have h1 : ∑ i, ∑ j, (A * B) i j ^ 2 ≤ opNorm A ^ 2 * ∑ i, ∑ j, B i j ^ 2 := by
    rw [sum_comm, sum_comm (f := fun i j => B i j ^ 2), mul_sum]
    exact sum_le_sum fun j _ => frobNorm_mul_le_sum_sq_mulVec A fun i => B i j
  unfold frobNorm
  refine (Real.sqrt_le_sqrt h1).trans (le_of_eq ?_)
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hop]

theorem frobNorm_smul (c : ℝ) (A : Matrix m n ℝ) : frobNorm (c • A) = |c| * frobNorm A := by
  unfold frobNorm
  rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul (sq_nonneg _), mul_sum]
  refine congrArg Real.sqrt (sum_congr rfl fun i _ => ?_)
  rw [mul_sum]
  exact sum_congr rfl fun j _ => mul_pow _ _ _

theorem frobNorm_sum_le {ι : Type*} (s : Finset ι) (A : ι → Matrix m n ℝ) :
    frobNorm (∑ i ∈ s, A i) ≤ ∑ i ∈ s, frobNorm (A i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [sum_empty, sum_empty, Ch5.natcanc_frobNorm_zero]
  | insert i s hi ih =>
    rw [sum_insert hi, sum_insert hi]
    exact (frobNorm_add_le _ _).trans (add_le_add_left ih _)

/-- The norm of the accumulated term of the decomposition. -/
theorem accumulated_term_le {Word ι J κ : Type*} [Fintype Word] [Fintype ι] [DecidableEq ι] [Fintype J] [Fintype κ]
    (Z : ℕ → Matrix Word ι ℝ) (Δ : ℕ → Matrix J ι ℝ) (U : Matrix J κ ℝ) (η : ℕ → ℝ) (s : Finset ℕ)
    (hη : ∀ n ∈ s, 0 ≤ η n) : frobNorm (∑ n ∈ s, η n • (Z n * (Δ n).transpose * U)) ≤
      frobNorm U * ∑ n ∈ s, η n * opNorm (Z n) * opNorm (Δ n) := by
  refine (frobNorm_sum_le s _).trans ?_
  rw [mul_sum]
  refine sum_le_sum fun n hn => ?_
  have h1 : frobNorm ((Δ n).transpose * U) ≤ frobNorm U * opNorm (Δ n) := by
    rw [← frobNorm_transpose ((Δ n).transpose * U), Matrix.transpose_mul, Matrix.transpose_transpose,
      ← frobNorm_transpose U]
    exact frobNorm_mul_le _ _
  have h2 : frobNorm (Z n * (Δ n).transpose * U) ≤ opNorm (Z n) * (frobNorm U * opNorm (Δ n)) := by
    rw [Matrix.mul_assoc]
    exact (frobNorm_mul_le_left _ _).trans (mul_le_mul_of_nonneg_left h1 (norm_nonneg _))
  rw [frobNorm_smul, abs_of_nonneg (hη n hn)]
  exact (mul_le_mul_of_nonneg_left h2 (hη n hn)).trans (le_of_eq (by ring))

end Norms

section Reader
variable {ι Word J κ : Type*} [Fintype ι] [Fintype Word] [Fintype J]

/-- The summation of the updates of the reader along a direction `U`. -/
theorem reader_telescope {W : ℕ → Matrix Word J ℝ} {Z : ℕ → Matrix Word ι ℝ} {H : ℕ → Matrix J ι ℝ} {η : ℕ → ℝ}
    (h : ∀ n, W (n + 1) = W n - η n • (Z n * (H n).transpose)) (U : Matrix J κ ℝ) {l t : ℕ} (hlt : l ≤ t) :
    W t * U = W l * U - ∑ n ∈ Ico l t, η n • (Z n * (H n).transpose * U) := by
  induction t, hlt using Nat.le_induction with
  | base => rw [Ico_self, sum_empty, sub_zero]
  | succ t ht ih => rw [sum_Ico_succ_top ht, h, Matrix.sub_mul, ih, Matrix.smul_mul, sub_sub]

/-- The part of the contrast outside the natural inputs is orthogonal to them. -/
theorem outside_orthogonal [Fintype κ] (H : Matrix J ι ℝ) (D : Matrix J κ ℝ) :
    H.transpose * (D - H * (pinv H * D)) = 0 := by
  have hs := pinv_spec H
  have key : H.transpose * (H * pinv H) = H.transpose := by
    have h1 : (H * pinv H * H).transpose = H.transpose := by rw [hs.left]
    rwa [Matrix.transpose_mul, hs.range_symm] at h1
  rw [Matrix.mul_sub, ← Matrix.mul_assoc H, ← Matrix.mul_assoc H.transpose, key, sub_self]

/-- The algebraic form of the decomposition for any `D = H_t C + U` with `H_t^* U = 0`. -/
theorem reader_decomposition [Fintype κ] {W : ℕ → Matrix Word J ℝ} {Z : ℕ → Matrix Word ι ℝ} {H : ℕ → Matrix J ι ℝ}
    {η : ℕ → ℝ} (h : ∀ n, W (n + 1) = W n - η n • (Z n * (H n).transpose)) {l t : ℕ} (hlt : l ≤ t)
    {D U : Matrix J κ ℝ} {C : Matrix ι κ ℝ} (hD : D = H t * C + U) (hU : (H t).transpose * U = 0)
    (L : Matrix Word ι ℝ) (T : Matrix Word κ ℝ) : W t * D - T =
      (W t * H t - L) * C + (L * C + W l * U - T) -
        ∑ n ∈ Ico l t, η n • (Z n * (H n - H t).transpose * U) := by
  have h1 : ∑ n ∈ Ico l t, η n • (Z n * (H n - H t).transpose * U) =
      ∑ n ∈ Ico l t, η n • (Z n * (H n).transpose * U) := sum_congr rfl fun n _ => by
    rw [Matrix.transpose_sub, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc (Z n) (H t).transpose U, hU,
      Matrix.mul_zero, sub_zero]
  rw [h1, hD, Matrix.mul_add, reader_telescope h U hlt, Matrix.sub_mul, ← Matrix.mul_assoc]
  abel

variable [DecidableEq ι] (N : NaturalRows ι Word)

/-- The linear part of the map from the reader to the weighted logits. -/
def readerMap (a : ι → J → ℝ) : EuclideanSpace ℝ (Word × J) →L[ℝ] EuclideanSpace ℝ (ι × Word) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun Δ => N.weighted fun x v => ∑ j, Δ (v, j) * a x j
      map_add' := fun Δ Δ' => by
        ext q
        show Real.sqrt (N.w q.1) * ∑ j, (Δ (q.2, j) + Δ' (q.2, j)) * a q.1 j =
          Real.sqrt (N.w q.1) * ∑ j, Δ (q.2, j) * a q.1 j + Real.sqrt (N.w q.1) * ∑ j, Δ' (q.2, j) * a q.1 j
        rw [← mul_add, ← sum_add_distrib]
        exact congrArg _ (sum_congr rfl fun j _ => add_mul _ _ _)
      map_smul' := fun c Δ => by
        ext q
        show Real.sqrt (N.w q.1) * ∑ j, (c * Δ (q.2, j)) * a q.1 j =
          c * (Real.sqrt (N.w q.1) * ∑ j, Δ (q.2, j) * a q.1 j)
        rw [mul_left_comm, mul_sum (a := c)]
        exact congrArg _ (sum_congr rfl fun j _ => mul_assoc _ _ _) }

theorem readerMap_apply (a : ι → J → ℝ) (Δ : EuclideanSpace ℝ (Word × J)) (q : ι × Word) :
    readerMap N a Δ q = Real.sqrt (N.w q.1) * ∑ j, Δ (q.2, j) * a q.1 j := rfl

theorem reader_hasFDerivAt (a : ι → J → ℝ) (b : Word → ℝ) (W : EuclideanSpace ℝ (Word × J)) :
    HasFDerivAt (fun W => N.weighted (NaturalRows.readerLogits a b W)) (readerMap N a) W := by
  have h : (fun W => N.weighted (NaturalRows.readerLogits a b W)) =
      fun W => readerMap N a W + N.weighted fun _ v => b v := by
    funext W
    ext q
    exact mul_add (Real.sqrt (N.w q.1)) (∑ j, W (q.2, j) * a q.1 j) (b q.2)
  rw [h]
  exact (readerMap N a).hasFDerivAt.add_const _

/-- The gradient of the natural NLL in the matrix of an affine reader is the product of the weighted residuals and
the weighted inputs. -/
theorem affine_reader_gradient [Nonempty Word] (a : ι → J → ℝ) (b : Word → ℝ) (W : EuclideanSpace ℝ (Word × J)) :
    gradient (fun W => N.nll univ (NaturalRows.readerLogits a b W)) W =
      asVector (N.residualTable a b W * (N.inputTable a).transpose) := by
  rw [(N.nll_hasGradientAt (reader_hasFDerivAt N a b W) univ).gradient]
  refine ext_inner_right ℝ fun Δ => ?_
  rw [ContinuousLinearMap.adjoint_inner_left, euclid_inner, euclid_inner, Fintype.sum_prod_type,
    Fintype.sum_prod_type, sum_comm]
  refine sum_congr rfl fun v _ => ?_
  obtain ⟨z, hz⟩ : ∃ z : ι → ℝ, ∀ x, z x = N.residual univ (NaturalRows.readerLogits a b W) (x, v) :=
    ⟨_, fun _ => rfl⟩
  have h1 : ∀ x, N.residual univ (NaturalRows.readerLogits a b W) (x, v) * readerMap N a Δ (x, v) =
      ∑ j, z x * (Real.sqrt (N.w x) * a x j) * Δ (v, j) := fun x => by
    rw [readerMap_apply, ← hz, mul_sum, mul_sum]
    exact sum_congr rfl fun j _ => by ring
  have h2 : ∀ j, asVector (N.residualTable a b W * (N.inputTable a).transpose) (v, j) =
      ∑ x, z x * (Real.sqrt (N.w x) * a x j) := fun j => by
    show (N.residualTable a b W * (N.inputTable a).transpose) v j = _
    rw [Matrix.mul_apply]
    exact sum_congr rfl fun x _ => by rw [hz]; rfl
  rw [sum_congr rfl fun x _ => h1 x, sum_comm]
  exact sum_congr rfl fun j _ => by rw [h2, sum_mul]

end Reader

end
end LTIntRelease.LTInt.Ch6
