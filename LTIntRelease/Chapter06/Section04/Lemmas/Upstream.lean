/- Auxiliary lemmas for Proposition 615: several steps of gradient descent to the second order, products of
tables, and the gradient of a risk with an independent reader. They are not statements of the paper. -/
import LTIntRelease.Chapter06.Section02.Lemmas
import LTIntRelease.Chapter06.Section04.Lemmas.Birth
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Slope

namespace LTIntRelease.LTInt.Ch6
open scoped InnerProductSpace Topology
open Finset Filter Asymptotics
noncomputable section

/-! ### Several steps of descent -/

/-- Taylor's formula in a ball where the derivative differs from its value at the center by at most
`L ‖x - x₀‖`. -/
theorem taylor_ball {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : E → F} {f' : E → E →L[ℝ] F} {x₀ : E} {ρ L : ℝ} (hL : 0 ≤ L)
    (hf : ∀ x ∈ Metric.ball x₀ ρ, HasFDerivAt f (f' x) x)
    (hl : ∀ x ∈ Metric.ball x₀ ρ, ‖f' x - f' x₀‖ ≤ L * ‖x - x₀‖) {x : E} (hx : x ∈ Metric.ball x₀ ρ) :
    ‖f x - f x₀ - f' x₀ (x - x₀)‖ ≤ L * ‖x - x₀‖ ^ 2 := by
  have h1 : Metric.closedBall x₀ ‖x - x₀‖ ⊆ Metric.ball x₀ ρ :=
    Metric.closedBall_subset_ball (mem_ball_iff_norm.1 hx)
  have h2 := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le' (𝕜 := ℝ) (f := f) (f' := f')
    (φ := f' x₀) (C := L * ‖x - x₀‖) (s := Metric.closedBall x₀ ‖x - x₀‖) (x := x₀) (y := x)
    (fun y hy => (hf y (h1 hy)).hasFDerivWithinAt)
    (fun y hy => (hl y (h1 hy)).trans (mul_le_mul_of_nonneg_left (mem_closedBall_iff_norm.1 hy) hL))
    (convex_closedBall x₀ ‖x - x₀‖) (Metric.mem_closedBall_self (norm_nonneg _))
    (mem_closedBall_iff_norm.2 le_rfl)
  rw [sq, ← mul_assoc]
  exact h2

/-- `n` steps of descent with the step `η` to the second order in `n η`. -/
theorem descent_expansion {Θ : Type*} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] {g : Θ → Θ}
    {D : Θ → Θ →L[ℝ] Θ} {θ₀ : Θ} {ρ L : ℝ} (hρ : 0 < ρ) (hL : 0 ≤ L)
    (hg : ∀ θ ∈ Metric.ball θ₀ ρ, HasFDerivAt g (D θ) θ)
    (hD : ∀ θ ∈ Metric.ball θ₀ ρ, ‖D θ - D θ₀‖ ≤ L * ‖θ - θ₀‖) :
    ∃ K > 0, ∃ τ₀ > 0, ∀ (n : ℕ) (η : ℝ), 0 ≤ η → n * η ≤ τ₀ →
      ‖descent g η θ₀ n - (θ₀ - (n * η) • g θ₀ + ((n.choose 2 : ℝ) * η ^ 2) • D θ₀ (g θ₀))‖ ≤
        K * (n * η) ^ 3 := by
  obtain ⟨M, hM⟩ : ∃ M, M = ‖D θ₀‖ + L * ρ := ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G, G = ‖g θ₀‖ + M * ρ := ⟨_, rfl⟩
  have hM0 : 0 ≤ M := by rw [hM]; positivity
  have hG0 : 0 ≤ G := by rw [hG]; positivity
  have hDM : ‖D θ₀‖ ≤ M := by
    rw [hM]
    have := mul_nonneg hL hρ.le
    linarith
  have hT : ∀ θ ∈ Metric.ball θ₀ ρ, ‖g θ - g θ₀ - D θ₀ (θ - θ₀)‖ ≤ L * ‖θ - θ₀‖ ^ 2 :=
    fun θ hθ => taylor_ball hL hg hD hθ
  have hB : ∀ θ ∈ Metric.ball θ₀ ρ, ‖g θ - g θ₀‖ ≤ M * ‖θ - θ₀‖ := by
    intro θ hθ
    have h1 := hT θ hθ
    have h2 := (D θ₀).le_opNorm (θ - θ₀)
    have h3 := norm_add_le (g θ - g θ₀ - D θ₀ (θ - θ₀)) (D θ₀ (θ - θ₀))
    rw [sub_add_cancel] at h3
    have h4 : L * ‖θ - θ₀‖ ^ 2 ≤ L * ρ * ‖θ - θ₀‖ := by
      rw [sq, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (mem_ball_iff_norm.1 hθ).le hL) (norm_nonneg _)
    rw [hM, add_mul]
    linarith
  have hC : ∀ θ ∈ Metric.ball θ₀ ρ, ‖g θ‖ ≤ G := by
    intro θ hθ
    have h1 := hB θ hθ
    have h2 := norm_add_le (g θ - g θ₀) (g θ₀)
    rw [sub_add_cancel] at h2
    have h3 := mul_le_mul_of_nonneg_left (mem_ball_iff_norm.1 hθ).le hM0
    rw [hG]
    linarith
  have key : ∀ (η : ℝ), 0 ≤ η → ∀ m : ℕ, (m : ℝ) * η ≤ ρ / (G + 1) →
      ‖descent g η θ₀ m - θ₀‖ ≤ m * η * G ∧
      ‖descent g η θ₀ m - θ₀ + (m * η) • g θ₀‖ ≤ M * G * (m * η) ^ 2 ∧
      ‖descent g η θ₀ m - (θ₀ - (m * η) • g θ₀ + ((m.choose 2 : ℝ) * η ^ 2) • D θ₀ (g θ₀))‖ ≤
        (L * G ^ 2 + M * (M * G)) * (m * η) ^ 3 := by
    intro η hη m
    induction m with
    | zero =>
      intro _
      simp [descent, Nat.choose]
    | succ m ih =>
      intro hm
      obtain ⟨a, ha⟩ : ∃ a, a = (m : ℝ) * η := ⟨_, rfl⟩
      have ha0 : 0 ≤ a := by rw [ha]; positivity
      have ha1 : ((m + 1 : ℕ) : ℝ) * η = a + η := by
        rw [ha]
        push_cast
        ring
      rw [ha1] at hm ⊢
      obtain ⟨h1, h2, h3⟩ := ih (by rw [← ha]; linarith)
      rw [← ha] at h1 h2 h3
      obtain ⟨θ, hθ⟩ : ∃ θ, θ = descent g η θ₀ m := ⟨_, rfl⟩
      rw [← hθ] at h1 h2 h3
      have hs : descent g η θ₀ (m + 1) = θ - η • g θ := by
        rw [hθ]
        rfl
      rw [hs]
      have hin : θ ∈ Metric.ball θ₀ ρ := by
        rw [mem_ball_iff_norm]
        have h4 : a * (G + 1) ≤ ρ := by
          rw [← le_div_iff₀ (by positivity)]
          linarith
        rcases ha0.eq_or_lt with h | h
        · rw [← h, zero_mul] at h1
          exact h1.trans_lt hρ
        · have h5 : a * (G + 1) = a * G + a := by ring
          linarith
      have hηn : ∀ v : Θ, ‖η • v‖ = η * ‖v‖ := fun v => by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hη]
      refine ⟨?_, ?_, ?_⟩
      · have e : θ - η • g θ - θ₀ = (θ - θ₀) - η • g θ := by abel
        rw [e]
        refine (norm_sub_le _ _).trans ?_
        rw [hηn, add_mul]
        exact add_le_add h1 (mul_le_mul_of_nonneg_left (hC θ hin) hη)
      · have e : θ - η • g θ - θ₀ + (a + η) • g θ₀ =
            (θ - θ₀ + a • g θ₀) - η • (g θ - g θ₀) := by module
        rw [e]
        refine (norm_sub_le _ _).trans ?_
        rw [hηn]
        have h5 : η * ‖g θ - g θ₀‖ ≤ η * (M * (a * G)) :=
          mul_le_mul_of_nonneg_left ((hB θ hin).trans (mul_le_mul_of_nonneg_left h1 hM0)) hη
        have h6 : 0 ≤ M * G * (a * η + η ^ 2) := by positivity
        have h7 : M * G * (a + η) ^ 2 =
            M * G * a ^ 2 + η * (M * (a * G)) + M * G * (a * η + η ^ 2) := by ring
        linarith
      · have hc : (((m + 1).choose 2 : ℕ) : ℝ) = m + (m.choose 2 : ℝ) := by
          have h5 := Nat.choose_succ_succ' m 1
          rw [Nat.choose_one_right] at h5
          have h6 : (m + 1).choose 2 = m + m.choose 2 := h5
          exact_mod_cast h6
        have e : θ - η • g θ -
            (θ₀ - (a + η) • g θ₀ + ((((m + 1).choose 2 : ℕ) : ℝ) * η ^ 2) • D θ₀ (g θ₀)) =
            (θ - (θ₀ - a • g θ₀ + ((m.choose 2 : ℝ) * η ^ 2) • D θ₀ (g θ₀))) -
              η • ((g θ - g θ₀ - D θ₀ (θ - θ₀)) + D θ₀ (θ - θ₀ + a • g θ₀)) := by
          rw [hc, map_add (D θ₀), map_smul (D θ₀), ha]
          module
        rw [e]
        refine (norm_sub_le _ _).trans ?_
        rw [hηn]
        have h5 : ‖(g θ - g θ₀ - D θ₀ (θ - θ₀)) + D θ₀ (θ - θ₀ + a • g θ₀)‖ ≤
            L * (a * G) ^ 2 + M * (M * G * a ^ 2) := by
          refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
          · exact (hT θ hin).trans
              (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h1 2) hL)
          · exact ((D θ₀).le_opNorm _).trans (mul_le_mul hDM h2 (norm_nonneg _) hM0)
        have h6 := mul_le_mul_of_nonneg_left h5 hη
        have h7 : 0 ≤ (L * G ^ 2 + M * (M * G)) * (2 * a ^ 2 * η + 3 * a * η ^ 2 + η ^ 3) := by
          positivity
        have h8 : (L * G ^ 2 + M * (M * G)) * (a + η) ^ 3 =
            (L * G ^ 2 + M * (M * G)) * a ^ 3 + η * (L * (a * G) ^ 2 + M * (M * G * a ^ 2)) +
              (L * G ^ 2 + M * (M * G)) * (2 * a ^ 2 * η + 3 * a * η ^ 2 + η ^ 3) := by ring
        linarith
  refine ⟨L * G ^ 2 + M * (M * G) + 1, by positivity, ρ / (G + 1), by positivity, fun n η hη hn => ?_⟩
  exact (key η hη n hn).2.2.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))

/-- `n²/4 ≤ C(n, 2)` for `n ≥ 2`, and `C(n, 2) ≤ n²`. -/
theorem choose_two_bounds (n : ℕ) (η : ℝ) : (n.choose 2 : ℝ) * η ^ 2 ≤ (n * η) ^ 2 ∧
    (2 ≤ n → (n * η) ^ 2 ≤ 4 * ((n.choose 2 : ℝ) * η ^ 2)) := by
  have h1 : (n.choose 2 : ℝ) = n * (n - 1) / 2 := Nat.cast_choose_two ℝ n
  have h2 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h3 := sq_nonneg η
  rw [h1, mul_pow]
  constructor
  · refine mul_le_mul_of_nonneg_right ?_ h3
    nlinarith
  · intro h
    have h4 : (2 : ℝ) ≤ n := by exact_mod_cast h
    have h5 : (n : ℝ) ^ 2 ≤ 4 * (n * (n - 1) / 2) := by nlinarith
    have h6 := mul_le_mul_of_nonneg_right h5 h3
    linarith

/-! ### Products of tables -/

section Products
variable {I J K : Type*} [Fintype I] [Fintype J] [Fintype K]

/-- The product of tables as a continuous bilinear map. -/
def mulC : EuclideanSpace ℝ (I × J) →L[ℝ] EuclideanSpace ℝ (J × K) →L[ℝ] EuclideanSpace ℝ (I × K) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A => LinearMap.toContinuousLinearMap
        { toFun := tableMul A
          map_add' := fun B B' => by
            ext p
            show ∑ j, A (p.1, j) * (B (j, p.2) + B' (j, p.2)) =
              ∑ j, A (p.1, j) * B (j, p.2) + ∑ j, A (p.1, j) * B' (j, p.2)
            rw [← sum_add_distrib]
            exact sum_congr rfl fun j _ => mul_add _ _ _
          map_smul' := fun r B => by
            ext p
            show ∑ j, A (p.1, j) * (r * B (j, p.2)) = r * ∑ j, A (p.1, j) * B (j, p.2)
            rw [mul_sum]
            exact sum_congr rfl fun j _ => mul_left_comm _ _ _ }
      map_add' := fun A A' => by
        refine ContinuousLinearMap.ext fun B => ?_
        ext p
        show ∑ j, (A (p.1, j) + A' (p.1, j)) * B (j, p.2) =
          ∑ j, A (p.1, j) * B (j, p.2) + ∑ j, A' (p.1, j) * B (j, p.2)
        rw [← sum_add_distrib]
        exact sum_congr rfl fun j _ => add_mul _ _ _
      map_smul' := fun r A => by
        refine ContinuousLinearMap.ext fun B => ?_
        ext p
        show ∑ j, (r * A (p.1, j)) * B (j, p.2) = r * ∑ j, A (p.1, j) * B (j, p.2)
        rw [mul_sum]
        exact sum_congr rfl fun j _ => mul_assoc _ _ _ }

theorem mulC_apply (A : EuclideanSpace ℝ (I × J)) (B : EuclideanSpace ℝ (J × K)) :
    mulC A B = tableMul A B := rfl

theorem inner_mul_left (z : EuclideanSpace ℝ (I × K)) (A : EuclideanSpace ℝ (I × J))
    (B : EuclideanSpace ℝ (J × K)) : ⟪z, tableMul A B⟫_ℝ = ⟪tableMul z (tableTranspose B), A⟫_ℝ := by
  rw [euclid_inner, euclid_inner, Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  show ∑ k, z (i, k) * ∑ j, A (i, j) * B (j, k) = ∑ j, (∑ k, z (i, k) * B (j, k)) * A (i, j)
  simp only [mul_sum, sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun k _ => by ring

theorem inner_mul_right (z : EuclideanSpace ℝ (I × K)) (A : EuclideanSpace ℝ (I × J))
    (B : EuclideanSpace ℝ (J × K)) : ⟪z, tableMul A B⟫_ℝ = ⟪tableMul (tableTranspose A) z, B⟫_ℝ := by
  rw [euclid_inner, euclid_inner, Fintype.sum_prod_type, Fintype.sum_prod_type]
  show ∑ i, ∑ k, z (i, k) * ∑ j, A (i, j) * B (j, k) = ∑ j, ∑ k, (∑ i, A (i, j) * z (i, k)) * B (j, k)
  simp only [mul_sum, sum_mul]
  rw [sum_comm, sum_comm (s := (univ : Finset J))]
  refine sum_congr rfl fun k _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => by ring

omit [Fintype I] [Fintype K] in
theorem transpose_mul_transpose (z : EuclideanSpace ℝ (I × J)) (B : EuclideanSpace ℝ (K × J)) :
    tableTranspose (tableMul z (tableTranspose B)) = tableMul B (tableTranspose z) := by
  ext p
  show ∑ j, z (p.2, j) * B (p.1, j) = ∑ j, B (p.1, j) * z (p.2, j)
  exact sum_congr rfl fun j _ => mul_comm _ _

/-- A table as an operator, linearly in the table. -/
def tableOp : EuclideanSpace ℝ (I × J) →L[ℝ] EuclideanSpace ℝ J →L[ℝ] EuclideanSpace ℝ I :=
  LinearMap.toContinuousLinearMap
    { toFun := actR
      map_add' := fun A B => by
        refine ContinuousLinearMap.ext fun a => ?_
        show act (A + B) a = act A a + act B a
        rw [← actL_apply, map_add]
        rfl
      map_smul' := fun r A => by
        refine ContinuousLinearMap.ext fun a => ?_
        show act (r • A) a = r • act A a
        rw [← actL_apply, map_smul]
        rfl }

end Products

/-! ### The gradient of a risk with an independent reader -/

section Reader
variable {P M N Ψ : Type*} [Fintype P] [Fintype M] [Fintype N] [NormedAddCommGroup Ψ]
  [InnerProductSpace ℝ Ψ] [CompleteSpace Ψ]

/-- The parameters of the reader. -/
def readerPart : WithLp 2 (EuclideanSpace ℝ (P × M) × Ψ) →L[ℝ] EuclideanSpace ℝ (P × M) :=
  (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (P × M)) Ψ).comp
    (WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (P × M)) Ψ :
      WithLp 2 (EuclideanSpace ℝ (P × M) × Ψ) →L[ℝ] EuclideanSpace ℝ (P × M) × Ψ)

/-- The parameters that compute the inputs of the reader. -/
def inputPart : WithLp 2 (EuclideanSpace ℝ (P × M) × Ψ) →L[ℝ] Ψ :=
  (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (P × M)) Ψ).comp
    (WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (P × M)) Ψ :
      WithLp 2 (EuclideanSpace ℝ (P × M) × Ψ) →L[ℝ] EuclideanSpace ℝ (P × M) × Ψ)

theorem inputPart_norm_le (θ : WithLp 2 (EuclideanSpace ℝ (P × M) × Ψ)) : ‖inputPart θ‖ ≤ ‖θ‖ := by
  refine Ch5.strong_le_of_sq_le (norm_nonneg _) ?_
  rw [WithLp.prod_norm_sq_eq_of_L2 θ]
  show ‖θ.2‖ ^ 2 ≤ _
  have h := sq_nonneg ‖θ.1‖
  linarith

/-- `g_W = z H*` and `g_ψ = J*(W* z)`. -/
theorem reader_gradient {Φ : EuclideanSpace ℝ (P × N) → ℝ} {H : Ψ → EuclideanSpace ℝ (M × N)}
    {W : EuclideanSpace ℝ (P × M)} {ψ : Ψ} {J : Ψ →L[ℝ] EuclideanSpace ℝ (M × N)}
    (hΦ : DifferentiableAt ℝ Φ (tableMul W (H ψ))) (hH : HasFDerivAt H J ψ) :
    HasGradientAt (fun θ : WithLp 2 (EuclideanSpace ℝ (P × M) × Ψ) => Φ (tableMul θ.1 (H θ.2)))
      ((WithLp.equiv 2 (EuclideanSpace ℝ (P × M) × Ψ)).symm
        (tableMul (gradient Φ (tableMul W (H ψ))) (tableTranspose (H ψ)),
          ContinuousLinearMap.adjoint J (tableMul (tableTranspose W) (gradient Φ (tableMul W (H ψ))))))
      ((WithLp.equiv 2 (EuclideanSpace ℝ (P × M) × Ψ)).symm (W, ψ)) := by
  obtain ⟨θ, hθ⟩ : ∃ θ : WithLp 2 (EuclideanSpace ℝ (P × M) × Ψ),
    θ = (WithLp.equiv 2 (EuclideanSpace ℝ (P × M) × Ψ)).symm (W, ψ) := ⟨_, rfl⟩
  have e1 : readerPart θ = W := by rw [hθ]; rfl
  have e2 : inputPart θ = ψ := by rw [hθ]; rfl
  rw [← hθ]
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : WithLp 2 (EuclideanSpace ℝ (P × M) × Ψ) →L[ℝ]
      EuclideanSpace ℝ (M × N) →L[ℝ] EuclideanSpace ℝ (P × N), ∀ θ, Λ θ = mulC (readerPart θ) :=
    ⟨(mulC (I := P) (J := M) (K := N)).comp (readerPart (P := P) (M := M) (Ψ := Ψ)), fun _ => rfl⟩
  obtain ⟨I₂, hI₂⟩ : ∃ I₂ : WithLp 2 (EuclideanSpace ℝ (P × M) × Ψ) →L[ℝ] Ψ, ∀ θ, I₂ θ = inputPart θ :=
    ⟨inputPart (P := P) (M := M) (Ψ := Ψ), fun _ => rfl⟩
  have h2' : HasFDerivAt H J (I₂ θ) := by
    rw [hI₂, e2]
    exact hH
  have h2 : HasFDerivAt (fun θ => H (I₂ θ)) (J.comp I₂) θ := h2'.comp θ I₂.hasFDerivAt
  have h3 := Λ.hasFDerivAt.clm_apply h2
  have h4 : HasFDerivAt Φ (fderiv ℝ Φ (tableMul W (H ψ))) (Λ θ (H (I₂ θ))) := by
    rw [hΛ, hI₂, e1, e2]
    exact hΦ.hasFDerivAt
  have h5 : (fun θ : WithLp 2 (EuclideanSpace ℝ (P × M) × Ψ) => Φ (tableMul θ.1 (H θ.2))) =
      fun θ => Φ (Λ θ (H (I₂ θ))) := funext fun θ => by
    rw [hΛ, hI₂]
    rfl
  rw [h5]
  refine hasGradientAt_of_inner (h4.comp θ h3) fun d => ?_
  show fderiv ℝ Φ (tableMul W (H ψ)) (Λ θ (J (I₂ d)) + Λ d (H (I₂ θ))) = _
  rw [hΛ, hΛ, hI₂, hI₂, e1, e2, grad_inner hΦ, mulC_apply, mulC_apply, inner_add_right, inner_mul_right,
    inner_mul_left, WithLp.prod_inner_apply]
  refine (add_comm _ _).trans ?_
  show _ = ⟪tableMul (gradient Φ (tableMul W (H ψ))) (tableTranspose (H ψ)), readerPart d⟫_ℝ +
    ⟪ContinuousLinearMap.adjoint J (tableMul (tableTranspose W) (gradient Φ (tableMul W (H ψ)))),
      inputPart d⟫_ℝ
  rw [ContinuousLinearMap.adjoint_inner_left]

theorem hasDerivAt_smul_self {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → E}
    (hf : ContinuousAt f 0) : HasDerivAt (fun t => t • f t) (f 0) 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  refine (hf.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : t ≠ 0 := ht
  show f t = t⁻¹ • ((0 + t) • f (0 + t) - (0 : ℝ) • f 0)
  rw [zero_add, zero_smul, sub_zero, smul_smul, inv_mul_cancel₀ ht', one_smul]

theorem gradient_continuous {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {f : E → ℝ} (hf : ContDiff ℝ 1 f) : Continuous (gradient f) :=
  (InnerProductSpace.toDual ℝ E).symm.continuous.comp (hf.continuous_fderiv le_rfl)

/-- The risk of a reader `W` with the inputs `H(ψ)`, as a function of the pair of parameters. -/
def readerRisk (Φ : EuclideanSpace ℝ (P × N) → ℝ) (H : Ψ → EuclideanSpace ℝ (M × N))
    (θ : WithLp 2 (EuclideanSpace ℝ (P × M) × Ψ)) : ℝ := Φ (tableMul θ.1 (H θ.2))

/-- The components of the gradient of the risk at a zero reader and of its derivative along itself. -/
theorem zero_reader {Φ : EuclideanSpace ℝ (P × N) → ℝ} (hΦ : ContDiff ℝ 1 Φ)
    {H : Ψ → EuclideanSpace ℝ (M × N)} {ψ₀ : Ψ} {J : Ψ →L[ℝ] EuclideanSpace ℝ (M × N)}
    (hH : HasFDerivAt H J ψ₀) {θ₀ : WithLp 2 (EuclideanSpace ℝ (P × M) × Ψ)}
    (hθ₀ : θ₀ = (WithLp.equiv 2 (EuclideanSpace ℝ (P × M) × Ψ)).symm (0, ψ₀))
    {D : WithLp 2 (EuclideanSpace ℝ (P × M) × Ψ) →L[ℝ] WithLp 2 (EuclideanSpace ℝ (P × M) × Ψ)}
    (hD : HasFDerivAt (gradient (readerRisk Φ H)) D θ₀) {z₀ : EuclideanSpace ℝ (P × N)}
    (hz₀ : z₀ = gradient Φ 0) :
    inputPart (gradient (readerRisk Φ H) θ₀) = 0 ∧ inputPart (D (gradient (readerRisk Φ H) θ₀)) =
      ContinuousLinearMap.adjoint J (tableMul (tableMul (H ψ₀) (tableTranspose z₀)) z₀) := by
  have hd := hΦ.differentiable le_rfl
  have hmul0 : tableMul (0 : EuclideanSpace ℝ (P × M)) (H ψ₀) = 0 := by
    rw [← mulC_apply, map_zero]
    rfl
  have htr : ∀ (t : ℝ) (A : EuclideanSpace ℝ (P × M)), tableTranspose (t • A) = t • tableTranspose A :=
    fun t A => rfl
  obtain ⟨V, hV⟩ : ∃ V, V = tableMul z₀ (tableTranspose (H ψ₀)) := ⟨_, rfl⟩
  have hg : ∀ W : EuclideanSpace ℝ (P × M), gradient (readerRisk Φ H)
      ((WithLp.equiv 2 (EuclideanSpace ℝ (P × M) × Ψ)).symm (W, ψ₀)) =
      (WithLp.equiv 2 (EuclideanSpace ℝ (P × M) × Ψ)).symm
        (tableMul (gradient Φ (tableMul W (H ψ₀))) (tableTranspose (H ψ₀)),
          ContinuousLinearMap.adjoint J
            (tableMul (tableTranspose W) (gradient Φ (tableMul W (H ψ₀))))) :=
    fun W => (reader_gradient (hd _) hH).gradient
  have hzero : tableTranspose (0 : EuclideanSpace ℝ (P × M)) = 0 := rfl
  have h1 : gradient (readerRisk Φ H) θ₀ =
      (WithLp.equiv 2 (EuclideanSpace ℝ (P × M) × Ψ)).symm (V, 0) := by
    rw [hθ₀, hg, hmul0, ← hz₀, ← hV, hzero, ← mulC_apply (0 : EuclideanSpace ℝ (M × P)), map_zero,
      ContinuousLinearMap.zero_apply, map_zero]
  constructor
  · rw [h1]
    rfl
  · -- the derivative along the line of the reader
    obtain ⟨f, hf⟩ : ∃ f : ℝ → Ψ, f = fun t => ContinuousLinearMap.adjoint J
      (mulC (tableTranspose V) (gradient Φ (mulC (t • V) (H ψ₀)))) := ⟨_, rfl⟩
    have hline : ∀ t : ℝ, inputPart (gradient (readerRisk Φ H)
        (θ₀ + t • gradient (readerRisk Φ H) θ₀)) = t • f t := by
      intro t
      have h2 : θ₀ + t • gradient (readerRisk Φ H) θ₀ =
          (WithLp.equiv 2 (EuclideanSpace ℝ (P × M) × Ψ)).symm (t • V, ψ₀) := by
        rw [h1, hθ₀]
        show (WithLp.equiv 2 (EuclideanSpace ℝ (P × M) × Ψ)).symm
          ((0 : EuclideanSpace ℝ (P × M)) + t • V, ψ₀ + t • (0 : Ψ)) = _
        rw [zero_add, smul_zero, add_zero]
      rw [h2, hg]
      show ContinuousLinearMap.adjoint J
        (tableMul (tableTranspose (t • V)) (gradient Φ (tableMul (t • V) (H ψ₀)))) = _
      rw [htr, hf, ← mulC_apply (t • tableTranspose V), map_smul mulC, ContinuousLinearMap.smul_apply,
        map_smul]
      rfl
    have hfc : Continuous f := by
      rw [hf]
      refine (ContinuousLinearMap.continuous _).comp ((ContinuousLinearMap.continuous _).comp
        ((gradient_continuous hΦ).comp ?_))
      have h3 : (fun t : ℝ => (mulC (t • V) (H ψ₀) : EuclideanSpace ℝ (P × N))) =
          fun t => t • (mulC V (H ψ₀) : EuclideanSpace ℝ (P × N)) := by
        funext t
        rw [map_smul mulC, ContinuousLinearMap.smul_apply]
      rw [h3]
      exact continuous_id.smul continuous_const
    have h4 : HasDerivAt (fun t : ℝ => θ₀ + t • gradient (readerRisk Φ H) θ₀)
        (gradient (readerRisk Φ H) θ₀) 0 := by
      have := ((hasDerivAt_id (0 : ℝ)).smul_const (gradient (readerRisk Φ H) θ₀)).const_add θ₀
      rw [one_smul] at this
      exact this
    have h5 : HasFDerivAt (gradient (readerRisk Φ H)) D
        (θ₀ + (0 : ℝ) • gradient (readerRisk Φ H) θ₀) := by
      rw [zero_smul, add_zero]
      exact hD
    have h6 := (inputPart (P := P) (M := M) (Ψ := Ψ)).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
      (h5.comp_hasDerivAt (0 : ℝ) h4)
    have h7 : HasDerivAt (fun t : ℝ => t • f t)
        (inputPart (D (gradient (readerRisk Φ H) θ₀))) 0 := by
      have h8 : (fun t : ℝ => t • f t) = fun t => inputPart (gradient (readerRisk Φ H)
          (θ₀ + t • gradient (readerRisk Φ H) θ₀)) := funext fun t => (hline t).symm
      rw [h8]
      exact h6
    rw [h7.unique (hasDerivAt_smul_self hfc.continuousAt), hf]
    show ContinuousLinearMap.adjoint J
      (mulC (tableTranspose V) (gradient Φ (mulC ((0 : ℝ) • V) (H ψ₀)))) = _
    rw [zero_smul, map_zero, ContinuousLinearMap.zero_apply, ← hz₀, hV, transpose_mul_transpose]
    rfl

/-- The leading upstream correction of the inputs. -/
theorem upstream_correction {Φ : EuclideanSpace ℝ (P × N) → ℝ} (hΦ : ContDiff ℝ 1 Φ)
    {H : Ψ → EuclideanSpace ℝ (M × N)} {ψ₀ : Ψ} (hH : ContDiffAt ℝ 2 H ψ₀)
    {θ₀ : WithLp 2 (EuclideanSpace ℝ (P × M) × Ψ)}
    (hθ₀ : θ₀ = (WithLp.equiv 2 (EuclideanSpace ℝ (P × M) × Ψ)).symm (0, ψ₀))
    {D : WithLp 2 (EuclideanSpace ℝ (P × M) × Ψ) →
      WithLp 2 (EuclideanSpace ℝ (P × M) × Ψ) →L[ℝ] WithLp 2 (EuclideanSpace ℝ (P × M) × Ψ)}
    {ρ L : ℝ} (hρ : 0 < ρ) (hL : 0 ≤ L)
    (hg : ∀ θ ∈ Metric.ball θ₀ ρ, HasFDerivAt (gradient (readerRisk Φ H)) (D θ) θ)
    (hD : ∀ θ ∈ Metric.ball θ₀ ρ, ‖D θ - D θ₀‖ ≤ L * ‖θ - θ₀‖) {z₀ : EuclideanSpace ℝ (P × N)}
    (hz₀ : z₀ = gradient Φ 0) :
    ∃ K > 0, ∃ τ₀ > 0, ∀ (n : ℕ) (η : ℝ), 0 ≤ η → n * η ≤ τ₀ →
      ‖H (descent (gradient (readerRisk Φ H)) η θ₀ n).2 - H ψ₀ - ((n.choose 2 : ℝ) * η ^ 2) •
        fderiv ℝ H ψ₀ (ContinuousLinearMap.adjoint (fderiv ℝ H ψ₀)
          (tableMul (tableMul (H ψ₀) (tableTranspose z₀)) z₀))‖ ≤ K * (n * η) ^ 3 := by
  obtain ⟨J, hJ⟩ : ∃ J, J = fderiv ℝ H ψ₀ := ⟨_, rfl⟩
  have hHd : HasFDerivAt H J ψ₀ := by
    rw [hJ]
    exact (hH.differentiableAt (by norm_num)).hasFDerivAt
  rw [← hJ]
  obtain ⟨v, hv⟩ : ∃ v, v = ContinuousLinearMap.adjoint J
    (tableMul (tableMul (H ψ₀) (tableTranspose z₀)) z₀) := ⟨_, rfl⟩
  rw [← hv]
  obtain ⟨hg1, hg2⟩ := zero_reader hΦ hHd hθ₀ (hg θ₀ (Metric.mem_ball_self hρ)) hz₀
  rw [← hv] at hg2
  obtain ⟨K₁, hK₁, τ₁, hτ₁, h1⟩ := descent_expansion hρ hL hg hD
  -- the inputs near the initial parameters
  obtain ⟨C, t, ht, hC⟩ := (hH.fderiv_right (m := 1) (by norm_num)).exists_lipschitzOnWith
  have hev : ∀ᶠ ψ in 𝓝 ψ₀, HasFDerivAt H (fderiv ℝ H ψ) ψ ∧ ‖fderiv ℝ H ψ - J‖ ≤ C * ‖ψ - ψ₀‖ := by
    filter_upwards [hH.eventually (by simp), ht] with ψ h2 h3
    refine ⟨(h2.differentiableAt (by norm_num)).hasFDerivAt, ?_⟩
    have h4 := hC.dist_le_mul ψ h3 ψ₀ (mem_of_mem_nhds ht)
    rwa [dist_eq_norm, dist_eq_norm, ← hJ] at h4
  obtain ⟨r, hr, hr'⟩ := Metric.eventually_nhds_iff_ball.1 hev
  have hC0 : (0 : ℝ) ≤ C := C.coe_nonneg
  obtain ⟨q, hq⟩ : ∃ q, q = ‖v‖ + K₁ := ⟨_, rfl⟩
  have hq0 : 0 ≤ q := by rw [hq]; positivity
  refine ⟨C * q ^ 2 + ‖J‖ * K₁ + 1, by positivity, min τ₁ (min 1 (r / (q + 1))), by positivity,
    fun n η hη hn => ?_⟩
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = (n : ℝ) * η := ⟨_, rfl⟩
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = (n.choose 2 : ℝ) * η ^ 2 := ⟨_, rfl⟩
  have h2 := h1 n η hη (hn.trans (min_le_left _ _))
  have h3 := (choose_two_bounds n η).1
  have hκ0 : 0 ≤ κ := by rw [hκ]; positivity
  have hτ0 : 0 ≤ τ := by rw [hτ]; positivity
  rw [← hτ] at hn h2 h3 ⊢
  rw [← hκ] at h2 h3 ⊢
  have hτ1 : τ ≤ 1 := hn.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hτ2 : τ ≤ r / (q + 1) := hn.trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = descent (gradient (readerRisk Φ H)) η θ₀ n := ⟨_, rfl⟩
  rw [← hθ] at h2 ⊢
  obtain ⟨w, hw⟩ : ∃ w, w = inputPart θ - ψ₀ := ⟨_, rfl⟩
  have h4 : ‖w - κ • v‖ ≤ K₁ * τ ^ 3 := by
    refine le_trans (le_of_eq ?_) ((inputPart_norm_le _).trans h2)
    have e0 : inputPart θ₀ = ψ₀ := by rw [hθ₀]; rfl
    rw [map_sub, map_add, map_sub, map_smul, map_smul, hg1, hg2, e0, smul_zero, sub_zero, hw]
    congr 1
    abel
  have hτ3 : τ ^ 3 ≤ τ ^ 2 := pow_le_pow_of_le_one hτ0 hτ1 (by norm_num)
  have h5 : ‖w‖ ≤ q * τ ^ 2 := by
    have h6 := norm_add_le (w - κ • v) (κ • v)
    rw [sub_add_cancel, norm_smul, Real.norm_eq_abs, abs_of_nonneg hκ0] at h6
    have h7 := mul_le_mul_of_nonneg_right h3 (norm_nonneg v)
    have h8 := mul_le_mul_of_nonneg_left hτ3 hK₁.le
    rw [hq, add_mul]
    linarith
  have h6 : inputPart θ ∈ Metric.ball ψ₀ r := by
    rw [mem_ball_iff_norm, ← hw]
    have h7 : τ * (q + 1) ≤ r := (le_div_iff₀ (by positivity)).1 hτ2
    have h8 : τ ^ 2 ≤ τ := by
      rw [sq]
      exact mul_le_of_le_one_right hτ0 hτ1
    have h9 := mul_le_mul_of_nonneg_left h8 hq0
    rcases hτ0.eq_or_lt with h | h
    · rw [← h] at h5
      have h10 : q * (0 : ℝ) ^ 2 = 0 := by ring
      linarith
    · have h10 : τ * (q + 1) = q * τ + τ := by ring
      linarith
  have h7 : ‖H (inputPart θ) - H ψ₀ - J w‖ ≤ C * ‖w‖ ^ 2 := by
    have h8 := taylor_ball (f := H) (f' := fderiv ℝ H) hC0 (fun ψ hψ => (hr' ψ hψ).1)
      (fun ψ hψ => by rw [← hJ]; exact (hr' ψ hψ).2) h6
    rw [← hJ, ← hw] at h8
    exact h8
  have h8 : ‖J (w - κ • v)‖ ≤ ‖J‖ * (K₁ * τ ^ 3) :=
    (J.le_opNorm _).trans (mul_le_mul_of_nonneg_left h4 (norm_nonneg _))
  have e : H (inputPart θ) - H ψ₀ - κ • J v = (H (inputPart θ) - H ψ₀ - J w) + J (w - κ • v) := by
    rw [map_sub, map_smul]
    abel
  show ‖H (inputPart θ) - H ψ₀ - κ • J v‖ ≤ _
  rw [e]
  refine (norm_add_le _ _).trans ?_
  have h9 : C * ‖w‖ ^ 2 ≤ C * q ^ 2 * τ ^ 3 := by
    have h10 : ‖w‖ ^ 2 ≤ (q * τ ^ 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h5 2
    have h11 : τ ^ 4 ≤ τ ^ 3 := pow_le_pow_of_le_one hτ0 hτ1 (by norm_num)
    have h12 : (q * τ ^ 2) ^ 2 = q ^ 2 * τ ^ 4 := by ring
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hC0
    rw [h12] at h10
    exact h10.trans (mul_le_mul_of_nonneg_left h11 (sq_nonneg _))
  have h10 : (C * q ^ 2 + ‖J‖ * K₁ + 1) * τ ^ 3 = C * q ^ 2 * τ ^ 3 + ‖J‖ * (K₁ * τ ^ 3) + τ ^ 3 := by
    ring
  have h11 : 0 ≤ τ ^ 3 := by positivity
  linarith

/-- The normal block of the upstream correction gives new directions. -/
theorem upstream_birth [DecidableEq M] [DecidableEq N] {T : ℕ → ℝ → EuclideanSpace ℝ (M × N)}
    {H₀ B : EuclideanSpace ℝ (M × N)} {K τ₀ : ℝ} (hK : 0 < K) (hτ₀ : 0 < τ₀)
    (h : ∀ (n : ℕ) (η : ℝ), 0 ≤ η → n * η ≤ τ₀ →
      ‖T n η - H₀ - ((n.choose 2 : ℝ) * η ^ 2) • B‖ ≤ K * (n * η) ^ 3)
    {ι : Type*} {l : Filter ι} {n : ι → ℕ} {η : ι → ℝ} (hn : ∀ i, 2 ≤ n i) (hη : ∀ i, 0 < η i)
    (hlim : Tendsto (fun i => n i * η i) l (𝓝 0)) {d j : ℕ}
    (S : ∀ i, Ch5.SingularSystem (actR (T (n i) (η i)) : EuclideanSpace ℝ N →ₗ[ℝ] EuclideanSpace ℝ M) d)
    (SN : Ch5.SingularSystem (normalBlock (actR H₀) (actR B) :
      EuclideanSpace ℝ N →ₗ[ℝ] EuclideanSpace ℝ M) d) (hs : 0 < SN.sv j) :
    (fun i => (S i).sv (Module.finrank ℝ (colSpace (actR H₀)) + j) -
      ((n i).choose 2 : ℝ) * η i ^ 2 * SN.sv j) =o[l] fun i => ((n i).choose 2 : ℝ) * η i ^ 2 := by
  have hτ : ∀ i, 0 < (n i : ℝ) * η i := fun i =>
    mul_pos (by exact_mod_cast (by have := hn i; omega : 0 < n i)) (hη i)
  have hδ0 : ∀ i, 0 < ((n i).choose 2 : ℝ) * η i ^ 2 := fun i => by
    have h1 := (choose_two_bounds (n i) (η i)).2 (hn i)
    have h2 := pow_pos (hτ i) 2
    linarith
  refine birth (T := fun i => actR (T (n i) (η i))) ?_ (Eventually.of_forall hδ0) (actR H₀) (actR B) ?_
    S SN hs
  · have h1 := hlim.pow 2
    rw [zero_pow two_ne_zero] at h1
    exact squeeze_zero (fun i => (hδ0 i).le) (fun i => (choose_two_bounds (n i) (η i)).1) h1
  · obtain ⟨Λ, hΛ⟩ : ∃ Λ, Λ = ‖(tableOp : EuclideanSpace ℝ (M × N) →L[ℝ] EuclideanSpace ℝ N →L[ℝ] EuclideanSpace ℝ M)‖ :=
      ⟨_, rfl⟩
    have hΛ0 : 0 ≤ Λ := hΛ ▸ norm_nonneg
      (tableOp : EuclideanSpace ℝ (M × N) →L[ℝ] EuclideanSpace ℝ N →L[ℝ] EuclideanSpace ℝ M)
    refine isLittleO_iff.2 fun ε hε => ?_
    have h1 : ∀ᶠ i in l, (n i : ℝ) * η i ≤ min τ₀ (ε / (4 * (Λ * K + 1))) :=
      (hlim.eventually (Iio_mem_nhds (by positivity))).mono fun i hi => (Set.mem_Iio.1 hi).le
    filter_upwards [h1] with i hi
    have h2 := h (n i) (η i) (hη i).le (hi.trans (min_le_left _ _))
    have h3 : actR (T (n i) (η i)) - actR H₀ - (((n i).choose 2 : ℝ) * η i ^ 2) • actR B =
        tableOp (T (n i) (η i) - H₀ - (((n i).choose 2 : ℝ) * η i ^ 2) • B) := by
      rw [map_sub, map_sub, map_smul]
      rfl
    rw [h3, Real.norm_eq_abs, abs_of_pos (hδ0 i)]
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    rw [← hΛ]
    refine (mul_le_mul_of_nonneg_left h2 hΛ0).trans ?_
    obtain ⟨τ, hτ'⟩ : ∃ τ, τ = (n i : ℝ) * η i := ⟨_, rfl⟩
    have h4 := (choose_two_bounds (n i) (η i)).2 (hn i)
    have h5 : τ ≤ ε / (4 * (Λ * K + 1)) := by rw [hτ']; exact hi.trans (min_le_right _ _)
    have h6 : 0 < τ := by rw [hτ']; exact hτ i
    rw [← hτ'] at h4 ⊢
    have h7 : τ * (4 * (Λ * K + 1)) ≤ ε := (le_div_iff₀ (by positivity)).1 h5
    calc Λ * (K * τ ^ 3) ≤ (Λ * K + 1) * τ * τ ^ 2 := by
          have h8 : 0 ≤ τ ^ 3 := by positivity
          have h9 : (Λ * K + 1) * τ * τ ^ 2 = Λ * (K * τ ^ 3) + τ ^ 3 := by ring
          linarith
      _ ≤ (Λ * K + 1) * τ * (4 * (((n i).choose 2 : ℝ) * η i ^ 2)) :=
          mul_le_mul_of_nonneg_left h4 (by positivity)
      _ = τ * (4 * (Λ * K + 1)) * (((n i).choose 2 : ℝ) * η i ^ 2) := by ring
      _ ≤ ε * (((n i).choose 2 : ℝ) * η i ^ 2) := mul_le_mul_of_nonneg_right h7 (hδ0 i).le

omit [Fintype P] [Fintype M] [Fintype N] [NormedAddCommGroup Ψ] [InnerProductSpace ℝ Ψ]
  [CompleteSpace Ψ] in
/-- A product with a table of class type on the right is of class type. -/
theorem classTable_mul [Fintype P] {S : Type*} {w : N → ℝ} {σ : N → S} (A : EuclideanSpace ℝ (M × P))
    {z : EuclideanSpace ℝ (P × N)} (hz : ClassTable w σ z) : ClassTable w σ (tableMul A z) := by
  obtain ⟨v, hv⟩ := hz
  refine ⟨fun m s => ∑ p, A (m, p) * v p s, fun m x => ?_⟩
  show ∑ p, A (m, p) * z (p, x) = _
  rw [mul_sum]
  exact sum_congr rfl fun p _ => by rw [hv]; ring

end Reader

end
end LTIntRelease.LTInt.Ch6
