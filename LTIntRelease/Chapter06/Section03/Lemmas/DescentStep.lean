/- One step of gradient descent on a part of the risk in the presence of the other uses: the common estimate of
Propositions 599 and 631. It is not a statement of the paper. -/
import LTIntRelease.Chapter06.Section01.Lemmas

namespace LTIntRelease.LTInt.Ch6
open scoped InnerProductSpace
noncomputable section

/-- `J` is the part of the risk, `gZ` its gradient, `gB` the gradient of the other part; the step is
`θ - η (gZ + gB)`. The square of `gZ` is at least `κ L`. -/
theorem descent_step {Θ : Type*} [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [CompleteSpace Θ] {J : Θ → ℝ}
    {θ gZ gB : Θ} (hgZ : gZ = gradient J θ) {κ L ρ b η M : ℝ} (h1 : κ * L ≤ ‖gZ‖ ^ 2) (hρ1 : ρ < 1)
    (hη : 0 < η) (hint : -ρ * ‖gZ‖ ^ 2 - b * ‖gZ‖ ≤ ⟪gZ, gB⟫_ℝ)
    (hstep : ∀ t ∈ Set.Icc (0 : ℝ) 1, DifferentiableAt ℝ J (θ + t • (-η • (gZ + gB))) ∧
      ‖gradient J (θ + t • (-η • (gZ + gB))) - gZ‖ ≤ M * ‖t • (-η • (gZ + gB))‖) :
    J (θ - η • (gZ + gB)) ≤ J θ - η * (1 - ρ) * κ / 2 * L + η * b ^ 2 / (2 * (1 - ρ)) +
      M * η ^ 2 / 2 * ‖gZ + gB‖ ^ 2 := by
  have h2 := taylor_step (fun t h => (hstep t h).1) (fun t h => by
    rw [← hgZ]
    exact (hstep t h).2)
  have h3 := (abs_le.1 h2).2
  have h4 : θ + -η • (gZ + gB) = θ - η • (gZ + gB) := by rw [neg_smul, sub_eq_add_neg]
  have h5 : ‖-η • (gZ + gB)‖ ^ 2 = η ^ 2 * ‖gZ + gB‖ ^ 2 := by
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, neg_sq]
  have h6 : ⟪gZ, -η • (gZ + gB)⟫_ℝ = -η * (‖gZ‖ ^ 2 + ⟪gZ, gB⟫_ℝ) := by
    rw [real_inner_smul_right, inner_add_right, real_inner_self_eq_norm_sq]
  rw [← hgZ, h4, h5, h6] at h3
  have hρ' : 0 < 1 - ρ := by linarith
  have h9 : b * ‖gZ‖ ≤ (1 - ρ) * ‖gZ‖ ^ 2 / 2 + b ^ 2 / (2 * (1 - ρ)) := by
    have h10 : (1 - ρ) * ‖gZ‖ ^ 2 / 2 + b ^ 2 / (2 * (1 - ρ)) - b * ‖gZ‖ =
        ((1 - ρ) * ‖gZ‖ - b) ^ 2 / (2 * (1 - ρ)) := by
      field_simp
      ring
    have h11 : 0 ≤ ((1 - ρ) * ‖gZ‖ - b) ^ 2 / (2 * (1 - ρ)) := by positivity
    linarith
  have h12 : (1 - ρ) * ‖gZ‖ ^ 2 / 2 - b ^ 2 / (2 * (1 - ρ)) ≤ ‖gZ‖ ^ 2 + ⟪gZ, gB⟫_ℝ := by linarith
  have h13 := mul_le_mul_of_nonneg_left h12 hη.le
  have h14 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ η * (1 - ρ) / 2)
  have h15 : η * b ^ 2 / (2 * (1 - ρ)) = η * (b ^ 2 / (2 * (1 - ρ))) := by ring
  rw [h15]
  linarith

end
end LTIntRelease.LTInt.Ch6
