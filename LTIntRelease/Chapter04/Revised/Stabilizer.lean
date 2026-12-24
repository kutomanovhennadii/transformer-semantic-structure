/- Operational factorization and semantic capacity.
In the paper: Section 3.7.
Related paper statements: Proposition 303. -/
import Mathlib

/- The stabilizer of RMS normalization. If N_ε ∘ A = B ∘ N_ε for linear A and B, with A injective, then B = A and A preserves norms. The proof compares the equality at x and 2 • x. -/

namespace LTIntRelease.LTInt.P03R

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/- RMS normalization of width δ with regularization constant ε. -/

/- Paper: Proposition 303 "Stabilizer of RMS normalization" (Section 3.7). -/
noncomputable def rmsNorm (δ ε : ℝ) (x : V) : V :=
  (Real.sqrt (‖x‖ ^ 2 / δ + ε))⁻¹ • x

/- Scalar consequence: (a+ε)(4b+ε) = (4a+ε)(b+ε) and ε > 0 imply a = b. -/

theorem quad_compare {a b ε : ℝ} (hε : 0 < ε)
    (h : (a + ε) * (4 * b + ε) = (4 * a + ε) * (b + ε)) : a = b := by
  have h3 : (b - a) * (3 * ε) = 0 := by linarith [h]
  rcases mul_eq_zero.mp h3 with h4 | h4
  · linarith
  · linarith

/- The RMS-normalization stabilizer for ε > 0. -/

/- Paper: Proposition 303 "Stabilizer of RMS normalization" (Section 3.7). -/
theorem rmsNorm_stabilizer {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε)
    (A B : V →ₗ[ℝ] V) (hA : Function.Injective A)
    (h : ∀ x, rmsNorm δ ε (A x) = B (rmsNorm δ ε x)) :
    B = A ∧ ∀ x, ‖A x‖ = ‖x‖ := by
  have key : ∀ x, A x = B x ∧ ‖A x‖ = ‖x‖ := by
    intro x
    by_cases hx : x = 0
    · subst hx; simp
    have hAx : A x ≠ 0 := fun h0 => hx (hA (by rw [h0, map_zero]))
    have ha0 : 0 ≤ ‖A x‖ ^ 2 / δ := by positivity
    have hb0 : 0 ≤ ‖x‖ ^ 2 / δ := by positivity
    set a := ‖A x‖ ^ 2 / δ with ha
    set b := ‖x‖ ^ 2 / δ with hb
    set p := Real.sqrt (a + ε) with hp
    set q := Real.sqrt (b + ε) with hq
    set r := Real.sqrt (4 * a + ε) with hr
    set s := Real.sqrt (4 * b + ε) with hs
    have pp : 0 < p := Real.sqrt_pos.mpr (by linarith)
    have qp : 0 < q := Real.sqrt_pos.mpr (by linarith)
    have rp : 0 < r := Real.sqrt_pos.mpr (by linarith)
    have sp : 0 < s := Real.sqrt_pos.mpr (by linarith)
    have h1 : p⁻¹ • A x = q⁻¹ • B x := by
      have := h x
      simpa [rmsNorm, map_smul, ← ha, ← hb, ← hp, ← hq] using this
    have h2 : r⁻¹ • ((2 : ℝ) • A x) = s⁻¹ • ((2 : ℝ) • B x) := by
      have := h ((2 : ℝ) • x)
      have e1 : ‖(2 : ℝ) • A x‖ ^ 2 / δ = 4 * a := by
        rw [norm_smul, ha]; simp only [Real.norm_ofNat]; ring
      have e2 : ‖(2 : ℝ) • x‖ ^ 2 / δ = 4 * b := by
        rw [norm_smul, hb]; simp only [Real.norm_ofNat]; ring
      simp only [rmsNorm, map_smul] at this
      rw [e1, e2] at this
      exact this
    -- Express A x in terms of B x in two ways.
    have g1 : A x = (p * q⁻¹) • B x := by
      have := congrArg (fun v => p • v) h1
      simp only [smul_smul, mul_inv_cancel₀ pp.ne', one_smul] at this
      exact this
    have g2 : A x = (r * s⁻¹) • B x := by
      have := congrArg (fun v => (r * (2 : ℝ)⁻¹) • v) h2
      simp only [smul_smul] at this
      have c1 : r * (2 : ℝ)⁻¹ * (r⁻¹ * 2) = 1 := by field_simp
      have c2 : r * (2 : ℝ)⁻¹ * (s⁻¹ * 2) = r * s⁻¹ := by field_simp
      rw [c1, c2, one_smul] at this
      exact this
    have hBx : B x ≠ 0 := by
      intro h0; apply hAx; rw [g1, h0, smul_zero]
    have hc : p * q⁻¹ = r * s⁻¹ := by
      have := g1.symm.trans g2
      exact smul_left_injective ℝ hBx this
    have hps : p * s = r * q := by
      field_simp at hc; linarith [hc]
    have hsq : (a + ε) * (4 * b + ε) = (4 * a + ε) * (b + ε) := by
      have := congrArg (fun t => t ^ 2) hps
      simp only [mul_pow] at this
      rw [hp, hq, hr, hs, Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith),
        Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith)] at this
      exact this
    have hab : a = b := quad_compare hε hsq
    have hpq : p = q := by rw [hp, hq, hab]
    refine ⟨?_, ?_⟩
    · rw [g1, hpq, mul_inv_cancel₀ qp.ne', one_smul]
    · have h6 : ‖A x‖ ^ 2 / δ = ‖x‖ ^ 2 / δ := by rw [← ha, ← hb]; exact hab
      have h5 : ‖A x‖ ^ 2 = ‖x‖ ^ 2 := (div_left_inj' hδ.ne').mp h6
      nlinarith [norm_nonneg (A x), norm_nonneg x, h5]
  exact ⟨LinearMap.ext fun x => (key x).1.symm, fun x => (key x).2⟩

/- Conversely, an isometry commutes with RMS normalization. -/

/- Paper: Proposition 303 "Stabilizer of RMS normalization" (Section 3.7). -/
theorem rmsNorm_isometry {δ ε : ℝ} (A : V →ₗ[ℝ] V) (hA : ∀ x, ‖A x‖ = ‖x‖) (x : V) :
    rmsNorm δ ε (A x) = A (rmsNorm δ ε x) := by
  simp [rmsNorm, map_smul, hA]

/- RMS normalization vanishes only at zero. -/

/- Paper: Proposition 303 "Stabilizer of RMS normalization" (Section 3.7). -/
theorem rmsNorm_eq_zero_iff {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) (x : V) :
    rmsNorm δ ε x = 0 ↔ x = 0 := by
  have : 0 < Real.sqrt (‖x‖ ^ 2 / δ + ε) := Real.sqrt_pos.mpr (by positivity)
  simp [rmsNorm, smul_eq_zero, this.ne']

end LTIntRelease.LTInt.P03R

