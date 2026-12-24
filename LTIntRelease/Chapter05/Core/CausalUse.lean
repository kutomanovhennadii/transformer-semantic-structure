/- Training risk and causal use.
In the paper: Sections 5.5, 5.6, 5.8, 5.9, 7.2; Appendix H.3.
Related paper statements: Definition 485, Theorem 488, Theorem 489, Theorem 495, Theorem 503,
  Theorem 509, Proposition 512, Corollary 536, Theorem 541, Theorem 554, Definition 686,
  Proposition 692, Proposition 700, Proposition 850. -/
import Mathlib

open scoped InnerProductSpace

namespace LTIntRelease.LTInt.P04

section
variable {E Z : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

-- The directional effect, with exactly the natural orientation. Only used
-- as a certificate when the natural projected observation is nonzero.
/- Paper: Definition 485 "Directional effect" (Section 5.5);
   Theorem 488 "Forced use of a difference" (Section 5.5);
   Theorem 495 "Sign after a joint removal" (Section 5.5). -/
theorem directedUse_eq_inner (y yminus : E) (hy : 0 < ‖y‖) :
    (‖y‖ - ⟪(‖y‖⁻¹ : ℝ) • y, yminus⟫_ℝ) = ⟪(‖y‖⁻¹ : ℝ) • y, y-yminus⟫_ℝ := by
  have heq : ‖y‖⁻¹ * ‖y‖^2 = ‖y‖ := by
    field_simp [ne_of_gt hy]
    ring
  simp only [inner_sub_right, real_inner_smul_left,
    real_inner_self_eq_norm_sq, heq]

/- Paper: Definition 485 "Directional effect" (Section 5.5);
   Proposition 512 "Affine reading" (Section 5.6);
   Corollary 536 "Coincidence of states" (Section 5.8). -/
theorem directedUse_self (y : E) (hy : 0 < ‖y‖) :
    (‖y‖ - ⟪(‖y‖⁻¹ : ℝ) • y, y⟫_ℝ) = 0 := by
  rw [directedUse_eq_inner y y hy, sub_self, inner_zero_right]

/- Paper: Definition 485 "Directional effect" (Section 5.5);
   Theorem 488 "Forced use of a difference" (Section 5.5);
   Proposition 700 "Directed joint causal contrast" (Section 7.2). -/
theorem directedUse_lower (y yminus : E) (B : ℝ)
    (hy : 0 < ‖y‖) (hb : ‖yminus‖ ≤ B) :
    ‖y‖ - B ≤ (‖y‖ - ⟪(‖y‖⁻¹ : ℝ) • y, yminus⟫_ℝ) := by
  have hu : ‖(‖y‖⁻¹ : ℝ) • y‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg y))]
    exact inv_mul_cancel₀ (ne_of_gt hy)
  have hc := real_inner_le_norm ((‖y‖⁻¹ : ℝ) • y) yminus
  rw [hu, one_mul] at hc
  linarith only [hc, hb]

/- Paper: Theorem 488 "Forced use of a difference" (Section 5.5);
   Proposition 512 "Affine reading" (Section 5.6). -/
theorem projected_target_lower (Q : E →ₗ[ℝ] E)
    (hQ : ∀ v, ‖Q v‖ ≤ ‖v‖) (Y F : E) (e : ℝ)
    (herr : ‖Y-F‖ ≤ e) :
    ‖Q F‖ - e ≤ ‖Q Y‖ := by
  have heq : Q F = Q Y - Q (Y-F) := by rw [map_sub]; abel
  have htri : ‖Q F‖ ≤ ‖Q Y‖ + ‖Q (Y-F)‖ := by
    rw [heq]
    exact norm_sub_le _ _
  have h := (hQ (Y-F)).trans herr
  linarith only [htri, h]

-- Taylor/Jensen supplies the decomposition and remainder norm from
-- operators; no causal sign or ablated response bound is postulated.
/- Paper: Theorem 488 "Forced use of a difference" (Section 5.5);
   Theorem 489 "Directional estimate" (Section 5.5). -/
theorem projected_remainder_bound (Q : E →ₗ[ℝ] E)
    (hQ : ∀ v, ‖Q v‖ ≤ ‖v‖) (Yminus base linear rem : E) (B : ℝ)
    (hbase : Q base = 0) (hlinear : Q linear = 0)
    (hTaylor : Yminus = base + linear + rem) (hrem : ‖rem‖ ≤ B) :
    ‖Q Yminus‖ ≤ B := by
  rw [hTaylor, map_add, map_add, hbase, hlinear, zero_add, zero_add]
  exact (hQ rem).trans hrem

-- Use the very same suffix G on the entire live table
-- before and after removal. The abstract weighted Hilbert table and
-- orthogonal projectors are instantiated by the analytical bridge.
/- Paper: Definition 485 "Directional effect" (Section 5.5);
   Theorem 488 "Forced use of a difference" (Section 5.5);
   Theorem 489 "Directional estimate" (Section 5.5);
   Definition 686 "Projection of a record" (Section 7.2);
   Proposition 692 "Correspondence of classes and actual responses" (Section 7.2);
   Proposition 850 "Transfer of the estimate to the contrast" (Appendix H.3). -/
theorem t171_projected_budget (P : Z →ₗ[ℝ] Z) (Q : E →ₗ[ℝ] E)
    (G : Z → E) (z : Z) (F base linear rem : E) (e B : ℝ)
    (hQ : ∀ v, ‖Q v‖ ≤ ‖v‖)
    (hbase : Q base = 0) (hlinear : Q linear = 0)
    (hTaylor : G (z-P z) = base + linear + rem)
    (hrem : ‖rem‖ ≤ B) (herr : ‖G z-F‖ ≤ e)
    (hsmall : e+B < ‖Q F‖) :
    ‖Q F‖-e ≤ ‖Q (G z)‖ ∧
    0 < ‖Q (G z)‖ ∧ ‖Q (G (z-P z))‖ ≤ B ∧
    ‖Q F‖-e-B ≤ (‖(Q (G z))‖ - ⟪(‖(Q (G z))‖⁻¹ : ℝ) • (Q (G z)), (Q (G (z-P z)))⟫_ℝ) ∧
    0 < (‖(Q (G z))‖ - ⟪(‖(Q (G z))‖⁻¹ : ℝ) • (Q (G z)), (Q (G (z-P z)))⟫_ℝ) ∧ P z ≠ 0 := by
  have ha := projected_target_lower Q hQ (G z) F e herr
  have hb := projected_remainder_bound Q hQ (G (z-P z)) base linear rem B
    hbase hlinear hTaylor hrem
  have hB : 0 ≤ B := (norm_nonneg rem).trans hrem
  have hap : 0 < ‖Q (G z)‖ := by linarith only [ha, hB, hsmall]
  have hj := directedUse_lower (Q (G z)) (Q (G (z-P z))) B hap hb
  have hjb : ‖Q F‖-e-B ≤ (‖(Q (G z))‖ - ⟪(‖(Q (G z))‖⁻¹ : ℝ) • (Q (G z)), (Q (G (z-P z)))⟫_ℝ) := by
    linarith only [ha, hj]
  have hsign : 0 < (‖(Q (G z))‖ - ⟪(‖(Q (G z))‖⁻¹ : ℝ) • (Q (G z)), (Q (G (z-P z)))⟫_ℝ) := by
    linarith only [hjb, hsmall]
  refine ⟨ha, hap, hb, hjb, hsign, ?_⟩
  intro hz
  rw [hz, sub_zero, directedUse_self _ hap] at hsign
  exact (lt_irrefl 0) hsign

/- Paper: Theorem 488 "Forced use of a difference" (Section 5.5);
   Theorem 489 "Directional estimate" (Section 5.5);
   Theorem 503 "Transmission of strong directions" (Section 5.6). -/
theorem component_norm_lower (P : Z →ₗ[ℝ] Z) (Q : E →ₗ[ℝ] E)
    (G : Z → E) (z : Z) (F : E) (e B L : ℝ)
    (hQ : ∀ v, ‖Q v‖ ≤ ‖v‖)
    (herr : ‖G z-F‖ ≤ e) (hb : ‖Q (G (z-P z))‖ ≤ B)
    (hLip : ‖G z-G (z-P z)‖ ≤ L*‖P z‖) (hL : 0 < L) :
    (‖Q F‖-e-B)/L ≤ ‖P z‖ := by
  have ha := projected_target_lower Q hQ (G z) F e herr
  have heq : Q (G z) = Q (G z-G (z-P z)) + Q (G (z-P z)) := by
    rw [map_sub]; abel
  have ht : ‖Q (G z)‖ ≤ ‖Q (G z-G (z-P z))‖ + ‖Q (G (z-P z))‖ := by
    conv_lhs => rw [heq]
    exact norm_add_le _ _
  have hl := (hQ (G z-G (z-P z))).trans hLip
  apply (div_le_iff₀ hL).2
  linarith only [ha, hb, ht, hl, mul_comm L ‖P z‖]

-- One fixed group intervention, natural orientation.
/- Paper: Theorem 488 "Forced use of a difference" (Section 5.5);
   Theorem 495 "Sign after a joint removal" (Section 5.5);
   Theorem 509 "Transfer over natural states" (Section 5.6);
   Proposition 700 "Directed joint causal contrast" (Section 7.2). -/
theorem directional_form_positive (a b : E) (h : ‖b‖ < ‖a‖) :
    0 < ⟪a, a-b⟫_ℝ := by
  rw [inner_sub_right, real_inner_self_eq_norm_sq]
  have hpos : 0 < ‖a‖ := (norm_nonneg b).trans_lt h
  have hc := real_inner_le_norm a b
  have hp := mul_pos hpos (sub_pos.mpr h)
  nlinarith only [hc, hp]

-- Conditional log-normalizer term remains explicit.
/- Paper: Theorem 541 "Cost of removal and sign" (Section 5.8). -/
theorem risk_sign_lower (q t d : E) (gamma Rd Phi : ℝ)
    (hg : 0 ≤ gamma) (hR : Rd-Phi = gamma*⟪t,d⟫_ℝ) :
    Rd-Phi-gamma*‖q-t‖*‖d‖ ≤ gamma*⟪q,d⟫_ℝ := by
  have hc := (abs_le.mp (abs_real_inner_le_norm (q-t) d)).1
  rw [inner_sub_left] at hc
  have hm := mul_le_mul_of_nonneg_left hc hg
  nlinarith only [hm, hR]

end

section
variable {H M V : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
  [NormedAddCommGroup M] [NormedSpace ℝ M]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

-- SA.2 and its directional consequence, on the declared spectral
-- subspace. The Hilbert-Schmidt/SVD and physical Jacobian links remain
-- analytical; the factor bound is not inferred from output accuracy alone.
/- Paper: Theorem 503 "Transmission of strong directions" (Section 5.6);
   Theorem 509 "Transfer over natural states" (Section 5.6);
   Proposition 512 "Affine reading" (Section 5.6);
   Theorem 554 "Share of direct reading" (Section 5.9). -/
theorem spectral_factor_lower (A : H →ₗ[ℝ] V)
    (J : H →ₗ[ℝ] M) (D : M →ₗ[ℝ] V)
    (v : H) (s delta L : ℝ)
    (hs : s*‖v‖ ≤ ‖A v‖)
    (he : ‖A v-D (J v)‖ ≤ delta*‖v‖)
    (hD : ‖D (J v)‖ ≤ L*‖J v‖) :
    (s-delta)*‖v‖ ≤ L*‖J v‖ := by
  have heq : A v = (A v-D (J v)) + D (J v) := by abel
  have htri : ‖A v‖ ≤ ‖A v-D (J v)‖ + ‖D (J v)‖ := by
    conv_lhs => rw [heq]
    exact norm_add_le _ _
  nlinarith only [hs, he, hD, htri]

/- Paper: Theorem 488 "Forced use of a difference" (Section 5.5);
   Theorem 503 "Transmission of strong directions" (Section 5.6);
   Theorem 509 "Transfer over natural states" (Section 5.6);
   Proposition 512 "Affine reading" (Section 5.6);
   Theorem 554 "Share of direct reading" (Section 5.9). -/
theorem spectral_factor_injective (J : H →ₗ[ℝ] M) (s L : ℝ)
    (hs : 0 < s) (h : ∀ v, s*‖v‖ ≤ L*‖J v‖) :
    Function.Injective J := by
  intro x y hxy
  have hz := h (x-y)
  rw [map_sub, hxy, sub_self, norm_zero, mul_zero] at hz
  have hn : ‖x-y‖ = 0 := by
    by_contra hn
    exact (not_lt_of_ge hz) (mul_pos hs (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hn)))
  exact sub_eq_zero.mp (norm_eq_zero.mp hn)

end
end LTIntRelease.LTInt.P04
