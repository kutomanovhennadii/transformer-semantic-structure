/- Auxiliary lemmas for the proofs of Section 8.6 of the paper. They are not statements of the paper;
the statements are in `Section06.lean`. -/
import LTIntRelease.Chapter08.Section06.Definitions

namespace LTIntRelease.LTInt.Ch8
open Finset P04
noncomputable section
universe u v w x

/-! ### Definition 764. Discrepancy vector -/

/-- The squared norm of the discrepancy vector of two laws. -/
theorem lawVector_norm_sq {W : Type u} [Fintype W] {E : Type v} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (q p : W → ℝ) :
    ‖(lawVector q p : DiscrepancySpace W E)‖ ^ 2 = (∑ a, (q a - p a) ^ 2) / 2 := by
  unfold lawVector
  rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
  simp [Real.norm_eq_abs, sq_abs, div_pow, Finset.sum_div]

/-- For two laws the sum of squared differences is at most two. -/
theorem discrepancy_norm_sq_law_le {W : Type u} [Fintype W] {q p : W → ℝ}
    (hq : IsLaw q) (hp : IsLaw p) : ∑ a, (q a - p a) ^ 2 ≤ 2 := by
  have hq1 : ∀ a, q a ≤ 1 := fun a => by
    have := Finset.single_le_sum (f := q) (fun a _ => hq.nonneg a) (mem_univ a)
    rwa [hq.total] at this
  have hp1 : ∀ a, p a ≤ 1 := fun a => by
    have := Finset.single_le_sum (f := p) (fun a _ => hp.nonneg a) (mem_univ a)
    rwa [hp.total] at this
  calc ∑ a, (q a - p a) ^ 2 ≤ ∑ a, (q a + p a) := Finset.sum_le_sum fun a _ => by
        nlinarith [mul_nonneg (hq.nonneg a) (sub_nonneg.2 (hq1 a)),
          mul_nonneg (hp.nonneg a) (sub_nonneg.2 (hp1 a)), mul_nonneg (hq.nonneg a) (hp.nonneg a)]
    _ = 2 := by rw [Finset.sum_add_distrib, hq.total, hp.total]; norm_num

/-- The squared norms of the discrepancy vectors; in particular the norm is at most one. -/
theorem TrialResult.discrepancy_norm_sq {W : Type u} [Fintype W] {E : Type v}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    (∀ q p hq hp, ‖(TrialResult.law q p hq hp : TrialResult W E).discrepancy‖ ^ 2 =
      (∑ a, (q a - p a) ^ 2) / 2) ∧
    (∀ d, ‖(TrialResult.representation d : TrialResult W E).discrepancy‖ ^ 2 =
      ‖d‖ ^ 2 / (1 + ‖d‖ ^ 2)) ∧
    ‖(TrialResult.failure : TrialResult W E).discrepancy‖ ^ 2 = 1 ∧
    ‖(TrialResult.correctUndefined : TrialResult W E).discrepancy‖ ^ 2 = 0 ∧
    ∀ r : TrialResult W E, ‖r.discrepancy‖ ≤ 1 := by
  have hlaw : ∀ q p hq hp, ‖(TrialResult.law q p hq hp : TrialResult W E).discrepancy‖ ^ 2 =
      (∑ a, (q a - p a) ^ 2) / 2 := fun q p _ _ => lawVector_norm_sq q p
  have hrep : ∀ d, ‖(TrialResult.representation d : TrialResult W E).discrepancy‖ ^ 2 =
      ‖d‖ ^ 2 / (1 + ‖d‖ ^ 2) := by
    intro d
    simp only [TrialResult.discrepancy]
    rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
    have h1 : (0 : ℝ) < 1 + ‖d‖ ^ 2 := by positivity
    simp [norm_smul, mul_pow, inv_pow, Real.sq_sqrt h1.le, div_eq_inv_mul]
  have hfail : ‖(TrialResult.failure : TrialResult W E).discrepancy‖ ^ 2 = 1 := by
    simp only [TrialResult.discrepancy]
    rw [WithLp.prod_norm_sq_eq_of_L2]
    simp
  have hund : ‖(TrialResult.correctUndefined : TrialResult W E).discrepancy‖ ^ 2 = 0 := by
    simp [TrialResult.discrepancy]
  refine ⟨hlaw, hrep, hfail, hund, fun r => ?_⟩
  have hsq : ‖r.discrepancy‖ ^ 2 ≤ 1 := by
    cases r with
    | law q p hq hp =>
      rw [hlaw]
      linarith [discrepancy_norm_sq_law_le hq hp]
    | representation d =>
      rw [hrep, div_le_one (by positivity)]
      linarith
    | failure => rw [hfail]
    | correctUndefined => rw [hund]; norm_num
  nlinarith [norm_nonneg r.discrepancy]

namespace CatalogExecution
variable {C : TrialCatalog.{u}} {Θ : Type v} (X : CatalogExecution C Θ)

/-! ### Definition 765. Homomorphism defect -/

/-- The weights of the trials of a catalog are positive. -/
theorem defect_weight_pos (i : C.Index) : 0 < C.weight i :=
  mul_pos (C.μ_pos _) (C.lam_pos _ _)

/-- A sum over all trials is the iterated sum over histories and trials of their weights. -/
theorem defect_sum_index (f : C.Index → ℝ) :
    ∑ i, C.weight i * f i = ∑ h, C.μ h * ∑ j, C.lam h j * f ⟨h, j⟩ := by
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by simp [TrialCatalog.weight, mul_assoc]

/-- The squared norm of the discrepancy vector of a trial is at most one. -/
theorem defect_y_sq_le (θ : Θ) (i : C.Index) : ‖X.y θ i‖ ^ 2 ≤ 1 :=
  pow_le_one₀ (norm_nonneg _)
    ((TrialResult.discrepancy_norm_sq (W := X.Outcome i) (E := X.Port i)).2.2.2.2
      (X.accounted θ i))

/-- The mean square of the discrepancy of a history lies in `[0,1]`. -/
theorem defect_e_mem (θ : Θ) (h : C.History) : 0 ≤ X.e θ h ∧ X.e θ h ≤ 1 := by
  refine ⟨Finset.sum_nonneg fun j _ => mul_nonneg (C.lam_pos h j).le (sq_nonneg _), ?_⟩
  calc X.e θ h ≤ ∑ j, C.lam h j :=
        Finset.sum_le_sum fun j _ => mul_le_of_le_one_right (C.lam_pos h j).le
          (X.defect_y_sq_le θ ⟨h, j⟩)
    _ = 1 := C.lam_sum h

/-- The squared norm of the vector of all discrepancies. -/
theorem defect_norm_Y_sq (θ : Θ) : ‖X.Y θ‖ ^ 2 = ∑ i, C.weight i * ‖X.y θ i‖ ^ 2 := by
  rw [Y, PiLp.norm_sq_eq_of_L2]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [WithLp.equiv_symm_pi_apply]
  rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (defect_weight_pos i).le]

/-- The equality `D = ‖Y‖²` of Definition 765, and `𝒞 ∈ [0,1]`. -/
theorem defect_eq_norm_sq (θ : Θ) :
    X.defect θ = ‖X.Y θ‖ ^ 2 ∧ X.defect θ = ∑ h, C.μ h * X.e θ h ∧
      0 ≤ X.complement θ ∧ X.complement θ ≤ 1 := by
  have hD : X.defect θ = ∑ h, C.μ h * X.e θ h := by
    unfold defect complement c
    have : ∑ h, C.μ h * (1 - X.e θ h) = 1 - ∑ h, C.μ h * X.e θ h := by
      simp only [mul_sub, mul_one, Finset.sum_sub_distrib, C.μ_sum]
    rw [this]; ring
  have hY : ‖X.Y θ‖ ^ 2 = ∑ h, C.μ h * X.e θ h := by
    rw [defect_norm_Y_sq]
    exact defect_sum_index (fun i => ‖X.y θ i‖ ^ 2)
  refine ⟨hD.trans hY.symm, hD, ?_, ?_⟩
  · exact Finset.sum_nonneg fun h _ => mul_nonneg (C.μ_pos h).le
      (by unfold c; linarith [(X.defect_e_mem θ h).2])
  · calc X.complement θ ≤ ∑ h, C.μ h :=
          Finset.sum_le_sum fun h _ => mul_le_of_le_one_right (C.μ_pos h).le
            (by unfold c; linarith [(X.defect_e_mem θ h).1])
      _ = 1 := C.μ_sum

end CatalogExecution

/-! ### Lemma 767. Estimates by histories and trials -/

/-- The mean square of the discrepancy of a history is nonnegative. -/
theorem estimates_e_nonneg {C : TrialCatalog.{u}} {Θ : Type v} (X : CatalogExecution C Θ)
    (θ : Θ) (h : C.History) : 0 ≤ X.e θ h :=
  Finset.sum_nonneg fun j _ => mul_nonneg (C.lam_pos h j).le (sq_nonneg _)

/-! ### Definition 768. Functional defect -/

/-- The loss of a row lies in `[0, upperLoss]` and the conservative bound is at most one. -/
theorem functional_defect_row {W : Type u} [Fintype W] (s : FunctionalStatus W) (e : ℝ)
    (h : s.IsLoss e) : 0 ≤ e ∧ e ≤ s.upperLoss ∧ s.upperLoss ≤ 1 := by
  cases s with
  | compared q p hq hp =>
    have h1 := (TrialResult.discrepancy_norm_sq (W := W) (E := ℝ)).1 q p hq hp
    have h2 := (TrialResult.discrepancy_norm_sq (W := W) (E := ℝ)).2.2.2.2
      (TrialResult.law q p hq hp)
    have h3 := pow_le_one₀ (n := 2) (norm_nonneg _) h2
    rw [h1] at h3
    simp only [FunctionalStatus.IsLoss, FunctionalStatus.upperLoss] at h ⊢
    refine ⟨?_, h.le, h3⟩
    rw [h]
    exact div_nonneg (Finset.sum_nonneg fun a _ => sq_nonneg _) (by norm_num)
  | failed =>
    simp only [FunctionalStatus.IsLoss, FunctionalStatus.upperLoss] at h ⊢
    exact ⟨h.symm ▸ zero_le_one, h.le, le_rfl⟩
  | correctUndefined =>
    simp only [FunctionalStatus.IsLoss, FunctionalStatus.upperLoss] at h ⊢
    exact ⟨h.ge, h.le, zero_le_one⟩
  | unverified =>
    simp only [FunctionalStatus.IsLoss, FunctionalStatus.upperLoss] at h ⊢
    exact ⟨h.1, h.2, le_rfl⟩

/-- The weights of all trials of a catalog have sum one. -/
theorem functional_defect_sum_weight (C : TrialCatalog.{u}) : ∑ i, C.weight i = 1 := by
  rw [Fintype.sum_sigma]
  calc ∑ h, ∑ j, C.weight ⟨h, j⟩ = ∑ h, C.μ h := Finset.sum_congr rfl fun h _ => by
        simp only [TrialCatalog.weight]
        rw [← Finset.mul_sum, C.lam_sum, mul_one]
    _ = 1 := C.μ_sum

/-- The functional defect lies in `[0,1]` and does not exceed its conservative estimate. -/
theorem FunctionalReading.defect_le {C : TrialCatalog.{u}} (F : FunctionalReading C) :
    0 ≤ F.defect ∧ F.defect ≤ F.upperDefect ∧ F.upperDefect ≤ 1 := by
  have hw : ∀ i, 0 < C.weight i := fun i => mul_pos (C.μ_pos _) (C.lam_pos _ _)
  have hrow := fun i => functional_defect_row _ _ (F.isLoss i)
  refine ⟨?_, ?_, ?_⟩
  · exact Finset.sum_nonneg fun i _ => mul_nonneg (hw i).le (hrow i).1
  · exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hrow i).2.1 (hw i).le
  · calc F.upperDefect ≤ ∑ i, C.weight i :=
          Finset.sum_le_sum fun i _ => mul_le_of_le_one_right (hw i).le (hrow i).2.2
      _ = 1 := functional_defect_sum_weight C

/-! ### Lemma 770. Signature error through the natural risk -/

/-- The divergence of the law of an observation of a natural support is nonnegative. -/
theorem signature_error_kl_nonneg (Z : NaturalSupport.{u, v}) (d : Z.Obs) :
    0 ≤ finiteKL (Z.P d) (Z.Q d) :=
  observable_correspondence_kl_nonneg (Z.law_P d).nonneg (Z.law_Q d).nonneg

/-- The natural risk is nonnegative when the weights are. -/
theorem signature_error_risk_nonneg (Z : NaturalSupport.{u, v}) (hω : ∀ d, 0 ≤ Z.ω d) :
    0 ≤ Z.risk :=
  Finset.sum_nonneg fun d _ => mul_nonneg (hω d) (signature_error_kl_nonneg Z d)

/-- The square of the `ℓ₁` distance on one observation is at most twice the divergence. -/
theorem signature_error_term_sq (Z : NaturalSupport.{u, v}) (d : Z.Obs) :
    (∑ a, |Z.Q d a - Z.P d a|) ^ 2 ≤ 2 * finiteKL (Z.P d) (Z.Q d) := by
  have h := pinsker_of_dominated (Z.law_P d) (Z.law_Q d) (Z.dominated d)
  have e : ∑ a, |Z.Q d a - Z.P d a| = 2 * totalVariation (Z.P d) (Z.Q d) := by
    have : ∑ a, |Z.Q d a - Z.P d a| = ∑ a, |Z.P d a - Z.Q d a| :=
      Finset.sum_congr rfl fun a _ => abs_sub_comm _ _
    rw [this]
    unfold totalVariation
    ring
  rw [e]
  nlinarith [h]

/-- Item 1 of Lemma 770 for one support. -/
theorem signature_error_support_bound (Z : NaturalSupport.{u, v}) (m : ℕ) (wmin : ℝ)
    (hw : 0 < wmin) (hcard : Fintype.card Z.Obs ≤ m) (hweight : ∀ d, wmin ≤ Z.ω d) :
    Z.signatureError Z.Q ≤ Real.sqrt (2 * m / wmin) * Real.sqrt Z.risk := by
  have hterm : ∀ d, wmin * (∑ a, |Z.Q d a - Z.P d a|) ^ 2 ≤
      2 * (Z.ω d * finiteKL (Z.P d) (Z.Q d)) := by
    intro d
    have h1 := signature_error_term_sq Z d
    have h2 := signature_error_kl_nonneg Z d
    nlinarith [mul_le_mul_of_nonneg_right (hweight d) h2,
      mul_le_mul_of_nonneg_left h1 hw.le]
  have hsum : wmin * ∑ d, (∑ a, |Z.Q d a - Z.P d a|) ^ 2 ≤ 2 * Z.risk := by
    calc wmin * ∑ d, (∑ a, |Z.Q d a - Z.P d a|) ^ 2
        = ∑ d, wmin * (∑ a, |Z.Q d a - Z.P d a|) ^ 2 := by rw [Finset.mul_sum]
      _ ≤ ∑ d, 2 * (Z.ω d * finiteKL (Z.P d) (Z.Q d)) := Finset.sum_le_sum fun d _ => hterm d
      _ = 2 * Z.risk := by rw [NaturalSupport.risk, Finset.mul_sum]
  have hcs := sq_sum_le_card_mul_sum_sq (s := (univ : Finset Z.Obs))
    (f := fun d => ∑ a, |Z.Q d a - Z.P d a|)
  have hcard' : ((univ : Finset Z.Obs).card : ℝ) ≤ m := by
    rw [Finset.card_univ]
    exact_mod_cast hcard
  have hT : 0 ≤ ∑ d, (∑ a, |Z.Q d a - Z.P d a|) ^ 2 :=
    Finset.sum_nonneg fun d _ => sq_nonneg _
  have hsq : (Z.signatureError Z.Q) ^ 2 ≤ (2 * m / wmin) * Z.risk := by
    rw [show 2 * (m : ℝ) / wmin * Z.risk = (2 * m * Z.risk) / wmin by ring, le_div_iff₀ hw]
    calc (Z.signatureError Z.Q) ^ 2 * wmin
        ≤ (((univ : Finset Z.Obs).card : ℝ) * ∑ d, (∑ a, |Z.Q d a - Z.P d a|) ^ 2) * wmin :=
          mul_le_mul_of_nonneg_right hcs hw.le
      _ = ((univ : Finset Z.Obs).card : ℝ) * (wmin * ∑ d, (∑ a, |Z.Q d a - Z.P d a|) ^ 2) := by
          ring
      _ ≤ m * (2 * Z.risk) :=
          mul_le_mul hcard' hsum (mul_nonneg hw.le hT) (Nat.cast_nonneg m)
      _ = 2 * m * Z.risk := by ring
  rw [← Real.sqrt_mul (by positivity)]
  exact (le_abs_self _).trans (Real.abs_le_sqrt hsq)

/-- Item 2 of Lemma 770 for one support. -/
theorem signature_error_triangle (Z : NaturalSupport.{u, v}) (R : ∀ d, Z.Outcome d → ℝ)
    (B C : ℝ) (hB : ∑ d, ∑ a, |R d a - Z.Q d a| ≤ B)
    (hC : Z.signatureError Z.Q ≤ C * Real.sqrt Z.risk) (hrisk : 0 ≤ Z.risk) :
    (Z.signatureError R) ^ 2 ≤ 2 * (C ^ 2 * Z.risk) + 2 * B ^ 2 := by
  have hle : Z.signatureError R ≤ B + C * Real.sqrt Z.risk := by
    calc Z.signatureError R = ∑ d, ∑ a, |R d a - Z.P d a| := rfl
      _ ≤ ∑ d, ∑ a, (|R d a - Z.Q d a| + |Z.Q d a - Z.P d a|) :=
          Finset.sum_le_sum fun d _ => Finset.sum_le_sum fun a _ =>
            abs_sub_le (R d a) (Z.Q d a) (Z.P d a)
      _ = ∑ d, ∑ a, |R d a - Z.Q d a| + Z.signatureError Z.Q := by
          simp only [Finset.sum_add_distrib]
          rfl
      _ ≤ B + C * Real.sqrt Z.risk := add_le_add hB hC
  have h0 : 0 ≤ Z.signatureError R :=
    Finset.sum_nonneg fun d _ => Finset.sum_nonneg fun a _ => abs_nonneg _
  have hs : Real.sqrt Z.risk ^ 2 = Z.risk := Real.sq_sqrt hrisk
  have hz : (C * Real.sqrt Z.risk) ^ 2 = C ^ 2 * Z.risk := by rw [mul_pow, hs]
  nlinarith [mul_self_le_mul_self h0 hle, sq_nonneg (B - C * Real.sqrt Z.risk)]

end
end LTIntRelease.LTInt.Ch8
