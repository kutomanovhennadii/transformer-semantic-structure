/- Formation and reuse of semantic structures.
In the paper: Sections 6.5, 6.6.
Related paper statements: Lemma 619, Theorem 621, Theorem 623. -/
import LTIntRelease.Chapter06.Core.MixedTable

namespace LTIntRelease.LTInt.P05
open Finset
open scoped BigOperators RealInnerProductSpace InnerProductSpace
noncomputable section
section Reuse
variable {S H : Type*} [Fintype S] [DecidableEq S]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

def rowMean (p : S → ℝ) (m : S → S → H) (t : S) : H :=
  weightedMean p (m t)

def rowRegeneration (p : S → ℝ) (m : S → S → H) (t : S) : ℝ :=
  weightedRMS p (weightedCenter p (m t))

def regenerationBar (p : S → ℝ) (m : S → S → H) : ℝ :=
  Real.sqrt (∑ s, p s*(rowRegeneration p m s)^2)

def regenerationHat (p : S → ℝ) (m : S → S → H) : ℝ :=
  Real.sqrt (∑ s, (1-p s)*(rowRegeneration p m s)^2)

/- Paper: Theorem 621 "Decomposition and test by substitution" (Section 6.5). -/
theorem centered_indicator_norm_sq (p : S → ℝ) (hp1 : ∑ s, p s = 1)
    (s : S) :
    (∑ u, p u*((if u = s then (1:ℝ) else 0)-p s)^2) =
      p s*(1-p s) := by
  classical
  have he : ∀ u, p u*((if u = s then (1:ℝ) else 0)-p s)^2 =
      (if u = s then p u*(1-2*p s) else 0)+p u*(p s)^2 := by
    intro u
    by_cases hu : u=s <;> simp [hu] <;> ring
  simp_rw [he]
  rw [Finset.sum_add_distrib,Finset.sum_ite_eq',if_pos (mem_univ s),
    ← Finset.sum_mul,hp1,one_mul]
  ring

-- Exact rarity factor from centered indicator, not a uniform bound over
-- recipient classes. The singleton case p_s=1 is included.
/- Paper: Theorem 621 "Decomposition and test by substitution" (Section 6.5). -/
theorem diagonal_defect_sq (p : S → ℝ) (hp : ∀ s, 0 < p s)
    (hp1 : ∑ s, p s = 1) (m : S → S → H) (s : S) :
    p s*‖m s s-rowMean p m s‖^2 ≤
      (1-p s)*(rowRegeneration p m s)^2 := by
  let z := weightedCenter p (m s)
  let chi : S → ℝ := fun u => (if u=s then 1 else 0)-p s
  have hz : ∑ u, p u • z u = 0 := weighted_mean_center_zero p hp1 (m s)
  have he : (∑ u, (p u*chi u) • z u) = p s • z s := by
    calc
      _ = ∑ u, ((if u=s then p u • z u else 0) - p s • (p u • z u)) := by
        apply Finset.sum_congr rfl
        intro u hu
        by_cases he : u=s <;> simp [chi,he,mul_sub,sub_smul,smul_smul,mul_comm]
      _ = _ := by
        rw [Finset.sum_sub_distrib,← Finset.smul_sum,hz,smul_zero,sub_zero]
        simp
  have H := weighted_vector_CS p chi (fun u => (hp u).le) z
  rw [he,norm_smul,Real.norm_eq_abs,abs_of_pos (hp s),mul_pow] at H
  rw [show (∑ u, p u*(chi u)^2) = p s*(1-p s) from
        centered_indicator_norm_sq p hp1 s] at H
  rw [← weightedRMS_sq p z (fun u => (hp u).le)] at H
  have H' : p s * (p s * ‖z s‖^2) ≤
      p s * ((1-p s) * weightedRMS p z ^ 2) := by nlinarith
  exact (mul_le_mul_left (hp s)).mp H'

/- Paper: Theorem 621 "Decomposition and test by substitution" (Section 6.5). -/
theorem diagonal_defect_pointwise (p : S → ℝ) (hp : ∀ s, 0 < p s)
    (hp1 : ∑ s, p s = 1) (m : S → S → H) (s : S) :
    ‖m s s-rowMean p m s‖ ≤
      Real.sqrt ((1-p s)/p s)*rowRegeneration p m s := by
  have hps : p s ≤ 1 := by
    rw [← hp1]
    exact Finset.single_le_sum (fun t _ => (hp t).le) (mem_univ s)
  have hs : 0 ≤ (1-p s)/p s := div_nonneg (by linarith) (hp s).le
  have H := diagonal_defect_sq p hp hp1 m s
  have hsq : ‖m s s-rowMean p m s‖^2 ≤
      ((1-p s)/p s)*(rowRegeneration p m s)^2 := by
    apply (mul_le_mul_left (hp s)).mp
    have he : p s * (((1-p s)/p s)*(rowRegeneration p m s)^2) =
        (1-p s)*(rowRegeneration p m s)^2 := by
      field_simp [(hp s).ne']
    rw [he]
    exact H
  have H' : (Real.sqrt ((1-p s)/p s)*rowRegeneration p m s)^2 =
      ((1-p s)/p s)*(rowRegeneration p m s)^2 := by
    rw [mul_pow,Real.sq_sqrt hs]
  rw [← H'] at hsq
  have hn : 0 ≤ Real.sqrt ((1-p s)/p s)*rowRegeneration p m s :=
    mul_nonneg (Real.sqrt_nonneg _) (weightedRMS_nonneg _ _)
  nlinarith [norm_nonneg (m s s-rowMean p m s)]

/- Paper: Theorem 621 "Decomposition and test by substitution" (Section 6.5). -/
theorem diagonal_defect_rms (p : S → ℝ) (hp : ∀ s, 0 < p s)
    (hp1 : ∑ s, p s = 1) (m : S → S → H) :
    weightedRMS p (fun s => m s s-rowMean p m s) ≤ regenerationHat p m := by
  have hnon : ∀ s, 0 ≤ 1-p s := by
    intro s
    have hs : p s ≤ 1 := by
      rw [← hp1]
      exact Finset.single_le_sum (fun t _ => (hp t).le) (mem_univ s)
    linarith
  have hh : 0 ≤ ∑ s, (1-p s)*(rowRegeneration p m s)^2 :=
    Finset.sum_nonneg (fun s _ => mul_nonneg (hnon s) (sq_nonneg _))
  have H : weightedRMS p (fun s => m s s-rowMean p m s)^2 ≤
      regenerationHat p m ^ 2 := by
    rw [weightedRMS_sq p _ (fun s => (hp s).le),regenerationHat,Real.sq_sqrt hh]
    exact Finset.sum_le_sum (fun s _ => diagonal_defect_sq p hp hp1 m s)
  exact le_of_sq_le_sq H (Real.sqrt_nonneg _)

-- M is the FULL context-centered class response, hence H is the
-- weighted context Hilbert space, not a single summary score.
theorem value_content_error (p : S → ℝ) (hp : ∀ s, 0 < p s)
    (hp1 : ∑ s, p s = 1) (m : S → S → H) :
    weightedRMS p (fun s => weightedCenter p (fun t => m t t) s -
        weightedCenter p (rowMean p m) s) ≤ regenerationHat p m := by
  have he : (fun s => weightedCenter p (fun t => m t t) s -
      weightedCenter p (rowMean p m) s) =
      weightedCenter p (fun s => m s s-rowMean p m s) := by
    funext s
    exact (weighted_center_sub p (fun t => m t t) (rowMean p m) s).symm
  rw [he]
  exact (weighted_center_contraction p (fun s => (hp s).le) hp1
    (fun s => m s s-rowMean p m s)).trans (diagonal_defect_rms p hp hp1 m)

-- The bound before inserting the natural error bound by conditional/context
-- contraction. The bound uses the actual language constructor target f.
/- Paper: Theorem 621 "Decomposition and test by substitution" (Section 6.5). -/
theorem class_constructor_error (p : S → ℝ) (hp : ∀ s, 0 < p s)
    (hp1 : ∑ s, p s = 1) (m : S → S → H) (f : S → H) :
    weightedRMS p (fun s => rowMean p m s-f s) ≤
      regenerationHat p m + weightedRMS p (fun s => m s s-f s) := by
  have he : (fun s => rowMean p m s-f s) =
      fun s => (rowMean p m s-m s s)+(m s s-f s) := by
    funext s
    abel
  rw [he]
  have hrev : weightedRMS p (fun s => rowMean p m s-m s s) =
      weightedRMS p (fun s => m s s-rowMean p m s) := by
    have H : weightedRMS p (fun s => rowMean p m s-m s s)^2 =
        weightedRMS p (fun s => m s s-rowMean p m s)^2 := by
      rw [weightedRMS_sq p _ (fun s => (hp s).le),
        weightedRMS_sq p _ (fun s => (hp s).le)]
      apply Finset.sum_congr rfl
      intro s hs
      rw [norm_sub_rev]
    nlinarith [weightedRMS_nonneg p (fun s => rowMean p m s-m s s),
      weightedRMS_nonneg p (fun s => m s s-rowMean p m s)]
  exact (weightedRMS_triangle p _ _).trans
    (by rw [hrev]; exact add_le_add_right (diagonal_defect_rms p hp hp1 m) _)

-- Exact swap RMS in the product of the donor and recipient measures.
def swapRMS (p : S → ℝ) (m : S → S → H) (f : S → H) : ℝ :=
  weightedRMS p (fun s => weightedL2 p (fun u => m s u-f s))

/- Paper: Theorem 621 "Decomposition and test by substitution" (Section 6.5). -/
theorem swap_variance_lower (p : S → ℝ) (hp : ∀ s, 0 < p s)
    (hp1 : ∑ s, p s = 1) (m : S → S → H) (f : S → H) :
    regenerationBar p m ≤ swapRMS p m f := by
  have hn : 0 ≤ ∑ s, p s*(rowRegeneration p m s)^2 :=
    Finset.sum_nonneg (fun s _ => mul_nonneg (hp s).le (sq_nonneg _))
  have hsq : regenerationBar p m ^ 2 ≤ swapRMS p m f ^ 2 := by
    rw [regenerationBar,Real.sq_sqrt hn,swapRMS,weightedRMS_sq p _ (fun s => (hp s).le)]
    apply Finset.sum_le_sum
    intro s hs
    have H := weighted_variance_split p (fun s => (hp s).le) hp1 (m s) (f s)
    change weightedRMS p (fun u => m s u-f s)^2 =
        rowRegeneration p m s ^ 2 + ‖rowMean p m s-f s‖^2 at H
    change p s * rowRegeneration p m s ^ 2 ≤
      p s * weightedRMS p (fun u => m s u-f s)^2
    apply mul_le_mul_of_nonneg_left _ (hp s).le
    linarith [sq_nonneg ‖rowMean p m s-f s‖]
  exact le_of_sq_le_sq hsq (weightedRMS_nonneg _ _)

/- Paper: Theorem 621 "Decomposition and test by substitution" (Section 6.5). -/
theorem swap_error_upper (p : S → ℝ) (hp : ∀ s, 0 < p s)
    (hp1 : ∑ s, p s = 1) (m : S → S → H) (f : S → H) :
    swapRMS p m f ≤ regenerationBar p m + regenerationHat p m +
      weightedRMS p (fun s => m s s-f s) := by
  let A := fun s => weightedL2 p (weightedCenter p (m s))
  let B := fun s => weightedL2 p (fun _ : S => rowMean p m s-f s)
  have he : (fun s => weightedL2 p (fun u => m s u-f s)) =
      fun s => A s+B s := by
    funext s
    dsimp [A,B]
    rw [← weightedL2_add]
    congr 1
    funext u
    unfold weightedCenter rowMean
    abel
  have hA : weightedRMS p A = regenerationBar p m := by
    have H : weightedRMS p A ^ 2 = regenerationBar p m ^ 2 := by
      rw [weightedRMS_sq p _ (fun s => (hp s).le),regenerationBar,
        Real.sq_sqrt (Finset.sum_nonneg (fun s _ => mul_nonneg (hp s).le (sq_nonneg _)))]
      rfl
    exact (sq_eq_sq₀ (weightedRMS_nonneg p A) (Real.sqrt_nonneg _)).mp H
  have hB : weightedRMS p B = weightedRMS p (fun s => rowMean p m s-f s) := by
    have H : weightedRMS p B ^ 2 = weightedRMS p (fun s => rowMean p m s-f s)^2 := by
      rw [weightedRMS_sq p _ (fun s => (hp s).le),
        weightedRMS_sq p _ (fun s => (hp s).le)]
      apply Finset.sum_congr rfl
      intro s hs
      change p s * weightedRMS p (fun _ : S => rowMean p m s-f s)^2 = _
      rw [weightedRMS_const p (fun s => (hp s).le) hp1]
    nlinarith [weightedRMS_nonneg p B,weightedRMS_nonneg p (fun s => rowMean p m s-f s)]
  unfold swapRMS
  rw [he]
  have H := weightedRMS_triangle p A B
  rw [hA,hB] at H
  linarith [class_constructor_error p hp hp1 m f]

-- Separation in the context Hilbert norm. Exact separation is a conclusion
-- about the same response to a value, not about a fitted classifier.
/- Paper: Theorem 621 "Decomposition and test by substitution" (Section 6.5). -/
theorem class_separation (p : S → ℝ) (hp : ∀ s, 0 < p s)
    (hp1 : ∑ s, p s = 1) (m : S → S → H) (f : S → H) (s t : S)
    (gap : ‖f s-f t‖ >
      (Real.sqrt ((1-p s)/p s)*rowRegeneration p m s + ‖m s s-f s‖) +
      (Real.sqrt ((1-p t)/p t)*rowRegeneration p m t + ‖m t t-f t‖)) :
    rowMean p m s ≠ rowMean p m t := by
  have hd : ∀ u, ‖rowMean p m u-f u‖ ≤
      Real.sqrt ((1-p u)/p u)*rowRegeneration p m u + ‖m u u-f u‖ := by
    intro u
    have he : rowMean p m u-f u = (rowMean p m u-m u u)+(m u u-f u) := by abel
    rw [he]
    have H := norm_add_le (rowMean p m u-m u u) (m u u-f u)
    rw [norm_sub_rev (rowMean p m u) (m u u)] at H
    exact H.trans (add_le_add_right (diagonal_defect_pointwise p hp hp1 m u) _)
  intro he
  have H : f s-f t = (f s-rowMean p m s)+(rowMean p m t-f t) := by rw [← he]; abel
  rw [H] at gap
  have htri := norm_add_le (f s-rowMean p m s) (rowMean p m t-f t)
  rw [norm_sub_rev (f s) (rowMean p m s)] at htri
  linarith [hd s,hd t]

end Reuse

section Directed
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

-- Direction is fixed by the natural projected output.
/- Paper: Theorem 621 "Decomposition and test by substitution" (Section 6.5). -/
theorem deletion_score_lower (y yminus : H) (hy : 0 < ‖y‖) :
    ‖y‖ - ⟪‖y‖⁻¹ • y,yminus⟫_ℝ ≥ ‖y‖-‖yminus‖ := by
  have he : ‖‖y‖⁻¹ • y‖ = 1 := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hy),inv_mul_cancel₀ hy.ne']
  have H := real_inner_le_norm (‖y‖⁻¹ • y) yminus
  rw [he,one_mul] at H
  linarith

/- Paper: Theorem 621 "Decomposition and test by substitution" (Section 6.5);
   Theorem 623 "Reading in a natural act" (Section 6.6). -/
theorem value_score_lower (y v : H) (hy : 0 < ‖y‖) :
    ⟪‖y‖⁻¹ • y,v⟫_ℝ ≥ ‖y‖-‖y-v‖ := by
  have he : ⟪‖y‖⁻¹ • y,y⟫_ℝ = ‖y‖ := by
    rw [real_inner_smul_left,real_inner_self_eq_norm_sq]
    field_simp [hy.ne'] <;> ring
  have H := deletion_score_lower y (y-v) hy
  rw [inner_sub_right,he] at H
  linarith

/- Paper: Theorem 621 "Decomposition and test by substitution" (Section 6.5). -/
theorem value_norm_lower (y v : H) : ‖v‖ ≥ ‖y‖-‖y-v‖ := by
  have H := norm_add_le (y-v) v
  rw [sub_add_cancel] at H
  linarith

-- Same actual Q, output and residual, all errors bounded independently.
/- Paper: Lemma 619 "Sign of participation" (Section 6.5). -/
theorem regeneration_gap (y yminus target : H) (hy : 0 < ‖y‖)
    (e rho : ℝ) (he : ‖y-target‖ ≤ e) (hr : ‖yminus‖ ≤ rho) :
    ‖y‖ - ⟪‖y‖⁻¹ • y,yminus⟫_ℝ ≥ ‖target‖-e-rho := by
  have H := deletion_score_lower y yminus hy
  have hY := value_norm_lower target y
  rw [norm_sub_rev] at hY
  linarith

end Directed
end
end LTIntRelease.LTInt.P05
