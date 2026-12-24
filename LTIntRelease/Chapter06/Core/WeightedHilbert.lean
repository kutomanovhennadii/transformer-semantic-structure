/- Formation and reuse of semantic structures.
In the paper: Sections 5.3, 5.7, 8.10.
Related paper statements: Proposition 468, Theorem 470, Proposition 527, Theorem 783. -/
import LTIntRelease.Chapter06.Core.FiniteSignal
import Mathlib.Analysis.InnerProductSpace.PiL2

namespace LTIntRelease.LTInt.P05
open Finset
open scoped BigOperators RealInnerProductSpace InnerProductSpace
noncomputable section
section WeightedAlgebra
variable {S H : Type*} [Fintype S] [AddCommGroup H] [Module ℝ H]

def weightedMean (p : S → ℝ) (f : S → H) : H :=
  ∑ s, p s • f s

def weightedCenter (p : S → ℝ) (f : S → H) (s : S) : H :=
  f s - weightedMean p f

theorem weighted_mean_center_zero (p : S → ℝ) (hp1 : ∑ s, p s = 1)
    (f : S → H) :
    weightedMean p (weightedCenter p f) = 0 := by
  unfold weightedMean weightedCenter
  simp only [smul_sub,Finset.sum_sub_distrib,← Finset.sum_smul,hp1,one_smul]
  exact sub_self _

theorem weighted_center_sub (p : S → ℝ) (f g : S → H) (s : S) :
    weightedCenter p (fun i => f i-g i) s =
      weightedCenter p f s-weightedCenter p g s := by
  unfold weightedCenter weightedMean
  simp only [smul_sub,Finset.sum_sub_distrib]
  abel

end WeightedAlgebra

section Weighted
variable {S H : Type*} [Fintype S]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

-- Exact finite weighted Hilbert embedding. Do NOT take the default Pi norm.
def weightedL2 (p : S → ℝ) (f : S → H) : PiLp 2 (fun _ : S => H) :=
  (WithLp.equiv 2 (S → H)).symm (fun s => Real.sqrt (p s) • f s)

def weightedRMS (p : S → ℝ) (f : S → H) : ℝ := ‖weightedL2 p f‖

theorem weightedL2_apply (p : S → ℝ) (f : S → H) (s : S) :
    weightedL2 p f s = Real.sqrt (p s) • f s := rfl

theorem weightedRMS_nonneg (p : S → ℝ) (f : S → H) :
    0 ≤ weightedRMS p f := norm_nonneg _

theorem weightedRMS_sq (p : S → ℝ) (f : S → H) (hp : ∀ s, 0 ≤ p s) :
    weightedRMS p f ^ 2 = ∑ s, p s * ‖f s‖^2 := by
  unfold weightedRMS
  rw [PiLp.norm_sq_eq_of_L2]
  apply Finset.sum_congr rfl
  intro s hs
  rw [weightedL2_apply,norm_smul,Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _),mul_pow,Real.sq_sqrt (hp s)]

theorem weightedL2_add (p : S → ℝ) (f g : S → H) :
    weightedL2 p (fun s => f s + g s) = weightedL2 p f + weightedL2 p g := by
  ext s
  simp [weightedL2_apply,smul_add]

theorem weightedL2_sub (p : S → ℝ) (f g : S → H) :
    weightedL2 p (fun s => f s - g s) = weightedL2 p f - weightedL2 p g := by
  ext s
  simp [weightedL2_apply,smul_sub]

/- Paper: Theorem 783 "General quantitative bound of the functional error" (Section 8.10). -/
theorem weightedRMS_triangle (p : S → ℝ) (f g : S → H) :
    weightedRMS p (fun s => f s + g s) ≤ weightedRMS p f + weightedRMS p g := by
  unfold weightedRMS
  rw [weightedL2_add]
  exact norm_add_le _ _

theorem weightedRMS_sq_mono (p : S → ℝ) (hp : ∀ s, 0 ≤ p s)
    (f g : S → H) (hfg : ∀ s, ‖f s‖ ≤ ‖g s‖) :
    weightedRMS p f ≤ weightedRMS p g := by
  have hsq : weightedRMS p f ^ 2 ≤ weightedRMS p g ^ 2 := by
    rw [weightedRMS_sq p f hp,weightedRMS_sq p g hp]
    apply Finset.sum_le_sum
    intro s hs
    apply mul_le_mul_of_nonneg_left _ (hp s)
    nlinarith [norm_nonneg (f s),norm_nonneg (g s),hfg s]
  nlinarith [weightedRMS_nonneg p f,weightedRMS_nonneg p g]

theorem weightedRMS_const (p : S → ℝ) (hp : ∀ s, 0 ≤ p s)
    (hp1 : ∑ s, p s = 1) (z : H) :
    weightedRMS p (fun _ => z) = ‖z‖ := by
  have he : weightedRMS p (fun _ => z) ^ 2 = ‖z‖^2 := by
    rw [weightedRMS_sq p _ hp,← Finset.sum_mul,hp1,one_mul]
  nlinarith [weightedRMS_nonneg p (fun _ => z),norm_nonneg z]

-- Vector-valued Cauchy–Schwarz for arbitrary finite weights (no dimension
-- restriction). The scalar Cauchy–Schwarz applies to the norms only.
theorem weighted_vector_CS (p c : S → ℝ) (hp : ∀ s, 0 ≤ p s)
    (z : S → H) :
    ‖∑ s, (p s*c s) • z s‖^2 ≤
      (∑ s, p s*(c s)^2) * (∑ s, p s*‖z s‖^2) := by
  let f : S → ℝ := fun s => Real.sqrt (p s) * |c s|
  let g : S → ℝ := fun s => Real.sqrt (p s) * ‖z s‖
  have hnorm : ‖∑ s, (p s*c s) • z s‖ ≤ ∑ s, f s*g s := by
    calc
      _ ≤ ∑ s, ‖(p s*c s) • z s‖ := norm_sum_le _ _
      _ = _ := by
        apply Finset.sum_congr rfl
        intro s hs
        rw [norm_smul,Real.norm_eq_abs,abs_mul,abs_of_nonneg (hp s)]
        dsimp [f,g]
        linear_combination - |c s| * ‖z s‖ * Real.sq_sqrt (hp s)
  have hnonneg : 0 ≤ ∑ s, f s*g s := by
    apply Finset.sum_nonneg
    intro s hs
    dsimp [f,g]
    positivity
  have hsq : ‖∑ s, (p s*c s) • z s‖^2 ≤ (∑ s, f s*g s)^2 := by
    nlinarith [norm_nonneg (∑ s, (p s*c s) • z s)]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset S) f g
  have hf : (∑ s, (f s)^2) = ∑ s, p s*(c s)^2 := by
    apply Finset.sum_congr rfl
    intro s hs
    dsimp [f]
    rw [mul_pow,Real.sq_sqrt (hp s),sq_abs]
  have hg : (∑ s, (g s)^2) = ∑ s, p s*‖z s‖^2 := by
    apply Finset.sum_congr rfl
    intro s hs
    dsimp [g]
    rw [mul_pow,Real.sq_sqrt (hp s)]
  rw [hf,hg] at hcs
  exact hsq.trans hcs

theorem weighted_mean_jensen_sq (p : S → ℝ) (hp : ∀ s, 0 ≤ p s)
    (hp1 : ∑ s, p s = 1) (f : S → H) :
    ‖weightedMean p f‖^2 ≤ weightedRMS p f^2 := by
  have H := weighted_vector_CS p (fun _ => 1) hp f
  rw [weightedRMS_sq p f hp]
  simpa [weightedMean,hp1] using H

-- Exact variance identity, valid for vector-valued observations.
/- Paper: Proposition 468 "Functional variability of realizations" (Section 5.3);
   Theorem 470 "Expected risk and consistency of functional responses" (Section 5.3);
   Proposition 527 "Joint compensation under affine reading" (Section 5.7). -/
theorem weighted_variance_split (p : S → ℝ) (hp : ∀ s, 0 ≤ p s)
    (hp1 : ∑ s, p s = 1) (f : S → H) (b : H) :
    weightedRMS p (fun s => f s-b)^2 =
      weightedRMS p (weightedCenter p f)^2 + ‖weightedMean p f-b‖^2 := by
  let m := weightedMean p f
  let z := m-b
  have hzero : ∑ s, p s • (f s-m) = 0 :=
    weighted_mean_center_zero p hp1 f
  have hcross : ∑ s, p s * ⟪f s-m,z⟫_ℝ = 0 := by
    rw [← show ⟪∑ s, p s • (f s-m),z⟫_ℝ =
        ∑ s, p s * ⟪f s-m,z⟫_ℝ from by simp [sum_inner,real_inner_smul_left]]
    simp [hzero]
  rw [weightedRMS_sq p _ hp,weightedRMS_sq p _ hp]
  have hs : ∀ s, ‖f s-b‖^2 =
      ‖f s-m‖^2 + 2*⟪f s-m,z⟫_ℝ + ‖z‖^2 := by
    intro s
    rw [← norm_add_sq_real]
    congr 1
    dsimp [z]
    abel
  simp_rw [hs,mul_add]
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.sum_mul,hp1,one_mul]
  have hc2 : (∑ s, p s * (2*⟪f s-m,z⟫_ℝ)) = 0 := by
    calc
      _ = 2 * ∑ s, p s * ⟪f s-m,z⟫_ℝ := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro s hs
        ring
      _ = 0 := by rw [hcross,mul_zero]
  rw [hc2,add_zero]
  rfl

theorem weighted_center_contraction (p : S → ℝ) (hp : ∀ s, 0 ≤ p s)
    (hp1 : ∑ s, p s = 1) (f : S → H) :
    weightedRMS p (weightedCenter p f) ≤ weightedRMS p f := by
  have H := weighted_variance_split p hp hp1 f (0:H)
  simp only [sub_zero] at H
  nlinarith [weightedRMS_nonneg p f,weightedRMS_nonneg p (weightedCenter p f),
    sq_nonneg ‖weightedMean p f‖]

end Weighted
end
end LTIntRelease.LTInt.P05
