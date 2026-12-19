/- Formation and reuse of semantic structures.
Related numbered paper statements: 478. -/
import LTIntRelease.Chapter06.Core.LegacyPatternRank

import LTIntRelease.Chapter06.Core.LegacyGeneralResource

namespace LTIntRelease.LTInt.P05

open Finset

open scoped BigOperators

noncomputable section

variable {I : Type*} [Fintype I]

variable {E F G : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G]

-- In the source I enumerates the fixed orthonormal basis of the
-- coefficient space of the announced output contrasts. The column
-- family is the actual W*, not an external fitted readout.

def patternColumnRMS (w : I→E) : ℝ := Real.sqrt (∑ i,‖w i‖^2)

theorem pattern_column_rms_nonnegative (w : I→E) :
    0≤patternColumnRMS w := Real.sqrt_nonneg _

theorem pattern_column_rms_sq (w : I→E) :
    patternColumnRMS w^2=∑ i,‖w i‖^2 := by
  unfold patternColumnRMS
  exact Real.sq_sqrt (Finset.sum_nonneg (fun _ _=>sq_nonneg _))

theorem pattern_column_rms_op_bound (A : E→L[ℝ] F) (w : I→E)
    (B : ℝ) (hB : ‖A‖≤B) :
    patternColumnRMS (fun i=>A (w i))≤B*patternColumnRMS w := by
  have hb : 0≤B := (norm_nonneg _).trans hB
  have hpoint (i : I) : ‖A (w i)‖≤B*‖w i‖ :=
    (A.le_opNorm _).trans (mul_le_mul_of_nonneg_right hB (norm_nonneg _))
  have hs : patternColumnRMS (fun i=>A (w i))^2≤(B*patternColumnRMS w)^2 := by
    rw [pattern_column_rms_sq,mul_pow,pattern_column_rms_sq,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    have h := hpoint i
    have hnonneg := mul_nonneg hb (norm_nonneg (w i))
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (add_nonneg hnonneg (norm_nonneg (A (w i))))]
  have hn := pattern_column_rms_nonnegative (fun i=>A (w i))
  have hn' := mul_nonneg hb (pattern_column_rms_nonnegative w)
  nlinarith [mul_nonneg (sub_nonneg.mpr (show 0≤B*patternColumnRMS w by exact hn')) hn']

-- Actual projected columns embedded in the unweighted Hilbert
-- direct product: this is precisely the HS norm on the fixed
-- orthonormal coefficient coordinates.

def patternColumnVector (w : I→E) : PiLp 2 (fun _ : I=>E) :=
  weightedL2 (fun _=>1) w

theorem pattern_column_vector_norm (w : I→E) :
    ‖patternColumnVector w‖=patternColumnRMS w := by
  change weightedRMS (fun _ : I=>1) w=_
  unfold patternColumnRMS
  rw [← Real.sqrt_sq (weightedRMS_nonneg (fun _ : I=>1) w),
    weightedRMS_sq _ _ (fun _=>zero_le_one)]
  simp

/- Paper statement 478 (partial). -/
theorem pattern_actual_hs_directed (X D : E→L[ℝ] F) (Q : F→L[ℝ] F)
    (w : I→E) (B : ℝ) (hB : ‖Q.comp D‖≤B)
    (ha : 0<patternColumnRMS (fun i=>Q (X (w i)))) :
    let y := patternColumnVector (fun i=>Q (X (w i)))
    let d := patternColumnVector (fun i=>Q (D (w i)))
    patternColumnRMS (fun i=>Q (X (w i)))-B*patternColumnRMS w≤
      economicDirected y d := by
  dsimp only
  have hy : 0<‖patternColumnVector (fun i=>Q (X (w i)))‖ := by
    rwa [pattern_column_vector_norm]
  have hd : ‖patternColumnVector (fun i=>Q (D (w i)))‖≤B*patternColumnRMS w := by
    rw [pattern_column_vector_norm]
    exact pattern_column_rms_op_bound (Q.comp D) w B hB
  have h := economic_directed_ge _ (patternColumnVector (fun i=>Q (D (w i)))) hy
  rw [pattern_column_vector_norm] at h
  linarith

-- R3/R5 with the original transport debit, not a new definition
-- of the group intervention. The zero-debit case uses debit=0.

/- Paper statement 478 (partial). -/
theorem pattern_column_combination_error (a : I→F) (c : I→ℝ) :
    ‖∑ i,c i • a i‖≤
      Real.sqrt (∑ i,c i^2)*patternColumnRMS a := by
  have ht : ‖∑ i,c i • a i‖≤∑ i,|c i| *‖a i‖ := by
    simpa [norm_smul,Real.norm_eq_abs] using norm_sum_le univ (fun i=>c i • a i)
  apply ht.trans
  unfold patternColumnRMS
  have h := Finset.sum_mul_sq_le_sq_mul_sq univ (fun i=>|c i|) (fun i=>‖a i‖)
  simp only [sq_abs] at h
  have h1 : 0≤∑ i,|c i| *‖a i‖ := Finset.sum_nonneg (fun _ _=>by positivity)
  have h2 := Real.sq_sqrt (Finset.sum_nonneg (fun i (_:i∈(univ:Finset I))=>sq_nonneg (c i)))
  have h3 := Real.sq_sqrt (Finset.sum_nonneg (fun i (_:i∈(univ:Finset I))=>sq_nonneg ‖a i‖))
  have h4 : (Real.sqrt (∑ i,c i^2)*Real.sqrt (∑ i,‖a i‖^2))^2=
      (∑ i,c i^2)*(∑ i,‖a i‖^2) := by rw [mul_pow,h2,h3]
  nlinarith [mul_nonneg (Real.sqrt_nonneg (∑ i,c i^2)) (Real.sqrt_nonneg (∑ i,‖a i‖^2))]

end

end LTIntRelease.LTInt.P05

