/- Formation and reuse of semantic structures.
In the paper: Section 8.4; Appendix G.1.
Related paper statements: Theorem 758, Proposition 817. -/
import LTIntRelease.Chapter06.Core.LegacyAnalyticAffineTable

import LTIntRelease.Support.Literature.ModernAnchorSimulation

import Mathlib

namespace LTIntRelease.LTInt.P05

open Finset Filter Matrix

open LTIntRelease.Literature.ModernCausal

open AnchorSimulation

open scoped BigOperators Topology

noncomputable section

-- The inputs t are sorted scalar readings of distinct finite
-- anchor=1 states. r is the strictly positive normalized anchor.

def semanticHingeMatrix {N : ℕ} (t a r : Fin N→ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  fun i j=>r i*BOSCode.relu (r i*(t i-a j))

def semanticSmoothMatrix {N : ℕ} (t a r : Fin N→ℝ) (k : ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  fun i j=>r i*scaledSiLU k (r i*(t i-a j))

theorem semantic_hinge_matrix_det {N : ℕ} (t a r : Fin N→ℝ)
    (hr : ∀ i,0<r i) (hdiag : ∀ i,a i<t i)
    (htri : ∀ i j,i<j→t i≤a j) :
    (semanticHingeMatrix t a r).det≠0 := by
  have hT : (semanticHingeMatrix t a r).BlockTriangular OrderDual.toDual := by
    intro i j hij
    change i<j at hij
    unfold semanticHingeMatrix BOSCode.relu
    rw [max_eq_left (mul_nonpos_of_nonneg_of_nonpos (hr i).le (sub_nonpos.mpr (htri i j hij))),
      mul_zero]
  rw [Matrix.det_of_lowerTriangular _ hT]
  apply Finset.prod_ne_zero_iff.mpr
  intro i _
  unfold semanticHingeMatrix BOSCode.relu
  rw [max_eq_right (mul_nonneg (hr i).le (sub_nonneg.mpr (hdiag i).le))]
  exact (mul_pos (hr i) (mul_pos (hr i) (sub_pos.mpr (hdiag i)))).ne'

theorem semantic_smooth_matrix_entry_error {N : ℕ} (t a r : Fin N→ℝ)
    (hr : ∀ i,0<r i) (k : ℝ) (hk : 0<k) (i j : Fin N) :
    |semanticSmoothMatrix t a r k i j-semanticHingeMatrix t a r i j|≤r i/k := by
  unfold semanticSmoothMatrix semanticHingeMatrix
  rw [← mul_sub,abs_mul,abs_of_pos (hr i)]
  have H := mul_le_mul_of_nonneg_left
    (scaled_silu_relu k (r i*(t i-a j)) hk) (hr i).le
  simpa [div_eq_mul_inv] using H

-- The determinant remains nonzero at some finite positive scale.
-- This is ordinary SwiGLU, not an infinite-temperature activation.

/- Paper: Proposition 817 "What a nontrivial minor gives" (Appendix G.1). -/
theorem semantic_smooth_matrix_exists {N : ℕ} (t a r : Fin N→ℝ)
    (hr : ∀ i,0<r i) (hdiag : ∀ i,a i<t i)
    (htri : ∀ i j,i<j→t i≤a j) :
    ∃ k:ℝ,0<k ∧ (semanticSmoothMatrix t a r k).det≠0 := by
  have hlim : Tendsto (semanticSmoothMatrix t a r) atTop
      (𝓝 (semanticHingeMatrix t a r)) := by
    apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_pi_nhds.mpr
    intro j
    have hzero : Tendsto (fun k:ℝ=>r i/k) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using (tendsto_const_nhds (x := r i)).mul (tendsto_inv_atTop_zero (𝕜 := ℝ))
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    refine squeeze_zero' (Eventually.of_forall fun _=>norm_nonneg _) ?_ hzero
    filter_upwards [eventually_gt_atTop (0:ℝ)] with k hk
    simpa [Real.norm_eq_abs] using semantic_smooth_matrix_entry_error t a r hr k hk i j
  have hdet : Tendsto (fun k=> (semanticSmoothMatrix t a r k).det) atTop
      (𝓝 (semanticHingeMatrix t a r).det) :=
    (continuous_id.matrix_det.continuousAt.tendsto.comp hlim)
  have hne := semantic_hinge_matrix_det t a r hr hdiag htri
  have h : ∀ᶠ k:ℝ in atTop,(semanticSmoothMatrix t a r k).det≠0 :=
    hdet.eventually (isOpen_ne.mem_nhds hne)
  obtain ⟨k,hk,hk'⟩ := ((eventually_gt_atTop (0:ℝ)).and h).exists
  exact ⟨k,hk,hk'⟩

-- Every prescribed finite output coordinate is solved by the same
-- actual hidden matrix. Natural and intervention inputs are included
-- in a single table only when their prescribed outputs agree on
-- coincident nodes.

/- Paper: Theorem 758 "Existence and learning of the operations of the full signature" (Section 8.4);
   Proposition 817 "What a nontrivial minor gives" (Appendix G.1). -/
theorem semantic_smooth_matrix_fit {N : ℕ} {O : Type*}
    (t a r : Fin N→ℝ) (k : ℝ)
    (hk : (semanticSmoothMatrix t a r k).det≠0)
    (Y : Fin N→O→ℝ) :
    ∃ W : O→Fin N→ℝ,
      ∀ i o,∑ j,semanticSmoothMatrix t a r k i j*W o j=Y i o := by
  let A := semanticSmoothMatrix t a r k
  have hu : IsUnit A.det := isUnit_iff_ne_zero.mpr hk
  refine ⟨fun o=>A⁻¹.mulVec (fun i=>Y i o),?_⟩
  intro i o
  change (A.mulVec (A⁻¹.mulVec (fun i=>Y i o))) i=Y i o
  rw [Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ hu,Matrix.one_mulVec]

-- A single fresh raw coordinate can encode an exact desired
-- normalized value. a is the remaining square sum divided by d
-- plus epsilon, and is strictly positive.

end

end LTIntRelease.LTInt.P05

