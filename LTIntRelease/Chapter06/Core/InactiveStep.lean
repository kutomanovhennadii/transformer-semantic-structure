/- Formation and reuse of semantic structures.
Related numbered paper statements: 330, 335. -/
import LTIntRelease.Chapter06.Core.Element

import Mathlib.Analysis.Calculus.Deriv.MeanValue

namespace LTIntRelease.LTInt.P05

open Set Filter

open scoped Topology RealInnerProductSpace

noncomputable section

section Inactive

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]

-- The actual weight slot is any finite-dimensional matrix Hilbert space;
-- this lemma uses its Frobenius inner product, not the Pi sup norm.

/- Paper statement 330 (full). -/
theorem negative_derivative_eventual_descent (f : ℝ → ℝ) (m : ℝ)
    (hm : 0 < m) (hd : HasDerivAt f (-m) 0) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), f t < f 0 := by
  have H := hd.tendsto_slope_zero_right
  have hlim : ∀ᶠ t in 𝓝[>] (0:ℝ), t⁻¹ * (f t - f 0) < 0 := by
    simpa [smul_eq_mul] using H.eventually (Iio_mem_nhds (show -m < 0 by linarith))
  have hpos : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
  filter_upwards [hlim,hpos] with t ht hp
  have hinv : 0 < t⁻¹ := inv_pos.mpr hp
  have hneg : f t - f 0 < 0 := by
    by_contra hn
    exact (not_lt_of_ge (mul_nonneg hinv.le (le_of_not_gt hn))) ht
  linarith

/- Paper statement 330 (full). -/
theorem inactive_descent_bound (f f' : ℝ → ℝ) (m L τ : ℝ)
    (hτ : 0 ≤ τ) (hL : 0 ≤ L) (h0 : f' 0 = -m)
    (hd : ∀ t ∈ Icc (0:ℝ) τ, HasDerivAt f (f' t) t)
    (hlip : ∀ t ∈ Icc (0:ℝ) τ, |f' t - f' 0| ≤ L*t) :
    f τ ≤ f 0 - m*τ + L*τ^2/2 := by
  let g : ℝ → ℝ := fun t => f t + m*t - L/2*t^2
  let d : ℝ → ℝ := fun t => f' t + m - L*t
  have hg : ∀ t ∈ Icc (0:ℝ) τ, HasDerivAt g (d t) t := by
    intro t ht
    have hlin : HasDerivAt (fun y : ℝ => m*y) m t := by
      simpa using (hasDerivAt_id t).const_mul m
    have hquad : HasDerivAt (fun y : ℝ => L/2*y^2) (L*t) t := by
      convert ((hasDerivAt_id t).pow 2).const_mul (L/2) using 1 <;>
        simp <;> ring
    exact ((hd t ht).add hlin).sub hquad
  have hnonpos : ∀ t ∈ Icc (0:ℝ) τ, d t ≤ 0 := by
    intro t ht
    have he := (le_abs_self (f' t - f' 0)).trans (hlip t ht)
    rw [h0] at he
    dsimp [d]
    linarith
  have hc : ContinuousOn g (Icc (0:ℝ) τ) :=
    fun t ht => (hg t ht).continuousAt.continuousWithinAt
  have hant : AntitoneOn g (Icc (0:ℝ) τ) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) hc
    · intro t ht
      exact (hg t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [(hg t (interior_subset ht)).deriv]
      exact hnonpos t (interior_subset ht)
  have H := hant (show (0:ℝ) ∈ Icc 0 τ from ⟨le_rfl,hτ⟩)
    (show τ ∈ Icc 0 τ from ⟨hτ,le_rfl⟩) hτ
  dsimp [g] at H
  nlinarith

-- H3: exact gain at τ=c/L, preserving the original c^2/(2L).

/- Paper statement 335 (partial). -/
theorem inactive_inf_gap (f f' : ℝ → ℝ) (Rinf m c L : ℝ)
    (hc : 0 < c) (hcm : c ≤ m) (hL : 0 < L) (h0 : f' 0 = -m)
    (hd : ∀ t ∈ Icc (0:ℝ) (c/L), HasDerivAt f (f' t) t)
    (hlip : ∀ t ∈ Icc (0:ℝ) (c/L), |f' t - f' 0| ≤ L*t)
    (hinf : Rinf ≤ f (c/L)) :
    Rinf ≤ f 0 - c^2/(2*L) := by
  have hτ : 0 ≤ c/L := div_nonneg hc.le hL.le
  have H := inactive_descent_bound f f' m L (c/L) hτ hL.le h0 hd hlip
  have he : L*(c/L)^2/2 = c^2/(2*L) := by field_simp [hL.ne'] <;> ring
  rw [he] at H
  have hmul := mul_le_mul_of_nonneg_right hcm hτ
  have hc2 : c*(c/L) = 2*(c^2/(2*L)) := by field_simp [hL.ne'] <;> ring
  rw [hc2] at hmul
  linarith

end Inactive

end

end LTIntRelease.LTInt.P05

