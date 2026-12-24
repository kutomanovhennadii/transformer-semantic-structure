/- Auxiliary lemmas for Proposition 632: a second-order path along a zero direction of a two-factor interface.
They are not statements of the paper. -/
import LTIntRelease.Chapter06.Section04.Lemmas.Upstream
import LTIntRelease.Chapter06.Section03.Lemmas.Contributions
import LTIntRelease.Chapter05.Section06.Lemmas.Curvature

namespace LTIntRelease.LTInt.Ch6
open scoped InnerProductSpace Topology
open Finset Filter
noncomputable section

/-- The product of the factors on the path with the steps `α` and `β` along the direction `e`. -/
theorem product_path {I J : Type*} [Fintype I] [Fintype J] {m : ℕ} (O : Matrix I (Fin m) ℝ)
    (A : Matrix (Fin m) J ℝ) (a : EuclideanSpace ℝ I) (b : EuclideanSpace ℝ J)
    {e : EuclideanSpace ℝ (Fin m)} (he : ‖e‖ = 1) {x : EuclideanSpace ℝ I} {y : EuclideanSpace ℝ J}
    (hx : ∀ i, x i = ∑ k, O i k * e k) (hy : ∀ j, y j = ∑ k, e k * A k j) (α β : ℝ) :
    asVector ((O + α • Matrix.vecMulVec a e) * (A + β • Matrix.vecMulVec e b)) =
      asVector (O * A) + (α • outer a y + β • outer x b) + (α * β) • outer a b := by
  have h1 : ∑ k, e k ^ 2 = 1 := by rw [← Ch5.euc_norm_sq, he, one_pow]
  ext p
  show ∑ k, (O p.1 k + α * (a p.1 * e k)) * (A k p.2 + β * (e k * b p.2)) =
    ∑ k, O p.1 k * A k p.2 + (α * (a p.1 * y p.2) + β * (x p.1 * b p.2)) + α * β * (a p.1 * b p.2)
  have h2 : α * β * (a p.1 * b p.2) = α * β * (a p.1 * b p.2) * ∑ k, e k ^ 2 := by rw [h1, mul_one]
  rw [h2, hx, hy]
  simp only [mul_sum, sum_mul, ← sum_add_distrib]
  exact sum_congr rfl fun k _ => by ring

/-- A path `T + t X + c t² Y` with an arbitrary `c > 0` leaves a local minimum if `Y` is a direction of
descent. -/
theorem no_second_order_descent {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {R : V → ℝ} {T : V}
    (hR : ContDiffAt ℝ 2 R T) (X : V) {Y : V} (hY : fderiv ℝ R T Y < 0)
    (hmin : ∀ c > 0, ∀ᶠ t in 𝓝 (0 : ℝ), R T ≤ R (T + t • X + (c * t ^ 2) • Y)) : False := by
  obtain ⟨D, hD⟩ : ∃ D, D = fderiv ℝ R T := ⟨_, rfl⟩
  rw [← hD] at hY
  obtain ⟨K, s, hs, hK⟩ := (hR.fderiv_right (m := 1) (by norm_num)).exists_lipschitzOnWith
  have hev : ∀ᶠ x in 𝓝 T, HasFDerivAt R (fderiv ℝ R x) x ∧ ‖fderiv ℝ R x - fderiv ℝ R T‖ ≤ K * ‖x - T‖ := by
    filter_upwards [hR.eventually (by simp), hs] with x h2 h3
    refine ⟨(h2.differentiableAt (by norm_num)).hasFDerivAt, ?_⟩
    have h4 := hK.dist_le_mul x h3 T (mem_of_mem_nhds hs)
    rwa [dist_eq_norm, dist_eq_norm] at h4
  obtain ⟨r, hr, hr'⟩ := Metric.eventually_nhds_iff_ball.1 hev
  have hK0 : (0 : ℝ) ≤ K := K.coe_nonneg
  have hup : ∀ v : V, ‖v‖ < r → R (T + v) ≤ R T + D v + K * ‖v‖ ^ 2 := by
    intro v hv
    have h1 := taylor_ball hK0 (fun x hx => (hr' x hx).1) (fun x hx => (hr' x hx).2) (x := T + v)
      (by rwa [mem_ball_iff_norm, add_sub_cancel_left])
    rw [add_sub_cancel_left, ← hD, Real.norm_eq_abs] at h1
    have h2 := (abs_le.1 h1).2
    linarith
  have hsmall : ∀ c : ℝ, ∀ᶠ t in 𝓝 (0 : ℝ), ‖t • X + (c * t ^ 2) • Y‖ < r := by
    intro c
    have h1 : Continuous fun t : ℝ => ‖t • X + (c * t ^ 2) • Y‖ := by fun_prop
    have h2 : ‖(0 : ℝ) • X + (c * (0 : ℝ) ^ 2) • Y‖ < r := by simpa using hr
    exact h1.continuousAt.eventually_lt continuousAt_const h2
  have hall : ∀ c > 0, ∀ᶠ t in 𝓝 (0 : ℝ),
      0 ≤ t * D X + c * t ^ 2 * D Y + K * ‖t • X + (c * t ^ 2) • Y‖ ^ 2 := by
    intro c hc
    filter_upwards [hmin c hc, hsmall c] with t h1 h2
    have h3 := hup _ h2
    rw [← add_assoc, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at h3
    linarith
  -- the first-order term vanishes
  have hX : D X = 0 := by
    have hd : HasDerivAt (fun t : ℝ => t * D X + 1 * t ^ 2 * D Y + K * ‖t • X + (1 * t ^ 2) • Y‖ ^ 2) (D X) 0 := by
      have h1 : HasDerivAt (fun t : ℝ => t • X + (1 * t ^ 2) • Y) X 0 := by
        have h2 := ((hasDerivAt_id' (0 : ℝ)).smul_const X).add
          ((((hasDerivAt_id' (0 : ℝ)).pow 2).const_mul 1).smul_const Y)
        refine h2.congr_deriv ?_
        simp
      have h3 := (((hasDerivAt_id' (0 : ℝ)).mul_const (D X)).add
        ((((hasDerivAt_id' (0 : ℝ)).pow 2).const_mul 1).mul_const (D Y))).add (h1.norm_sq.const_mul (K : ℝ))
      refine h3.congr_deriv ?_
      simp
    have hm : IsLocalMin (fun t : ℝ => t * D X + 1 * t ^ 2 * D Y + K * ‖t • X + (1 * t ^ 2) • Y‖ ^ 2) 0 := by
      filter_upwards [hall 1 one_pos] with t ht
      refine le_trans (le_of_eq ?_) ht
      simp
    exact hm.hasDerivAt_eq_zero hd
  obtain ⟨c, hc⟩ : ∃ c, c = (2 * K * ‖X‖ ^ 2 + 1) / -D Y := ⟨_, rfl⟩
  have hnY : 0 < -D Y := by linarith
  have hc0 : 0 < c := by rw [hc]; positivity
  have hcD : c * D Y = -(2 * K * ‖X‖ ^ 2 + 1) := by
    rw [hc, div_mul_eq_mul_div, div_eq_iff hnY.ne']
    ring
  have hlast : ∀ᶠ t in 𝓝 (0 : ℝ), 2 * K * c ^ 2 * ‖Y‖ ^ 2 * t ^ 2 < 1 := by
    have h1 : Continuous fun t : ℝ => 2 * K * c ^ 2 * ‖Y‖ ^ 2 * t ^ 2 := by fun_prop
    exact h1.continuousAt.eventually_lt continuousAt_const (by simp)
  obtain ⟨t, ⟨h1, h2⟩, h3⟩ := ((((hall c hc0).and hlast).filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin : {(0 : ℝ)}ᶜ ∈ 𝓝[≠] (0 : ℝ))).exists
  have ht : 0 < t ^ 2 := by
    have : t ≠ 0 := h3
    positivity
  have h4 : ‖t • X + (c * t ^ 2) • Y‖ ^ 2 ≤ 2 * (t ^ 2 * ‖X‖ ^ 2) + 2 * (c ^ 2 * t ^ 4 * ‖Y‖ ^ 2) := by
    have h5 := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (t • X) ((c * t ^ 2) • Y)) 2
    have h6 : ‖t • X‖ ^ 2 = t ^ 2 * ‖X‖ ^ 2 := by rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    have h7 : ‖(c * t ^ 2) • Y‖ ^ 2 = c ^ 2 * t ^ 4 * ‖Y‖ ^ 2 := by
      rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
      ring
    have h8 := sq_nonneg (‖t • X‖ - ‖(c * t ^ 2) • Y‖)
    rw [← h6, ← h7]
    linarith
  have h5 := mul_le_mul_of_nonneg_left h4 hK0
  rw [hX, mul_zero, zero_add] at h1
  have h6 : c * t ^ 2 * D Y = t ^ 2 * (c * D Y) := by ring
  rw [h6, hcD] at h1
  have h7 : t ^ 2 * 1 ≤ t ^ 2 * (2 * K * c ^ 2 * ‖Y‖ ^ 2 * t ^ 2) := by linarith
  exact absurd (le_of_mul_le_mul_left h7 ht) (not_le.2 h2)

/-- A matrix whose rank is smaller than the number of its columns has a unit zero direction. -/
theorem exists_unit_kernel {I : Type*} [Fintype I] {m : ℕ} (M : Matrix I (Fin m) ℝ) (h : M.rank ≠ m) :
    ∃ e : EuclideanSpace ℝ (Fin m), ‖e‖ = 1 ∧ ∀ i, ∑ k, M i k * e k = 0 := by
  have h1 := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
  rw [Module.finrank_fin_fun] at h1
  have h2 : Module.finrank ℝ (LinearMap.range M.mulVecLin) ≠ m := h
  have h3 : LinearMap.ker M.mulVecLin ≠ ⊥ := fun h0 => by
    rw [h0, finrank_bot] at h1
    omega
  obtain ⟨f, hf, hf0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h3
  obtain ⟨g, hg⟩ : ∃ g : EuclideanSpace ℝ (Fin m), ∀ k, g k = f k :=
    ⟨(WithLp.equiv 2 (Fin m → ℝ)).symm f, fun _ => rfl⟩
  have hg0 : ‖g‖ ≠ 0 := fun h0 => hf0 (funext fun k => by rw [← hg, norm_eq_zero.1 h0])
  refine ⟨‖g‖⁻¹ • g, by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hg0], fun i => ?_⟩
  have h4 : ∑ k, M i k * f k = 0 := congrFun (LinearMap.mem_ker.1 hf) i
  calc ∑ k, M i k * (‖g‖⁻¹ • g) k = ‖g‖⁻¹ * ∑ k, M i k * f k := by
        rw [mul_sum]
        refine sum_congr rfl fun k _ => ?_
        rw [← hg]
        show M i k * (‖g‖⁻¹ * g k) = _
        ring
    _ = 0 := by rw [h4, mul_zero]

end
end LTIntRelease.LTInt.Ch6
