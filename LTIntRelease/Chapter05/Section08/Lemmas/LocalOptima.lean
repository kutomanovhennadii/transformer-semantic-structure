/- Helper lemmas of Theorems 538 and 539: the local structure of the zero set of a composite loss `ℓ ∘ G` with
a submersion `G` and a loss `ℓ` with a nondegenerate minimum, and the basins of attraction of its zeros for
the gradient flow and for gradient descent with a small constant step. -/
import LTIntRelease.Chapter05.Section07.Lemmas.Flow

namespace LTIntRelease.LTInt.Ch5
open Filter Set Metric
open scoped InnerProductSpace Topology NNReal
noncomputable section

section Composite
variable {E Y : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
  [FiniteDimensional ℝ Y]

omit [FiniteDimensional ℝ E] in
theorem norm_gradient_sub (f : E → ℝ) (x y : E) :
    ‖gradient f x - gradient f y‖ = ‖fderiv ℝ f x - fderiv ℝ f y‖ := by
  rw [gradient, gradient, ← map_sub, LinearIsometryEquiv.norm_map]

omit [FiniteDimensional ℝ E] in
theorem norm_gradient (f : E → ℝ) (x : E) : ‖gradient f x‖ = ‖fderiv ℝ f x‖ := by
  rw [gradient, LinearIsometryEquiv.norm_map]

/-- Near a zero minimum with a positive definite Hessian the gradient is at least linear and the loss at most
quadratic. -/
theorem loss_near {ℓ : Y → ℝ} (hℓ : ContDiff ℝ 2 ℓ) (h0 : ℓ 0 = 0) (hg : gradient ℓ 0 = 0)
    (hpos : ∀ v, v ≠ 0 → 0 < ⟪hessOp ℓ 0 v, v⟫_ℝ) :
    ∃ c > 0, ∃ C > 0, ∀ᶠ y in 𝓝 (0 : Y), c * ‖y‖ ≤ ‖gradient ℓ y‖ ∧ ℓ y ≤ C * ‖y‖ ^ 2 := by
  have hker : LinearMap.ker (hessOp ℓ 0) = ⊥ := by
    refine LinearMap.ker_eq_bot'.2 fun v hv => ?_
    by_contra hne
    have := hpos v hne
    rw [hv, inner_zero_left] at this
    exact lt_irrefl _ this
  obtain ⟨K, hK, hA⟩ := LinearMap.exists_antilipschitzWith _ hker
  have hK' : (0 : ℝ) < K := hK
  have hd : HasFDerivAt (gradient ℓ) (fderiv ℝ (gradient ℓ) 0) 0 :=
    ((gradient_contDiff hℓ).differentiable le_rfl 0).hasFDerivAt
  obtain ⟨D, hD⟩ : ∃ D, D = fderiv ℝ (gradient ℓ) 0 := ⟨_, rfl⟩
  rw [← hD] at hd
  have hA' : ∀ v, ‖v‖ ≤ K * ‖D v‖ := fun v => by
    have h1 := hA.le_mul_dist v 0
    have h2 : hessOp ℓ 0 v = D v := by rw [hD]; rfl
    rw [map_zero, dist_zero_right, dist_zero_right, h2] at h1
    exact h1
  have hδ : (0 : ℝ) < 1 / (2 * K) := one_div_pos.2 (mul_pos two_pos hK')
  have hb : ∀ᶠ y in 𝓝 (0 : Y), ‖gradient ℓ y - D y‖ ≤ 1 / (2 * K) * ‖y‖ := by
    filter_upwards [hd.isLittleO.def hδ] with y hy
    simp only [hg, sub_zero] at hy
    exact hy
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 hb
  refine ⟨1 / (2 * K), hδ, ‖D‖ + 1 / (2 * K), add_pos_of_nonneg_of_pos (norm_nonneg _) hδ, ?_⟩
  have hup : ∀ y, dist y 0 < r → ‖gradient ℓ y‖ ≤ (‖D‖ + 1 / (2 * K)) * ‖y‖ := fun y hy => by
    have h1 := hball hy
    have h2 := D.le_opNorm y
    have h3 := norm_sub_norm_le (gradient ℓ y) (D y)
    rw [add_mul]
    linarith
  filter_upwards [Metric.ball_mem_nhds (0 : Y) hr] with y hy
  rw [mem_ball] at hy
  constructor
  · have h1 := hball hy
    have h3 := norm_sub_norm_le (D y) (gradient ℓ y)
    rw [norm_sub_rev] at h3
    have h4 : ‖y‖ / K ≤ ‖D y‖ := (div_le_iff₀' hK').2 (hA' y)
    have h5 : ‖y‖ / K = 1 / (2 * K) * ‖y‖ + 1 / (2 * K) * ‖y‖ := by
      have := hK'.ne'
      rw [← add_mul, ← two_mul, div_eq_inv_mul]
      congr 1
      field_simp
    linarith
  · have hbd : ∀ z ∈ closedBall (0 : Y) ‖y‖, ‖fderiv ℝ ℓ z‖ ≤ (‖D‖ + 1 / (2 * K)) * ‖y‖ := by
      intro z hz
      rw [mem_closedBall, dist_zero_right] at hz
      rw [← norm_gradient]
      refine (hup z ?_).trans
        (mul_le_mul_of_nonneg_left hz (add_nonneg (norm_nonneg _) hδ.le))
      rw [dist_zero_right] at hy ⊢
      exact hz.trans_lt hy
    have h1 := (convex_closedBall (0 : Y) ‖y‖).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
      (fun z _ => hℓ.differentiable (by norm_num) z) hbd (mem_closedBall_self (norm_nonneg y))
      (show y ∈ closedBall (0 : Y) ‖y‖ by rw [mem_closedBall, dist_zero_right])
    rw [h0, sub_zero, sub_zero, Real.norm_eq_abs] at h1
    calc ℓ y ≤ (‖D‖ + 1 / (2 * K)) * ‖y‖ * ‖y‖ := (le_abs_self _).trans h1
      _ = (‖D‖ + 1 / (2 * K)) * ‖y‖ ^ 2 := by ring

/-- The Hessian of `ℓ ∘ G` at a zero of `G`, where the gradient of `ℓ` vanishes. -/
theorem composite_hess {G : E → Y} (hG : ContDiff ℝ 2 G) {ℓ : Y → ℝ} (hℓ : ContDiff ℝ 2 ℓ)
    (hg : gradient ℓ 0 = 0) {θ : E} (hz : G θ = 0) (hgr : ∀ θ v,
      ⟪gradient (fun θ => ℓ (G θ)) θ, v⟫_ℝ = ⟪gradient ℓ (G θ), fderiv ℝ G θ v⟫_ℝ) (v w : E) :
    ⟪hessOp (fun θ => ℓ (G θ)) θ v, w⟫_ℝ = ⟪hessOp ℓ 0 (fderiv ℝ G θ v), fderiv ℝ G θ w⟫_ℝ := by
  have hd1 : Differentiable ℝ (gradient ℓ) := (gradient_contDiff hℓ).differentiable le_rfl
  have hd2 : Differentiable ℝ (fderiv ℝ G) :=
    (hG.fderiv_right (m := 1) (by norm_num)).differentiable le_rfl
  have hγ := line_hasDerivAt θ v 0
  have h0 : θ + (0 : ℝ) • v = θ := by rw [zero_smul, add_zero]
  have h2 : HasDerivAt (fun s : ℝ => G (θ + s • v)) (fderiv ℝ G θ v) 0 := by
    have h : HasFDerivAt G (fderiv ℝ G θ) (θ + (0 : ℝ) • v) := by
      rw [h0]
      exact (hG.differentiable (by norm_num) θ).hasFDerivAt
    exact h.comp_hasDerivAt (0 : ℝ) hγ
  have h3 : HasDerivAt (fun s : ℝ => gradient ℓ (G (θ + s • v))) (hessOp ℓ 0 (fderiv ℝ G θ v)) 0 := by
    have h : HasFDerivAt (gradient ℓ) (fderiv ℝ (gradient ℓ) 0) (G (θ + (0 : ℝ) • v)) := by
      rw [h0, hz]
      exact (hd1 0).hasFDerivAt
    exact h.comp_hasDerivAt (0 : ℝ) h2
  obtain ⟨d, h4⟩ : ∃ d, HasDerivAt (fun s : ℝ => fderiv ℝ G (θ + s • v) w) d 0 := by
    have h : Differentiable ℝ fun x : E => fderiv ℝ G x w :=
      fun x => (hd2 x).clm_apply (differentiableAt_const w)
    have h1 := (h (θ + (0 : ℝ) • v)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hγ
    exact ⟨_, h1⟩
  have h5 := h3.inner ℝ h4
  have h1 := line_second (hℓ.comp hG) θ v w
  have e : (fun s : ℝ => ⟪gradient (fun θ => ℓ (G θ)) (θ + s • v), w⟫_ℝ) =
      fun s : ℝ => ⟪gradient ℓ (G (θ + s • v)), fderiv ℝ G (θ + s • v) w⟫_ℝ := funext fun s => hgr _ _
  have h6 : HasDerivAt (fun s : ℝ => ⟪gradient ℓ (G (θ + s • v)), fderiv ℝ G (θ + s • v) w⟫_ℝ)
      ⟪hessOp (fun θ => ℓ (G θ)) θ v, w⟫_ℝ 0 := by
    rw [← e]
    exact h1
  refine (h6.unique h5).trans ?_
  rw [h0, hz, hg, inner_zero_left, zero_add]

/-- The local structure of the zeros of `ℓ ∘ G` at a regular point of `G`. -/
theorem composite_optima {G : E → Y} (hG : ContDiff ℝ 2 G) {ℓ : Y → ℝ} (hℓ : ContDiff ℝ 2 ℓ) (h0 : ℓ 0 = 0)
    (hnn : ∀ y, 0 ≤ ℓ y) (hpos : ∀ v, v ≠ 0 → 0 < ⟪hessOp ℓ 0 v, v⟫_ℝ) {x : E} (hx : G x = 0)
    (hs : Function.Surjective (fderiv ℝ G x)) :
    ∃ W, IsOpen W ∧ x ∈ W ∧ ∃ c > 0, ∀ θ ∈ W, Function.Surjective (fderiv ℝ G θ) ∧
      (gradient (fun θ => ℓ (G θ)) θ = 0 → G θ = 0) ∧ (ℓ (G θ) = 0 ↔ G θ = 0) ∧
      c * Real.sqrt (ℓ (G θ)) ≤ ‖gradient (fun θ => ℓ (G θ)) θ‖ ∧
      (G θ = 0 → LinearMap.ker (hessOp (fun θ => ℓ (G θ)) θ) =
        LinearMap.ker (fderiv ℝ G θ : E →ₗ[ℝ] Y)) := by
  have hg : gradient ℓ 0 = 0 := gradient_zero_of_min hnn h0
  have hdG : Differentiable ℝ G := hG.differentiable (by norm_num)
  have hdℓ : Differentiable ℝ ℓ := hℓ.differentiable (by norm_num)
  have hL : ContDiff ℝ 2 fun θ => ℓ (G θ) := hℓ.comp hG
  have hgr : ∀ θ v, ⟪gradient (fun θ => ℓ (G θ)) θ, v⟫_ℝ = ⟪gradient ℓ (G θ), fderiv ℝ G θ v⟫_ℝ := by
    intro θ v
    have h1 : fderiv ℝ (fun θ => ℓ (G θ)) θ = (fderiv ℝ ℓ (G θ)).comp (fderiv ℝ G θ) :=
      ((hdℓ (G θ)).hasFDerivAt.comp θ (hdG θ).hasFDerivAt).fderiv
    rw [inner_gradient, inner_gradient, h1]
    rfl
  obtain ⟨c, hc, C, hC, hev⟩ := loss_near hℓ h0 hg hpos
  obtain ⟨g, hgi⟩ := (fderiv ℝ G x : E →ₗ[ℝ] Y).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.2 hs)
  obtain ⟨B, hB⟩ : ∃ B : Y →L[ℝ] E, ∀ u, fderiv ℝ G x (B u) = u :=
    ⟨LinearMap.toContinuousLinearMap g, fun u => LinearMap.congr_fun hgi u⟩
  obtain ⟨b, hb⟩ : ∃ b, b = ‖B‖ + 1 := ⟨_, rfl⟩
  have hb0 : 0 < b := by rw [hb]; positivity
  have hBb : ∀ u, ‖B u‖ ≤ b * ‖u‖ := fun u => (B.le_opNorm u).trans
    (mul_le_mul_of_nonneg_right (by rw [hb]; linarith) (norm_nonneg _))
  have hnear : ∀ᶠ θ in 𝓝 x, ‖fderiv ℝ G θ - fderiv ℝ G x‖ < 1 / (2 * b) := by
    have h1 := (hG.continuous_fderiv (by norm_num)).continuousAt (x := x)
    filter_upwards [h1 (ball_mem_nhds _ (show 0 < 1 / (2 * b) by positivity))] with θ hθ
    have h2 : dist (fderiv ℝ G θ) (fderiv ℝ G x) < 1 / (2 * b) := hθ
    rwa [dist_eq_norm] at h2
  have hGc : Tendsto G (𝓝 x) (𝓝 0) := by
    have := hG.continuous.tendsto x
    rwa [hx] at this
  obtain ⟨W, hW, hWo, hxW⟩ := _root_.eventually_nhds_iff.1 (hnear.and (hGc.eventually hev))
  have hsC : 0 < Real.sqrt C := Real.sqrt_pos.2 hC
  refine ⟨W, hWo, hxW, c / (2 * b * Real.sqrt C), by positivity, fun θ hθ => ?_⟩
  obtain ⟨hn, hc1, hC1⟩ := hW θ hθ
  have hT : ∀ u, ‖fderiv ℝ G θ (B u) - u‖ ≤ ‖u‖ / 2 := by
    intro u
    have h1 : fderiv ℝ G θ (B u) - u = (fderiv ℝ G θ - fderiv ℝ G x) (B u) := by
      rw [ContinuousLinearMap.sub_apply, hB]
    rw [h1]
    calc ‖(fderiv ℝ G θ - fderiv ℝ G x) (B u)‖ ≤ ‖fderiv ℝ G θ - fderiv ℝ G x‖ * ‖B u‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ 1 / (2 * b) * (b * ‖u‖) := mul_le_mul hn.le (hBb u) (norm_nonneg _) (by positivity)
      _ = ‖u‖ / 2 := by field_simp; ring
  obtain ⟨y, hy⟩ : ∃ y, y = gradient ℓ (G θ) := ⟨_, rfl⟩
  have hkey : ‖y‖ ≤ 2 * b * ‖gradient (fun θ => ℓ (G θ)) θ‖ := by
    rcases (norm_nonneg y).eq_or_lt with h | h
    · rw [← h]
      positivity
    have h1 : ⟪y, fderiv ℝ G θ (B y)⟫_ℝ ≤ ‖gradient (fun θ => ℓ (G θ)) θ‖ * (b * ‖y‖) := by
      rw [hy, ← hgr, ← hy]
      exact (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hBb y) (norm_nonneg _))
    have h2 : ⟪y, fderiv ℝ G θ (B y)⟫_ℝ = ‖y‖ ^ 2 + ⟪y, fderiv ℝ G θ (B y) - y⟫_ℝ := by
      rw [inner_sub_right, real_inner_self_eq_norm_sq]
      ring
    have h3 := (abs_le.1 (abs_real_inner_le_norm y (fderiv ℝ G θ (B y) - y))).1
    have h4 := mul_le_mul_of_nonneg_left (hT y) (norm_nonneg y)
    refine le_of_mul_le_mul_right ?_ h
    nlinarith
  have hzero : gradient ℓ (G θ) = 0 → G θ = 0 := fun h => by
    rw [h, norm_zero] at hc1
    exact norm_le_zero_iff.1 (nonpos_of_mul_nonpos_right hc1 hc)
  refine ⟨?_, fun h => hzero ?_, ⟨fun h => hzero (gradient_zero_of_min hnn h), fun h => by rw [h, h0]⟩, ?_, ?_⟩
  · have h1 : Function.Injective ((fderiv ℝ G θ : E →ₗ[ℝ] Y) ∘ₗ (B : Y →ₗ[ℝ] E)) := by
      refine (injective_iff_map_eq_zero _).2 fun u hu => ?_
      have h2 : fderiv ℝ G θ (B u) = 0 := hu
      have h3 := hT u
      rw [h2, zero_sub, norm_neg] at h3
      exact norm_le_zero_iff.1 (by linarith)
    intro v
    obtain ⟨u, hu⟩ := LinearMap.injective_iff_surjective.1 h1 v
    exact ⟨B u, hu⟩
  · rw [h, norm_zero, mul_zero, hy] at hkey
    exact norm_le_zero_iff.1 hkey
  · have h1 : Real.sqrt (ℓ (G θ)) ≤ Real.sqrt C * ‖G θ‖ := by
      refine (Real.sqrt_le_sqrt hC1).trans_eq ?_
      rw [Real.sqrt_mul hC.le, Real.sqrt_sq (norm_nonneg _)]
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    calc c * Real.sqrt (ℓ (G θ)) ≤ c * (Real.sqrt C * ‖G θ‖) := mul_le_mul_of_nonneg_left h1 hc.le
      _ = Real.sqrt C * (c * ‖G θ‖) := by ring
      _ ≤ Real.sqrt C * (2 * b * ‖gradient (fun θ => ℓ (G θ)) θ‖) :=
          mul_le_mul_of_nonneg_left (hc1.trans (hy ▸ hkey)) hsC.le
      _ = ‖gradient (fun θ => ℓ (G θ)) θ‖ * (2 * b * Real.sqrt C) := by ring
  · intro hz
    have hq := composite_hess hG hℓ hg hz hgr
    ext v
    rw [LinearMap.mem_ker, LinearMap.mem_ker]
    constructor
    · intro hv
      show fderiv ℝ G θ v = 0
      by_contra hne
      have h1 := hpos _ hne
      rw [← hq v v, hv, inner_zero_left] at h1
      exact lt_irrefl _ h1
    · intro hv
      have hv' : fderiv ℝ G θ v = 0 := hv
      refine ext_inner_right ℝ fun w => ?_
      rw [hq, hv', map_zero, inner_zero_left, inner_zero_left]

end Composite

/-! ### Gradient descent near a zero minimum -/

section Descent
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- One step of gradient descent. -/
def gradStep (f : E → ℝ) (η : ℝ) (x : E) : E := x - η • gradient f x

theorem descent_step {f : E → ℝ} {x₀ : E} {ρ : ℝ} {K : ℝ≥0}
    (hd : ∀ y ∈ closedBall x₀ ρ, DifferentiableAt ℝ f y)
    (hK : LipschitzOnWith K (gradient f) (closedBall x₀ ρ)) {x : E} (hx : x ∈ closedBall x₀ ρ) {η : ℝ}
    (hη : 0 ≤ η) (hηK : η * K ≤ 1 / 2) (hy : gradStep f η x ∈ closedBall x₀ ρ) :
    f (gradStep f η x) ≤ f x - η / 2 * ‖gradient f x‖ ^ 2 := by
  obtain ⟨y, hye⟩ : ∃ y, y = gradStep f η x := ⟨_, rfl⟩
  rw [← hye] at hy ⊢
  have hyx : y - x = -(η • gradient f x) := by
    rw [hye, gradStep]
    abel
  have hn : ‖y - x‖ = η * ‖gradient f x‖ := by
    rw [hyx, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_nonneg hη]
  have hbd : ∀ z ∈ closedBall x₀ ρ ∩ closedBall x ‖y - x‖, ‖fderiv ℝ f z - fderiv ℝ f x‖ ≤ K * ‖y - x‖ := by
    rintro z ⟨hz, hz'⟩
    rw [← norm_gradient_sub, ← dist_eq_norm]
    rw [mem_closedBall] at hz'
    exact (hK.dist_le_mul z hz x hx).trans (mul_le_mul_of_nonneg_left hz' K.coe_nonneg)
  have h1 := ((convex_closedBall x₀ ρ).inter (convex_closedBall x ‖y - x‖)).norm_image_sub_le_of_norm_fderiv_le'
    (𝕜 := ℝ) (fun z hz => hd z hz.1) hbd ⟨hx, mem_closedBall_self (norm_nonneg _)⟩
    (show y ∈ closedBall x₀ ρ ∩ closedBall x ‖y - x‖ from ⟨hy, by rw [mem_closedBall, dist_eq_norm]⟩)
  have h2 : fderiv ℝ f x (y - x) = -(η * ‖gradient f x‖ ^ 2) := by
    rw [← inner_gradient, hyx, inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
  rw [h2, hn, Real.norm_eq_abs] at h1
  have h3 := (abs_le.1 h1).2
  have h4 := mul_le_mul_of_nonneg_right hηK (mul_nonneg hη (sq_nonneg ‖gradient f x‖))
  nlinarith

/-- Gradient descent that starts close to a zero minimum with the gradient inequality `c √f ≤ ‖∇f‖` converges
to a zero of `f` in the ball. -/
theorem descent_converge {f : E → ℝ} {x₀ : E} {ρ : ℝ} (hρ : 0 < ρ) {c : ℝ} (hc : 0 < c) {K : ℝ≥0}
    (hd : ∀ y ∈ closedBall x₀ ρ, DifferentiableAt ℝ f y)
    (hK : LipschitzOnWith K (gradient f) (closedBall x₀ ρ)) (h0 : ∀ y, 0 ≤ f y)
    (hg0 : gradient f x₀ = 0) (hPL : ∀ y ∈ closedBall x₀ ρ, c * Real.sqrt (f y) ≤ ‖gradient f y‖) {η : ℝ}
    (hη : 0 < η) (hηK : η * K ≤ 1 / 2) {x : E} (h1 : ‖x - x₀‖ < ρ / 4)
    (h2 : 4 / c * Real.sqrt (f x) < ρ / 4) :
    ∃ z ∈ closedBall x₀ ρ, f z = 0 ∧ Tendsto (fun n => (gradStep f η)^[n] x) atTop (𝓝 z) := by
  have hc4 : 0 < 4 / c := by positivity
  have hB : ∀ y, ‖y - x₀‖ ≤ ρ / 2 → y ∈ closedBall x₀ ρ := fun y hy => by
    rw [mem_closedBall, dist_eq_norm]
    linarith
  have hx₀ : x₀ ∈ closedBall x₀ ρ := mem_closedBall_self hρ.le
  have hstep : ∀ y, ‖y - x₀‖ ≤ ρ / 2 →
      ‖gradStep f η y - y‖ ≤ 4 / c * (Real.sqrt (f y) - Real.sqrt (f (gradStep f η y))) ∧
        f (gradStep f η y) ≤ (1 - η * c ^ 2 / 2) * f y := by
    intro y hy
    have hyb := hB y hy
    have hn : ‖gradStep f η y - y‖ = η * ‖gradient f y‖ := by
      rw [gradStep, sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos hη]
    have hnext : gradStep f η y ∈ closedBall x₀ ρ := by
      have e1 := hK.dist_le_mul y hyb x₀ hx₀
      rw [hg0, dist_zero_right, dist_eq_norm] at e1
      have e2 := mul_le_mul_of_nonneg_left e1 hη.le
      have e3 := mul_le_mul_of_nonneg_right hηK (norm_nonneg (y - x₀))
      have e4 := norm_sub_le_norm_sub_add_norm_sub (gradStep f η y) y x₀
      rw [mem_closedBall, dist_eq_norm]
      nlinarith
    have hdec := descent_step hd hK hyb hη.le hηK hnext
    obtain ⟨G, hG⟩ : ∃ G, G = ‖gradient f y‖ := ⟨_, rfl⟩
    have hG0 : 0 ≤ G := hG ▸ norm_nonneg _
    have hpl := hPL y hyb
    rw [← hG] at hdec hpl hn
    have hle : f (gradStep f η y) ≤ f y := by
      have : 0 ≤ η / 2 * G ^ 2 := by positivity
      linarith
    obtain ⟨a, ha⟩ : ∃ a, a = Real.sqrt (f y) := ⟨_, rfl⟩
    obtain ⟨b, hb⟩ : ∃ b, b = Real.sqrt (f (gradStep f η y)) := ⟨_, rfl⟩
    have ha2 : a ^ 2 = f y := by rw [ha, Real.sq_sqrt (h0 _)]
    have hb2 : b ^ 2 = f (gradStep f η y) := by rw [hb, Real.sq_sqrt (h0 _)]
    have ha0 : 0 ≤ a := ha ▸ Real.sqrt_nonneg _
    have hba : b ≤ a := by rw [ha, hb]; exact Real.sqrt_le_sqrt hle
    rw [← ha] at hpl ⊢
    rw [← hb, hn]
    constructor
    · rw [div_mul_eq_mul_div, le_div_iff₀ hc]
      rcases hG0.eq_or_lt with h | h
      · rw [← h, mul_zero, zero_mul]
        linarith
      · have e1 : η / 2 * G ^ 2 ≤ (a - b) * (a + b) := by nlinarith
        have e2 : (a - b) * (a + b) ≤ (a - b) * (2 * a) :=
          mul_le_mul_of_nonneg_left (by linarith) (by linarith)
        have e3 : (a - b) * (c * a) ≤ (a - b) * G := mul_le_mul_of_nonneg_left hpl (by linarith)
        have e4 := mul_le_mul_of_nonneg_left (e1.trans e2) hc.le
        refine le_of_mul_le_mul_right ?_ h
        nlinarith
    · have e1 := pow_le_pow_left₀ (mul_nonneg hc.le ha0) hpl 2
      rw [mul_pow, ha2] at e1
      have e2 := mul_le_mul_of_nonneg_left e1 (show 0 ≤ η / 2 by positivity)
      nlinarith
  obtain ⟨u, hu⟩ : ∃ u : ℕ → E, u = fun n => (gradStep f η)^[n] x := ⟨_, rfl⟩
  have hu0 : u 0 = x := by rw [hu]; rfl
  have hus : ∀ n, u (n + 1) = gradStep f η (u n) := fun n => by
    rw [hu]
    exact Function.iterate_succ_apply' _ _ _
  have hs0 : ∀ y, 0 ≤ 4 / c * Real.sqrt (f y) := fun y => mul_nonneg hc4.le (Real.sqrt_nonneg _)
  have hhalf : ∀ n, ‖u n - x₀‖ ≤ ‖x - x₀‖ + 4 / c * (Real.sqrt (f x) - Real.sqrt (f (u n))) →
      ‖u n - x₀‖ ≤ ρ / 2 := fun n hn => by
    have := hs0 (u n)
    rw [mul_sub] at hn
    linarith
  have hind : ∀ n, ‖u n - x₀‖ ≤ ‖x - x₀‖ + 4 / c * (Real.sqrt (f x) - Real.sqrt (f (u n))) := by
    intro n
    induction n with
    | zero => rw [hu0, sub_self, mul_zero, add_zero]
    | succ n ih =>
      have e1 := (hstep (u n) (hhalf n ih)).1
      have e2 := norm_sub_le_norm_sub_add_norm_sub (gradStep f η (u n)) (u n) x₀
      rw [hus]
      rw [mul_sub] at e1 ih ⊢
      linarith
  have hin : ∀ n, ‖u n - x₀‖ ≤ ρ / 2 := fun n => hhalf n (hind n)
  have htel : ∀ n m, n ≤ m → ‖u m - u n‖ ≤ 4 / c * (Real.sqrt (f (u n)) - Real.sqrt (f (u m))) := by
    intro n m hnm
    induction m, hnm using Nat.le_induction with
    | base => rw [sub_self, sub_self, norm_zero, mul_zero]
    | succ m _ ih =>
      have e1 := (hstep (u m) (hin m)).1
      have e2 := norm_sub_le_norm_sub_add_norm_sub (gradStep f η (u m)) (u m) (u n)
      rw [hus]
      rw [mul_sub] at e1 ih ⊢
      linarith
  obtain ⟨q, hq⟩ : ∃ q, q = max (1 - η * c ^ 2 / 2) 0 := ⟨_, rfl⟩
  have hq0 : 0 ≤ q := hq ▸ le_max_right _ _
  have hq1 : q < 1 := by
    have : 0 < η * c ^ 2 / 2 := by positivity
    rw [hq]
    exact max_lt (by linarith) one_pos
  have hgeo : ∀ n, f (u n) ≤ q ^ n * f x := by
    intro n
    induction n with
    | zero => rw [hu0, pow_zero, one_mul]
    | succ n ih =>
      rw [hus]
      calc f (gradStep f η (u n)) ≤ (1 - η * c ^ 2 / 2) * f (u n) := (hstep (u n) (hin n)).2
        _ ≤ q * f (u n) := mul_le_mul_of_nonneg_right (hq ▸ le_max_left _ _) (h0 _)
        _ ≤ q * (q ^ n * f x) := mul_le_mul_of_nonneg_left ih hq0
        _ = q ^ (n + 1) * f x := by ring
  have hf0 : Tendsto (fun n => f (u n)) atTop (𝓝 0) := by
    refine squeeze_zero (fun n => h0 _) hgeo ?_
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).mul_const (f x)
    rwa [zero_mul] at this
  have hbn : Tendsto (fun n => 4 / c * Real.sqrt (f (u n))) atTop (𝓝 0) := by
    have := (hf0.sqrt).const_mul (4 / c)
    rwa [Real.sqrt_zero, mul_zero] at this
  have hC : CauchySeq u := by
    refine cauchySeq_of_le_tendsto_0' _ (fun n m hnm => ?_) hbn
    rw [dist_comm, dist_eq_norm]
    have e1 := htel n m hnm
    have e2 := hs0 (u m)
    rw [mul_sub] at e1
    linarith
  obtain ⟨z, hz⟩ := cauchySeq_tendsto_of_complete hC
  have hzb : z ∈ closedBall x₀ ρ :=
    isClosed_closedBall.mem_of_tendsto hz (Eventually.of_forall fun n => hB _ (hin n))
  refine ⟨z, hzb, tendsto_nhds_unique ((hd z hzb).continuousAt.tendsto.comp hz) hf0, ?_⟩
  rw [hu] at hz
  exact hz

/-- Training of `f` from `θ₀` attains the set `S`: the gradient flow exists for all times, every flow
converges to a point of `S`, and so does gradient descent with every constant step up to `η₀`. -/
def Attains (f : E → ℝ) (η₀ : ℝ) (S : Set E) (θ₀ : E) : Prop :=
  (∃ γ : ℝ → E, γ 0 = θ₀ ∧ IsGradientFlow f γ) ∧
    (∀ γ : ℝ → E, γ 0 = θ₀ → IsGradientFlow f γ → ∃ θ ∈ S, Tendsto γ atTop (𝓝 θ)) ∧
    ∀ η, 0 < η → η ≤ η₀ → ∃ θ ∈ S, Tendsto (fun n => (gradStep f η)^[n] θ₀) atTop (𝓝 θ)

theorem Attains.mono {f : E → ℝ} {η₀ η₁ : ℝ} {S T : Set E} {θ₀ : E} (h : Attains f η₀ S θ₀) (hη : η₁ ≤ η₀)
    (hS : S ⊆ T) : Attains f η₁ T θ₀ :=
  ⟨h.1, fun γ h0 h1 => (h.2.1 γ h0 h1).imp fun _ h' => ⟨hS h'.1, h'.2⟩,
    fun η h0 h1 => (h.2.2 η h0 (h1.trans hη)).imp fun _ h' => ⟨hS h'.1, h'.2⟩⟩

/-- The basin of attraction of a zero minimum with the gradient inequality `c √f ≤ ‖∇f‖`. -/
theorem basin [FiniteDimensional ℝ E] {f : E → ℝ} {x : E} (hf : ContDiff ℝ 2 f) (h0 : ∀ y, 0 ≤ f y)
    (hx : f x = 0) {c : ℝ} (hc : 0 < c) (hPL : ∀ᶠ y in 𝓝 x, c * Real.sqrt (f y) ≤ ‖gradient f y‖) {N : Set E}
    (hN : N ∈ 𝓝 x) :
    ∃ V, IsOpen V ∧ x ∈ V ∧ ∃ η₀ > 0, ∀ θ₀ ∈ V, Attains f η₀ {θ | θ ∈ N ∧ f θ = 0} θ₀ := by
  obtain ⟨ρ₁, _, hN₁, V₁, hV₁, hflow⟩ := loj_flow hf.contDiffAt h0 hx hc
    (show (1 / 2 : ℝ) ∈ Ico (1 / 2 : ℝ) 1 by constructor <;> norm_num) (by
      filter_upwards [hPL] with y hy
      rwa [hx, sub_zero, abs_of_nonneg (h0 y), ← Real.sqrt_eq_rpow]) hN
  obtain ⟨K, t, ht, hK⟩ := (gradient_contDiffAt hf.contDiffAt (x := x)).exists_lipschitzOnWith
  obtain ⟨ρ, hρ, hball⟩ := nhds_basis_closedBall.eventually_iff.1
    ((hPL.and hN).and ht)
  have hfc : Tendsto (fun y => 4 / c * Real.sqrt (f y)) (𝓝 x) (𝓝 0) := by
    have := ((hf.continuous.tendsto x).sqrt).const_mul (4 / c)
    rwa [hx, Real.sqrt_zero, mul_zero] at this
  have hV₂ : {y | ‖y - x‖ < ρ / 4 ∧ 4 / c * Real.sqrt (f y) < ρ / 4} ∈ 𝓝 x := by
    have h1 : ∀ᶠ y in 𝓝 x, ‖y - x‖ < ρ / 4 := by
      filter_upwards [ball_mem_nhds x (show 0 < ρ / 4 by positivity)] with y hy
      rwa [mem_ball, dist_eq_norm] at hy
    exact h1.and (hfc.eventually (gt_mem_nhds (show 0 < ρ / 4 by positivity)))
  refine ⟨interior (V₁ ∩ {y | ‖y - x‖ < ρ / 4 ∧ 4 / c * Real.sqrt (f y) < ρ / 4}), isOpen_interior,
    mem_interior_iff_mem_nhds.2 (inter_mem hV₁ hV₂), 1 / (2 * (K + 1)), by positivity, fun θ₀ hθ => ?_⟩
  obtain ⟨hθ1, hθ2, hθ3⟩ := interior_subset hθ
  obtain ⟨h1, h2⟩ := hflow θ₀ hθ1
  refine ⟨h1, fun γ hγ0 hγ => ?_, fun η hη hη0 => ?_⟩
  · obtain ⟨-, θ, hθ, hfθ, hT⟩ := h2 γ hγ0 hγ
    exact ⟨θ, ⟨hN₁ hθ, hfθ⟩, hT⟩
  · have hηK : η * K ≤ 1 / 2 := by
      have hK1 : (0 : ℝ) < K + 1 := by positivity
      calc η * K ≤ 1 / (2 * (K + 1)) * (K + 1) :=
            mul_le_mul hη0 (by linarith) K.coe_nonneg (by positivity)
        _ = 1 / 2 := by field_simp; ring
    obtain ⟨z, hz, hfz, hT⟩ := descent_converge hρ hc
      (fun y _ => hf.differentiable (by norm_num) y) (hK.mono fun y hy => (hball hy).2) h0
      (gradient_zero_of_min h0 hx) (fun y hy => (hball hy).1.1) hη hηK hθ2 hθ3
    exact ⟨z, ⟨(hball hz).1.2, hfz⟩, hT⟩

end Descent

end
end LTIntRelease.LTInt.Ch5
