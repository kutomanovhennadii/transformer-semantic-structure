/- Auxiliary lemmas for Proposition 631: the normal component of the error of a table, the residual of the
predictions and the gradient of the excess. They are not statements of the paper. -/
import LTIntRelease.Chapter06.Section03.Lemmas.DescentStep
import LTIntRelease.Chapter06.Section03.Lemmas.Natural
import LTIntRelease.Chapter06.Section06.Lemmas.Width
import LTIntRelease.Chapter05.Section08.Lemmas.Optima

namespace LTIntRelease.LTInt.Ch6
open scoped InnerProductSpace
open Finset
noncomputable section
universe u

/-! ### The normal component -/

section Normal
variable {F G : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]

/-- The normal component of the error is quadratic in the error: `Q_L T_* Q_E = Q_L (T_* - T) T_*⁺ (T_* - T) Q_E`. -/
theorem normal_quadratic (T Ts : F →L[ℝ] G) {n : ℕ} (S : Ch5.SingularSystem (Ts : F →ₗ[ℝ] G) n)
    (hpos : 0 < S.sv (Module.finrank ℝ (colSpace Ts))) :
    Ch5.hsNorm (normalBlock T (Ts - T) : F →ₗ[ℝ] G) ≤
      Ch5.hsNorm (Ts - T : F →ₗ[ℝ] G) ^ 2 / S.sv (Module.finrank ℝ (colSpace Ts)) := by
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = S.sv (Module.finrank ℝ (colSpace Ts)) := ⟨_, rfl⟩
  have hlow := lower_by_rank S hpos
  rw [← hσ] at hpos hlow ⊢
  obtain ⟨V, hV1, hV2, hV3, -⟩ := exists_partial_inverse Ts
  obtain ⟨D, hD⟩ : ∃ D : F →L[ℝ] G, D = Ts - T := ⟨_, rfl⟩
  have hDa : ∀ x, D x = Ts x - T x := fun x => by rw [hD]; rfl
  obtain ⟨P, hP⟩ : ∃ P : F →ₗ[ℝ] F, ∀ x, P x = x - projOn (rowSpace T) x :=
    ⟨((ContinuousLinearMap.id ℝ F - projOn (rowSpace T) : F →L[ℝ] F) : F →ₗ[ℝ] F), fun _ => rfl⟩
  have hPo : Ch5.IsOrthProjector P := by
    refine ⟨fun x y => ?_, LinearMap.ext fun x => ?_⟩
    · rw [hP, hP, inner_sub_left, inner_sub_right, projOn_symm]
    · show P (P x) = P x
      rw [hP (P x), hP x, projOn_orth (projOn_sub _ x), sub_zero]
  have hVn : ∀ y, ‖V y‖ ≤ ‖y‖ / σ := by
    intro y
    have h1 := hlow (V y)
    rw [projOn_of_mem (hV3 y), hV1] at h1
    rw [le_div_iff₀ hpos, mul_comm]
    exact h1.trans (projOn_norm_le _ _)
  have hD0 := Ch5.strong_hs_nonneg (D : F →ₗ[ℝ] G)
  have hDn : ∀ x, ‖D x‖ ≤ Ch5.hsNorm (D : F →ₗ[ℝ] G) * ‖x‖ := Ch5.strong_norm_le_hs (D : F →ₗ[ℝ] G)
  have h1 : ∀ x, ‖(normalBlock T D : F →ₗ[ℝ] G) x‖ ≤
      Ch5.hsNorm (D : F →ₗ[ℝ] G) / σ * ‖((D : F →ₗ[ℝ] G) ∘ₗ P) x‖ := by
    intro x
    obtain ⟨y, hy⟩ : ∃ y, y = x - projOn (rowSpace T) x := ⟨_, rfl⟩
    have hTy : T y = 0 := by rw [hy]; exact apply_of_orth T (projOn_sub _ x)
    have hDy : D y = Ts y := by rw [hDa, hTy, sub_zero]
    have h2 : D (V (D y)) = D y - T (V (D y)) := by
      have e : projOn (colSpace Ts) (Ts y) = Ts y :=
        projOn_of_mem (LinearMap.mem_range_self (Ts : F →ₗ[ℝ] G) y)
      rw [hDa (V (D y)), hV1, hDy, e]
    have h3 : normalBlock T D x = D (V (D y)) - projOn (colSpace T) (D (V (D y))) := by
      have e : projOn (colSpace T) (T (V (D y))) = T (V (D y)) :=
        projOn_of_mem (LinearMap.mem_range_self (T : F →ₗ[ℝ] G) (V (D y)))
      rw [normalBlock_apply, ← hy, h2, map_sub, e]
      abel
    have h4 : ((D : F →ₗ[ℝ] G) ∘ₗ P) x = D y := by
      show D (P x) = D y
      rw [hP, hy]
    show ‖normalBlock T D x‖ ≤ _
    rw [h4, h3]
    refine (projOn_sub_norm_le _ _).trans ((hDn _).trans ?_)
    calc _ ≤ Ch5.hsNorm (D : F →ₗ[ℝ] G) * (‖D y‖ / σ) := mul_le_mul_of_nonneg_left (hVn _) hD0
      _ = _ := by ring
  rw [← ContinuousLinearMap.coe_sub, ← hD]
  refine (hs_le_of_pointwise _ _ (div_nonneg hD0 hpos.le) h1).trans ?_
  refine (mul_le_mul_of_nonneg_left (Ch5.strong_hs_comp_proj_le _ hPo) (div_nonneg hD0 hpos.le)).trans
    (le_of_eq ?_)
  ring

/-- A symmetric operator can be moved from one factor of the Hilbert--Schmidt scalar product to the other. -/
theorem hs_inner_move {κ : Type*} [Fintype κ] (e : OrthonormalBasis κ ℝ F) (A B : F →ₗ[ℝ] G) {P : F →ₗ[ℝ] F}
    (hP : ∀ x y, ⟪P x, y⟫_ℝ = ⟪x, P y⟫_ℝ) :
    ∑ k, ⟪A (e k), B (P (e k))⟫_ℝ = ∑ k, ⟪A (P (e k)), B (e k)⟫_ℝ := by
  have h1 : ∀ k, P (e k) = ∑ j, ⟪e j, P (e k)⟫_ℝ • e j := fun k => (e.sum_repr' (P (e k))).symm
  have h2 : ∀ k, ⟪A (e k), B (P (e k))⟫_ℝ = ∑ j, ⟪e j, P (e k)⟫_ℝ * ⟪A (e k), B (e j)⟫_ℝ := by
    intro k
    conv_lhs => rw [h1 k, map_sum, inner_sum]
    exact sum_congr rfl fun j _ => by rw [map_smul, real_inner_smul_right]
  have h3 : ∀ k, ⟪A (P (e k)), B (e k)⟫_ℝ = ∑ j, ⟪e j, P (e k)⟫_ℝ * ⟪A (e j), B (e k)⟫_ℝ := by
    intro k
    conv_lhs => rw [h1 k, map_sum, sum_inner]
    exact sum_congr rfl fun j _ => by rw [map_smul, real_inner_smul_left]
  rw [sum_congr rfl fun k _ => h2 k, sum_congr rfl fun k _ => h3 k, sum_comm]
  refine sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
  rw [← hP, real_inner_comm]

/-- The scalar product of the error with its normal component is the square of the latter. -/
theorem normal_inner {κ : Type*} [Fintype κ] (e : OrthonormalBasis κ ℝ F) (T D : F →L[ℝ] G) :
    ∑ k, ⟪D (e k), normalBlock T D (e k)⟫_ℝ = ∑ k, ‖normalBlock T D (e k)‖ ^ 2 := by
  obtain ⟨P, hP⟩ : ∃ P : F →ₗ[ℝ] F, ∀ x, P x = x - projOn (rowSpace T) x :=
    ⟨((ContinuousLinearMap.id ℝ F - projOn (rowSpace T) : F →L[ℝ] F) : F →ₗ[ℝ] F), fun _ => rfl⟩
  have hPs : ∀ x y, ⟪P x, y⟫_ℝ = ⟪x, P y⟫_ℝ := fun x y => by
    rw [hP, hP, inner_sub_left, inner_sub_right, projOn_symm]
  have hPP : ∀ x, P (P x) = P x := fun x => by rw [hP (P x), hP x, projOn_orth (projOn_sub _ x), sub_zero]
  have hN : ∀ x, normalBlock T D x = D (P x) - projOn (colSpace T) (D (P x)) := fun x => by
    rw [normalBlock_apply, hP]
  have hNP : ∀ x, normalBlock T D (P x) = normalBlock T D x := fun x => by rw [hN, hN, hPP]
  have h1 := hs_inner_move e (D : F →ₗ[ℝ] G) (normalBlock T D : F →ₗ[ℝ] G) hPs
  have h2 : ∀ k, ⟪(D : F →ₗ[ℝ] G) (e k), (normalBlock T D : F →ₗ[ℝ] G) (P (e k))⟫_ℝ =
      ⟪D (e k), normalBlock T D (e k)⟫_ℝ := fun k => congrArg (fun y => ⟪D (e k), y⟫_ℝ) (hNP (e k))
  rw [sum_congr rfl fun k _ => h2 k] at h1
  rw [h1]
  refine sum_congr rfl fun k _ => ?_
  show ⟪D (P (e k)), normalBlock T D (e k)⟫_ℝ = _
  have h3 := Submodule.inner_right_of_mem_orthogonal (projOn_mem (colSpace T) (D (P (e k))))
    (normalBlock_orth T D (e k))
  rw [← real_inner_self_eq_norm_sq]
  conv_rhs => rw [hN (e k), inner_sub_left, ← hN (e k), h3, sub_zero]

end Normal

/-- The table of an operator. -/
def entries {J X : Type*} [Fintype J] [Fintype X] [DecidableEq X]
    (N : EuclideanSpace ℝ X →L[ℝ] EuclideanSpace ℝ J) : Matrix J X ℝ :=
  Matrix.of fun j x => N (EuclideanSpace.single x 1) j

theorem matOp_entries {J X : Type*} [Fintype J] [Fintype X] [DecidableEq X]
    (N : EuclideanSpace ℝ X →L[ℝ] EuclideanSpace ℝ J) : matOp (entries N) = N := by
  refine ContinuousLinearMap.coe_injective ((EuclideanSpace.basisFun X ℝ).toBasis.ext fun x => ?_)
  rw [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
  ext j
  exact matOp_single _ x j

/-! ### Tables as vectors -/

section Vectors
variable {J X : Type*} [Fintype J] [Fintype X]

theorem asVector_sub (M M' : Matrix J X ℝ) : asVector (M - M') = asVector M - asVector M' := rfl

theorem asVector_norm_sq (M : Matrix J X ℝ) : ‖asVector M‖ ^ 2 = ∑ j, ∑ x, M j x ^ 2 := by
  rw [Ch5.euc_norm_sq, Fintype.sum_prod_type]
  rfl

theorem asVector_inner (M M' : Matrix J X ℝ) : ⟪asVector M, asVector M'⟫_ℝ = ∑ j, ∑ x, M j x * M' j x := by
  rw [euclid_inner, Fintype.sum_prod_type]
  rfl

theorem hsNorm_matOp (M : Matrix J X ℝ) :
    Ch5.hsNorm (matOp M : EuclideanSpace ℝ X →ₗ[ℝ] EuclideanSpace ℝ J) = ‖asVector M‖ := by
  refine (sq_eq_sq₀ (Ch5.strong_hs_nonneg _) (norm_nonneg _)).1 ?_
  rw [hsNorm_matOp_sq, asVector_norm_sq]

theorem asVector_inner_columns [DecidableEq X] (M M' : Matrix J X ℝ) : ⟪asVector M, asVector M'⟫_ℝ =
    ∑ x, ⟪matOp M (EuclideanSpace.basisFun X ℝ x), matOp M' (EuclideanSpace.basisFun X ℝ x)⟫_ℝ := by
  rw [asVector_inner, sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [EuclideanSpace.basisFun_apply, euclid_inner]
  exact sum_congr rfl fun j _ => by rw [matOp_single, matOp_single]

end Vectors

/-! ### The residual of one row -/

/-- The covariance is at most the half-sum of the variances. -/
theorem covariance_le {A : Type*} [Fintype A] (q δ e : A → ℝ) (hq : ∀ a, 0 ≤ q a) (h1 : ∑ a, q a = 1) :
    ∑ a, q a * (δ a - ∑ b, q b * δ b) * e a ≤
      ((∑ a, q a * δ a ^ 2 - (∑ a, q a * δ a) ^ 2) + (∑ a, q a * e a ^ 2 - (∑ a, q a * e a) ^ 2)) / 2 := by
  obtain ⟨m, hm⟩ : ∃ m, m = ∑ b, q b * δ b := ⟨_, rfl⟩
  obtain ⟨k, hk⟩ : ∃ k, k = ∑ b, q b * e b := ⟨_, rfl⟩
  have h2 : 0 ≤ ∑ a, q a * ((δ a - e a) - (m - k)) ^ 2 :=
    sum_nonneg fun a _ => mul_nonneg (hq a) (sq_nonneg _)
  have h3 : ∑ a, q a * ((δ a - e a) - (m - k)) ^ 2 = ∑ a, q a * δ a ^ 2 + ∑ a, q a * e a ^ 2 -
      2 * ∑ a, q a * (δ a * e a) - 2 * (m - k) * (∑ a, q a * δ a - ∑ a, q a * e a) +
        (m - k) ^ 2 * ∑ a, q a := by
    simp only [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun a _ => by ring
  have h4 : ∑ a, q a * (δ a - m) * e a = ∑ a, q a * (δ a * e a) - m * ∑ a, q a * e a := by
    rw [mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun a _ => by ring
  rw [h3, h1, ← hm, ← hk] at h2
  rw [← hm, ← hk, h4, ← hk]
  nlinarith

/-- An upper bound of the curvature on the segment from the target logits bounds the residual by the error of
the logits. -/
theorem row_smooth {Word : Type*} [Fintype Word] [Nonempty Word] (p l : Word → ℝ) (hp : ∀ v, 0 < p v)
    (h1 : ∑ v, p v = 1) {w M : ℝ} (hM : 0 < M)
    (hH : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ v : Word → ℝ, ∑ a, v a = 0 →
      w * Ch5.logsumexpHessian (fun a => Ch5.centeredLog p a + t * (l a - Ch5.centeredLog p a)) v ≤
        M * ∑ a, v a ^ 2) (hw : 0 ≤ w) (hl : ∑ a, l a = 0) :
    ∑ a, (w * (Ch5.softmax l a - p a)) ^ 2 ≤ M ^ 2 * ∑ a, (Ch5.centeredLog p a - l a) ^ 2 := by
  obtain ⟨m, hm⟩ : ∃ m : Word → ℝ, m = Ch5.centeredLog p := ⟨_, rfl⟩
  have hsm : Ch5.softmax m = p := by rw [hm]; exact funext (Ch5.natcanc_softmax_centeredLog p hp h1)
  have hm0 : ∑ a, m a = 0 := by rw [hm]; exact Ch5.natcanc_centeredLog_sum p
  obtain ⟨δ, hδ⟩ : ∃ δ : Word → ℝ, ∀ a, δ a = l a - m a := ⟨_, fun _ => rfl⟩
  obtain ⟨e, he⟩ : ∃ e : Word → ℝ, ∀ a, e a = w * (Ch5.softmax l a - p a) / M := ⟨_, fun _ => rfl⟩
  have hδ0 : ∑ a, δ a = 0 := by simp only [hδ, sum_sub_distrib, hl, hm0, sub_self]
  have he0 : ∑ a, e a = 0 := by
    simp only [he]
    rw [← sum_div, ← mul_sum, sum_sub_distrib, Ch5.natcanc_sum_softmax, h1, sub_self, mul_zero, zero_div]
  have hder : ∀ t : ℝ, HasDerivAt (fun s => ∑ a, Ch5.softmax (fun b => m b + s * δ b) a * e a)
      (∑ a, Ch5.softmax (fun b => m b + t * δ b) a *
        (δ a - ∑ b, Ch5.softmax (fun c => m c + t * δ c) b * δ b) * e a) t := fun t =>
    HasDerivAt.sum fun a _ => (Ch5.natcanc_hasDerivAt_softmax m δ a t).mul_const (e a)
  obtain ⟨t, ht, hslope⟩ := exists_hasDerivAt_eq_slope _ _ (zero_lt_one' ℝ)
    (fun t _ => (hder t).continuousAt.continuousWithinAt) fun t _ => hder t
  have e0 : (fun b => m b + (0 : ℝ) * δ b) = m := funext fun b => by ring
  have e1 : (fun b => m b + (1 : ℝ) * δ b) = l := funext fun b => by rw [hδ]; ring
  rw [e0, e1, hsm, sub_zero, div_one, ← sum_sub_distrib] at hslope
  have h2 := covariance_le (Ch5.softmax fun b => m b + t * δ b) δ e
    (fun a => (Ch5.natcanc_softmax_pos _ a).le) (Ch5.natcanc_sum_softmax _)
  rw [hslope] at h2
  have e2 : (fun a => Ch5.centeredLog p a + t * (l a - Ch5.centeredLog p a)) = fun b => m b + t * δ b :=
    funext fun b => by rw [hδ, hm]
  have h3 := hH t ⟨ht.1.le, ht.2.le⟩ δ hδ0
  have h4 := hH t ⟨ht.1.le, ht.2.le⟩ e he0
  rw [e2] at h3 h4
  unfold Ch5.logsumexpHessian at h3 h4
  have h5 := mul_le_mul_of_nonneg_left h2 hw
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = ∑ a, (w * (Ch5.softmax l a - p a)) ^ 2 := ⟨_, rfl⟩
  have h6 : w * ∑ a, (Ch5.softmax l a * e a - p a * e a) = Z / M := by
    rw [hZ, mul_sum, sum_div]
    refine sum_congr rfl fun a _ => ?_
    rw [he]
    ring
  have h7 : ∑ a, e a ^ 2 = Z / M ^ 2 := by
    rw [hZ, sum_div]
    refine sum_congr rfl fun a _ => ?_
    rw [he, div_pow]
  have h8 : ∑ a, (Ch5.centeredLog p a - l a) ^ 2 = ∑ a, δ a ^ 2 :=
    sum_congr rfl fun a _ => by rw [hδ, hm]; ring
  have h9 : M * (Z / M ^ 2) = Z / M := by
    have : M ≠ 0 := hM.ne'
    field_simp
    ring
  rw [h6] at h5
  rw [h7, h9] at h4
  rw [← hZ, h8]
  have h10 : Z / M ≤ M * ∑ a, δ a ^ 2 := by linarith
  rw [div_le_iff₀ hM] at h10
  linarith

/-! ### The gradient of the excess -/

/-- The estimate of the gradient through a preimage of the tangent part of the correction. -/
theorem gradient_from_tangent {a g d' L μ M s σ : ℝ} {zd zN : ℝ} (hL : 0 ≤ L) (hμ : 0 < μ) (hM : 0 < M)
    (hs : 0 < s) (hσ : 0 < σ) (ha : 0 ≤ a) (hg : 0 ≤ g) (hzd : zd ≤ -L) (hzN : -(M * a * (a ^ 2 / σ)) ≤ zN)
    (hsmall : a ≤ μ * σ / (4 * M)) (hda : a ^ 2 ≤ 2 * L / μ) (hd' : d' ≤ a) (hu : zN - zd ≤ g * (d' / s)) :
    μ * s ^ 2 / 8 * L ≤ g ^ 2 := by
  have h1 : M * a * (a ^ 2 / σ) ≤ L / 2 := by
    rw [le_div_iff₀ (by positivity)] at hsmall hda
    have h2 : M * a * (a ^ 2 / σ) = (a * (4 * M)) * a ^ 2 / (4 * σ) := by
      field_simp
      ring
    rw [h2, div_le_iff₀ (by positivity)]
    have h3 := mul_le_mul_of_nonneg_right hsmall (sq_nonneg a)
    have h4 := mul_le_mul_of_nonneg_left hda hσ.le
    linarith
  have h2 : s * (L / 2) ≤ g * a := by
    have h3 : L / 2 ≤ g * (d' / s) := by linarith
    have h4 := mul_le_mul_of_nonneg_left h3 hs.le
    have h5 : s * (g * (d' / s)) = g * d' := by
      field_simp
    rw [h5] at h4
    exact h4.trans (mul_le_mul_of_nonneg_left hd' hg)
  have h3 := pow_le_pow_left₀ (by positivity) h2 2
  rw [mul_pow, mul_pow g a] at h3
  have h4 := h3.trans (mul_le_mul_of_nonneg_left hda (sq_nonneg g))
  rcases hL.eq_or_lt with h0 | h0
  · rw [← h0, mul_zero]
    exact sq_nonneg g
  · refine le_of_mul_le_mul_right ?_ h0
    have h5 : g ^ 2 * (2 * L / μ) = 2 * (g ^ 2 * L) / μ := by ring
    rw [h5, le_div_iff₀ hμ] at h4
    linarith

namespace AffineInterface
variable {X C Word : Type u} [Fintype X] [Fintype C] [Fintype Word] {m : ℕ} (I : AffineInterface X C Word m)

/-- The pairs `(x, c)` of the catalog as natural rows. -/
def rows : NaturalRows (X × C) Word where
  w q := I.w q.1 q.2
  w_pos q := I.w_pos q.1 q.2
  p q := I.p q.1 q.2
  p_nonneg q v := (I.p_pos q.1 q.2 v).le
  p_sum q := I.p_sum q.1 q.2

theorem centeredLogits_sum [Nonempty Word] (x : X) (c : C) : ∑ k, I.centeredLogits (c, k) x = 0 := by
  have hN : (Fintype.card Word : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  show ∑ k, (I.logits x c k - (∑ j, I.logits x c j) / Fintype.card Word) = 0
  rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, mul_div_cancel₀ _ hN, sub_self]

theorem excess_rows [Nonempty Word] {l : X × C → Word → ℝ}
    (hl : ∀ x c k, l (x, c) k = I.centeredLogits (c, k) x) : I.rows.excess univ l = I.excessRisk := by
  show ∑ q : X × C, I.w q.1 q.2 * P04.finiteKL (I.p q.1 q.2) (Ch5.softmax (l q)) = _
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ => sum_congr rfl fun c _ => ?_
  have h1 : l (x, c) = fun k => I.logits x c k + -((∑ j, I.logits x c j) / Fintype.card Word) :=
    funext fun k => (hl x c k).trans (sub_eq_add_neg _ _)
  have h2 : Ch5.softmax (l (x, c)) = Ch5.softmax (I.logits x c) := by
    rw [h1]
    generalize -((∑ j, I.logits x c j) / (Fintype.card Word : ℝ)) = m
    funext k
    show Real.exp (I.logits x c k + m) / ∑ j, Real.exp (I.logits x c j + m) =
      Real.exp (I.logits x c k) / ∑ j, Real.exp (I.logits x c j)
    simp only [Real.exp_add]
    rw [← sum_mul, mul_div_mul_right _ _ (Real.exp_ne_zero _)]
  show I.w x c * P04.finiteKL (I.p x c) (Ch5.softmax (l (x, c))) = _
  rw [h2]

/-- The normal component does not see the mean of a table over the prefixes. -/
theorem normal_mean_zero {N : Matrix (C × Word) X ℝ}
    (hN : matOp N = normalBlock (matOp I.T) (matOp (I.Tstar - I.T))) (q : C × Word) : ∑ x, N q x = 0 := by
  obtain ⟨o, ho⟩ : ∃ o : EuclideanSpace ℝ X, ∀ x, o x = 1 :=
    ⟨(WithLp.equiv 2 (X → ℝ)).symm fun _ => 1, fun _ => rfl⟩
  have hc : ∀ (M : Matrix (C × Word) X ℝ) (q : C × Word), ∑ x, center M q x = 0 := by
    intro M q
    rcases isEmpty_or_nonempty X with h | h
    · simp
    · have hX : (Fintype.card X : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
      show ∑ x, (M q x - (∑ y, M q y) / Fintype.card X) = 0
      rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, mul_div_cancel₀ _ hX, sub_self]
  have h1 : matOp I.T o = 0 := by
    ext q
    rw [matOp_apply]
    simp only [ho, mul_one]
    exact hc _ q
  have h2 : matOp (I.Tstar - I.T) o = 0 := by
    have h3 : matOp I.Tstar o = 0 := by
      ext q
      rw [matOp_apply]
      simp only [ho, mul_one]
      exact hc _ q
    rw [matOp_sub, h1, h3, sub_zero]
  have h3 : o ∈ (rowSpace (matOp I.T))ᗮ := Submodule.le_orthogonal_orthogonal _ (LinearMap.mem_ker.2 h1)
  have h4 : matOp N o = 0 := by
    rw [hN, normalBlock_apply, projOn_orth h3, sub_zero, h2, map_zero, sub_zero]
  have h5 : matOp N o q = 0 := by rw [h4]; rfl
  rw [matOp_apply] at h5
  simpa only [ho, mul_one] using h5

/-- The tangent part of the error is not longer than the error. -/
theorem tangent_part_le {d N : Matrix (C × Word) X ℝ} (hd : d = I.targetLogits - I.centeredLogits)
    (hN : matOp N = normalBlock (matOp I.T) (matOp (I.Tstar - I.T))) : ‖asVector (d - N)‖ ≤ ‖asVector d‖ := by
  classical
  have h1 : ⟪asVector d, asVector N⟫_ℝ = ⟪asVector (I.Tstar - I.T), asVector N⟫_ℝ := by
    rw [asVector_inner, asVector_inner]
    refine sum_congr rfl fun q _ => ?_
    obtain ⟨k, hk⟩ : ∃ k, k = (∑ y, I.targetLogits q y) / Fintype.card X -
      (∑ y, I.centeredLogits q y) / Fintype.card X := ⟨_, rfl⟩
    have h2 : ∀ x, d q x * N q x = (I.Tstar - I.T) q x * N q x + k * N q x := by
      intro x
      have h3 : (I.Tstar - I.T) q x = (I.targetLogits q x - (∑ y, I.targetLogits q y) / Fintype.card X) -
        (I.centeredLogits q x - (∑ y, I.centeredLogits q y) / Fintype.card X) := rfl
      have h4 : d q x = I.targetLogits q x - I.centeredLogits q x := by rw [hd]; rfl
      rw [h3, h4, hk]
      ring
    rw [sum_congr rfl fun x _ => h2 x, sum_add_distrib, ← mul_sum, I.normal_mean_zero hN q, mul_zero, add_zero]
  have h2 : ⟪asVector d, asVector N⟫_ℝ = ‖asVector N‖ ^ 2 := by
    rw [h1, asVector_inner_columns, ← hsNorm_matOp, Ch5.strong_hs_sq_basis _ (EuclideanSpace.basisFun X ℝ)]
    have h3 := normal_inner (EuclideanSpace.basisFun X ℝ) (matOp I.T) (matOp (I.Tstar - I.T))
    rw [← hN] at h3
    exact h3
  refine Ch5.strong_le_of_sq_le (norm_nonneg _) ?_
  rw [asVector_sub, norm_sub_sq_real, h2]
  have := sq_nonneg ‖asVector N‖
  linarith

/-- The error of the centered tables is not greater than the error of the logits. -/
theorem center_error_le {d : Matrix (C × Word) X ℝ} (hd : d = I.targetLogits - I.centeredLogits) :
    ‖asVector (I.Tstar - I.T)‖ ≤ ‖asVector d‖ := by
  refine Ch5.strong_le_of_sq_le (norm_nonneg _) ?_
  rw [asVector_norm_sq, asVector_norm_sq]
  refine sum_le_sum fun q _ => ?_
  refine le_trans (le_of_eq (sum_congr rfl fun x _ => ?_)) (center_sq_le fun x => d q x)
  congr 1
  have h3 : (I.Tstar - I.T) q x = (I.targetLogits q x - (∑ y, I.targetLogits q y) / Fintype.card X) -
    (I.centeredLogits q x - (∑ y, I.centeredLogits q y) / Fintype.card X) := rfl
  have h4 : ∀ x, d q x = I.targetLogits q x - I.centeredLogits q x := fun x => by rw [hd]; rfl
  simp only [h3, h4, sum_sub_distrib, sub_div]
  ring

/-- `z`: the residual of the predictions with the natural weights. -/
def residualTable (l : X × C → Word → ℝ) : Matrix (C × Word) X ℝ :=
  Matrix.of fun q x => I.w x q.1 * (Ch5.softmax (l (x, q.1)) q.2 - I.p x q.1 q.2)

/-- The sum over the entries of a table is the sum over the rows of the catalog. -/
theorem sum_entries (f : X → C → Word → ℝ) :
    ∑ q : C × Word, ∑ x, f x q.1 q.2 = ∑ r : X × C, ∑ k, f r.1 r.2 k := by
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  exact (sum_congr rfl fun c _ => sum_comm).trans sum_comm

/-- The scalar product of the weighted residual with a weighted table. -/
theorem residual_inner [DecidableEq X] [DecidableEq C] (l : X × C → Word → ℝ) (M : Matrix (C × Word) X ℝ)
    {y : EuclideanSpace ℝ ((X × C) × Word)} (hy : ∀ x c k, y ((x, c), k) = Real.sqrt (I.w x c) * M (c, k) x) :
    ⟪I.rows.residual univ l, y⟫_ℝ = ⟪asVector (I.residualTable l), asVector M⟫_ℝ := by
  rw [asVector_inner, NaturalRows.residual, NaturalRows.mask_inner_table]
  rw [show (∑ q : C × Word, ∑ x, I.residualTable l q x * M q x) = ∑ r : X × C, ∑ k,
    I.w r.1 r.2 * (Ch5.softmax (l (r.1, r.2)) k - I.p r.1 r.2 k) * M (r.2, k) r.1 from
      sum_entries fun x c k => I.w x c * (Ch5.softmax (l (x, c)) k - I.p x c k) * M (c, k) x]
  refine sum_congr rfl fun r _ => sum_congr rfl fun k _ => ?_
  obtain ⟨x, c⟩ := r
  rw [hy]
  show Real.sqrt (I.w x c) * (Ch5.softmax (l (x, c)) k - I.p x c k) * (Real.sqrt (I.w x c) * M (c, k) x) = _
  have h1 : Real.sqrt (I.w x c) * Real.sqrt (I.w x c) = I.w x c := Real.mul_self_sqrt (I.w_pos x c).le
  calc _ = (Real.sqrt (I.w x c) * Real.sqrt (I.w x c)) * (Ch5.softmax (l (x, c)) k - I.p x c k) * M (c, k) x := by
        ring
    _ = _ := by rw [h1]

/-- The estimates of the residual and of the correction by the curvatures of the risk. -/
theorem curvature_bounds [Nonempty Word] {l : X × C → Word → ℝ}
    (hl : ∀ x c k, l (x, c) k = I.centeredLogits (c, k) x) {d : Matrix (C × Word) X ℝ}
    (hd : d = I.targetLogits - I.centeredLogits) {μ M : ℝ} (hμ : 0 < μ) (hM : 0 < M)
    (hH : ∀ x c, ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ v : Word → ℝ, ∑ a, v a = 0 →
      μ * ∑ a, v a ^ 2 ≤ I.w x c * Ch5.logsumexpHessian (fun a => Ch5.centeredLog (I.p x c) a +
          t * (l (x, c) a - Ch5.centeredLog (I.p x c) a)) v ∧
        I.w x c * Ch5.logsumexpHessian (fun a => Ch5.centeredLog (I.p x c) a +
          t * (l (x, c) a - Ch5.centeredLog (I.p x c) a)) v ≤ M * ∑ a, v a ^ 2) :
    ‖asVector d‖ ^ 2 ≤ 2 * I.excessRisk / μ ∧ ‖asVector (I.residualTable l)‖ ≤ M * ‖asVector d‖ ∧
      ⟪asVector (I.residualTable l), asVector d⟫_ℝ ≤ -I.excessRisk := by
  classical
  have hl0 : ∀ x c, ∑ a, l (x, c) a = 0 := fun x c => by
    simp only [hl]
    exact I.centeredLogits_sum x c
  have hda : ∀ x c k, d (c, k) x = Ch5.centeredLog (I.p x c) k - l (x, c) k := fun x c k => by
    rw [hd, hl]
    rfl
  have hds : ‖asVector d‖ ^ 2 = ∑ r : X × C, ∑ k, (Ch5.centeredLog (I.p r.1 r.2) k - l (r.1, r.2) k) ^ 2 := by
    rw [asVector_norm_sq, ← sum_entries fun x c k => (Ch5.centeredLog (I.p x c) k - l (x, c) k) ^ 2]
    exact sum_congr rfl fun q _ => sum_congr rfl fun x _ => by rw [← hda]
  refine ⟨?_, ?_, ?_⟩
  · rw [hds, le_div_iff₀ hμ, ← I.excess_rows hl, NaturalRows.excess, sum_mul, mul_sum]
    refine sum_le_sum fun r _ => ?_
    obtain ⟨x, c⟩ := r
    have hw := I.w_pos x c
    have h1 := Ch5.natcanc_kl_lower (μ / I.w x c) (I.p x c) (l (x, c)) (I.p_pos x c) (I.p_sum x c) (hl0 x c)
      fun t ht v hv => by
        rw [div_mul_eq_mul_div, div_le_iff₀ hw, mul_comm _ (I.w x c)]
        exact (hH x c t ht v hv).1
    have h2 := mul_le_mul_of_nonneg_left h1 hw.le
    have h3 : I.w x c * (μ / I.w x c / 2 * ∑ a, (l (x, c) a - Ch5.centeredLog (I.p x c) a) ^ 2) =
        (∑ a, (Ch5.centeredLog (I.p x c) a - l (x, c) a) ^ 2) * μ / 2 := by
      rw [sum_congr rfl fun a _ => (by ring : (l (x, c) a - Ch5.centeredLog (I.p x c) a) ^ 2 =
        (Ch5.centeredLog (I.p x c) a - l (x, c) a) ^ 2)]
      have := hw.ne'
      field_simp
      ring
    rw [h3] at h2
    show (∑ a, (Ch5.centeredLog (I.p x c) a - l (x, c) a) ^ 2) * μ ≤
      2 * (I.w x c * P04.finiteKL (I.p x c) (Ch5.softmax (l (x, c))))
    linarith
  · refine Ch5.strong_le_of_sq_le (mul_nonneg hM.le (norm_nonneg _)) ?_
    rw [mul_pow, hds, asVector_norm_sq, mul_sum]
    rw [show (∑ q : C × Word, ∑ x, I.residualTable l q x ^ 2) = ∑ r : X × C, ∑ k,
      (I.w r.1 r.2 * (Ch5.softmax (l (r.1, r.2)) k - I.p r.1 r.2 k)) ^ 2 from
        sum_entries fun x c k => (I.w x c * (Ch5.softmax (l (x, c)) k - I.p x c k)) ^ 2]
    exact sum_le_sum fun r _ => row_smooth (I.p r.1 r.2) (l (r.1, r.2)) (I.p_pos _ _) (I.p_sum _ _) hM
      (fun t ht v hv => (hH r.1 r.2 t ht v hv).2) (I.w_pos _ _).le (hl0 _ _)
  · rw [← I.residual_inner l d (y := I.rows.correction univ l) fun x c k => by
      show (if (x, c) ∈ univ then Real.sqrt (I.w x c) * (Ch5.centeredLog (I.p x c) k - l (x, c) k) else 0) = _
      rw [if_pos (mem_univ _), hda], ← I.excess_rows hl]
    exact I.rows.residual_inner_correction fun r _ v => I.p_pos r.1 r.2 v

end AffineInterface

end
end LTIntRelease.LTInt.Ch6
