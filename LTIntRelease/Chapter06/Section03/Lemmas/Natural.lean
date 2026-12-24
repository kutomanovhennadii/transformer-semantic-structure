/- Lemmas for Section 6.3 of the paper: the natural NLL on a labeled sample, its gradient, the correction of
the logits, the variability within a class (Theorem 598, Propositions 599, 600). -/
import LTIntRelease.Chapter06.Section03.Lemmas.Contributions
import LTIntRelease.Chapter05.Section03.Lemmas
import LTIntRelease.Chapter05.Section07.Lemmas.Coverage

namespace LTIntRelease.LTInt.Ch6
open scoped InnerProductSpace Topology
open Finset Filter
noncomputable section

/-! ### One row -/

section Row
variable {Word : Type*} [Fintype Word] [Nonempty Word]

omit [Nonempty Word] in
theorem hessianBound_symm {μ : ℝ} {l l' : Word → ℝ} (h : Ch5.HessianBound μ l l') :
    Ch5.HessianBound μ l' l := by
  intro t ht v hv
  have h1 := h (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩ v hv
  have h2 : (fun α => l α + (1 - t) * (l' α - l α)) = fun α => l' α + t * (l α - l' α) :=
    funext fun α => by ring
  rwa [h2] at h1

theorem kl_softmax_nonneg (m l : Word → ℝ) :
    0 ≤ P04.finiteKL (Ch5.softmax m) (Ch5.softmax l) :=
  Ch5.contcov_kl_nonneg _ _ (fun α => (Ch5.natcanc_softmax_pos m α).le) (Ch5.natcanc_softmax_pos l)

/-- The two divergences between a positive law and a softmax. -/
theorem kl_row (p l : Word → ℝ) (hp : ∀ v, 0 < p v) (h1 : ∑ v, p v = 1) :
    P04.finiteKL p (Ch5.softmax l) + (Real.log (∑ v, Real.exp (Ch5.centeredLog p v)) -
        Real.log (∑ v, Real.exp (l v)) - ∑ v, Ch5.softmax l v * (Ch5.centeredLog p v - l v)) =
      -∑ v, (Ch5.softmax l v - p v) * (Ch5.centeredLog p v - l v) := by
  have h := Ch5.natcanc_kl_softmax (Ch5.centeredLog p) l
  have hs : Ch5.softmax (Ch5.centeredLog p) = p := funext (Ch5.natcanc_softmax_centeredLog p hp h1)
  rw [hs] at h
  have e : ∑ v, (Ch5.softmax l v - p v) * (Ch5.centeredLog p v - l v) =
      ∑ v, Ch5.softmax l v * (Ch5.centeredLog p v - l v) +
        ∑ v, p v * (l v - Ch5.centeredLog p v) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun v _ => by ring
  rw [h, e]
  ring

theorem kl_row_le (p l : Word → ℝ) (hp : ∀ v, 0 < p v) (h1 : ∑ v, p v = 1) :
    P04.finiteKL p (Ch5.softmax l) ≤
      -∑ v, (Ch5.softmax l v - p v) * (Ch5.centeredLog p v - l v) := by
  have h := kl_row p l hp h1
  have h2 := kl_softmax_nonneg l (Ch5.centeredLog p)
  rw [Ch5.natcanc_kl_softmax] at h2
  linarith

/-- The excess of one row is at most the squared residual divided by `2 μ`. -/
theorem kl_row_residual {μ : ℝ} (hμ : 0 < μ) (p l : Word → ℝ) (hp : ∀ v, 0 < p v)
    (h1 : ∑ v, p v = 1) (hl : ∑ v, l v = 0) (hH : Ch5.HessianBound μ (Ch5.centeredLog p) l) :
    P04.finiteKL p (Ch5.softmax l) ≤ (∑ v, (Ch5.softmax l v - p v) ^ 2) / (2 * μ) := by
  have h := kl_row p l hp h1
  have h2 := Ch5.natcanc_lse_taylor μ l (Ch5.centeredLog p)
    (by rw [Finset.sum_sub_distrib, hl, Ch5.natcanc_centeredLog_sum, sub_zero]) (hessianBound_symm hH)
  have h3 : -∑ v, (Ch5.softmax l v - p v) * (Ch5.centeredLog p v - l v) -
      μ / 2 * ∑ v, (Ch5.centeredLog p v - l v) ^ 2 ≤ (∑ v, (Ch5.softmax l v - p v) ^ 2) / (2 * μ) := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib, Finset.sum_div]
    refine Finset.sum_le_sum fun v _ => ?_
    rw [le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg ((Ch5.softmax l v - p v) + μ * (Ch5.centeredLog p v - l v))]
  linarith

/-- The divergence from a law splits at an intermediate vector of logits. -/
theorem kl_split_row (p m l : Word → ℝ) (h1 : ∑ v, p v = 1) :
    P04.finiteKL p (Ch5.softmax l) = P04.finiteKL p (Ch5.softmax m) +
      P04.finiteKL (Ch5.softmax m) (Ch5.softmax l) +
        ∑ v, (Ch5.softmax m v - p v) * (l v - m v) := by
  have e : ∑ v, (Ch5.softmax m v - p v) * (l v - m v) =
      ∑ v, Ch5.softmax m v * (l v - m v) - (∑ v, p v * l v - ∑ v, p v * m v) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun v _ => by ring
  rw [Ch5.natcanc_kl_form p l h1, Ch5.natcanc_kl_form p m h1, Ch5.natcanc_kl_softmax, e]
  ring

/-- The softmax is strongly monotone where the Hessian is bounded from below. -/
theorem softmax_monotone {μ : ℝ} (m l : Word → ℝ) (hv : ∑ v, (l v - m v) = 0)
    (hH : Ch5.HessianBound μ m l) :
    μ * ∑ v, (l v - m v) ^ 2 ≤ ∑ v, (Ch5.softmax l v - Ch5.softmax m v) * (l v - m v) := by
  have h1 := Ch5.natcanc_lse_taylor μ m l hv hH
  have h2 := Ch5.natcanc_lse_taylor μ l m
    (by rw [← neg_eq_zero, ← Finset.sum_neg_distrib, ← hv]
        exact Finset.sum_congr rfl fun v _ => by ring) (hessianBound_symm hH)
  have e1 : ∑ v, (m v - l v) ^ 2 = ∑ v, (l v - m v) ^ 2 :=
    Finset.sum_congr rfl fun v _ => by ring
  have e2 : ∑ v, (Ch5.softmax l v - Ch5.softmax m v) * (l v - m v) =
      -∑ v, Ch5.softmax l v * (m v - l v) - ∑ v, Ch5.softmax m v * (l v - m v) := by
    rw [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun v _ => by ring
  rw [e1] at h2
  rw [e2]
  linarith

/-- The upper curvature of logsumexp is at most one. -/
theorem kl_softmax_upper (m l : Word → ℝ) :
    P04.finiteKL (Ch5.softmax m) (Ch5.softmax l) ≤ (∑ v, (l v - m v) ^ 2) / 2 := by
  obtain ⟨d, hd⟩ : ∃ d : Word → ℝ, ∀ v, d v = l v - m v := ⟨_, fun _ => rfl⟩
  have hC : 0 ≤ ∑ v, d v ^ 2 := Finset.sum_nonneg fun v _ => sq_nonneg _
  have h0 : (fun v => m v + (0 : ℝ) * d v) = m := funext fun v => by ring
  have h1 : (fun v => m v + (1 : ℝ) * d v) = l := funext fun v => by rw [hd]; ring
  have h := taylor_segment (φ := fun s => Real.log (∑ v, Real.exp (m v + s * d v)))
    (φ' := fun s => ∑ v, Ch5.softmax (fun v => m v + s * d v) v * d v) (T := 1) (C := ∑ v, d v ^ 2)
    zero_le_one (fun s _ => Ch5.natcanc_hasDerivAt_lse m d s) (fun s hs => by
      beta_reduce
      rw [h0, ← Finset.sum_sub_distrib]
      have h2 := Finset.sum_mul_sq_le_sq_mul_sq univ
        (fun v => Ch5.softmax (fun v => m v + s * d v) v - Ch5.softmax m v) d
      have h3 := Ch5.contcov_softmax_lipschitz (fun v => m v + s * d v) m
      have h4 : ∑ v, (m v + s * d v - m v) ^ 2 = s ^ 2 * ∑ v, d v ^ 2 := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun v _ => by ring
      rw [h4] at h3
      have h5 : (∑ v, (Ch5.softmax (fun v => m v + s * d v) v - Ch5.softmax m v) * d v) ^ 2 ≤
          ((∑ v, d v ^ 2) * s) ^ 2 :=
        h2.trans ((mul_le_mul_of_nonneg_right h3 hC).trans (le_of_eq (by ring)))
      have h6 := Real.abs_le_sqrt h5
      rw [Real.sqrt_sq (mul_nonneg hC hs.1)] at h6
      refine le_of_eq_of_le (congrArg _ (Finset.sum_congr rfl fun v _ => ?_)) h6
      ring)
  beta_reduce at h
  rw [Ch5.natcanc_kl_softmax]
  have e1 : ∑ v, Real.exp (m v + 1 * d v) = ∑ v, Real.exp (l v) :=
    Finset.sum_congr rfl fun v _ => by rw [congrFun h1 v]
  have e0 : ∑ v, Real.exp (m v + 0 * d v) = ∑ v, Real.exp (m v) :=
    Finset.sum_congr rfl fun v _ => by rw [congrFun h0 v]
  rw [e1, e0, h0, one_mul, one_pow, mul_one] at h
  have h7 := (abs_le.1 h).2
  simp only [hd] at h7
  exact h7

end Row

/-! ### The tables -/

namespace NaturalRows
variable {ι Word : Type*} [Fintype ι] [DecidableEq ι] [Fintype Word] (N : NaturalRows ι Word)

theorem sqrt_mul_self (x : ι) : Real.sqrt (N.w x) * Real.sqrt (N.w x) = N.w x :=
  Real.mul_self_sqrt (N.w_pos x).le

theorem sqrt_ne_zero (x : ι) : Real.sqrt (N.w x) ≠ 0 := (Real.sqrt_pos.2 (N.w_pos x)).ne'

theorem mask_inner_table (Z : Finset ι) (f : ι → Word → ℝ) (y : EuclideanSpace ℝ (ι × Word)) :
    ⟪N.mask Z f, y⟫_ℝ = ∑ x ∈ Z, ∑ v, Real.sqrt (N.w x) * f x v * y (x, v) := by
  rw [euclid_inner, Fintype.sum_prod_type]
  rw [← Finset.sum_subset (Finset.subset_univ Z) (fun x _ hx => ?_)]
  · refine Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun v _ => ?_
    show (if x ∈ Z then Real.sqrt (N.w x) * f x v else 0) * _ = _
    rw [if_pos hx]
  · refine Finset.sum_eq_zero fun v _ => ?_
    show (if x ∈ Z then Real.sqrt (N.w x) * f x v else 0) * _ = 0
    rw [if_neg hx, zero_mul]

theorem mask_inner {Z Z' : Finset ι} (hZ : Z' ⊆ Z) (f g : ι → Word → ℝ) :
    ⟪N.mask Z f, N.mask Z' g⟫_ℝ = ∑ x ∈ Z', N.w x * ∑ v, f x v * g x v := by
  rw [real_inner_comm, mask_inner_table]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  show Real.sqrt (N.w x) * g x v * (if x ∈ Z then Real.sqrt (N.w x) * f x v else 0) = _
  rw [if_pos (hZ hx)]
  calc _ = (Real.sqrt (N.w x) * Real.sqrt (N.w x)) * (f x v * g x v) := by ring
    _ = _ := by rw [N.sqrt_mul_self]

theorem mask_norm_sq (Z : Finset ι) (f : ι → Word → ℝ) :
    ‖N.mask Z f‖ ^ 2 = ∑ x ∈ Z, N.w x * ∑ v, f x v ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, N.mask_inner (Finset.Subset.refl Z)]
  exact Finset.sum_congr rfl fun x _ => by simp only [sq]

variable [Nonempty Word]

theorem nll_eq (Z : Finset ι) (l : ι → Word → ℝ) :
    N.nll Z l = ∑ x ∈ Z, N.w x * (Real.log (∑ v, Real.exp (l x v)) - ∑ v, N.p x v * l x v) :=
  Finset.sum_congr rfl fun x _ => by rw [softmax_loss_eq _ _ (N.p_sum x)]

theorem excess_eq (Z : Finset ι) (l : ι → Word → ℝ) :
    N.excess Z l = N.nll Z l + ∑ x ∈ Z, N.w x * ∑ v, N.p x v * Real.log (N.p x v) := by
  rw [nll_eq, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Ch5.natcanc_kl_form _ _ (N.p_sum x)]
  ring

theorem excess_nonneg (Z : Finset ι) (l : ι → Word → ℝ) : 0 ≤ N.excess Z l :=
  Finset.sum_nonneg fun x _ => mul_nonneg (N.w_pos x).le
    (Ch5.contcov_kl_nonneg _ _ (N.p_nonneg x) (Ch5.natcanc_softmax_pos _))

/-- The gradient of the natural NLL is the adjoint Jacobian of the weighted logits applied to the
residual. -/
theorem nll_hasGradientAt {Θ : Type*} [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [CompleteSpace Θ]
    {l : Θ → ι → Word → ℝ} {A : Θ →L[ℝ] EuclideanSpace ℝ (ι × Word)} {θ : Θ}
    (hA : HasFDerivAt (fun θ => N.weighted (l θ)) A θ) (Z : Finset ι) :
    HasGradientAt (fun θ => N.nll Z (l θ)) (ContinuousLinearMap.adjoint A (N.residual Z (l θ))) θ := by
  let L : ι → Word → Θ →L[ℝ] ℝ := fun x v => (Real.sqrt (N.w x))⁻¹ •
    (EuclideanSpace.proj (x, v) : EuclideanSpace ℝ (ι × Word) →L[ℝ] ℝ).comp A
  have hl : ∀ x v, HasFDerivAt (fun θ => l θ x v) (L x v) θ := by
    intro x v
    have h1 := ((EuclideanSpace.proj (x, v) : EuclideanSpace ℝ (ι × Word) →L[ℝ] ℝ).hasFDerivAt.comp θ
      hA).const_mul (Real.sqrt (N.w x))⁻¹
    refine h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun θ' => ?_)
    show l θ' x v = (Real.sqrt (N.w x))⁻¹ * (Real.sqrt (N.w x) * l θ' x v)
    rw [← mul_assoc, inv_mul_cancel₀ (N.sqrt_ne_zero x), one_mul]
  have hrow : ∀ x, HasFDerivAt (fun θ => -∑ v, N.p x v * Real.log (Ch5.softmax (l θ x) v))
      (∑ v, (Ch5.softmax (l θ x) v - N.p x v) • L x v) θ := by
    intro x
    have hS : HasFDerivAt (fun θ => ∑ v, Real.exp (l θ x v)) (∑ v, Real.exp (l θ x v) • L x v) θ :=
      HasFDerivAt.sum fun v _ => (hl x v).exp
    have h1 := hS.log (Ch5.natcanc_Z_pos (l θ x)).ne'
    have h2 : HasFDerivAt (fun θ => ∑ v, N.p x v * l θ x v) (∑ v, N.p x v • L x v) θ :=
      HasFDerivAt.sum fun v _ => (hl x v).const_mul _
    have h3 : (fun θ => -∑ v, N.p x v * Real.log (Ch5.softmax (l θ x) v)) =
        fun θ => Real.log (∑ v, Real.exp (l θ x v)) - ∑ v, N.p x v * l θ x v :=
      funext fun θ => softmax_loss_eq _ _ (N.p_sum x)
    rw [h3]
    refine (h1.sub h2).congr_fderiv ?_
    rw [Finset.smul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [smul_smul, ← sub_smul, Ch5.softmax, div_eq_inv_mul]
  refine hasGradientAt_of_inner (HasFDerivAt.sum fun x _ => (hrow x).const_mul (N.w x)) fun d => ?_
  rw [ContinuousLinearMap.adjoint_inner_left, residual, mask_inner_table,
    ContinuousLinearMap.sum_apply]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [ContinuousLinearMap.smul_apply, ContinuousLinearMap.sum_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  show N.w x * ((Ch5.softmax (l θ x) v - N.p x v) * ((Real.sqrt (N.w x))⁻¹ * (A d) (x, v))) = _
  have h4 : N.w x * (Real.sqrt (N.w x))⁻¹ = Real.sqrt (N.w x) := by
    rw [mul_inv_eq_iff_eq_mul₀ (N.sqrt_ne_zero x)]
    exact (N.sqrt_mul_self x).symm
  calc _ = (N.w x * (Real.sqrt (N.w x))⁻¹) * (Ch5.softmax (l θ x) v - N.p x v) * (A d) (x, v) := by
        ring
    _ = _ := by rw [h4]

/-! ### The correction to the target logits -/

section Correction
variable {Z : Finset ι} {l : ι → Word → ℝ} {μ : ℝ} (hμ : 0 < μ) (hc : ∀ x ∈ Z, ∑ v, l x v = 0)
  (hp : ∀ x ∈ Z, ∀ v, 0 < N.p x v)
  (hH : ∀ x ∈ Z, Ch5.HessianBound μ (Ch5.centeredLog (N.p x)) (l x))
include hμ hc hp hH

theorem correction_norm_sq : ‖N.correction Z l‖ ^ 2 ≤ 2 * N.excess Z l / μ := by
  rw [correction, mask_norm_sq, le_div_iff₀ hμ, excess, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_le_sum fun x hx => ?_
  have h := Ch5.natcanc_kl_lower μ (N.p x) (l x) (hp x hx) (N.p_sum x) (hc x hx) (hH x hx)
  have e : ∑ v, (l x v - Ch5.centeredLog (N.p x) v) ^ 2 =
      ∑ v, (Ch5.centeredLog (N.p x) v - l x v) ^ 2 := Finset.sum_congr rfl fun v _ => by ring
  rw [e] at h
  have h2 := mul_le_mul_of_nonneg_left h (N.w_pos x).le
  linarith

omit hμ hc hH in
theorem residual_inner_correction :
    ⟪N.residual univ l, N.correction Z l⟫_ℝ ≤ -N.excess Z l := by
  rw [residual, correction, N.mask_inner (Finset.subset_univ Z), excess, ← Finset.sum_neg_distrib]
  refine Finset.sum_le_sum fun x hx => ?_
  have h := mul_le_mul_of_nonneg_left (kl_row_le (N.p x) (l x) (hp x hx) (N.p_sum x)) (N.w_pos x).le
  linarith

theorem excess_le_residual : N.excess Z l ≤ ‖N.residual Z l‖ ^ 2 / (2 * μ) := by
  rw [residual, mask_norm_sq, Finset.sum_div, excess]
  refine Finset.sum_le_sum fun x hx => ?_
  have h := mul_le_mul_of_nonneg_left
    (kl_row_residual hμ (N.p x) (l x) (hp x hx) (N.p_sum x) (hc x hx) (hH x hx)) (N.w_pos x).le
  rwa [← mul_div_assoc] at h

end Correction

/-! ### Class averages -/

section Classes
variable {S : Type*} [DecidableEq S] (Z : Finset ι) (s : ι → S)

omit [Nonempty Word] [Fintype ι] [DecidableEq ι] in
theorem class_weight_pos {x : ι} (hx : x ∈ Z) : 0 < ∑ y ∈ Z.filter (fun y => s y = s x), N.w y :=
  Finset.sum_pos (fun y _ => N.w_pos y) ⟨x, Finset.mem_filter.2 ⟨hx, rfl⟩⟩

omit [Nonempty Word] [Fintype ι] [DecidableEq ι] in
theorem deviation_sum {F : Type*} (l : ι → F → ℝ) {x : ι} (hx : x ∈ Z) (v : F) :
    ∑ y ∈ Z.filter (fun y => s y = s x), N.w y * (l y v - N.rowMean Z s l (s x) v) = 0 := by
  simp only [mul_sub, Finset.sum_sub_distrib]
  rw [← Finset.sum_mul, rowMean, mul_div_cancel₀ _ (N.class_weight_pos Z s hx).ne', sub_self]

omit [Nonempty Word] [Fintype ι] [DecidableEq ι] in
/-- A linear expression with coefficients depending only on the class has zero weighted sum over the
deviations. -/
theorem mean_zero {F : Type*} [Fintype F] (l : ι → F → ℝ) (G : S → F → ℝ) :
    ∑ x ∈ Z, N.w x * ∑ v, G (s x) v * (l x v - N.rowMean Z s l (s x) v) = 0 := by
  rw [← Finset.sum_fiberwise_of_maps_to (t := Z.image s) (g := s)
    (fun x hx => Finset.mem_image_of_mem s hx)]
  refine Finset.sum_eq_zero fun k hk => ?_
  obtain ⟨x₀, hx₀, rfl⟩ := Finset.mem_image.1 hk
  have h1 : ∀ x ∈ Z.filter (fun x => s x = s x₀),
      N.w x * ∑ v, G (s x) v * (l x v - N.rowMean Z s l (s x) v) =
        ∑ v, G (s x₀) v * (N.w x * (l x v - N.rowMean Z s l (s x₀) v)) := by
    intro x hx
    rw [(Finset.mem_filter.1 hx).2, Finset.mul_sum]
    exact Finset.sum_congr rfl fun v _ => by ring
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  refine Finset.sum_eq_zero fun v _ => ?_
  rw [← Finset.mul_sum, N.deviation_sum Z s l hx₀, mul_zero]

omit [Nonempty Word] [Fintype ι] [DecidableEq ι] in
theorem rowMean_centered {l : ι → Word → ℝ} (hc : ∀ x ∈ Z, ∑ v, l x v = 0) (c : S) :
    ∑ v, N.rowMean Z s l c v = 0 := by
  simp only [rowMean]
  rw [← Finset.sum_div, Finset.sum_comm]
  have h : ∑ x ∈ Z.filter (fun x => s x = c), ∑ v, N.w x * l x v = 0 := by
    refine Finset.sum_eq_zero fun x hx => ?_
    rw [← Finset.mul_sum, hc x (Finset.mem_filter.1 hx).1, mul_zero]
  rw [h, zero_div]

omit [Nonempty Word] [Fintype ι] [DecidableEq ι] in
/-- The class average minimizes the weighted sum of squared distances. -/
theorem variability_le (l : ι → Word → ℝ) (m : S → Word → ℝ) :
    N.variability Z s l ≤ ∑ x ∈ Z, N.w x * ∑ v, (l x v - m (s x) v) ^ 2 := by
  have h1 : ∀ x, ∑ v, (l x v - m (s x) v) ^ 2 = ∑ v, (l x v - N.rowMean Z s l (s x) v) ^ 2 +
      (∑ v, (2 * (N.rowMean Z s l (s x) v - m (s x) v)) * (l x v - N.rowMean Z s l (s x) v) +
        ∑ v, (N.rowMean Z s l (s x) v - m (s x) v) ^ 2) := by
    intro x
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun v _ => by ring
  have h2 := N.mean_zero Z s l (fun c v => 2 * (N.rowMean Z s l c v - m c v))
  simp only [h1, mul_add, Finset.sum_add_distrib]
  rw [h2, zero_add]
  have h3 : 0 ≤ ∑ x ∈ Z, N.w x * ∑ v, (N.rowMean Z s l (s x) v - m (s x) v) ^ 2 :=
    Finset.sum_nonneg fun x _ => mul_nonneg (N.w_pos x).le (Finset.sum_nonneg fun v _ => sq_nonneg _)
  unfold variability
  linarith

omit [Nonempty Word] [Fintype ι] [DecidableEq ι] in
theorem variability_nonneg (l : ι → Word → ℝ) : 0 ≤ N.variability Z s l :=
  Finset.sum_nonneg fun x _ => mul_nonneg (N.w_pos x).le (Finset.sum_nonneg fun v _ => sq_nonneg _)

variable {p : S → Word → ℝ} (hlaw : ∀ x ∈ Z, N.p x = p (s x))
include hlaw

/-- The excess splits into the excess of the geometric mean of the class and the Jensen gap. -/
theorem excess_split (l : ι → Word → ℝ) :
    N.excess Z l =
      ∑ x ∈ Z, N.w x * P04.finiteKL (p (s x)) (Ch5.softmax (N.rowMean Z s l (s x))) +
        ∑ x ∈ Z, N.w x * P04.finiteKL (Ch5.softmax (N.rowMean Z s l (s x))) (Ch5.softmax (l x)) := by
  have h0 := N.mean_zero Z s l (fun c v => Ch5.softmax (N.rowMean Z s l c) v - p c v)
  rw [← add_zero (∑ x ∈ Z, _ + ∑ x ∈ Z, _), ← h0, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x hx => ?_
  have h1 : ∑ v, p (s x) v = 1 := by rw [← hlaw x hx]; exact N.p_sum x
  rw [hlaw x hx, kl_split_row (p (s x)) (N.rowMean Z s l (s x)) (l x) h1]
  ring

theorem residual_inner_deviation {l : ι → Word → ℝ} {μ : ℝ} (hc : ∀ x ∈ Z, ∑ v, l x v = 0)
    (hH : ∀ x ∈ Z, Ch5.HessianBound μ (N.rowMean Z s l (s x)) (l x)) :
    μ * N.variability Z s l ≤ ⟪N.residual univ l, N.deviation Z s l⟫_ℝ := by
  rw [residual, deviation, N.mask_inner (Finset.subset_univ Z)]
  have h0 := N.mean_zero Z s l (fun c v => Ch5.softmax (N.rowMean Z s l c) v - p c v)
  have h1 : ∀ x ∈ Z, N.w x * ∑ v, (Ch5.softmax (l x) v - N.p x v) * (l x v - N.rowMean Z s l (s x) v) =
      N.w x * ∑ v, (Ch5.softmax (l x) v - Ch5.softmax (N.rowMean Z s l (s x)) v) *
          (l x v - N.rowMean Z s l (s x) v) +
        N.w x * ∑ v, (Ch5.softmax (N.rowMean Z s l (s x)) v - p (s x) v) *
          (l x v - N.rowMean Z s l (s x) v) := by
    intro x hx
    rw [← mul_add, ← Finset.sum_add_distrib, hlaw x hx]
    exact congrArg _ (Finset.sum_congr rfl fun v _ => by ring)
  rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, h0, add_zero, variability, Finset.mul_sum]
  refine Finset.sum_le_sum fun x hx => ?_
  have h2 := softmax_monotone (N.rowMean Z s l (s x)) (l x)
    (by rw [Finset.sum_sub_distrib, hc x hx, N.rowMean_centered Z s hc, sub_zero]) (hH x hx)
  have h3 := mul_le_mul_of_nonneg_left h2 (N.w_pos x).le
  linarith

end Classes

end NaturalRows

/-! ### Preimages of a correction -/

/-- A lower bound on the orthogonal complement of the kernel gives a small preimage. -/
theorem small_preimage {Θ F : Type*} [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ]
    [FiniteDimensional ℝ Θ] [NormedAddCommGroup F] [InnerProductSpace ℝ F] (A : Θ →L[ℝ] F) {σ : ℝ}
    (h : ∀ u ∈ (LinearMap.ker A)ᗮ, σ * ‖u‖ ≤ ‖A u‖) {d : F} (hd : ∃ u, A u = d) :
    ∃ u, A u = d ∧ σ * ‖u‖ ≤ ‖d‖ := by
  obtain ⟨u, rfl⟩ := hd
  obtain ⟨y, hy, w, hw, huw⟩ := Submodule.exists_add_mem_mem_orthogonal (K := LinearMap.ker A) u
  have h1 : A u = A w := by
    rw [huw, map_add, LinearMap.mem_ker.1 hy, zero_add]
  exact ⟨w, h1.symm, by rw [h1]; exact h w hw⟩

/-- An approximate preimage of a correction bounds the excess through the gradient and the residual. -/
theorem excess_from_preimage {Θ F : Type*} [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ]
    [CompleteSpace Θ] [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F] (A : Θ →L[ℝ] F)
    {z d : F} {u : Θ} {L K ε : ℝ} (hL : 0 ≤ L) (hK : 0 ≤ K) (hε : 0 ≤ ε)
    (hz : ⟪z, d⟫_ℝ ≤ -L)
    (hu : ‖u‖ ≤ Real.sqrt (K * L)) (hAu : ‖A u - d‖ ≤ ε * Real.sqrt L) :
    Real.sqrt L ≤ Real.sqrt K * ‖ContinuousLinearMap.adjoint A z‖ + ε * ‖z‖ := by
  have h1 : ⟪ContinuousLinearMap.adjoint A z, u⟫_ℝ = ⟪z, d⟫_ℝ + ⟪z, A u - d⟫_ℝ := by
    rw [ContinuousLinearMap.adjoint_inner_left, ← inner_add_right, add_sub_cancel]
  have h2 := (abs_le.1 (abs_real_inner_le_norm (ContinuousLinearMap.adjoint A z) u)).1
  have h3 := real_inner_le_norm z (A u - d)
  have h4 := mul_le_mul_of_nonneg_left hu (norm_nonneg (ContinuousLinearMap.adjoint A z))
  have h5 := mul_le_mul_of_nonneg_left hAu (norm_nonneg z)
  rw [Real.sqrt_mul hK] at h4
  rcases eq_or_lt_of_le (Real.sqrt_nonneg L) with h0 | hpos
  · rw [← h0]
    positivity
  · have h6 : Real.sqrt L * Real.sqrt L = L := Real.mul_self_sqrt hL
    refine le_of_mul_le_mul_right ?_ hpos
    have h7 : (Real.sqrt K * ‖ContinuousLinearMap.adjoint A z‖ + ε * ‖z‖) * Real.sqrt L =
        ‖ContinuousLinearMap.adjoint A z‖ * (Real.sqrt K * Real.sqrt L) + ‖z‖ * (ε * Real.sqrt L) := by
      ring
    rw [h6, h7]
    linarith

end
end LTIntRelease.LTInt.Ch6
