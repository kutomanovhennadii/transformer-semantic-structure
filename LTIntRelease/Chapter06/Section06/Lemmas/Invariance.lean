/- Auxiliary lemmas for Propositions 633-635: the derivative of the risk along the change that removes the
within-class deviations, and its lower bound. They are not statements of the paper. -/
import LTIntRelease.Chapter06.Section03.Lemmas.Natural
import LTIntRelease.Chapter06.Section06.Definitions

namespace LTIntRelease.LTInt.Ch6
open scoped InnerProductSpace
open Finset
noncomputable section

/-! ### Derivatives along a curve of logits -/

section Curve
variable {Word : Type*} [Fintype Word] [Nonempty Word]

theorem softmax_curve {l : ℝ → Word → ℝ} {l' : Word → ℝ} {t : ℝ}
    (h : ∀ k, HasDerivAt (fun s => l s k) (l' k) t) (k : Word) :
    HasDerivAt (fun s => Ch5.softmax (l s) k)
      (Ch5.softmax (l t) k * (l' k - ∑ j, Ch5.softmax (l t) j * l' j)) t := by
  have hS : HasDerivAt (fun s => ∑ j, Real.exp (l s j)) (∑ j, Real.exp (l t j) * l' j) t :=
    HasDerivAt.sum fun j _ => (h j).exp
  have hZ := (Ch5.natcanc_Z_pos (l t)).ne'
  refine ((h k).exp.div hS hZ).congr_deriv ?_
  have hs : ∑ j, Ch5.softmax (l t) j * l' j = (∑ j, Real.exp (l t j) * l' j) / ∑ j, Real.exp (l t j) := by
    unfold Ch5.softmax
    rw [sum_div]
    exact sum_congr rfl fun j _ => by ring
  rw [hs]
  unfold Ch5.softmax
  field_simp
  try ring

/-- The derivative of `⟨q - p, ℓ'⟩` along a curve is the Hessian of the NLL on `ℓ'` plus the term of the
second derivative. -/
theorem gap_curve (p : Word → ℝ) {l l₁ : ℝ → Word → ℝ} {l₂ : Word → ℝ} {t : ℝ}
    (h : ∀ k, HasDerivAt (fun s => l s k) (l₁ t k) t) (h₁ : ∀ k, HasDerivAt (fun s => l₁ s k) (l₂ k) t) :
    HasDerivAt (fun s => ∑ k, (Ch5.softmax (l s) k - p k) * l₁ s k)
      (Ch5.logsumexpHessian (l t) (l₁ t) + ∑ k, (Ch5.softmax (l t) k - p k) * l₂ k) t := by
  refine (HasDerivAt.sum fun k _ => ((softmax_curve h k).sub_const (p k)).mul (h₁ k)).congr_deriv ?_
  rw [sum_add_distrib]
  exact congrArg (· + _) (Ch5.natcanc_var_identity (fun a => Ch5.softmax (l t) a) (l₁ t))

theorem pair_abs (g e : EuclideanSpace ℝ Word) : |∑ k, g k * e k| ≤ ‖g‖ * ‖e‖ := by
  rw [← euclid_inner]
  exact abs_real_inner_le_norm g e

end Curve

/-- The weighted Cauchy inequality. -/
theorem weighted_cauchy {κ : Type*} [Fintype κ] {ν x y : κ → ℝ} (hν : ∀ i, 0 ≤ ν i) {B M : ℝ} (hB : 0 ≤ B)
    (hM : 0 ≤ M) (hx : ∑ i, ν i * x i ^ 2 ≤ B ^ 2) (hy : ∑ i, ν i * y i ^ 2 ≤ M ^ 2) :
    ∑ i, ν i * (x i * y i) ≤ B * M := by
  have h1 := Finset.sum_mul_sq_le_sq_mul_sq univ (fun i => Real.sqrt (ν i) * x i) fun i => Real.sqrt (ν i) * y i
  have e1 : ∀ i, Real.sqrt (ν i) * x i * (Real.sqrt (ν i) * y i) = ν i * (x i * y i) := fun i => by
    rw [mul_mul_mul_comm, Real.mul_self_sqrt (hν i)]
  have e2 : ∀ (z : κ → ℝ) (i : κ), (Real.sqrt (ν i) * z i) ^ 2 = ν i * z i ^ 2 := fun z i => by
    rw [mul_pow, Real.sq_sqrt (hν i)]
  simp only [e1, e2] at h1
  refine (le_abs_self _).trans (abs_le_of_sq_le_sq ?_ (mul_nonneg hB hM))
  rw [mul_pow]
  exact h1.trans (mul_le_mul hx hy (sum_nonneg fun i _ => mul_nonneg (hν i) (sq_nonneg _)) (sq_nonneg _))

namespace ClassInterface

section Mean
variable {Θ E X C S Word : Type*} [Fintype X] [Fintype Word] [DecidableEq S] [NormedAddCommGroup E]
  [NormedSpace ℝ E] (I : ClassInterface Θ E X C S Word)

/-- The weighted deviations of a class have zero sum. -/
theorem class_dev_zero (θ : Θ) (c : S) :
    ∑ x ∈ univ.filter (fun x => I.s x = c), I.ω x • I.dev θ x = 0 := by
  rcases (univ.filter fun x => I.s x = c).eq_empty_or_nonempty with h | h
  · rw [h, sum_empty]
  have hW : I.classWeight c ≠ 0 := (sum_pos (fun x _ => I.ω_pos x) h).ne'
  have h1 : ∀ x ∈ univ.filter (fun x => I.s x = c), I.ω x • I.dev θ x =
      I.ω x • I.a θ x - I.ω x • I.mean θ c := fun x hx => by
    rw [dev, (mem_filter.1 hx).2, smul_sub]
  rw [sum_congr rfl h1, sum_sub_distrib, ← sum_smul]
  show _ - I.classWeight c • ((I.classWeight c)⁻¹ • _) = 0
  rw [smul_smul, mul_inv_cancel₀ hW, one_smul, sub_self]

/-- A family of linear functions, one for a class, has zero weighted sum over the deviations. -/
theorem class_linear_zero (θ : Θ) (Λ : S → E →L[ℝ] ℝ) : ∑ x, I.ω x * Λ (I.s x) (I.dev θ x) = 0 := by
  rw [← sum_fiberwise_of_maps_to (t := univ.image I.s) (g := I.s) fun x hx => mem_image_of_mem I.s hx]
  refine sum_eq_zero fun c _ => ?_
  have h1 : ∀ x ∈ univ.filter (fun x => I.s x = c), I.ω x * Λ (I.s x) (I.dev θ x) =
      Λ c (I.ω x • I.dev θ x) := fun x hx => by
    rw [(mem_filter.1 hx).2, map_smul, smul_eq_mul]
  rw [sum_congr rfl h1, ← map_sum, I.class_dev_zero, map_zero]

theorem segment_zero (θ : Θ) (x : X) : I.segment θ x 0 = I.mean θ (I.s x) := by
  rw [segment, zero_smul, add_zero]

theorem segment_one (θ : Θ) (x : X) : I.segment θ x 1 = I.a θ x := by
  rw [segment, one_smul, dev, add_sub_cancel]

end Mean

section Direction
variable {Θ E X C S Word : Type*} [Fintype X] [Fintype C] [Fintype Word] [Nonempty Word] [DecidableEq S]
  [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [CompleteSpace Θ] [NormedAddCommGroup E] [NormedSpace ℝ E]
  (I : ClassInterface Θ E X C S Word)

omit [Fintype C] [Nonempty Word] [CompleteSpace Θ] in
/-- The logits along the change `u` that realizes the correction. -/
theorem logits_along {θ u : Θ} (hr : I.Realizes θ u) (x : X) (c : C) :
    ∃ L : Θ →L[ℝ] EuclideanSpace ℝ Word, HasFDerivAt (fun θ => I.logits θ x c) L θ ∧
      L u = -(fderiv ℝ (I.reader θ c) (I.a θ x) (I.dev θ x)) := by
  obtain ⟨hq, hq0⟩ := hr.readers x c
  obtain ⟨ha, hau⟩ := hr.state x
  obtain ⟨D, hD⟩ : ∃ D, D = fderiv ℝ (fun q : Θ × E => I.reader q.1 c q.2) (θ, I.a θ x) := ⟨_, rfl⟩
  have hF : HasFDerivAt (fun q : Θ × E => I.reader q.1 c q.2) D (θ, I.a θ x) := hD ▸ hq.hasFDerivAt
  rw [← hD] at hq0
  have h1 : HasFDerivAt (fun θ => I.logits θ x c)
      (D.comp ((ContinuousLinearMap.id ℝ Θ).prod (fderiv ℝ (fun θ => I.a θ x) θ))) θ :=
    HasFDerivAt.comp θ (f := fun θ' => (θ', I.a θ' x)) hF ((hasFDerivAt_id θ).prodMk ha.hasFDerivAt)
  have h2 : HasFDerivAt (I.reader θ c) (D.comp (ContinuousLinearMap.inr ℝ Θ E)) (I.a θ x) :=
    HasFDerivAt.comp (I.a θ x) (f := fun a => (θ, a)) hF (hasFDerivAt_prodMk_right θ (I.a θ x))
  refine ⟨_, h1, ?_⟩
  rw [h2.fderiv]
  show D (u, fderiv ℝ (fun θ => I.a θ x) θ u) = -D ((0 : Θ), I.dev θ x)
  have e : ((u, -I.dev θ x) : Θ × E) = (u, 0) - (0, I.dev θ x) := by
    rw [Prod.mk_sub_mk, sub_zero, zero_sub]
  rw [hau, e, map_sub, hq0, zero_sub]

/-- The derivative of the risk along the change `u`. -/
theorem risk_direction {θ u : Θ} (hr : I.Realizes θ u) :
    DifferentiableAt ℝ I.risk θ ∧ fderiv ℝ I.risk θ u = -∑ x, ∑ c, I.w x c *
      ∑ k, I.gap θ x c (I.a θ x) k * (fderiv ℝ (I.reader θ c) (I.a θ x) (I.dev θ x)) k := by
  classical
  let N : NaturalRows (X × C) Word :=
    { w := fun q => I.w q.1 q.2
      w_pos := fun q => I.w_pos q.1 q.2
      p := fun q => I.p (I.s q.1) q.2
      p_nonneg := fun q => I.p_nonneg _ _
      p_sum := fun q => I.p_sum _ _ }
  let l : Θ → X × C → Word → ℝ := fun θ q k => I.logits θ q.1 q.2 k
  choose L hL hLu using fun q : X × C => I.logits_along hr q.1 q.2
  have hcomp : ∀ q : (X × C) × Word, HasFDerivAt (fun θ => N.weighted (l θ) q)
      (Real.sqrt (N.w q.1) • (EuclideanSpace.proj q.2 : EuclideanSpace ℝ Word →L[ℝ] ℝ).comp (L q.1)) θ :=
    fun q => ((EuclideanSpace.proj q.2 : EuclideanSpace ℝ Word →L[ℝ] ℝ).hasFDerivAt.comp θ
      (hL q.1)).const_mul (Real.sqrt (N.w q.1))
  have hd : DifferentiableAt ℝ (fun θ => N.weighted (l θ)) θ :=
    differentiableAt_euclidean.2 fun q => (hcomp q).differentiableAt
  obtain ⟨A, hA⟩ : ∃ A, HasFDerivAt (fun θ => N.weighted (l θ)) A θ := ⟨_, hd.hasFDerivAt⟩
  have hAu : ∀ q : (X × C) × Word, (A u) q = Real.sqrt (N.w q.1) * (L q.1 u) q.2 := fun q =>
    congrArg (fun T : Θ →L[ℝ] ℝ => T u)
      (((EuclideanSpace.proj q : EuclideanSpace ℝ ((X × C) × Word) →L[ℝ] ℝ).hasFDerivAt.comp θ hA).unique
        (hcomp q))
  have hg := N.nll_hasGradientAt hA univ
  obtain ⟨hrd, hr0⟩ := hr.remaining
  have hrisk : I.risk = fun θ => N.nll univ (l θ) + I.rest θ := funext fun θ => by
    show _ = ∑ q : X × C, _ + _
    rw [Fintype.sum_prod_type]
    rfl
  have h1 : HasFDerivAt I.risk (InnerProductSpace.toDual ℝ Θ (ContinuousLinearMap.adjoint A
      (N.residual univ (l θ))) + fderiv ℝ I.rest θ) θ := by
    rw [hrisk]
    exact hg.hasFDerivAt.add hrd.hasFDerivAt
  refine ⟨h1.differentiableAt, ?_⟩
  rw [h1.fderiv, ContinuousLinearMap.add_apply, hr0, add_zero, InnerProductSpace.toDual_apply,
    ContinuousLinearMap.adjoint_inner_left, NaturalRows.residual, N.mask_inner_table, Fintype.sum_prod_type,
    ← sum_neg_distrib]
  refine sum_congr rfl fun x _ => ?_
  rw [← sum_neg_distrib]
  refine sum_congr rfl fun c _ => ?_
  rw [mul_sum, ← sum_neg_distrib]
  refine sum_congr rfl fun k _ => ?_
  rw [hAu, hLu]
  show Real.sqrt (I.w x c) * I.gap θ x c (I.a θ x) k * (Real.sqrt (I.w x c) *
    -(fderiv ℝ (I.reader θ c) (I.a θ x) (I.dev θ x)) k) = _
  have h2 : Real.sqrt (I.w x c) * Real.sqrt (I.w x c) = I.w x c := Real.mul_self_sqrt (I.w_pos x c).le
  calc _ = -((Real.sqrt (I.w x c) * Real.sqrt (I.w x c)) * (I.gap θ x c (I.a θ x) k *
        (fderiv ℝ (I.reader θ c) (I.a θ x) (I.dev θ x)) k)) := by ring
    _ = _ := by rw [h2]

omit [CompleteSpace Θ] [InnerProductSpace ℝ Θ] [NormedAddCommGroup Θ] in
/-- For balanced weights the terms at the mean representation of a class cancel, and the second derivative
along the segments bounds the sum from below. -/
theorem class_descent {θ : Θ} (hC : ∀ c, ContDiff ℝ 2 (I.reader θ c)) (K : X → ℝ)
    (hK : ∀ x, ∀ t ∈ Set.Icc (0 : ℝ) 1, K x ≤ ∑ c, I.ν (I.s x) c *
      (Ch5.logsumexpHessian (I.reader θ c (I.segment θ x t))
          (fderiv ℝ (I.reader θ c) (I.segment θ x t) (I.dev θ x)) +
        ∑ k, I.gap θ x c (I.segment θ x t) k *
          (fderiv ℝ (fderiv ℝ (I.reader θ c)) (I.segment θ x t) (I.dev θ x) (I.dev θ x)) k)) :
    ∑ x, I.ω x * K x ≤ ∑ x, ∑ c, I.ω x * I.ν (I.s x) c *
      ∑ k, I.gap θ x c (I.a θ x) k * (fderiv ℝ (I.reader θ c) (I.a θ x) (I.dev θ x)) k := by
  obtain ⟨g, hg⟩ : ∃ g : X → ℝ → ℝ, ∀ x t, g x t = ∑ c, I.ν (I.s x) c * ∑ k, I.gap θ x c (I.segment θ x t) k *
      (fderiv ℝ (I.reader θ c) (I.segment θ x t) (I.dev θ x)) k := ⟨_, fun _ _ => rfl⟩
  have hstep : ∀ x, K x ≤ g x 1 - g x 0 := by
    intro x
    have hy : ∀ t, HasDerivAt (I.segment θ x) (I.dev θ x) t := fun t =>
      (((hasDerivAt_id' t).smul_const (I.dev θ x)).const_add (I.mean θ (I.s x))).congr_deriv (one_smul ℝ _)
    have hder : ∀ t, HasDerivAt (g x) (∑ c, I.ν (I.s x) c *
        (Ch5.logsumexpHessian (I.reader θ c (I.segment θ x t))
            (fderiv ℝ (I.reader θ c) (I.segment θ x t) (I.dev θ x)) +
          ∑ k, I.gap θ x c (I.segment θ x t) k *
            (fderiv ℝ (fderiv ℝ (I.reader θ c)) (I.segment θ x t) (I.dev θ x) (I.dev θ x)) k)) t := by
      intro t
      rw [show g x = fun t => ∑ c, I.ν (I.s x) c * ∑ k, I.gap θ x c (I.segment θ x t) k *
        (fderiv ℝ (I.reader θ c) (I.segment θ x t) (I.dev θ x)) k from funext (hg x)]
      refine HasDerivAt.sum fun c _ => HasDerivAt.const_mul _ ?_
      have h1 : HasDerivAt (fun s => I.reader θ c (I.segment θ x s))
          (fderiv ℝ (I.reader θ c) (I.segment θ x t) (I.dev θ x)) t :=
        (((hC c).differentiable (by norm_num)) (I.segment θ x t)).hasFDerivAt.comp_hasDerivAt t (hy t)
      have h2 : HasDerivAt (fun s => fderiv ℝ (I.reader θ c) (I.segment θ x s))
          (fderiv ℝ (fderiv ℝ (I.reader θ c)) (I.segment θ x t) (I.dev θ x)) t :=
        ((((hC c).fderiv_right (m := 1) (by norm_num)).differentiable le_rfl)
          (I.segment θ x t)).hasFDerivAt.comp_hasDerivAt t (hy t)
      have h3 : HasDerivAt (fun s => fderiv ℝ (I.reader θ c) (I.segment θ x s) (I.dev θ x))
          (fderiv ℝ (fderiv ℝ (I.reader θ c)) (I.segment θ x t) (I.dev θ x) (I.dev θ x)) t :=
        (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ Word) (I.dev θ x)).hasFDerivAt.comp_hasDerivAt t h2
      exact gap_curve (I.p (I.s x) c) (l := fun s k => I.reader θ c (I.segment θ x s) k)
        (l₁ := fun s k => (fderiv ℝ (I.reader θ c) (I.segment θ x s) (I.dev θ x)) k)
        (fun k => (EuclideanSpace.proj k : EuclideanSpace ℝ Word →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t h1)
        fun k => (EuclideanSpace.proj k : EuclideanSpace ℝ Word →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t h3
    obtain ⟨t, ht, hslope⟩ := exists_hasDerivAt_eq_slope (g x) _ (zero_lt_one' ℝ)
      (fun t _ => (hder t).continuousAt.continuousWithinAt) fun t _ => hder t
    rw [sub_zero, div_one] at hslope
    rw [← hslope]
    exact hK x t ⟨ht.1.le, ht.2.le⟩
  have hzero : ∑ x, I.ω x * g x 0 = 0 := by
    refine Eq.trans (sum_congr rfl fun x _ => ?_) (I.class_linear_zero θ fun s => ∑ c, I.ν s c •
      ∑ k, (Ch5.softmax (I.reader θ c (I.mean θ s)) k - I.p s c k) •
        (EuclideanSpace.proj k : EuclideanSpace ℝ Word →L[ℝ] ℝ).comp (fderiv ℝ (I.reader θ c) (I.mean θ s)))
    rw [hg, segment_zero]
    congr 1
    rw [ContinuousLinearMap.sum_apply]
    refine sum_congr rfl fun c _ => ?_
    rw [ContinuousLinearMap.smul_apply, ContinuousLinearMap.sum_apply]
    rfl
  calc ∑ x, I.ω x * K x ≤ ∑ x, I.ω x * (g x 1 - g x 0) :=
        sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hstep x) (I.ω_pos x).le
    _ = ∑ x, I.ω x * g x 1 := by simp only [mul_sub, sum_sub_distrib, hzero, sub_zero]
    _ = _ := by
        refine sum_congr rfl fun x _ => ?_
        rw [hg, segment_one, mul_sum]
        exact sum_congr rfl fun c _ => (mul_assoc _ _ _).symm

omit [CompleteSpace Θ] in
/-- The affine reader: the visible variability bounds the sum from below. -/
theorem affine_descent {θ u : Θ} {O : C → E →L[ℝ] EuclideanSpace ℝ Word} {μ : ℝ}
    (h : I.AccessibleAffine θ u O μ) : (∀ c y, fderiv ℝ (I.reader θ c) y = O c) ∧
      μ * I.variability θ (fun x c => I.ω x * I.ν (I.s x) c) O ≤ ∑ x, ∑ c, I.ω x * I.ν (I.s x) c *
        ∑ k, I.gap θ x c (I.a θ x) k * (O c (I.dev θ x)) k := by
  obtain ⟨b, hb⟩ := h.affine
  have hfun : ∀ c, I.reader θ c = fun y => b c + O c y := fun c => funext (hb c)
  have hD : ∀ c y, fderiv ℝ (I.reader θ c) y = O c := fun c y => by
    rw [hfun]
    exact ((O c).hasFDerivAt.const_add (b c)).fderiv
  refine ⟨hD, ?_⟩
  have h1 := I.class_descent (θ := θ) (fun c => by rw [hfun]; exact contDiff_const.add (O c).contDiff)
    (fun x => μ * ∑ c, I.ν (I.s x) c * ‖O c (I.dev θ x)‖ ^ 2) fun x t ht => by
      show μ * ∑ c, I.ν (I.s x) c * ‖O c (I.dev θ x)‖ ^ 2 ≤ _
      rw [mul_sum]
      refine sum_le_sum fun c _ => ?_
      have h2 : fderiv ℝ (fderiv ℝ (I.reader θ c)) (I.segment θ x t) = 0 := by
        rw [show fderiv ℝ (I.reader θ c) = fun _ => O c from funext (hD c)]
        exact fderiv_const_apply _
      have h3 : ∑ k, I.gap θ x c (I.segment θ x t) k *
          (fderiv ℝ (fderiv ℝ (I.reader θ c)) (I.segment θ x t) (I.dev θ x) (I.dev θ x)) k = 0 := by
        rw [h2]
        exact sum_eq_zero fun k _ => mul_zero _
      have h4 : (fun k => I.reader θ c (I.mean θ (I.s x)) k + t * (I.reader θ c (I.a θ x) k -
          I.reader θ c (I.mean θ (I.s x)) k)) = fun k => I.reader θ c (I.segment θ x t) k := by
        funext k
        have h5 : I.reader θ c (I.segment θ x t) = I.reader θ c (I.mean θ (I.s x)) +
            t • (I.reader θ c (I.a θ x) - I.reader θ c (I.mean θ (I.s x))) := by
          rw [hb, hb, hb, segment, map_add, map_smul, dev, map_sub]
          rw [add_sub_add_left_eq_sub, add_assoc]
        rw [h5]
        rfl
      have h6 : μ * ∑ k, (O c (I.dev θ x)) k ^ 2 ≤ Ch5.logsumexpHessian (fun k =>
          I.reader θ c (I.mean θ (I.s x)) k + t * (I.reader θ c (I.a θ x) k -
            I.reader θ c (I.mean θ (I.s x)) k)) (O c (I.dev θ x)) :=
        h.curvature x c t ht (O c (I.dev θ x)) (h.centered c _)
      rw [h4] at h6
      rw [h3, add_zero, hD, Ch5.euc_norm_sq]
      calc μ * (I.ν (I.s x) c * ∑ k, (O c (I.dev θ x)) k ^ 2)
          = I.ν (I.s x) c * (μ * ∑ k, (O c (I.dev θ x)) k ^ 2) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left h6 (I.ν_pos _ _).le
  simp only [hD] at h1
  refine le_trans (le_of_eq ?_) h1
  rw [variability, mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [mul_sum, mul_sum, mul_sum]
  exact sum_congr rfl fun c _ => by ring

omit [Nonempty Word] [CompleteSpace Θ] [InnerProductSpace ℝ Θ] [NormedAddCommGroup Θ] in
theorem variability_nonneg (θ : Θ) {W : X → C → ℝ} (hW : ∀ x c, 0 < W x c)
    (O : C → E →L[ℝ] EuclideanSpace ℝ Word) : 0 ≤ I.variability θ W O :=
  sum_nonneg fun x _ => sum_nonneg fun c _ => mul_nonneg (hW x c).le (sq_nonneg _)

/-- For balanced weights the derivative of the risk along the correction is at most `-μ V`. -/
theorem balanced_direction (hw : ∀ x c, I.w x c = I.ω x * I.ν (I.s x) c) {θ u : Θ}
    {O : C → E →L[ℝ] EuclideanSpace ℝ Word} {μ : ℝ} (h : I.AccessibleAffine θ u O μ) :
    fderiv ℝ I.risk θ u ≤ -(μ * I.variability θ I.w O) := by
  obtain ⟨h1, h2⟩ := I.affine_descent h
  have h3 : I.w = fun x c => I.ω x * I.ν (I.s x) c := funext fun x => funext (hw x)
  rw [(I.risk_direction h.realizes).2, h3]
  simp only [h1]
  exact neg_le_neg h2

end Direction
end ClassInterface

end
end LTIntRelease.LTInt.Ch6
