/- Lemmas for Theorem 601 of the paper: the forced remainder under preservation of readings. -/
import LTIntRelease.Chapter06.Section03.Lemmas.Natural
import LTIntRelease.Chapter06.Section03.Lemmas.Width

namespace LTIntRelease.LTInt.Ch6
open scoped InnerProductSpace Topology
open Finset Filter Support
noncomputable section

/-! ### Matrices -/

section Matrices
variable {J ι Word : Type*} [Fintype J] [DecidableEq J] [Fintype ι] [DecidableEq ι] [Fintype Word]

omit [DecidableEq ι] in
/-- Multiplication by a symmetric projector does not increase the Frobenius norm. -/
theorem frobNorm_projector_le (T : Matrix Word ι ℝ) {Q : Matrix ι ι ℝ} (hs : Q.transpose = Q)
    (hi : Q * Q = Q) : frobNorm (T * Q) ≤ frobNorm T := by
  unfold frobNorm
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => ?_)
  refine le_of_eq_of_le (Finset.sum_congr rfl fun j _ => ?_) (Ch5.natcanc_proj_sq_le Q hs hi (T i))
  congr 1
  rw [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  have h : Q k j = Q j k := congrFun (congrFun hs j) k
  rw [h, mul_comm]

/-- The projector `I - K⁺ K` onto the kernel of `K` is symmetric and idempotent, and `K` annihilates
it. -/
theorem kernel_projector (K : Matrix J ι ℝ) :
    (1 - pinv K * K).transpose = 1 - pinv K * K ∧
      (1 - pinv K * K) * (1 - pinv K * K) = 1 - pinv K * K ∧ K * (1 - pinv K * K) = 0 := by
  have h := pinv_spec K
  have h1 : K * (1 - pinv K * K) = 0 := by
    rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, h.left, sub_self]
  refine ⟨by rw [Matrix.transpose_sub, Matrix.transpose_one, h.domain_symm], ?_, h1⟩
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, h1, Matrix.mul_zero, sub_zero]

variable {M : Submodule ℝ (J → ℝ)} {P : Matrix J J ℝ} (hPi : P * P = P)
  (hPM : ∀ v, P.mulVec v = 0 ↔ v ∈ M)
include hPi hPM

omit [Fintype Word] in
/-- A change of the reader that vanishes on `M` factors through the projector onto `M⊥`. -/
theorem change_through_projector {Δ : Matrix Word J ℝ} (hΔ : ∀ v ∈ M, Δ.mulVec v = 0) :
    Δ * P = Δ := by
  have h1 : Δ * (1 - P) = 0 := by
    refine Matrix.ext_of_mulVec_single fun j => ?_
    rw [← Matrix.mulVec_mulVec, Matrix.zero_mulVec]
    refine hΔ _ ((hPM _).1 ?_)
    rw [Matrix.mulVec_mulVec, Matrix.mul_sub, Matrix.mul_one, hPi, sub_self, Matrix.zero_mulVec]
  rw [Matrix.mul_sub, Matrix.mul_one, sub_eq_zero] at h1
  exact h1.symm

/-- The change `Δ_* = -W X K⁺ P` vanishes on `M`, and with it the table of the reader becomes
`W X (I - K⁺ K)`. -/
theorem optimal_change (W : Matrix Word J ℝ) (X : Matrix J ι ℝ) :
    (∀ v ∈ M, (-(W * X * pinv (P * X) * P)).mulVec v = 0) ∧
      (W + -(W * X * pinv (P * X) * P)) * X = W * (X * (1 - pinv (P * X) * (P * X))) := by
  constructor
  · intro v hv
    rw [Matrix.neg_mulVec, ← Matrix.mulVec_mulVec, (hPM v).2 hv, Matrix.mulVec_zero, neg_zero]
  · rw [Matrix.add_mul, Matrix.neg_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_one,
      sub_eq_add_neg]
    simp only [Matrix.mul_assoc]

/-- The smallest squared norm of the table of the reader under changes that vanish on `M`. -/
theorem forced_remainder_least (W : Matrix Word J ℝ) (X : Matrix J ι ℝ) :
    IsLeast {r | ∃ Δ : Matrix Word J ℝ, (∀ v ∈ M, Δ.mulVec v = 0) ∧ r = frobNorm ((W + Δ) * X) ^ 2}
      (frobNorm (W * (X * (1 - pinv (P * X) * (P * X)))) ^ 2) := by
  obtain ⟨h1, h2⟩ := optimal_change hPi hPM W X
  refine ⟨⟨_, h1, by rw [h2]⟩, ?_⟩
  rintro r ⟨Δ, hΔ, rfl⟩
  obtain ⟨hs, hi, hK⟩ := kernel_projector (P * X)
  have h3 : (W + Δ) * X * (1 - pinv (P * X) * (P * X)) =
      W * (X * (1 - pinv (P * X) * (P * X))) := by
    have h4 : Δ * X * (1 - pinv (P * X) * (P * X)) = 0 := by
      calc Δ * X * (1 - pinv (P * X) * (P * X)) = Δ * P * X * (1 - pinv (P * X) * (P * X)) := by
            rw [change_through_projector hPi hPM hΔ]
        _ = Δ * (P * X * (1 - pinv (P * X) * (P * X))) := by simp only [Matrix.mul_assoc]
        _ = 0 := by rw [hK, Matrix.mul_zero]
    rw [Matrix.add_mul, Matrix.add_mul, h4, add_zero, Matrix.mul_assoc]
  rw [← h3]
  exact pow_le_pow_left₀ (frobNorm_nonneg _) (frobNorm_projector_le _ hs hi) 2

omit hPM [Fintype Word] in
/-- `K⁺ P = K⁺` for `K = P X`. -/
theorem pinv_projector (hPs : P.transpose = P) (X : Matrix J ι ℝ) :
    pinv (P * X) * P = pinv (P * X) := by
  have h := pinv_spec (P * X)
  have h1 : P * X * pinv (P * X) * P = P * X * pinv (P * X) := by
    have h2 : (P * (P * X * pinv (P * X))).transpose = (P * X * pinv (P * X)).transpose := by
      congr 1
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hPi]
    rw [Matrix.transpose_mul, h.range_symm, hPs] at h2
    exact h2
  calc pinv (P * X) * P = pinv (P * X) * (P * X) * pinv (P * X) * P := by rw [h.right]
    _ = pinv (P * X) * (P * X * pinv (P * X) * P) := by simp only [Matrix.mul_assoc]
    _ = pinv (P * X) * (P * X * pinv (P * X)) := by rw [h1]
    _ = pinv (P * X) := by rw [← Matrix.mul_assoc, h.right]

end Matrices

/-! ### The affine reader -/

namespace NaturalRows
variable {ι Word J S : Type*} [Fintype ι] [DecidableEq ι] [Fintype Word] [Fintype J] [DecidableEq S]
  (N : NaturalRows ι Word) (Z : Finset ι) (s : ι → S) (a : ι → J → ℝ) (b : Word → ℝ)

omit [Fintype ι] [DecidableEq ι] in
/-- The class average of the logits of an affine reader is the reader at the class average. -/
theorem rowMean_reader (W : EuclideanSpace ℝ (Word × J)) {x : ι} (hx : x ∈ Z) (v : Word) :
    N.rowMean Z s (readerLogits a b W) (s x) v =
      ∑ j, W (v, j) * N.rowMean Z s a (s x) j + b v := by
  have hM := (N.class_weight_pos Z s hx).ne'
  have h1 : ∑ y ∈ Z.filter (fun y => s y = s x), N.w y * readerLogits a b W y v =
      ∑ j, W (v, j) * (∑ y ∈ Z.filter (fun y => s y = s x), N.w y * a y j) +
        (∑ y ∈ Z.filter (fun y => s y = s x), N.w y) * b v := by
    simp only [readerLogits, mul_add, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    congr 1
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun y _ => by ring
  rw [rowMean, h1, add_div, mul_div_cancel_left₀ _ hM, Finset.sum_div]
  congr 1
  exact Finset.sum_congr rfl fun j _ => by rw [rowMean, mul_div_assoc]

/-- `V_ℓ = ‖W X‖_F²`. -/
theorem variability_reader (W : EuclideanSpace ℝ (Word × J)) :
    N.variability Z s (readerLogits a b W) = frobNorm (asMatrix W * N.differences Z s a) ^ 2 := by
  rw [Ch5.natcanc_frobNorm_sq, Finset.sum_comm, variability,
    ← Finset.sum_subset (Finset.subset_univ Z) (fun x _ hx => ?_)]
  · refine Finset.sum_congr rfl fun x hx => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    have h1 : (asMatrix W * N.differences Z s a) v x =
        Real.sqrt (N.w x) * (readerLogits a b W x v - N.rowMean Z s (readerLogits a b W) (s x) v) := by
      rw [N.rowMean_reader Z s a b W hx, readerLogits, add_sub_add_right_eq_sub,
        ← Finset.sum_sub_distrib, Finset.mul_sum, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      show W (v, j) * (if x ∈ Z then Real.sqrt (N.w x) * (a x j - N.rowMean Z s a (s x) j) else 0) = _
      rw [if_pos hx]
      ring
    rw [h1, mul_pow, Real.sq_sqrt (N.w_pos x).le]
  · refine Finset.sum_eq_zero fun v _ => ?_
    have h1 : (asMatrix W * N.differences Z s a) v x = 0 := by
      rw [Matrix.mul_apply]
      refine Finset.sum_eq_zero fun j _ => ?_
      show W (v, j) * (if x ∈ Z then Real.sqrt (N.w x) * (a x j - N.rowMean Z s a (s x) j) else 0) = 0
      rw [if_neg hx, mul_zero]
    rw [h1]
    ring

omit [Fintype ι] [DecidableEq ι] in
/-- The logits after a change of the reader along a line. -/
theorem readerLogits_line (W Δ : EuclideanSpace ℝ (Word × J)) (t : ℝ) (x : ι) :
    readerLogits a b (W + t • Δ) x =
      fun v => readerLogits a b W x v + t * ∑ j, Δ (v, j) * a x j := by
  funext v
  have h : ∀ j, (W + t • Δ) (v, j) * a x j = W (v, j) * a x j + t * (Δ (v, j) * a x j) := by
    intro j
    show (W (v, j) + t * Δ (v, j)) * a x j = _
    ring
  simp only [readerLogits, h, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

variable [Nonempty Word]

/-- The gap between two readers with the same class averages is the difference of the Jensen gaps. -/
theorem nll_gap {p : S → Word → ℝ} (hlaw : ∀ x ∈ Z, N.p x = p (s x)) {l l' : ι → Word → ℝ}
    (hm : ∀ x ∈ Z, N.rowMean Z s l (s x) = N.rowMean Z s l' (s x)) :
    N.nll Z l - N.nll Z l' =
      ∑ x ∈ Z, N.w x * P04.finiteKL (Ch5.softmax (N.rowMean Z s l (s x))) (Ch5.softmax (l x)) -
        ∑ x ∈ Z, N.w x * P04.finiteKL (Ch5.softmax (N.rowMean Z s l' (s x))) (Ch5.softmax (l' x)) := by
  have h1 := N.excess_split Z s hlaw l
  have h2 := N.excess_split Z s hlaw l'
  rw [N.excess_eq] at h1 h2
  have h3 : ∑ x ∈ Z, N.w x * P04.finiteKL (p (s x)) (Ch5.softmax (N.rowMean Z s l (s x))) =
      ∑ x ∈ Z, N.w x * P04.finiteKL (p (s x)) (Ch5.softmax (N.rowMean Z s l' (s x))) :=
    Finset.sum_congr rfl fun x hx => by rw [hm x hx]
  linarith

/-- Convexity of the natural NLL in the reader, with the gradient of the full risk. -/
theorem nll_convex_step {R r : EuclideanSpace ℝ (Word × J) → ℝ} {W Δ g : EuclideanSpace ℝ (Word × J)}
    (hR : ∀ W', R W' = N.nll Z (readerLogits a b W') + r W') (hr : ∀ t : ℝ, r (W + t • Δ) = r W)
    (hg : HasGradientAt R g W) :
    N.nll Z (readerLogits a b W) - N.nll Z (readerLogits a b (W + Δ)) ≤ ‖g‖ * ‖Δ‖ := by
  obtain ⟨d, hd⟩ : ∃ d : ι → Word → ℝ, ∀ x v, d x v = ∑ j, Δ (v, j) * a x j := ⟨_, fun _ _ => rfl⟩
  have hline : ∀ (t : ℝ) (x : ι), readerLogits a b (W + t • Δ) x =
      fun v => readerLogits a b W x v + t * d x v := fun t x => by
    rw [readerLogits_line]
    funext v
    rw [hd]
  have h1 : HasDerivAt (fun t : ℝ => R (W + t • Δ))
      (∑ x ∈ Z, N.w x * ∑ v, (Ch5.softmax (fun v => readerLogits a b W x v + 0 * d x v) v - N.p x v) *
        d x v) 0 := by
    have h2 : (fun t : ℝ => R (W + t • Δ)) = fun t => ∑ x ∈ Z, N.w x *
        -∑ v, N.p x v * Real.log (Ch5.softmax (fun v => readerLogits a b W x v + t * d x v) v) + r W := by
      funext t
      rw [hR, hr]
      simp only [nll, hline]
    rw [h2]
    exact (HasDerivAt.sum fun x _ =>
      (softmax_loss_line (N.p x) (readerLogits a b W x) (d x) (N.p_sum x) 0).const_mul _).add_const _
  have h3 : HasDerivAt (fun t : ℝ => R (W + t • Δ)) ⟪g, Δ⟫_ℝ 0 := by
    have h4 : HasDerivAt (fun t : ℝ => W + t • Δ) Δ 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const Δ).const_add W
    have h5 : HasFDerivAt R (InnerProductSpace.toDual ℝ _ g) (W + (0 : ℝ) • Δ) := by
      rw [zero_smul, add_zero]
      exact hg.hasFDerivAt
    have h6 := h5.comp_hasDerivAt (0 : ℝ) h4
    rwa [InnerProductSpace.toDual_apply] at h6
  have h7 := h3.unique h1
  have h8 : N.nll Z (readerLogits a b W) - N.nll Z (readerLogits a b (W + Δ)) ≤ -⟪g, Δ⟫_ℝ := by
    have h9 : readerLogits a b (W + Δ) = fun x v => readerLogits a b W x v + d x v := by
      funext x v
      have h10 := congrFun (hline 1 x) v
      rw [one_smul, one_mul] at h10
      exact h10
    rw [h7, N.nll_eq, N.nll_eq, h9, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun x _ => ?_
    have h11 : (fun v => readerLogits a b W x v + 0 * d x v) = readerLogits a b W x :=
      funext fun v => by ring
    rw [h11]
    have h12 := kl_softmax_nonneg (readerLogits a b W x) (fun v => readerLogits a b W x v + d x v)
    rw [Ch5.natcanc_kl_softmax] at h12
    have e1 : ∑ v, Ch5.softmax (readerLogits a b W x) v *
        (readerLogits a b W x v + d x v - readerLogits a b W x v) =
        ∑ v, Ch5.softmax (readerLogits a b W x) v * d x v :=
      Finset.sum_congr rfl fun v _ => by ring
    have e2 : ∑ v, (Ch5.softmax (readerLogits a b W x) v - N.p x v) * d x v =
        ∑ v, Ch5.softmax (readerLogits a b W x) v * d x v - ∑ v, N.p x v * d x v := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun v _ => by ring
    have e3 : ∑ v, N.p x v * (readerLogits a b W x v + d x v) =
        ∑ v, N.p x v * readerLogits a b W x v + ∑ v, N.p x v * d x v := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun v _ => by ring
    rw [e1] at h12
    rw [e2, e3, ← mul_sub, ← mul_neg]
    exact mul_le_mul_of_nonneg_left (by linarith) (N.w_pos x).le
  have h13 := (abs_le.1 (abs_real_inner_le_norm g Δ)).1
  linarith

end NaturalRows

/-- The solution of the quadratic inequality `μ y² ≤ ρ² + 2 k y`. -/
theorem quadratic_bound {μ ρ k y : ℝ} (hμ : 0 < μ) (hρ : 0 ≤ ρ) (hk : 0 ≤ k)
    (h : μ * y ^ 2 ≤ ρ ^ 2 + 2 * k * y) : y ≤ 2 * k / μ + ρ / Real.sqrt μ := by
  by_contra hc
  push_neg at hc
  have hsq : Real.sqrt μ * Real.sqrt μ = μ := Real.mul_self_sqrt hμ.le
  have hs : 0 < Real.sqrt μ := Real.sqrt_pos.2 hμ
  obtain ⟨q, hq⟩ : ∃ q, q = ρ / Real.sqrt μ := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e, e = 2 * k / μ := ⟨_, rfl⟩
  have h1 : μ * q ^ 2 = ρ ^ 2 := by
    rw [hq, div_pow, sq (Real.sqrt μ), hsq, mul_div_cancel₀ _ hμ.ne']
  have h2 : μ * e = 2 * k := by rw [he, mul_div_cancel₀ _ hμ.ne']
  have hq0 : 0 ≤ q := by rw [hq]; positivity
  have he0 : 0 ≤ e := by rw [he]; positivity
  rw [← hq, ← he] at hc
  have h3 : q ^ 2 < y * (y - e) := by nlinarith
  have h4 := mul_lt_mul_of_pos_left h3 hμ
  have h5 : μ * (y * (y - e)) = μ * y ^ 2 - 2 * k * y := by
    rw [← h2]
    ring
  linarith

end
end LTIntRelease.LTInt.Ch6
