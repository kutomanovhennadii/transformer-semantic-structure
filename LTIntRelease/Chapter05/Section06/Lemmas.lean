/- Auxiliary lemmas for the proofs of Section 5.6 of the paper. They are not statements of the paper;
the statements are in `Section06.lean`. -/
import LTIntRelease.Chapter05.Section06.Definitions

namespace LTIntRelease.LTInt.Ch5
open Finset P04 Support
noncomputable section
universe u

/-! ### Proposition 515. Natural cancellation of the remaining arguments -/

/-- The squared Euclidean norm as a sum of squares. -/
theorem natcanc_norm_sq {ι : Type*} [Fintype ι] (x : EuclideanSpace ℝ ι) :
    ‖x‖ ^ 2 = ∑ i, x i ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)]
  simp [Real.norm_eq_abs, sq_abs]

/-- A bound on the squared images gives a bound on the operator norm. -/
theorem natcanc_opNorm_le {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (A : Matrix ι κ ℝ) (c : ℝ) (hc : 0 ≤ c)
    (h : ∀ y : κ → ℝ, ∑ i, (A.mulVec y i) ^ 2 ≤ c ^ 2 * ∑ j, y j ^ 2) : opNorm A ≤ c := by
  unfold opNorm
  refine ContinuousLinearMap.opNorm_le_bound _ hc (fun x => ?_)
  have e : (LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin A)) x =
      (WithLp.equiv 2 (ι → ℝ)).symm (A.mulVec (WithLp.equiv 2 (κ → ℝ) x)) := rfl
  rw [e]
  have h1 := h (WithLp.equiv 2 (κ → ℝ) x)
  have a1 := natcanc_norm_sq ((WithLp.equiv 2 (ι → ℝ)).symm (A.mulVec (WithLp.equiv 2 (κ → ℝ) x)))
  have a2 := natcanc_norm_sq x
  have h2 : ‖(WithLp.equiv 2 (ι → ℝ)).symm (A.mulVec (WithLp.equiv 2 (κ → ℝ) x))‖ ^ 2 ≤
      (c * ‖x‖) ^ 2 := by
    rw [a1, mul_pow, a2]
    simpa using h1
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hc (norm_nonneg _))).1 h2

open Matrix in
/-- A symmetric idempotent matrix does not increase the Euclidean norm. -/
theorem natcanc_proj_sq_le {ι : Type*} [Fintype ι] (Q : Matrix ι ι ℝ) (hs : Q.transpose = Q)
    (hi : Q * Q = Q) (y : ι → ℝ) : ∑ i, (Q *ᵥ y) i ^ 2 ≤ ∑ j, y j ^ 2 := by
  have h1 : (Q *ᵥ y) ⬝ᵥ (Q *ᵥ y) = (Q *ᵥ y) ⬝ᵥ y := by
    calc (Q *ᵥ y) ⬝ᵥ (Q *ᵥ y) = ((Q *ᵥ y) ᵥ* Q) ⬝ᵥ y := Matrix.dotProduct_mulVec _ _ _
      _ = ((Q *ᵥ y) ᵥ* Qᵀ) ⬝ᵥ y := by rw [hs]
      _ = (Q *ᵥ (Q *ᵥ y)) ⬝ᵥ y := by rw [Matrix.vecMul_transpose]
      _ = (Q *ᵥ y) ⬝ᵥ y := by rw [Matrix.mulVec_mulVec, hi]
  have h2 : ∑ i, (Q *ᵥ y) i ^ 2 = ∑ i, y i * (Q *ᵥ y) i := by
    calc ∑ i, (Q *ᵥ y) i ^ 2 = ∑ i, (Q *ᵥ y) i * (Q *ᵥ y) i := by simp [sq]
      _ = ∑ i, (Q *ᵥ y) i * y i := h1
      _ = ∑ i, y i * (Q *ᵥ y) i := by simp [mul_comm]
  have h3 : 0 ≤ ∑ i, (y i - (Q *ᵥ y) i) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have h4 : ∑ i, (y i - (Q *ᵥ y) i) ^ 2 =
      ∑ i, y i ^ 2 - 2 * ∑ i, y i * (Q *ᵥ y) i + ∑ i, (Q *ᵥ y) i ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  linarith

/-- The partition function is positive. -/
theorem natcanc_Z_pos {A : Type*} [Fintype A] [Nonempty A] (l : A → ℝ) :
    0 < ∑ β, Real.exp (l β) :=
  Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty

/-- The softmax probabilities are positive. -/
theorem natcanc_softmax_pos {A : Type*} [Fintype A] [Nonempty A] (l : A → ℝ) (α : A) :
    0 < softmax l α :=
  div_pos (Real.exp_pos _) (natcanc_Z_pos l)

/-- The softmax probabilities sum to one. -/
theorem natcanc_sum_softmax {A : Type*} [Fintype A] [Nonempty A] (l : A → ℝ) :
    ∑ α, softmax l α = 1 := by
  unfold softmax
  rw [← Finset.sum_div]
  exact div_self (natcanc_Z_pos l).ne'

/-- The logarithm of the softmax. -/
theorem natcanc_log_softmax {A : Type*} [Fintype A] [Nonempty A] (l : A → ℝ) (α : A) :
    Real.log (softmax l α) = l α - Real.log (∑ β, Real.exp (l β)) := by
  unfold softmax
  rw [Real.log_div (Real.exp_pos _).ne' (natcanc_Z_pos l).ne', Real.log_exp]

/-- The centered logarithms sum to zero. -/
theorem natcanc_centeredLog_sum {A : Type*} [Fintype A] [Nonempty A] (p : A → ℝ) :
    ∑ α, centeredLog p α = 0 := by
  unfold centeredLog
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hc : (Fintype.card A : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have : (Fintype.card A : ℝ) * ((∑ β, Real.log (p β)) / Fintype.card A) = ∑ β, Real.log (p β) := by
    field_simp
  rw [this, sub_self]

/-- The softmax of the centered logarithms of a positive law is the law. -/
theorem natcanc_softmax_centeredLog {A : Type*} [Fintype A] [Nonempty A] (p : A → ℝ)
    (hp : ∀ α, 0 < p α) (h1 : ∑ α, p α = 1) (α : A) : softmax (centeredLog p) α = p α := by
  have hE : ∀ β, Real.exp (centeredLog p β) =
      p β / Real.exp ((∑ γ, Real.log (p γ)) / Fintype.card A) := by
    intro β
    unfold centeredLog
    rw [Real.exp_sub, Real.exp_log (hp β)]
  unfold softmax
  simp_rw [hE]
  rw [← Finset.sum_div, h1]
  have := Real.exp_pos ((∑ γ, Real.log (p γ)) / Fintype.card A)
  field_simp

/-- The derivative of one exponential along a line. -/
theorem natcanc_hasDerivAt_exp {A : Type*} (l v : A → ℝ) (α : A) (t : ℝ) :
    HasDerivAt (fun s => Real.exp (l α + s * v α)) (Real.exp (l α + t * v α) * v α) t := by
  have h : HasDerivAt (fun s : ℝ => l α + s * v α) (v α) t := by
    simpa using ((hasDerivAt_id' t).mul_const (v α)).const_add (l α)
  simpa using h.exp

/-- The derivative of the partition function along a line. -/
theorem natcanc_hasDerivAt_Z {A : Type*} [Fintype A] (l v : A → ℝ) (t : ℝ) :
    HasDerivAt (fun s => ∑ β, Real.exp (l β + s * v β)) (∑ β, Real.exp (l β + t * v β) * v β) t :=
  HasDerivAt.sum (fun β _ => natcanc_hasDerivAt_exp l v β t)

/-- The derivative of a softmax probability along a line. -/
theorem natcanc_hasDerivAt_softmax {A : Type*} [Fintype A] [Nonempty A] (l v : A → ℝ) (α : A)
    (t : ℝ) :
    HasDerivAt (fun s => softmax (fun β => l β + s * v β) α)
      (softmax (fun β => l β + t * v β) α *
        (v α - ∑ β, softmax (fun γ => l γ + t * v γ) β * v β)) t := by
  have hZ := natcanc_Z_pos (fun β => l β + t * v β)
  have h := (natcanc_hasDerivAt_exp l v α t).div (natcanc_hasDerivAt_Z l v t) hZ.ne'
  refine h.congr_deriv ?_
  have hs : ∑ β, softmax (fun γ => l γ + t * v γ) β * v β =
      (∑ β, Real.exp (l β + t * v β) * v β) / ∑ γ, Real.exp (l γ + t * v γ) := by
    unfold softmax
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl (fun β _ => by ring)
  rw [hs]
  unfold softmax
  field_simp
  ring

/-- The derivative of `log ∑ exp` along a line. -/
theorem natcanc_hasDerivAt_lse {A : Type*} [Fintype A] [Nonempty A] (l v : A → ℝ) (t : ℝ) :
    HasDerivAt (fun s => Real.log (∑ β, Real.exp (l β + s * v β)))
      (∑ α, softmax (fun β => l β + t * v β) α * v α) t := by
  have hZ := natcanc_Z_pos (fun β => l β + t * v β)
  refine ((natcanc_hasDerivAt_Z l v t).log hZ.ne').congr_deriv ?_
  unfold softmax
  rw [Finset.sum_div]
  exact Finset.sum_congr rfl (fun β _ => by ring)

/-- The variance identity for a weight function. -/
theorem natcanc_var_identity {A : Type*} [Fintype A] (q v : A → ℝ) :
    ∑ α, q α * (v α - ∑ β, q β * v β) * v α = ∑ α, q α * v α ^ 2 - (∑ α, q α * v α) ^ 2 := by
  obtain ⟨m, hm⟩ : ∃ m, m = ∑ β, q β * v β := ⟨_, rfl⟩
  rw [← hm]
  have e : ∀ α, q α * (v α - m) * v α = q α * v α ^ 2 - m * (q α * v α) := fun α => by ring
  simp_rw [e]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← hm]
  ring

/-- The derivative of the first derivative: the Hessian quadratic form. -/
theorem natcanc_hasDerivAt_grad {A : Type*} [Fintype A] [Nonempty A] (l v : A → ℝ) (t : ℝ) :
    HasDerivAt (fun s => ∑ α, softmax (fun β => l β + s * v β) α * v α)
      (logsumexpHessian (fun β => l β + t * v β) v) t := by
  have h := HasDerivAt.sum (u := (Finset.univ : Finset A))
    (fun α _ => (natcanc_hasDerivAt_softmax l v α t).mul_const (v α))
  refine h.congr_deriv ?_
  exact natcanc_var_identity (fun α => softmax (fun β => l β + t * v β) α) v

/-- A function with nonnegative derivative on `[0,1]` is monotone there. -/
theorem natcanc_monotoneOn (f f' : ℝ → ℝ) (hf : ∀ t, HasDerivAt f (f' t) t)
    (hnn : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ f' t) : MonotoneOn f (Set.Icc 0 1) := by
  refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
    (fun t _ => (hf t).continuousAt.continuousWithinAt)
    (fun t _ => (hf t).differentiableAt.differentiableWithinAt) (fun t ht => ?_)
  rw [(hf t).deriv]
  exact hnn t (interior_subset ht)

/-- Taylor's inequality for `log ∑ exp` along a line with a Hessian lower bound. -/
theorem natcanc_lse_taylor_aux {A : Type*} [Fintype A] [Nonempty A] (μ : ℝ) (l v : A → ℝ)
    (hH : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      μ * ∑ α, v α ^ 2 ≤ logsumexpHessian (fun β => l β + t * v β) v) :
    μ / 2 * ∑ α, v α ^ 2 ≤ Real.log (∑ α, Real.exp (l α + v α)) -
      Real.log (∑ α, Real.exp (l α)) - ∑ α, softmax l α * v α := by
  have hk : MonotoneOn (fun s => (∑ α, softmax (fun β => l β + s * v β) α * v α) -
      μ * (∑ α, v α ^ 2) * s) (Set.Icc 0 1) := by
    refine natcanc_monotoneOn _
      (fun s => logsumexpHessian (fun β => l β + s * v β) v - μ * ∑ α, v α ^ 2) (fun t => ?_)
      (fun t ht => ?_)
    · refine ((natcanc_hasDerivAt_grad l v t).sub
        ((hasDerivAt_id' t).const_mul (μ * ∑ α, v α ^ 2))).congr_deriv ?_
      ring
    · have := hH t ht
      beta_reduce
      linarith
  have hψ : MonotoneOn (fun s => Real.log (∑ β, Real.exp (l β + s * v β)) -
      s * (∑ α, softmax (fun β => l β + 0 * v β) α * v α) -
      μ * (∑ α, v α ^ 2) * (s * s) / 2) (Set.Icc 0 1) := by
    refine natcanc_monotoneOn _
      (fun s => (∑ α, softmax (fun β => l β + s * v β) α * v α) -
        (∑ α, softmax (fun β => l β + 0 * v β) α * v α) - μ * (∑ α, v α ^ 2) * s)
      (fun t => ?_) (fun t ht => ?_)
    · have h1 := (natcanc_hasDerivAt_lse l v t).sub
        ((hasDerivAt_id' t).mul_const (∑ α, softmax (fun β => l β + 0 * v β) α * v α))
      have h2 := ((((hasDerivAt_id' t).mul (hasDerivAt_id' t))).const_mul
        (μ * ∑ α, v α ^ 2)).div_const 2
      refine (h1.sub h2).congr_deriv ?_
      ring
    · have h0 := hk (show (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 from ⟨le_refl _, zero_le_one⟩) ht ht.1
      beta_reduce at h0
      beta_reduce
      linarith
  have h01 := hψ (show (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 from ⟨le_refl _, zero_le_one⟩)
    (show (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 from ⟨zero_le_one, le_refl _⟩) zero_le_one
  beta_reduce at h01
  have eG : (∑ α, softmax (fun β => l β + 0 * v β) α * v α) = ∑ α, softmax l α * v α := by simp
  have e0 : Real.log (∑ β, Real.exp (l β + 0 * v β)) = Real.log (∑ α, Real.exp (l α)) := by simp
  have e1 : Real.log (∑ β, Real.exp (l β + 1 * v β)) = Real.log (∑ α, Real.exp (l α + v α)) := by
    simp
  rw [eG, e0, e1] at h01
  linarith

/-- Taylor's inequality for `log ∑ exp` between two centered logit tables. -/
theorem natcanc_lse_taylor {A : Type*} [Fintype A] [Nonempty A] (μ : ℝ) (l l' : A → ℝ)
    (hv : ∑ α, (l' α - l α) = 0) (hH : HessianBound μ l l') :
    μ / 2 * ∑ α, (l' α - l α) ^ 2 ≤ Real.log (∑ α, Real.exp (l' α)) -
      Real.log (∑ α, Real.exp (l α)) - ∑ α, softmax l α * (l' α - l α) := by
  have h := natcanc_lse_taylor_aux μ l (fun α => l' α - l α)
    (fun t ht => hH t ht (fun α => l' α - l α) hv)
  have e : ∀ α, l α + (l' α - l α) = l' α := fun α => by ring
  simpa only [e] using h

/-- The divergence from a law to a softmax in terms of `log ∑ exp`. -/
theorem natcanc_kl_form {A : Type*} [Fintype A] [Nonempty A] (p l : A → ℝ)
    (h1 : ∑ α, p α = 1) :
    finiteKL p (softmax l) = ∑ α, p α * Real.log (p α) - ∑ α, p α * l α +
      Real.log (∑ α, Real.exp (l α)) := by
  rw [finiteKL_eq_log p (softmax l) (natcanc_softmax_pos l)
    (by rw [h1, natcanc_sum_softmax])]
  have e : ∀ α, p α * (Real.log (p α) - Real.log (softmax l α)) =
      p α * Real.log (p α) - p α * l α + p α * Real.log (∑ β, Real.exp (l β)) := by
    intro α
    rw [natcanc_log_softmax]
    ring
  simp_rw [e]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, h1, one_mul]

/-- The divergence between two softmax laws is a Bregman divergence of `log ∑ exp`. -/
theorem natcanc_kl_softmax {A : Type*} [Fintype A] [Nonempty A] (l₀ l : A → ℝ) :
    finiteKL (softmax l₀) (softmax l) = Real.log (∑ α, Real.exp (l α)) -
      Real.log (∑ α, Real.exp (l₀ α)) - ∑ α, softmax l₀ α * (l α - l₀ α) := by
  rw [natcanc_kl_form _ _ (natcanc_sum_softmax l₀)]
  have e : ∀ α, softmax l₀ α * Real.log (softmax l₀ α) =
      softmax l₀ α * l₀ α - softmax l₀ α * Real.log (∑ β, Real.exp (l₀ β)) := fun α => by
    rw [natcanc_log_softmax]
    ring
  simp_rw [e, mul_sub]
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, natcanc_sum_softmax]
  ring

/-- The quadratic lower bound of the divergence from a positive law. -/
theorem natcanc_kl_lower {A : Type*} [Fintype A] [Nonempty A] (μ : ℝ) (p l : A → ℝ)
    (hp : ∀ α, 0 < p α) (h1 : ∑ α, p α = 1) (hl : ∑ α, l α = 0)
    (hH : HessianBound μ (centeredLog p) l) :
    μ / 2 * ∑ α, (l α - centeredLog p α) ^ 2 ≤ finiteKL p (softmax l) := by
  have hpf : softmax (centeredLog p) = p := funext (natcanc_softmax_centeredLog p hp h1)
  have hv : ∑ α, (l α - centeredLog p α) = 0 := by
    rw [Finset.sum_sub_distrib, hl, natcanc_centeredLog_sum, sub_zero]
  have h := natcanc_lse_taylor μ (centeredLog p) l hv hH
  rw [← natcanc_kl_softmax, hpf] at h
  exact h

/-- A centered matrix sends every vector to a centered vector. -/
theorem natcanc_mulVec_centered {A F : Type*} [Fintype A] [Fintype F] (W : Matrix A F ℝ)
    (hW : ∀ f, ∑ α, W α f = 0) (y : F → ℝ) : ∑ α, W.mulVec y α = 0 := by
  calc ∑ α, W.mulVec y α = ∑ α, ∑ f, W α f * y f := rfl
    _ = ∑ f, ∑ α, W α f * y f := Finset.sum_comm
    _ = ∑ f, (∑ α, W α f) * y f := by
        refine Finset.sum_congr rfl (fun f _ => ?_)
        rw [Finset.sum_mul]
    _ = 0 := by simp [hW]

/-- The Frobenius norm does not see the sign. -/
theorem natcanc_frobNorm_zero_sub {m n : Type*} [Fintype m] [Fintype n] (M : Matrix m n ℝ) :
    frobNorm (0 - M) = frobNorm M := by
  unfold frobNorm
  simp

/-- The Frobenius norm of the zero matrix. -/
theorem natcanc_frobNorm_zero {m n : Type*} [Fintype m] [Fintype n] :
    frobNorm (0 : Matrix m n ℝ) = 0 := by
  unfold frobNorm
  simp

/-- The square of the Frobenius norm is the sum of the squares of the entries. -/
theorem natcanc_frobNorm_sq {m n : Type*} [Fintype m] [Fintype n] (M : Matrix m n ℝ) :
    frobNorm M ^ 2 = ∑ i, ∑ j, M i j ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-- The actual logits of a natural row are centered. -/
theorem natcanc_logits_sum (T : TwoGroupTables.{u}) (x : T.Row) : ∑ α, T.logits x α = 0 := by
  unfold TwoGroupTables.logits
  rw [Finset.sum_add_distrib, natcanc_mulVec_centered _ T.WA_centered,
    natcanc_mulVec_centered _ T.WB_centered, add_zero]

/-- The entries of the table of the actual logits. -/
theorem natcanc_Ltab_apply (T : TwoGroupTables.{u}) (α : T.A) (x : T.Row) :
    T.Ltab α x = Real.sqrt (T.w x) * T.logits x α := by
  simp only [TwoGroupTables.Ltab, TwoGroupTables.HA, TwoGroupTables.HB, TwoGroupTables.logits,
    Matrix.add_apply, Matrix.mul_apply, Matrix.of_apply, Matrix.mulVec, dotProduct, mul_add,
    Finset.mul_sum]
  congr 1 <;> exact Finset.sum_congr rfl (fun _ _ => by ring)

/-- The deviation of the actual table from the target table is bounded by the natural risk. -/
theorem natcanc_frob_Ltab_sub_Lstar (T : TwoGroupTables.{u}) (μ : ℝ) (hμ : 0 < μ)
    (hH : ∀ x, HessianBound μ (centeredLog (T.p x)) (T.logits x)) :
    frobNorm (T.Ltab - T.Lstar) ≤ Real.sqrt (2 * T.LN / μ) := by
  unfold frobNorm
  apply Real.sqrt_le_sqrt
  rw [Finset.sum_comm]
  unfold TwoGroupTables.LN
  rw [Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_le_sum (fun x _ => ?_)
  have hk := natcanc_kl_lower μ (T.p x) (T.logits x) (T.p_pos x) (T.p_sum x)
    (natcanc_logits_sum T x) (hH x)
  have hw := T.w_pos x
  have hsq : ∀ α, ((T.Ltab - T.Lstar) α x) ^ 2 =
      T.w x * (T.logits x α - centeredLog (T.p x) α) ^ 2 := by
    intro α
    have hL : T.Lstar α x = Real.sqrt (T.w x) * centeredLog (T.p x) α := rfl
    rw [Matrix.sub_apply, natcanc_Ltab_apply, hL, ← mul_sub, mul_pow, Real.sq_sqrt hw.le]
  simp_rw [hsq]
  rw [← Finset.mul_sum]
  calc T.w x * ∑ α, (T.logits x α - centeredLog (T.p x) α) ^ 2
      ≤ T.w x * (2 * finiteKL (T.p x) (softmax (T.logits x)) / μ) := by
        refine mul_le_mul_of_nonneg_left ?_ hw.le
        rw [le_div_iff₀ hμ]
        linarith
    _ = 2 * (T.w x * finiteKL (T.p x) (softmax (T.logits x))) / μ := by ring

/-- `P_B` is symmetric. -/
theorem natcanc_PB_symm (T : TwoGroupTables.{u}) : T.PB.transpose = T.PB := by
  unfold TwoGroupTables.PB
  rw [Matrix.transpose_sub, Matrix.transpose_one, (pinv_spec T.HB).domain_symm]

/-- `P_B` is idempotent. -/
theorem natcanc_PB_idem (T : TwoGroupTables.{u}) : T.PB * T.PB = T.PB := by
  have hG : (pinv T.HB * T.HB) * (pinv T.HB * T.HB) = pinv T.HB * T.HB := by
    have h := (pinv_spec T.HB).left
    calc pinv T.HB * T.HB * (pinv T.HB * T.HB)
        = pinv T.HB * (T.HB * pinv T.HB * T.HB) := by simp only [Matrix.mul_assoc]
      _ = pinv T.HB * T.HB := by rw [h]
  unfold TwoGroupTables.PB
  have : (1 - pinv T.HB * T.HB) * (1 - pinv T.HB * T.HB) =
      1 - pinv T.HB * T.HB - pinv T.HB * T.HB + (pinv T.HB * T.HB) * (pinv T.HB * T.HB) := by
    noncomm_ring
  rw [this, hG]
  abel

/-- `H_B P_B = 0`. -/
theorem natcanc_HB_PB (T : TwoGroupTables.{u}) : T.HB * T.PB = 0 := by
  unfold TwoGroupTables.PB
  rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, (pinv_spec T.HB).left, sub_self]

/-- The response on the unexplained part. -/
theorem natcanc_WA_J (T : TwoGroupTables.{u}) : T.WA * T.J = T.Ltab * T.PB := by
  unfold TwoGroupTables.J TwoGroupTables.Ltab
  rw [Matrix.add_mul, Matrix.mul_assoc T.WB, natcanc_HB_PB, Matrix.mul_zero, add_zero,
    Matrix.mul_assoc]

/-- The operator norm of `P_B` is at most one. -/
theorem natcanc_opNorm_PB (T : TwoGroupTables.{u}) : opNorm T.PB ≤ 1 := by
  refine natcanc_opNorm_le T.PB 1 zero_le_one (fun y => ?_)
  have := natcanc_proj_sq_le T.PB (natcanc_PB_symm T) (natcanc_PB_idem T) y
  simpa using this

end
end LTIntRelease.LTInt.Ch5
