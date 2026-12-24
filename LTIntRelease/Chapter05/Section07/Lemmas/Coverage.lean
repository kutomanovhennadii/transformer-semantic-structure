/- Helper lemmas of Section 5.7 (Theorems 524, 525, Proposition 526). -/
import LTIntRelease.Chapter05.Section06
import LTIntRelease.Chapter05.Section07.Definitions

namespace LTIntRelease.LTInt.Ch5
open Finset P04 Support
noncomputable section
universe u

/-! ### Lemmas of Theorem 524. Natural contrast coverage -/

/-- The softmax Jacobian does not increase the Euclidean norm. -/
theorem contcov_jac_bound {A : Type*} [Fintype A] (q d : A → ℝ) (hq0 : ∀ α, 0 ≤ q α)
    (hq1 : ∑ α, q α = 1) : ∑ α, (q α * (d α - ∑ β, q β * d β)) ^ 2 ≤ ∑ α, d α ^ 2 := by
  obtain ⟨m, hm⟩ : ∃ m, m = ∑ β, q β * d β := ⟨_, rfl⟩
  rw [← hm]
  have hle : ∀ α, q α ≤ 1 := fun α => by
    calc q α ≤ ∑ γ, q γ := Finset.single_le_sum (fun γ _ => hq0 γ) (Finset.mem_univ α)
      _ = 1 := hq1
  have h1 : ∀ α, (q α * (d α - m)) ^ 2 ≤ q α * (d α - m) ^ 2 := fun α => by
    have h : q α * q α ≤ q α := mul_le_of_le_one_left (hq0 α) (hle α)
    calc (q α * (d α - m)) ^ 2 = (q α * q α) * (d α - m) ^ 2 := by ring
      _ ≤ q α * (d α - m) ^ 2 := mul_le_mul_of_nonneg_right h (sq_nonneg _)
  have h2 : ∑ α, q α * (d α - m) ^ 2 = ∑ α, q α * d α ^ 2 - m ^ 2 := by
    have e : ∀ α, q α * (d α - m) ^ 2 =
        q α * d α ^ 2 - 2 * m * (q α * d α) + m ^ 2 * q α := fun α => by ring
    simp_rw [e]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← hm,
      hq1]
    ring
  have h3 : ∑ α, q α * d α ^ 2 ≤ ∑ α, d α ^ 2 :=
    Finset.sum_le_sum (fun α _ => mul_le_of_le_one_left (sq_nonneg _) (hle α))
  calc ∑ α, (q α * (d α - m)) ^ 2 ≤ ∑ α, q α * (d α - m) ^ 2 :=
        Finset.sum_le_sum (fun α _ => h1 α)
    _ = ∑ α, q α * d α ^ 2 - m ^ 2 := h2
    _ ≤ ∑ α, d α ^ 2 := by nlinarith [sq_nonneg m]

/-- The softmax is nonexpansive for the Euclidean norm (along a direction). -/
theorem contcov_softmax_lipschitz_aux {A : Type*} [Fintype A] [Nonempty A] (l' d : A → ℝ) :
    ∑ α, (softmax (fun β => l' β + d β) α - softmax l' α) ^ 2 ≤ ∑ α, d α ^ 2 := by
  obtain ⟨u, hu⟩ : ∃ u : A → ℝ, ∀ α, u α = softmax (fun β => l' β + d β) α - softmax l' α :=
    ⟨_, fun _ => rfl⟩
  simp_rw [← hu]
  have hderiv : ∀ s : ℝ, HasDerivAt (fun s => ∑ α, u α * softmax (fun β => l' β + s * d β) α)
      (∑ α, u α * (softmax (fun β => l' β + s * d β) α *
        (d α - ∑ β, softmax (fun γ => l' γ + s * d γ) β * d β))) s :=
    fun s => HasDerivAt.sum (fun α _ => (natcanc_hasDerivAt_softmax l' d α s).const_mul (u α))
  obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope
    (fun s => ∑ α, u α * softmax (fun β => l' β + s * d β) α)
    (fun s => ∑ α, u α * (softmax (fun β => l' β + s * d β) α *
        (d α - ∑ β, softmax (fun γ => l' γ + s * d γ) β * d β)))
    zero_lt_one (fun s _ => (hderiv s).continuousAt.continuousWithinAt) (fun s _ => hderiv s)
  have h1 : (∑ α, u α * softmax (fun β => l' β + 1 * d β) α) -
      (∑ α, u α * softmax (fun β => l' β + 0 * d β) α) = ∑ α, u α ^ 2 := by
    have e1 : (fun β => l' β + 1 * d β) = fun β => l' β + d β := funext fun β => by ring
    have e0 : (fun β => l' β + 0 * d β) = l' := funext fun β => by ring
    rw [e1, e0, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun α _ => ?_)
    have := hu α
    calc u α * softmax (fun β => l' β + d β) α - u α * softmax l' α
        = u α * (softmax (fun β => l' β + d β) α - softmax l' α) := by ring
      _ = u α ^ 2 := by rw [← this]; ring
  rw [h1, sub_zero, div_one] at hc
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u
    (fun α => softmax (fun β => l' β + c * d β) α *
      (d α - ∑ β, softmax (fun γ => l' γ + c * d γ) β * d β))
  have hjac := contcov_jac_bound (fun α => softmax (fun β => l' β + c * d β) α) d
    (fun α => (natcanc_softmax_pos _ α).le) (natcanc_sum_softmax _)
  beta_reduce at hCS hjac
  rw [hc] at hCS
  have hS0 : 0 ≤ ∑ α, u α ^ 2 := Finset.sum_nonneg (fun α _ => sq_nonneg _)
  have h3 : (∑ α, u α ^ 2) ^ 2 ≤ (∑ α, u α ^ 2) * ∑ α, d α ^ 2 :=
    hCS.trans (mul_le_mul_of_nonneg_left hjac hS0)
  rcases eq_or_lt_of_le hS0 with h0 | hpos
  · rw [← h0]
    exact Finset.sum_nonneg (fun α _ => sq_nonneg _)
  · refine le_of_mul_le_mul_left ?_ hpos
    calc (∑ α, u α ^ 2) * ∑ α, u α ^ 2 = (∑ α, u α ^ 2) ^ 2 := (sq _).symm
      _ ≤ (∑ α, u α ^ 2) * ∑ α, d α ^ 2 := h3

/-- The softmax is nonexpansive for the Euclidean norm. -/
theorem contcov_softmax_lipschitz {A : Type*} [Fintype A] [Nonempty A] (l l' : A → ℝ) :
    ∑ α, (softmax l α - softmax l' α) ^ 2 ≤ ∑ α, (l α - l' α) ^ 2 := by
  have h := contcov_softmax_lipschitz_aux l' (fun α => l α - l' α)
  have e : (fun β => l' β + (l β - l' β)) = l := funext fun β => by ring
  simpa only [e] using h

/-- The divergence from a nonnegative law to a positive law is nonnegative. -/
theorem contcov_kl_nonneg {A : Type*} [Fintype A] (p q : A → ℝ) (hp : ∀ α, 0 ≤ p α)
    (hq : ∀ α, 0 < q α) : 0 ≤ finiteKL p q :=
  Finset.sum_nonneg (fun α _ => mul_nonneg (hq α).le
    (InformationTheory.klFun_nonneg (div_nonneg (hp α) (hq α).le)))

/-- Per-row bound of the divergence from the Hessian bound along the segment from the mean. -/
theorem contcov_class_bound {A : Type*} [Fintype A] [Nonempty A] (μ : ℝ) (p lx lb : A → ℝ)
    (hp0 : ∀ α, 0 ≤ p α) (hp1 : ∑ α, p α = 1) (hv : ∑ α, (lx α - lb α) = 0)
    (hH : HessianBound μ lb lx) :
    μ / 2 * ∑ α, (lx α - lb α) ^ 2 - ∑ α, (p α - softmax lb α) * (lx α - lb α) ≤
      finiteKL p (softmax lx) := by
  have h1 := natcanc_lse_taylor μ lb lx hv hH
  have h2 := natcanc_kl_form p lx hp1
  have h3 := natcanc_kl_form p lb hp1
  have h4 : 0 ≤ finiteKL p (softmax lb) := contcov_kl_nonneg p (softmax lb) hp0 (natcanc_softmax_pos lb)
  have h5 : ∑ α, (p α - softmax lb α) * (lx α - lb α) = ∑ α, p α * lx α - ∑ α, p α * lb α -
      ∑ α, softmax lb α * (lx α - lb α) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun α _ => by ring)
  linarith

/-- A weighted sum bound from the pointwise bounds and a vanishing correction. -/
theorem contcov_sum_split {ι : Type*} [Fintype ι] (w S E K : ι → ℝ) (μ : ℝ) (hw : ∀ i, 0 ≤ w i)
    (h : ∀ i, μ / 2 * S i - E i ≤ K i) (hE : ∑ i, w i * E i = 0) :
    μ / 2 * ∑ i, w i * S i ≤ ∑ i, w i * K i := by
  have h1 : ∑ i, w i * (μ / 2 * S i - E i) ≤ ∑ i, w i * K i :=
    Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (h i) (hw i))
  have e : ∑ i, w i * (μ / 2 * S i - E i) = μ / 2 * ∑ i, w i * S i - ∑ i, w i * E i := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  rw [e, hE, sub_zero] at h1
  exact h1

/-- Centering inside classes: weighted deviations from the class means cancel. -/
theorem contcov_class_center {R L : Type*} [Fintype R] [DecidableEq L] (s : R → L) (w : R → ℝ)
    (hw : ∀ x, 0 < w x) (e y : R → ℝ) (he : ∀ x x', s x = s x' → e x = e x') :
    ∑ x, w x * e x * (y x - (∑ x' ∈ univ.filter (fun x' => s x' = s x), w x' * y x') /
      ∑ x' ∈ univ.filter (fun x' => s x' = s x), w x') = 0 := by
  simp only [Finset.sum_filter]
  obtain ⟨W, hWdef⟩ : ∃ W : R → ℝ, ∀ x, W x = ∑ x', (if s x' = s x then w x' else 0) :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨Y, hYdef⟩ : ∃ Y : R → ℝ, ∀ x, Y x = ∑ x', (if s x' = s x then w x' * y x' else 0) :=
    ⟨_, fun _ => rfl⟩
  simp_rw [← hWdef, ← hYdef]
  have hWpos : ∀ x, 0 < W x := fun x => by
    rw [hWdef]
    refine Finset.sum_pos' (fun x' _ => ?_) ⟨x, Finset.mem_univ x, by simp [hw x]⟩
    split_ifs
    · exact (hw x').le
    · exact le_refl _
  have hWeq : ∀ x x', s x = s x' → W x = W x' := by
    intro x x' h
    rw [hWdef, hWdef]
    simp only [h]
  have hsumW : ∀ x', ∑ x, (if s x' = s x then w x else 0) = W x' := by
    intro x'
    rw [hWdef]
    exact Finset.sum_congr rfl (fun x _ => if_congr eq_comm rfl rfl)
  have key : ∑ x, w x * e x * (Y x / W x) = ∑ x, w x * e x * y x := by
    calc ∑ x, w x * e x * (Y x / W x)
        = ∑ x, ∑ x', (if s x' = s x then (w x * e x / W x) * (w x' * y x') else 0) := by
          refine Finset.sum_congr rfl (fun x _ => ?_)
          rw [show w x * e x * (Y x / W x) = (w x * e x / W x) * Y x by ring, hYdef x,
            Finset.mul_sum]
          exact Finset.sum_congr rfl (fun x' _ => by rw [mul_ite, mul_zero])
      _ = ∑ x', ∑ x, (if s x' = s x then (w x * e x / W x) * (w x' * y x') else 0) :=
          Finset.sum_comm
      _ = ∑ x', w x' * e x' * y x' := by
          refine Finset.sum_congr rfl (fun x' _ => ?_)
          have hx : ∀ x, (if s x' = s x then (w x * e x / W x) * (w x' * y x') else 0) =
              (e x' * w x' * y x' / W x') * (if s x' = s x then w x else 0) := by
            intro x
            split_ifs with h
            · rw [he x x' h.symm, hWeq x x' h.symm]
              ring
            · simp
          simp_rw [hx]
          rw [← Finset.mul_sum, hsumW x']
          have hne := (hWpos x').ne'
          rw [div_mul_cancel₀ _ hne]
          ring
  simp_rw [mul_sub]
  rw [Finset.sum_sub_distrib, key, sub_self]

/-- The splitting `D = X (X⁺ D) + (I - X X⁺) D` of a table into the covered and the remaining part. -/
theorem contcov_split {F R K : Type*} [Fintype F] [DecidableEq F] [Fintype R] [Fintype K]
    (X : Matrix F R ℝ) (D : Matrix F K ℝ) :
    X * (pinv X * D) + (1 - X * pinv X) * D = D := by
  rw [Matrix.sub_mul, Matrix.one_mul, ← Matrix.mul_assoc]
  abel

/-- The criterion for all centered readings: vanishing remainder. -/
theorem contcov_criterion {A F R K : Type*} [Fintype A] [Fintype F] [DecidableEq F] [Fintype R]
    [Fintype K] (hA : 1 < Fintype.card A) (M : Matrix F R ℝ) (D : Matrix F K ℝ)
    (h : ∀ N : Matrix A F ℝ, (∀ f, ∑ α, N α f = 0) → N * M = 0 → N * D = 0) :
    (1 - M * pinv M) * D = 0 := by
  classical
  obtain ⟨a, b, hab⟩ := Fintype.one_lt_card_iff.1 hA
  have hP := pinv_spec M
  obtain ⟨S, hSdef⟩ : ∃ S : Matrix F F ℝ, S = M * pinv M := ⟨_, rfl⟩
  have hSsymm : S.transpose = S := by rw [hSdef]; exact hP.range_symm
  have hSM : S * M = M := by rw [hSdef]; exact hP.left
  obtain ⟨U, hU⟩ : ∃ U : Matrix F K ℝ, U = (1 - S) * D := ⟨_, rfl⟩
  rw [← hSdef, ← hU]
  have hUM : U.transpose * M = 0 := by
    rw [hU, Matrix.transpose_mul, Matrix.transpose_sub, Matrix.transpose_one, hSsymm,
      Matrix.mul_assoc, Matrix.sub_mul, Matrix.one_mul, hSM, sub_self, Matrix.mul_zero]
  have hUS : U.transpose * S = 0 := by
    rw [hSdef, ← Matrix.mul_assoc, hUM, Matrix.zero_mul]
  have hD : D = U + S * D := by
    rw [hU, Matrix.sub_mul, Matrix.one_mul]
    abel
  have hUD : U.transpose * D = U.transpose * U := by
    calc U.transpose * D = U.transpose * (U + S * D) := by rw [← hD]
      _ = U.transpose * U + (U.transpose * S) * D := by rw [Matrix.mul_add, Matrix.mul_assoc]
      _ = U.transpose * U := by rw [hUS, Matrix.zero_mul, add_zero]
  ext f k
  have hsq : ∑ f', U f' k * U f' k = 0 := by
    let c : A → ℝ := fun α => (if α = a then 1 else 0) - (if α = b then 1 else 0)
    let N : Matrix A F ℝ := Matrix.of fun α f' => c α * U f' k
    have hNc : ∀ f', ∑ α, N α f' = 0 := by
      intro f'
      show ∑ α, c α * U f' k = 0
      rw [← Finset.sum_mul]
      have : ∑ α, c α = 0 := by
        simp only [c, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true,
          sub_self]
      rw [this, zero_mul]
    have hNM : N * M = 0 := by
      ext α r
      have hr : ∑ f', U f' k * M f' r = 0 := by
        have := congrFun (congrFun hUM k) r
        simpa [Matrix.mul_apply] using this
      show ∑ f', c α * U f' k * M f' r = 0
      calc ∑ f', c α * U f' k * M f' r = c α * ∑ f', U f' k * M f' r := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl (fun f' _ => by ring)
        _ = 0 := by rw [hr, mul_zero]
    have hND := h N hNc hNM
    have hca : c a = 1 := by simp [c, hab]
    have e1 : ∑ f', U f' k * D f' k = 0 := by
      have := congrFun (congrFun hND a) k
      simp only [Matrix.mul_apply, Matrix.zero_apply, N, Matrix.of_apply, hca, one_mul] at this
      exact this
    have e2 : ∑ f', U f' k * D f' k = ∑ f', U f' k * U f' k := by
      have := congrFun (congrFun hUD k) k
      simpa [Matrix.mul_apply] using this
    rw [← e2]
    exact e1
  have h0 := (Finset.sum_eq_zero_iff_of_nonneg (fun f' _ => mul_self_nonneg (U f' k))).1 hsq f
    (Finset.mem_univ f)
  exact mul_self_eq_zero.1 h0

/-- The logits of any data vector are centered. -/
theorem contcov_logits_sum (T : AffineTables.{u}) (y : T.Feature → ℝ) : ∑ α, T.logits y α = 0 := by
  unfold AffineTables.logits
  rw [Finset.sum_add_distrib, natcanc_mulVec_centered _ T.W_centered, T.b_centered, add_zero]

/-- The entries of the table `W X`. -/
theorem contcov_WX_apply (T : AffineTables.{u}) (α : T.A) (x : T.Row) :
    (T.W * T.X) α x =
      Real.sqrt (T.w x) * (T.logits (T.a x) α - T.logits (T.mean x) α) := by
  simp only [AffineTables.X, AffineTables.logits, Matrix.mul_apply, Matrix.of_apply,
    Matrix.mulVec, dotProduct]
  rw [add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun f _ => by ring)

/-- The entries of the table `W D`. -/
theorem contcov_WD_apply (T : AffineTables.{u}) (α : T.A) (h : T.Hist) :
    (T.W * T.D) α h =
      Real.sqrt (T.μ h) * (T.logits (T.aH h) α - T.logits (T.a (T.base h)) α) := by
  simp only [AffineTables.D, AffineTables.logits, Matrix.mul_apply, Matrix.of_apply,
    Matrix.mulVec, dotProduct]
  rw [add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun f _ => by ring)

/-- The response of the trials is bounded by the Frobenius norm of `W D`. -/
theorem contcov_Bact_le (T : AffineTables.{u}) : T.Bact ≤ frobNorm (T.W * T.D) ^ 2 := by
  rw [natcanc_frobNorm_sq, Finset.sum_comm]
  unfold AffineTables.Bact
  refine Finset.sum_le_sum (fun h _ => ?_)
  have hμ := T.μ_nonneg h
  have e : ∀ α, ((T.W * T.D) α h) ^ 2 =
      T.μ h * (T.logits (T.aH h) α - T.logits (T.a (T.base h)) α) ^ 2 := by
    intro α
    rw [contcov_WD_apply, mul_pow, Real.sq_sqrt hμ]
  simp_rw [e]
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (contcov_softmax_lipschitz _ _) hμ

/-- The bound of the differences of the responses. -/
theorem contcov_item1 (T : AffineTables.{u}) :
    Real.sqrt T.Bact ≤ opNorm (pinv T.X * T.D) * Real.sqrt (frobNorm (T.W * T.X) ^ 2) +
      frobNorm (T.W * ((1 - T.X * pinv T.X) * T.D)) := by
  have hWD : T.W * T.D = (T.W * T.X) * (pinv T.X * T.D) +
      T.W * ((1 - T.X * pinv T.X) * T.D) := by
    calc T.W * T.D = T.W * (T.X * (pinv T.X * T.D) + (1 - T.X * pinv T.X) * T.D) := by
          rw [contcov_split]
      _ = _ := by rw [Matrix.mul_add, ← Matrix.mul_assoc T.W T.X (pinv T.X * T.D)]
  have h1 : Real.sqrt T.Bact ≤ frobNorm (T.W * T.D) := by
    calc Real.sqrt T.Bact ≤ Real.sqrt (frobNorm (T.W * T.D) ^ 2) :=
          Real.sqrt_le_sqrt (contcov_Bact_le T)
      _ = frobNorm (T.W * T.D) := Real.sqrt_sq (frobNorm_nonneg _)
  rw [Real.sqrt_sq (frobNorm_nonneg _)]
  have h2 := frobNorm_mul_le (T.W * T.X) (pinv T.X * T.D)
  have h3 := frobNorm_add_le (T.W * T.X * (pinv T.X * T.D))
    (T.W * ((1 - T.X * pinv T.X) * T.D))
  rw [← hWD] at h3
  linarith [mul_comm (opNorm (pinv T.X * T.D)) (frobNorm (T.W * T.X))]

/-- The logits of the class mean are the weighted mean of the logits of the class. -/
theorem contcov_logits_mean (T : AffineTables.{u}) (x : T.Row) (α : T.A) :
    T.logits (T.mean x) α =
      (∑ x' ∈ univ.filter (fun x' => T.s x' = T.s x), T.w x' * T.logits (T.a x') α) /
        ∑ x' ∈ univ.filter (fun x' => T.s x' = T.s x), T.w x' := by
  have hc : 0 < ∑ x' ∈ univ.filter (fun x' => T.s x' = T.s x), T.w x' :=
    Finset.sum_pos (fun x' _ => T.w_pos x') ⟨x, by simp⟩
  rw [eq_div_iff hc.ne']
  have h1 : ∑ f, T.W α f * (∑ x' ∈ univ.filter (fun x' => T.s x' = T.s x), T.w x' * T.a x' f) =
      ∑ x' ∈ univ.filter (fun x' => T.s x' = T.s x), T.w x' * ∑ f, T.W α f * T.a x' f := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun x' _ => Finset.sum_congr rfl (fun f _ => by ring))
  have hne := hc.ne'
  have h2 : ∀ f, T.W α f * T.mean x f * (∑ x' ∈ univ.filter (fun x' => T.s x' = T.s x), T.w x') =
      T.W α f * ∑ x' ∈ univ.filter (fun x' => T.s x' = T.s x), T.w x' * T.a x' f := by
    intro f
    unfold AffineTables.mean
    field_simp
  have h3 : ∑ f, T.W α f * T.mean x f *
      (∑ x' ∈ univ.filter (fun x' => T.s x' = T.s x), T.w x') =
      ∑ f, T.W α f * ∑ x' ∈ univ.filter (fun x' => T.s x' = T.s x), T.w x' * T.a x' f :=
    Finset.sum_congr rfl (fun f _ => h2 f)
  have h4 : ∑ x' ∈ univ.filter (fun x' => T.s x' = T.s x),
      T.w x' * (∑ f, T.W α f * T.a x' f + T.b α) =
      ∑ x' ∈ univ.filter (fun x' => T.s x' = T.s x), T.w x' * ∑ f, T.W α f * T.a x' f +
        (∑ x' ∈ univ.filter (fun x' => T.s x' = T.s x), T.w x') * T.b α := by
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun x' _ => by ring)
  unfold AffineTables.logits
  simp only [Matrix.mulVec, dotProduct]
  rw [add_mul, Finset.sum_mul, h3, h1, h4]
  ring

/-- Rows of the same class have the same mean. -/
theorem contcov_mean_eq (T : AffineTables.{u}) (x x' : T.Row) (h : T.s x = T.s x') :
    T.mean x = T.mean x' := by
  funext f
  unfold AffineTables.mean
  simp only [h]

/-- The natural spread of the reading is bounded by the natural excess risk. -/
theorem contcov_Vl_le (T : AffineTables.{u}) (μ : ℝ)
    (hH : ∀ x, HessianBound μ (T.logits (T.mean x)) (T.logits (T.a x))) :
    μ / 2 * frobNorm (T.W * T.X) ^ 2 ≤ T.LN := by
  have hF : frobNorm (T.W * T.X) ^ 2 = ∑ x, T.w x * ∑ α,
      (T.logits (T.a x) α - T.logits (T.mean x) α) ^ 2 := by
    rw [natcanc_frobNorm_sq, Finset.sum_comm]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun α _ => ?_)
    rw [contcov_WX_apply, mul_pow, Real.sq_sqrt (T.w_pos x).le]
  have hE : ∑ x, T.w x * ∑ α, (T.p x α - softmax (T.logits (T.mean x)) α) *
      (T.logits (T.a x) α - T.logits (T.mean x) α) = 0 := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero (fun α _ => ?_)
    have hc := contcov_class_center T.s T.w T.w_pos
      (fun x => T.p x α - softmax (T.logits (T.mean x)) α) (fun x => T.logits (T.a x) α)
      (fun x x' h => by simp only [T.sufficient x x' h, contcov_mean_eq T x x' h])
    refine Eq.trans (Finset.sum_congr rfl (fun x _ => ?_)) hc
    rw [contcov_logits_mean T x α]
    ring
  have hx : ∀ x, μ / 2 * ∑ α, (T.logits (T.a x) α - T.logits (T.mean x) α) ^ 2 -
      ∑ α, (T.p x α - softmax (T.logits (T.mean x)) α) *
        (T.logits (T.a x) α - T.logits (T.mean x) α) ≤
      finiteKL (T.p x) (softmax (T.logits (T.a x))) := fun x =>
    contcov_class_bound μ (T.p x) (T.logits (T.a x)) (T.logits (T.mean x))
      (T.p_nonneg x) (T.p_sum x)
      (by rw [Finset.sum_sub_distrib, contcov_logits_sum, contcov_logits_sum, sub_zero]) (hH x)
  rw [hF]
  unfold AffineTables.LN
  exact contcov_sum_split T.w _ _ _ μ (fun x => (T.w_pos x).le) hx hE

/-! ### Lemmas of Theorem 525. Identifiability of the mixed contrast -/

/-- The entries of the table `W H` for a reading without bias. -/
theorem mixid_WH_apply (T : AffineTables.{u}) (hb : T.b = 0) (α : T.A) (x : T.Row) :
    (T.W * T.H) α x = Real.sqrt (T.w x) * T.logits (T.a x) α := by
  have hb' : T.b α = 0 := by simp [hb]
  simp only [AffineTables.H, AffineTables.logits, Matrix.mul_apply, Matrix.of_apply,
    Matrix.mulVec, dotProduct, hb', add_zero]
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun f _ => by ring)

/-- The deviation of `W H` from the target table is bounded by the natural excess risk. -/
theorem mixid_frob_WH_sub_Lstar (T : AffineTables.{u}) (hb : T.b = 0)
    (hp : ∀ x α, 0 < T.p x α) (μ : ℝ) (hμ : 0 < μ)
    (hH : ∀ x, HessianBound μ (centeredLog (T.p x)) (T.logits (T.a x))) :
    frobNorm (T.W * T.H - T.Lstar) ≤ Real.sqrt (2 * T.LN / μ) := by
  unfold frobNorm
  apply Real.sqrt_le_sqrt
  rw [Finset.sum_comm]
  unfold AffineTables.LN
  rw [Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_le_sum (fun x _ => ?_)
  have hk := natcanc_kl_lower μ (T.p x) (T.logits (T.a x)) (hp x) (T.p_sum x)
    (contcov_logits_sum T _) (hH x)
  have hw := T.w_pos x
  have hsq : ∀ α, ((T.W * T.H - T.Lstar) α x) ^ 2 =
      T.w x * (T.logits (T.a x) α - centeredLog (T.p x) α) ^ 2 := by
    intro α
    have hL : T.Lstar α x = Real.sqrt (T.w x) * centeredLog (T.p x) α := rfl
    rw [Matrix.sub_apply, mixid_WH_apply T hb, hL, ← mul_sub, mul_pow, Real.sq_sqrt hw.le]
  simp_rw [hsq]
  rw [← Finset.mul_sum]
  calc T.w x * ∑ α, (T.logits (T.a x) α - centeredLog (T.p x) α) ^ 2
      ≤ T.w x * (2 * finiteKL (T.p x) (softmax (T.logits (T.a x))) / μ) := by
        refine mul_le_mul_of_nonneg_left ?_ hw.le
        rw [le_div_iff₀ hμ]
        linarith
    _ = 2 * (T.w x * finiteKL (T.p x) (softmax (T.logits (T.a x)))) / μ := by ring

/-! ### Lemmas of Proposition 526. Affine criterion of the joint donor contrast -/

/-- A product with a centered matrix on the left is centered. -/
theorem donorc_centered_mul {A F G : Type*} [Fintype A] [Fintype F] (N : Matrix A F ℝ)
    (hN : ∀ f, ∑ α, N α f = 0) (M : Matrix F G ℝ) (g : G) : ∑ α, (N * M) α g = 0 := by
  calc ∑ α, (N * M) α g = ∑ α, ∑ f, N α f * M f g := by simp only [Matrix.mul_apply]
    _ = ∑ f, ∑ α, N α f * M f g := Finset.sum_comm
    _ = ∑ f, (∑ α, N α f) * M f g := by
        refine Finset.sum_congr rfl (fun f _ => ?_)
        rw [Finset.sum_mul]
    _ = 0 := Finset.sum_eq_zero (fun f _ => by rw [hN f, zero_mul])

/-- An exact free affine reading sends the table `J` to the target table `L* P_B`. -/
theorem donorc_valid_J (T : TwoGroupTables.{u}) (V : Matrix T.A T.FA ℝ) (V' : Matrix T.A T.FB ℝ)
    (h : V * T.HA + V' * T.HB = T.Lstar) : V * T.J = T.Lstar * T.PB := by
  unfold TwoGroupTables.J
  rw [← Matrix.mul_assoc, ← h, Matrix.add_mul, Matrix.mul_assoc V' T.HB T.PB, natcanc_HB_PB,
    Matrix.mul_zero, add_zero]

/-- The free part of an exact reading can be shifted by a reading that vanishes on `J`. -/
theorem donorc_shift (T : TwoGroupTables.{u}) (N : Matrix T.A T.FA ℝ) (hNJ : N * T.J = 0) :
    N * T.HA + (-(N * T.HA * pinv T.HB)) * T.HB = 0 := by
  have h : N * T.HA * T.PB = 0 := by
    unfold TwoGroupTables.J at hNJ
    rw [Matrix.mul_assoc]
    exact hNJ
  unfold TwoGroupTables.PB at h
  rw [Matrix.mul_sub, Matrix.mul_one] at h
  rw [Matrix.neg_mul, Matrix.mul_assoc (N * T.HA) (pinv T.HB) T.HB, ← sub_eq_add_neg]
  exact h

/-- Shifting an exact free affine reading by a reading that vanishes on `J` keeps it exact. -/
theorem donorc_valid_shift (T : TwoGroupTables.{u}) (V N : Matrix T.A T.FA ℝ)
    (V' : Matrix T.A T.FB ℝ) (hV : V * T.HA + V' * T.HB = T.Lstar) (hNJ : N * T.J = 0) :
    (V + N) * T.HA + (V' + -(N * T.HA * pinv T.HB)) * T.HB = T.Lstar := by
  have hs := donorc_shift T N hNJ
  calc (V + N) * T.HA + (V' + -(N * T.HA * pinv T.HB)) * T.HB
      = (V * T.HA + V' * T.HB) + (N * T.HA + (-(N * T.HA * pinv T.HB)) * T.HB) := by
        rw [Matrix.add_mul, Matrix.add_mul]
        abel
    _ = T.Lstar := by rw [hs, add_zero, hV]

end
end LTIntRelease.LTInt.Ch5
