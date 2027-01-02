/- Section 5.1 of the paper: directed training (Definition 450) and the training methods that satisfy it
(item 4 of Lemma 452): full gradient descent, descent on mini-batches, Adam and AdamW. -/
import LTIntRelease.Chapter05.Section01
import LTIntRelease.Chapter05.Section01.Adam

namespace LTIntRelease.LTInt.Ch5
open Finset P01R P04 Filter Topology
noncomputable section
universe u v

/-! ### Definition 450. Directed training -/

section Definition
variable {Ω : Type u} [Fintype Ω] {A : Type u} [Fintype A] [DecidableEq A]
  {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Definition 450. Directed training. The sum of the squared lengths of the steps is finite, and each
step has the form `P_t ∇R(θ_t) + λ_t θ_t + ξ_t + n_t`, where `P_t` is a symmetric positive semidefinite step
matrix, `λ_t` is the weight decay, `ξ_t` is the noise of the sample and `n_t` are the deviations, whose
lengths have a finite sum. The conditions on the noise are stated where it is used. -/
structure PredictionSetting.DirectedTraining (L : PredictionSetting Ω A E) (θ : ℕ → E)
    (P : ℕ → E →L[ℝ] E) (lam : ℕ → ℝ) (ξ n : ℕ → E) : Prop extends L.Training θ where
  symmetric : ∀ t v w, (inner (P t v) w : ℝ) = inner v (P t w)
  nonneg : ∀ t v, 0 ≤ (inner (P t v) v : ℝ)
  decay_nonneg : ∀ t, 0 ≤ lam t
  energy : Summable (fun t => ‖θ (t + 1) - θ t‖ ^ 2)
  deviations : Summable (fun t => ‖n t‖)
  step : ∀ t, θ t - θ (t + 1) = P t (gradient L.R (θ t)) + lam t • θ t + ξ t + n t

/-- Full gradient descent is a directed training. -/
theorem gradient_descent_directed (L : PredictionSetting Ω A E) (η Λ : ℝ) (θ : ℕ → E)
    (h : L.SmoothTraining η Λ θ) :
    L.DirectedTraining θ (fun _ => η • ContinuousLinearMap.id ℝ E) (fun _ => 0) (fun _ => 0)
      (fun _ => 0) := by
  have hη : 0 < η := h.step_pos
  obtain ⟨h1, h2⟩ := risk_decrease L η θ
  refine ⟨⟨h.mem⟩, fun t v w => ?_, fun t v => ?_, fun t => le_rfl, (h1 (h2 Λ h).2.1).1.1, ?_,
    fun t => ?_⟩
  · simp [real_inner_smul_left, real_inner_smul_right]
  · simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.id_apply, real_inner_smul_left,
      real_inner_self_eq_norm_sq]
    positivity
  · simp only [norm_zero]
    exact summable_zero
  · rw [h.step t]
    simp

/-- Descent on mini-batches is a directed training: `w_t` is the difference of the gradient of the
mini-batch and of the gradient of the risk, and the sum of the squared lengths of the steps is finite. -/
theorem minibatch_descent_directed (L : PredictionSetting Ω A E) (η : ℕ → ℝ) (hη : ∀ t, 0 ≤ η t)
    (θ w : ℕ → E) (hθ : L.Training θ)
    (hstep : ∀ t, θ (t + 1) = θ t - η t • (gradient L.R (θ t) + w t))
    (henergy : Summable (fun t => ‖θ (t + 1) - θ t‖ ^ 2)) :
    L.DirectedTraining θ (fun t => η t • ContinuousLinearMap.id ℝ E) (fun _ => 0)
      (fun t => η t • w t) (fun _ => 0) := by
  refine ⟨hθ, fun t v w => ?_, fun t v => ?_, fun t => le_rfl, henergy, ?_, fun t => ?_⟩
  · simp [real_inner_smul_left, real_inner_smul_right]
  · simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.id_apply, real_inner_smul_left,
      real_inner_self_eq_norm_sq]
    have := hη t
    positivity
  · simp only [norm_zero]
    exact summable_zero
  · rw [hstep t]
    simp

end Definition

/-! ### Auxiliary lemmas on averaged gradients -/

/-- A nonnegative sequence with `x_{t+1} ≤ β x_t + y_t`, `β < 1` and `Σ y_t < ∞` is summable. -/
theorem directed_recursion (x y : ℕ → ℝ) (β : ℝ) (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hx : ∀ t, 0 ≤ x t)
    (hy : ∀ t, 0 ≤ y t) (hys : Summable y) (h : ∀ t, x (t + 1) ≤ β * x t + y t) : Summable x := by
  have hb : 0 < 1 - β := by linarith
  obtain ⟨c, hc⟩ : ∃ c, c = (x 0 + ∑' t, y t) / (1 - β) := ⟨_, rfl⟩
  have hc' : (1 - β) * c = x 0 + ∑' t, y t := by rw [hc]; field_simp
  have hc0 : 0 ≤ c := by
    rw [hc]
    exact div_nonneg (add_nonneg (hx 0) (tsum_nonneg hy)) hb.le
  refine summable_of_sum_range_le hx (c := c) fun n => ?_
  induction n with
  | zero => simpa using hc0
  | succ n ih =>
    rw [Finset.sum_range_succ']
    have h1 : ∑ t ∈ range n, x (t + 1) ≤ β * ∑ t ∈ range n, x t + ∑ t ∈ range n, y t := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun t _ => h t
    have h2 : ∑ t ∈ range n, y t ≤ ∑' t, y t := hys.sum_le_tsum _ fun t _ => hy t
    have h3 := mul_le_mul_of_nonneg_left ih hβ0
    linarith

/-- The averaged distance of the past values from the current one. -/
def averagedLag (β : ℝ) (g : ℕ → ℝ) (t : ℕ) : ℝ := ∑ i ∈ range (t + 1), β ^ (t - i) * |g i - g t|

theorem averagedLag_nonneg (β : ℝ) (hβ : 0 ≤ β) (g : ℕ → ℝ) (t : ℕ) : 0 ≤ averagedLag β g t :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (pow_nonneg hβ _) (abs_nonneg _)

theorem averagedLag_step (β : ℝ) (hβ0 : 0 ≤ β) (hβ1 : β < 1) (g : ℕ → ℝ) (t : ℕ) :
    averagedLag β g (t + 1) ≤ β * (averagedLag β g t + |g t - g (t + 1)| / (1 - β)) := by
  unfold averagedLag
  rw [Finset.sum_range_succ, sub_self, abs_zero, mul_zero, add_zero]
  have h1 : ∀ i ∈ range (t + 1), β ^ (t + 1 - i) * |g i - g (t + 1)| ≤
      β * (β ^ (t - i) * |g i - g t|) + β * (β ^ (t - i) * |g t - g (t + 1)|) := by
    intro i hi
    have hi' : i ≤ t := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    have e : t + 1 - i = (t - i) + 1 := by omega
    have h2 : |g i - g (t + 1)| ≤ |g i - g t| + |g t - g (t + 1)| := abs_sub_le _ _ _
    rw [e, pow_succ]
    have h3 := mul_le_mul_of_nonneg_left h2 (mul_nonneg (pow_nonneg hβ0 (t - i)) hβ0)
    linarith
  refine (Finset.sum_le_sum h1).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.sum_mul, ← mul_add]
  refine mul_le_mul_of_nonneg_left (add_le_add_left ?_ _) hβ0
  have h4 : ∑ i ∈ range (t + 1), β ^ (t - i) ≤ 1 / (1 - β) := by
    simpa using adam_geometric β hβ0 hβ1 (t + 1)
  calc (∑ i ∈ range (t + 1), β ^ (t - i)) * |g t - g (t + 1)|
      ≤ 1 / (1 - β) * |g t - g (t + 1)| := mul_le_mul_of_nonneg_right h4 (abs_nonneg _)
    _ = |g t - g (t + 1)| / (1 - β) := by ring

/-- The corrected mean of the gradients differs from the current gradient by at most the averaged
distance. -/
theorem adamMean_sub_le (β : ℝ) (hβ0 : 0 ≤ β) (hβ1 : β < 1) (g : ℕ → ℝ) (t : ℕ) :
    |adamMean β g (t + 1) - g t| ≤ averagedLag β g t := by
  have hp : β ^ (t + 1) ≤ β := pow_le_of_le_one hβ0 hβ1.le (Nat.succ_ne_zero t)
  have hd : 0 < 1 - β ^ (t + 1) := by linarith
  have hgeo : (1 - β) * ∑ i ∈ range (t + 1), β ^ (t - i) = 1 - β ^ (t + 1) := by
    have h := Finset.sum_range_reflect (fun i => β ^ i) (t + 1)
    simp only [Nat.add_sub_cancel] at h
    rw [h, mul_neg_geom_sum]
  have e : adamMean β g (t + 1) - g t =
      (1 - β) * (∑ i ∈ range (t + 1), β ^ (t - i) * (g i - g t)) / (1 - β ^ (t + 1)) := by
    unfold adamMean
    simp only [Nat.add_sub_cancel, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
    rw [← mul_assoc, hgeo, sub_div, mul_div_assoc _ (g t), mul_comm _ (g t / _),
      div_mul_cancel₀ _ hd.ne']
  have h1 : |∑ i ∈ range (t + 1), β ^ (t - i) * (g i - g t)| ≤ averagedLag β g t := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
    exact Finset.sum_congr rfl fun i _ => by rw [abs_mul, abs_of_nonneg (pow_nonneg hβ0 _)]
  rw [e, abs_div, abs_mul, abs_of_pos hd, abs_of_pos (by linarith : 0 < 1 - β), div_le_iff₀ hd]
  have h2 := averagedLag_nonneg β hβ0 g t
  nlinarith [mul_le_mul_of_nonneg_left h1 (by linarith : 0 ≤ 1 - β)]

/-- The averaged distances are square summable when the changes of the values are. -/
theorem averagedLag_sq_summable (β : ℝ) (hβ0 : 0 ≤ β) (hβ1 : β < 1) (g : ℕ → ℝ)
    (hg : Summable (fun t => (g t - g (t + 1)) ^ 2)) :
    Summable (fun t => averagedLag β g t ^ 2) := by
  have hb : 0 < 1 - β := by linarith
  refine directed_recursion _ (fun t => β ^ 2 / (1 - β) ^ 3 * (g t - g (t + 1)) ^ 2) β hβ0 hβ1
    (fun t => sq_nonneg _) (fun t => by positivity) (hg.mul_left _) fun t => ?_
  obtain ⟨V, hV⟩ : ∃ V, V = averagedLag β g t := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, c = |g t - g (t + 1)| / (1 - β) := ⟨_, rfl⟩
  have h0 := averagedLag_nonneg β hβ0 g (t + 1)
  have h1 := averagedLag_step β hβ0 hβ1 g t
  rw [← hV, ← hc] at h1
  have hsq : (g t - g (t + 1)) ^ 2 = c ^ 2 * (1 - β) ^ 2 := by
    rw [hc, div_pow, sq_abs]
    field_simp
  have e : β ^ 2 / (1 - β) ^ 3 * (g t - g (t + 1)) ^ 2 = β ^ 2 / (1 - β) * c ^ 2 := by
    rw [hsq]
    field_simp
    ring
  have h2 : (β * (V + c)) ^ 2 ≤ β * V ^ 2 + β ^ 2 / (1 - β) * c ^ 2 := by
    have h3 : β * V ^ 2 + β ^ 2 / (1 - β) * c ^ 2 - (β * (V + c)) ^ 2 =
        β * ((1 - β) * V - β * c) ^ 2 / (1 - β) := by
      field_simp
      ring
    have h4 : 0 ≤ β * ((1 - β) * V - β * c) ^ 2 / (1 - β) := by positivity
    linarith
  rw [← hV]
  show averagedLag β g (t + 1) ^ 2 ≤ β * V ^ 2 + β ^ 2 / (1 - β) ^ 3 * (g t - g (t + 1)) ^ 2
  rw [e]
  exact (pow_le_pow_left₀ h0 h1 2).trans h2

/-! ### Methods with an averaged gradient: momentum, Adam, AdamW -/

section Averaged
variable {Ω : Type u} [Fintype Ω] {A : Type u} [Fintype A] [DecidableEq A] {ι : Type v} [Fintype ι]

/-- The diagonal step matrix with the entries `c i`. -/
def diagonalStep (c : ι → ℝ) : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => (WithLp.equiv 2 _).symm (fun i => c i * v i)
      map_add' := fun v w => by
        ext i
        simp [mul_add]
      map_smul' := fun k v => by
        ext i
        simp only [WithLp.equiv_symm_pi_apply, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
        ring }

theorem diagonalStep_apply (c : ι → ℝ) (v : EuclideanSpace ℝ ι) (i : ι) :
    diagonalStep c v i = c i * v i := rfl

/-- A vector with the coordinates bounded by a sum of squares has a summable norm. -/
theorem directed_norm_le_sum (v : EuclideanSpace ℝ ι) : ‖v‖ ≤ ∑ i, |v i| := by
  refine abs_le_of_sq_le_sq' ?_ (Finset.sum_nonneg fun i _ => abs_nonneg _) |>.2
  rw [PiLp.norm_sq_eq_of_L2]
  exact Finset.sum_sq_le_sq_sum_of_nonneg fun i _ => norm_nonneg _

/-- A method with an averaged gradient is a directed training. In the coordinate `i` the step is
`η_t (d_{t,i} m̂_{t,i} + λ θ_{t,i})`, where `m̂_t` is the corrected mean of the gradients of the risk with the
coefficient `β`, `0 ≤ d_{t,i} ≤ d_max` and `|d_{t,i} m̂_{t,i}| ≤ C`; `Σ η_t² < ∞`, `η_t λ ≤ 1`, and the gradient of
the risk is Lipschitz along the steps. The step matrix is diagonal with the entries `η_t d_{t,i}`. -/
theorem averaged_gradient_directed (L : PredictionSetting Ω A (EuclideanSpace ℝ ι))
    (θ : ℕ → EuclideanSpace ℝ ι) (hθ : L.Training θ) (η : ℕ → ℝ) (hη : ∀ t, 0 ≤ η t)
    (hηs : Summable (fun t => η t ^ 2)) (lam : ℝ) (hlam : 0 ≤ lam) (hηl : ∀ t, η t * lam ≤ 1)
    (β : ℝ) (hβ0 : 0 ≤ β) (hβ1 : β < 1) (d : ℕ → ι → ℝ) (dmax C : ℝ) (hd0 : ∀ t i, 0 ≤ d t i)
    (hd : ∀ t i, d t i ≤ dmax)
    (hC : ∀ t i, |d t i * adamMean β (fun s => gradient L.R (θ s) i) (t + 1)| ≤ C)
    (Λ : ℝ) (hlip : ∀ t, ‖gradient L.R (θ t) - gradient L.R (θ (t + 1))‖ ≤
      Λ * ‖θ (t + 1) - θ t‖)
    (hstep : ∀ t i, θ (t + 1) i = θ t i -
      η t * (d t i * adamMean β (fun s => gradient L.R (θ s) i) (t + 1) + lam * θ t i)) :
    ∃ n, L.DirectedTraining θ (fun t => diagonalStep fun i => η t * d t i) (fun t => η t * lam)
      (fun _ => 0) n := by
  obtain ⟨m, hm⟩ : ∃ m : ℕ → ι → ℝ, ∀ t i, m t i = adamMean β (fun s => gradient L.R (θ s) i) (t + 1) :=
    ⟨_, fun _ _ => rfl⟩
  simp only [← hm] at hC hstep
  -- the decayed weights stay bounded
  have hw : ∀ t i, |lam * θ t i| ≤ max |lam * θ 0 i| C := by
    intro t i
    induction t with
    | zero => exact le_max_left _ _
    | succ t ih =>
      have e : lam * θ (t + 1) i =
          (1 - η t * lam) * (lam * θ t i) + η t * lam * (-(d t i * m t i)) := by
        rw [hstep t i]; ring
      have h1 : 0 ≤ 1 - η t * lam := by linarith [hηl t]
      have h2 : 0 ≤ η t * lam := mul_nonneg (hη t) hlam
      rw [e]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul (1 - η t * lam), abs_mul (η t * lam), abs_of_nonneg h1, abs_of_nonneg h2, abs_neg]
      have h3 := mul_le_mul_of_nonneg_left ih h1
      have h4 := mul_le_mul_of_nonneg_left ((hC t i).trans (le_max_right |lam * θ 0 i| C)) h2
      linarith
  -- the squared lengths of the steps
  have hcoord : ∀ t i, |θ (t + 1) i - θ t i| ≤ η t * (C + max |lam * θ 0 i| C) := by
    intro t i
    have e : θ (t + 1) i - θ t i = -(η t * (d t i * m t i + lam * θ t i)) := by rw [hstep t i]; ring
    rw [e, abs_neg, abs_mul, abs_of_nonneg (hη t)]
    exact mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add (hC t i) (hw t i))) (hη t)
  have henergy : Summable (fun t => ‖θ (t + 1) - θ t‖ ^ 2) := by
    refine Summable.of_nonneg_of_le (fun t => sq_nonneg _) (fun t => ?_)
      (hηs.mul_right (∑ i, (C + max |lam * θ 0 i| C) ^ 2))
    rw [PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have h1 := pow_le_pow_left₀ (abs_nonneg _) (hcoord t i) 2
    rw [mul_pow] at h1
    exact h1
  -- the deviations from the current gradient
  have hgrad : ∀ i, Summable (fun t => (gradient L.R (θ t) i - gradient L.R (θ (t + 1)) i) ^ 2) := by
    intro i
    refine Summable.of_nonneg_of_le (fun t => sq_nonneg _) (fun t => ?_) (henergy.mul_left (Λ ^ 2))
    have h1 : ‖(gradient L.R (θ t) - gradient L.R (θ (t + 1))) i‖ ≤
        ‖gradient L.R (θ t) - gradient L.R (θ (t + 1))‖ := PiLp.norm_apply_le _ i
    have h2 := pow_le_pow_left₀ (norm_nonneg _) (h1.trans (hlip t)) 2
    rw [mul_pow, Real.norm_eq_abs, sq_abs, PiLp.sub_apply] at h2
    exact h2
  have hlag := fun i => averagedLag_sq_summable β hβ0 hβ1 (fun s => gradient L.R (θ s) i) (hgrad i)
  obtain ⟨n, hn⟩ : ∃ n : ℕ → EuclideanSpace ℝ ι, ∀ t i,
      n t i = η t * d t i * (m t i - gradient L.R (θ t) i) :=
    ⟨fun t => (WithLp.equiv 2 _).symm fun i => η t * d t i * (m t i - gradient L.R (θ t) i),
      fun _ _ => rfl⟩
  have hni : ∀ i, Summable (fun t => |n t i|) := by
    intro i
    refine Summable.of_nonneg_of_le (fun t => abs_nonneg _) (fun t => ?_)
      ((hηs.add (hlag i)).mul_left (dmax / 2))
    have h1 := adamMean_sub_le β hβ0 hβ1 (fun s => gradient L.R (θ s) i) t
    rw [← hm] at h1
    have hdm : 0 ≤ dmax := (hd0 t i).trans (hd t i)
    have h2 := averagedLag_nonneg β hβ0 (fun s => gradient L.R (θ s) i) t
    rw [hn, abs_mul, abs_of_nonneg (mul_nonneg (hη t) (hd0 t i))]
    calc η t * d t i * |m t i - gradient L.R (θ t) i|
        ≤ η t * dmax * averagedLag β (fun s => gradient L.R (θ s) i) t :=
          mul_le_mul (mul_le_mul_of_nonneg_left (hd t i) (hη t)) h1 (abs_nonneg _)
            (mul_nonneg (hη t) hdm)
      _ ≤ dmax / 2 * (η t ^ 2 + averagedLag β (fun s => gradient L.R (θ s) i) t ^ 2) := by
          nlinarith [mul_nonneg hdm
            (sq_nonneg (η t - averagedLag β (fun s => gradient L.R (θ s) i) t))]
  refine ⟨n, hθ, fun t v w => ?_, fun t v => ?_, fun t => mul_nonneg (hη t) hlam, henergy, ?_,
    fun t => ?_⟩
  · simp only [PiLp.inner_apply, diagonalStep_apply, RCLike.inner_apply, conj_trivial]
    exact Finset.sum_congr rfl fun i _ => by ring
  · simp only [PiLp.inner_apply, diagonalStep_apply, RCLike.inner_apply, conj_trivial]
    refine Finset.sum_nonneg fun i _ => ?_
    have := mul_nonneg (mul_nonneg (hη t) (hd0 t i)) (mul_self_nonneg (v i))
    linarith
  · exact Summable.of_nonneg_of_le (fun t => norm_nonneg _) (fun t => directed_norm_le_sum (n t))
      (summable_sum fun i _ => hni i)
  · ext i
    simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul,
      diagonalStep_apply, hn, hstep t i]
    ring

/-- Item 4 of Lemma 452. Adam (`λ = 0`) and AdamW (`λ > 0` is the weight decay) on the expected risk are
directed trainings: in the coordinate `i` the step is `η_t (m̂_{t,i} / (√v̂_{t,i} + ε) + λ θ_{t,i})`, `β₁² < β₂`,
`Σ η_t² < ∞`, `η_t λ ≤ 1`, and the gradient of the risk is Lipschitz along the steps. -/
theorem adamw_directed (L : PredictionSetting Ω A (EuclideanSpace ℝ ι))
    (θ : ℕ → EuclideanSpace ℝ ι) (hθ : L.Training θ) (η : ℕ → ℝ) (hη : ∀ t, 0 ≤ η t)
    (hηs : Summable (fun t => η t ^ 2)) (lam : ℝ) (hlam : 0 ≤ lam) (hηl : ∀ t, η t * lam ≤ 1)
    (β₁ β₂ ε : ℝ) (h1 : 0 ≤ β₁) (h1' : β₁ < 1) (h2 : 0 < β₂) (h2' : β₂ < 1) (h12 : β₁ ^ 2 < β₂)
    (hε : 0 < ε) (Λ : ℝ) (hlip : ∀ t, ‖gradient L.R (θ t) - gradient L.R (θ (t + 1))‖ ≤
      Λ * ‖θ (t + 1) - θ t‖)
    (hstep : ∀ t i, θ (t + 1) i = θ t i -
      η t * (adamStep β₁ β₂ ε (fun s => gradient L.R (θ s) i) (t + 1) + lam * θ t i)) :
    ∃ P n, L.DirectedTraining θ P (fun t => η t * lam) (fun _ => 0) n := by
  have hpos : ∀ t i, 0 < Real.sqrt (adamMean β₂ (fun s => gradient L.R (θ s) i ^ 2) (t + 1)) + ε :=
    fun t i => by linarith [Real.sqrt_nonneg (adamMean β₂ (fun s => gradient L.R (θ s) i ^ 2) (t + 1))]
  have e : ∀ t i, 1 / (Real.sqrt (adamMean β₂ (fun s => gradient L.R (θ s) i ^ 2) (t + 1)) + ε) *
      adamMean β₁ (fun s => gradient L.R (θ s) i) (t + 1) =
        adamStep β₁ β₂ ε (fun s => gradient L.R (θ s) i) (t + 1) := fun t i => by
    unfold adamStep
    ring
  obtain ⟨n, hn⟩ := averaged_gradient_directed L θ hθ η hη hηs lam hlam hηl β₁ h1 h1'
    (fun t i => 1 / (Real.sqrt (adamMean β₂ (fun s => gradient L.R (θ s) i ^ 2) (t + 1)) + ε))
    (1 / ε) (Real.sqrt (1 / ((1 - β₂) * (1 - β₁ ^ 2 / β₂))))
    (fun t i => (one_div_pos.2 (hpos t i)).le)
    (fun t i => one_div_le_one_div_of_le hε (by
      linarith [Real.sqrt_nonneg (adamMean β₂ (fun s => gradient L.R (θ s) i ^ 2) (t + 1))]))
    (fun t i => by
      rw [e]
      exact adam_step_bounded β₁ β₂ ε h1 h1' h2 h2' h12 hε _ (t + 1) (Nat.succ_pos t))
    Λ hlip (fun t i => by rw [e]; exact hstep t i)
  exact ⟨_, n, hn⟩

end Averaged
end
end LTIntRelease.LTInt.Ch5
