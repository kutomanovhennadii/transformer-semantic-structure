/- Training risk and causal use.
In the paper: Sections 5.1, 5.8.
Related paper statements: Definition 447, Lemma 449, Definition 450, Lemma 451, Lemma 452,
  Definition 453, Theorem 530. -/
import LTIntRelease.Chapter05.Core.LadderTree

/-! Chapter 5 of the paper: weighted log score and standard differentiable optimization.
No assertion that an arbitrary training trajectory converges to a minimum. -/
namespace LTIntRelease.LTInt.P04
noncomputable section
open Finset Set Filter
open scoped RealInnerProductSpace Topology

section Risk
variable {W : Type*} [Fintype W]

/- Paper: Definition 447 "Expected risk and excess risk" (Section 5.1). -/
def crossEntropy (p q : W → ℝ) : ℝ := ∑ w, p w * (-Real.log (q w))
/- Paper: Definition 447 "Expected risk and excess risk" (Section 5.1). -/
def entropy (p : W → ℝ) : ℝ := crossEntropy p p

/- Paper: Definition 447 "Expected risk and excess risk" (Section 5.1);
   Lemma 449 "Decomposition of the risk over prefixes" (Section 5.1). -/
theorem excess_eq_KL (p q : W → ℝ) (hq : ∀ w, 0 < q w)
    (hm : ∑ w, p w = ∑ w, q w) :
    crossEntropy p q - entropy p = finiteKL p q := by
  rw [finiteKL_eq_log p q hq hm]
  unfold entropy crossEntropy
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro w _
  ring

/- Paper: Definition 447 "Expected risk and excess risk" (Section 5.1);
   Lemma 449 "Decomposition of the risk over prefixes" (Section 5.1). -/
/-- Reorder loss by prefix and next symbol, retaining unnormalized visit weights. -/
theorem risk_regroup {X A : Type*} [Fintype X] [Fintype A]
    [DecidableEq X] [DecidableEq A]
    (p : W → ℝ) (trace : W → Finset (X × A)) (loss : X × A → ℝ) :
    (∑ w, p w * ∑ z ∈ trace w, loss z) =
      ∑ z : X × A, (∑ w ∈ univ.filter (fun w => z ∈ trace w), p w) * loss z := by
  classical
  calc
    _ = ∑ w, ∑ z : X × A, if z ∈ trace w then p w * loss z else 0 := by
      apply Finset.sum_congr rfl
      intro w _
      rw [Finset.mul_sum, ← Finset.sum_filter]
      have he : (univ.filter fun z => z ∈ trace w) = trace w := by ext z; simp
      rw [he]
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro z _
      rw [Finset.sum_mul, Finset.sum_filter]

/- Paper: Definition 447 "Expected risk and excess risk" (Section 5.1);
   Lemma 449 "Decomposition of the risk over prefixes" (Section 5.1). -/
theorem expected_length_regroup {X A : Type*} [Fintype X] [Fintype A]
    [DecidableEq X] [DecidableEq A]
    (p : W → ℝ) (trace : W → Finset (X × A)) :
    (∑ w, p w * ((trace w).card : ℝ)) =
      ∑ z : X × A, ∑ w ∈ univ.filter (fun w => z ∈ trace w), p w := by
  simpa using risk_regroup p trace (fun _ => (1:ℝ))

/- Paper: Definition 450 "Training" (Section 5.1);
   Lemma 451 "Gradient as a sum over repetitions" (Section 5.1);
   Theorem 530 "Tangent directions of the prediction" (Section 5.8). -/
theorem weighted_risk_derivative {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (θ : E) (p : W → ℝ) (loss : W → E → ℝ) (d : W → E →L[ℝ] ℝ)
    (hd : ∀ w, HasFDerivAt (loss w) (d w) θ) :
    HasFDerivAt (fun z => ∑ w, p w * loss w z) (∑ w, p w • d w) θ := by
  exact HasFDerivAt.sum (fun w _ => (hd w).const_mul (p w))

end Risk

section Training
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/- Paper: Definition 450 "Training" (Section 5.1). -/
def gradientStep (η : ℝ) (g : E → E) (x : E) : E := x - η • g x

/- Paper: Definition 453 "Trained transformer" (Section 5.1). -/
/-- Stopped configuration with local minimality, not merely stationarity. -/
def Trained (R : E → ℝ) (g : E → E) (η : ℝ) (x : E) : Prop :=
  gradientStep η g x = x ∧ IsLocalMin R x

/- Paper: Definition 453 "Trained transformer" (Section 5.1). -/
theorem local_min_stationary (R : E → ℝ) (g : E → E) (x : E)
    (hmin : IsLocalMin R x) (hgrad : HasGradientAt R (g x) x) :
    g x = 0 := by
  have h := hmin.hasFDerivAt_eq_zero hgrad.hasFDerivAt
  have h' := DFunLike.congr_fun h (g x)
  simp only [InnerProductSpace.toDual_apply, ContinuousLinearMap.zero_apply,
    real_inner_self_eq_norm_sq] at h'
  have h0 : ‖g x‖ = 0 := by nlinarith
  exact norm_eq_zero.mp h0

/- Paper: Lemma 452 "Decrease of the risk under gradient descent" (Section 5.1). -/
/-- The descent lemma along the actual segment, proved via the one-variable
derivative. The Lipschitz hypothesis is used only on that segment. -/
theorem gradient_descent_step (R : E → ℝ) (g : E → E) (x : E)
    (η L : ℝ) (hη : 0 < η) (hL : 0 ≤ L) (hstep : L*η ≤ 1)
    (hgrad : ∀ t ∈ Icc (0:ℝ) η, HasGradientAt R (g (x-t • g x)) (x-t • g x))
    (hlip : ∀ t ∈ Icc (0:ℝ) η,
      ‖g (x-t • g x)-g x‖ ≤ L*‖(x-t • g x)-x‖) :
    R (gradientStep η g x) ≤ R x - η/2*‖g x‖^2 := by
  let f : ℝ → ℝ := fun t =>
    R (x-t • g x) + t*‖g x‖^2 - L/2*t^2*‖g x‖^2
  let d : ℝ → ℝ := fun t =>
    -(@inner ℝ E _ (g (x-t • g x)) (g x)) + ‖g x‖^2 - L*t*‖g x‖^2
  have hd : ∀ t ∈ Icc (0:ℝ) η, HasDerivAt f (d t) t := by
    intro t ht
    have hline : HasDerivAt (fun z : ℝ => x-z • g x) (-g x) t := by
      convert (hasDerivAt_const t x).sub ((hasDerivAt_id t).smul_const (g x)) using 1 <;> simp
    have hR : HasDerivAt (fun z : ℝ => R (x-z • g x))
        (-(@inner ℝ E _ (g (x-t • g x)) (g x))) t := by
      simpa [Function.comp_def, InnerProductSpace.toDual_apply, inner_neg_right] using
        (hgrad t ht).hasFDerivAt.comp_hasDerivAt (f := fun z : ℝ => x-z • g x) t hline
    have hlin : HasDerivAt (fun y : ℝ => y * ‖g x‖^2) (‖g x‖^2) t := by
      simpa only [id_eq, one_mul] using (hasDerivAt_id t).mul_const (‖g x‖^2)
    have hquad : HasDerivAt (fun y : ℝ => L/2*y^2*‖g x‖^2)
        (L*t*‖g x‖^2) t := by
      have hh := (((hasDerivAt_id t).pow 2).const_mul (L/2)).mul_const (‖g x‖^2)
      convert hh using 1
      · norm_num [id] <;> ring <;> simp
    exact (hR.add hlin).sub hquad
  have hnonpos : ∀ t ∈ Icc (0:ℝ) η, d t ≤ 0 := by
    intro t ht
    have he : (x-t • g x)-x = -(t • g x) := by abel
    have h := hlip t ht
    rw [he, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1] at h
    have hi := real_inner_le_norm (-(g (x-t • g x)-g x)) (g x)
    rw [norm_neg, inner_neg_left, inner_sub_left, real_inner_self_eq_norm_sq] at hi
    have hmul := mul_le_mul_of_nonneg_right h (norm_nonneg (g x))
    dsimp [d]
    nlinarith
  have hc : ContinuousOn f (Icc (0:ℝ) η) :=
    fun t ht => (hd t ht).continuousAt.continuousWithinAt
  have ha : AntitoneOn f (Icc (0:ℝ) η) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) hc
    · intro t ht
      exact (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [(hd t (interior_subset ht)).deriv]
      exact hnonpos t (interior_subset ht)
  have hf := ha (show (0:ℝ) ∈ Icc 0 η from ⟨le_rfl,hη.le⟩)
    (show η ∈ Icc 0 η from ⟨hη.le,le_rfl⟩) hη.le
  dsimp [f] at hf
  simp only [zero_smul, sub_zero, zero_mul, zero_pow (by decide : 2 ≠ 0), add_zero] at hf
  unfold gradientStep
  have hmul := mul_le_mul_of_nonneg_right hstep (show 0 ≤ η/2*‖g x‖^2 by positivity)
  nlinarith

/- Paper: Lemma 452 "Decrease of the risk under gradient descent" (Section 5.1). -/
/-- Summing the descent inequalities with a lower bound for risk. -/
theorem descent_sum_bound (R : E → ℝ) (g : E → E) (θ : ℕ → E)
    (η B : ℝ) (hη : 0 < η) (hB : ∀ n, B ≤ R (θ n))
    (h : ∀ n, R (θ (n+1)) ≤ R (θ n) - η/2*‖g (θ n)‖^2)
    (n : ℕ) :
    ∑ k ∈ range n, ‖g (θ k)‖^2 ≤ 2*(R (θ 0)-B)/η := by
  have hs : ∀ n, η/2*(∑ k ∈ range n, ‖g (θ k)‖^2) ≤ R (θ 0)-R (θ n) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ]
      linarith [h n]
  apply (le_div_iff₀ hη).2
  nlinarith [hs n, hB n]

/- Paper: Lemma 452 "Decrease of the risk under gradient descent" (Section 5.1). -/
theorem descent_squared_gradient_summable (R : E → ℝ) (g : E → E) (θ : ℕ → E)
    (η B : ℝ) (hη : 0 < η) (hB : ∀ n, B ≤ R (θ n))
    (h : ∀ n, R (θ (n+1)) ≤ R (θ n) - η/2*‖g (θ n)‖^2) :
    Summable (fun n => ‖g (θ n)‖^2) :=
  summable_of_sum_range_le (fun n => sq_nonneg _) (descent_sum_bound R g θ η B hη hB h)

/- Paper: Lemma 452 "Decrease of the risk under gradient descent" (Section 5.1). -/
theorem descent_squared_gradient_tends_zero (R : E → ℝ) (g : E → E) (θ : ℕ → E)
    (η B : ℝ) (hη : 0 < η) (hB : ∀ n, B ≤ R (θ n))
    (h : ∀ n, R (θ (n+1)) ≤ R (θ n) - η/2*‖g (θ n)‖^2) :
    Tendsto (fun n => ‖g (θ n)‖^2) atTop (𝓝 0) :=
  (descent_squared_gradient_summable R g θ η B hη hB h).tendsto_atTop_zero

/- Paper: Lemma 452 "Decrease of the risk under gradient descent" (Section 5.1). -/
/-- Every convergent subsequence of the iterates has zero gradient if the
squared gradient tends to zero and the gradient is continuous at its limit. -/
theorem limit_stationary (g : E → E) (θ : ℕ → E) (x : E)
    (u : ℕ → ℕ) (hu : Tendsto u atTop atTop)
    (hθ : Tendsto (θ ∘ u) atTop (𝓝 x)) (hc : ContinuousAt g x)
    (hz : Tendsto (fun n => ‖g (θ n)‖^2) atTop (𝓝 0)) :
    g x = 0 := by
  have hl : Tendsto (fun n => ‖g (θ (u n))‖^2) atTop (𝓝 (‖g x‖^2)) :=
    ((hc.tendsto.comp hθ).norm).pow 2
  have hzero : Tendsto (fun n => ‖g (θ (u n))‖^2) atTop (𝓝 0) := hz.comp hu
  have h : ‖g x‖^2 = 0 := tendsto_nhds_unique hl hzero
  have h' : ‖g x‖ = 0 := by nlinarith
  exact norm_eq_zero.mp h'


end Training
end
end LTIntRelease.LTInt.P04
