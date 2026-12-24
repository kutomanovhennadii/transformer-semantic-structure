/- Helper lemmas of Theorem 550, items 2 and 3, and of Theorems 552 and 555: gradient steps in a positive definite
metric. A displacement that makes an acute angle with the antigradient is a gradient step in a suitable metric, and
strict inequalities that hold after the steps hold for open sets of initial parameters and metrics. -/
import LTIntRelease.Chapter05.Section09.Lemmas.Profile

namespace LTIntRelease.LTInt.Ch5
open scoped InnerProductSpace Topology
open Finset LTIntRelease.LTInt.Ch1
open LTIntRelease.LTabs.A11.ParameterProfile
noncomputable section

/-! ### Steps in a metric -/

section Metric
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A positive definite step matrix on the space of all parameters. -/
def IsStepMetric (P : E →L[ℝ] E) : Prop :=
  (∀ x y, ⟪P x, y⟫_ℝ = ⟪x, P y⟫_ℝ) ∧ ∀ x, x ≠ 0 → 0 < ⟪P x, x⟫_ℝ

/-- The parameters after `n` joint gradient steps `θ ↦ θ - P ∇R(θ)` with the step matrix `P`. -/
def gradSteps [CompleteSpace E] (R : E → ℝ) (P : E →L[ℝ] E) (n : ℕ) (θ : E) : E :=
  (fun θ => θ - P (gradient R θ))^[n] θ

theorem exists_metric {g v : E} (h : 0 < ⟪g, v⟫_ℝ) : ∃ P : E →L[ℝ] E, IsStepMetric P ∧ P g = v := by
  have hg : g ≠ 0 := fun h0 => by
    rw [h0, inner_zero_left] at h
    exact lt_irrefl _ h
  have hn : 0 < ‖g‖ ^ 2 := by
    have := norm_pos_iff.2 hg
    positivity
  obtain ⟨c, hc⟩ : ∃ c, c = ⟪g, v⟫_ℝ := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = ‖g‖ ^ 2 := ⟨_, rfl⟩
  rw [← hc] at h
  rw [← hb] at hn
  obtain ⟨P, hP⟩ : ∃ P : E →L[ℝ] E, P = ContinuousLinearMap.id ℝ E - b⁻¹ • (innerSL ℝ g).smulRight g +
    c⁻¹ • (innerSL ℝ v).smulRight v := ⟨_, rfl⟩
  have hPx : ∀ x, P x = x - b⁻¹ • (⟪g, x⟫_ℝ • g) + c⁻¹ • (⟪v, x⟫_ℝ • v) := fun x => by
    rw [hP]
    rfl
  have hin : ∀ x y, ⟪P x, y⟫_ℝ =
      ⟪x, y⟫_ℝ - b⁻¹ * (⟪g, x⟫_ℝ * ⟪g, y⟫_ℝ) + c⁻¹ * (⟪v, x⟫_ℝ * ⟪v, y⟫_ℝ) := fun x y => by
    rw [hPx, inner_add_left, inner_sub_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_smul_left]
  refine ⟨P, ⟨fun x y => ?_, fun x hx => ?_⟩, ?_⟩
  · rw [real_inner_comm (P y) x, hin, hin, real_inner_comm x y]
    ring
  · rw [hin, real_inner_self_eq_norm_sq]
    have h1 : ‖x - (b⁻¹ * ⟪g, x⟫_ℝ) • g‖ ^ 2 = ‖x‖ ^ 2 - b⁻¹ * (⟪g, x⟫_ℝ * ⟪g, x⟫_ℝ) := by
      rw [norm_sub_sq_real, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, ← hb, real_inner_smul_right,
        real_inner_comm g x]
      field_simp
      ring
    rw [← h1]
    have h2 : 0 ≤ c⁻¹ * (⟪v, x⟫_ℝ * ⟪v, x⟫_ℝ) := mul_nonneg (inv_pos.2 h).le (mul_self_nonneg _)
    rcases (sq_nonneg ‖x - (b⁻¹ * ⟪g, x⟫_ℝ) • g‖).eq_or_lt with h3 | h3
    · have h4 : x = (b⁻¹ * ⟪g, x⟫_ℝ) • g :=
        sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h3.symm))
      obtain ⟨s, hs⟩ : ∃ s, s = b⁻¹ * ⟪g, x⟫_ℝ := ⟨_, rfl⟩
      rw [← hs] at h4
      have hs0 : s ≠ 0 := fun h0 => hx (by rw [h4, h0, zero_smul])
      have h5 : ⟪v, x⟫_ℝ = s * c := by rw [h4, real_inner_smul_right, hc, real_inner_comm]
      rw [← h3, h5, zero_add]
      have : 0 < s * c * (s * c) := mul_self_pos.2 (mul_ne_zero hs0 h.ne')
      exact mul_pos (inv_pos.2 h) this
    · linarith
  · rw [hPx, real_inner_self_eq_norm_sq, ← hb, real_inner_comm, ← hc, smul_smul, smul_smul,
      inv_mul_cancel₀ hn.ne', inv_mul_cancel₀ h.ne', one_smul, one_smul, sub_self, zero_add]

/-- One step in a suitable metric leads to the given point, and the open conditions at this point hold after the
step for open sets of initial parameters and step matrices. -/
theorem step_to [FiniteDimensional ℝ E] {R : E → ℝ} (hR : ContDiff ℝ 2 R) {x y : E}
    (h : 0 < ⟪gradient R x, x - y⟫_ℝ) :
    ∃ P : E →L[ℝ] E, IsStepMetric P ∧ gradSteps R P 1 x = y ∧
      ∀ S : Set (E × E), IsOpen S → (x, y) ∈ S → ∃ (𝒰 : Set E) (𝒲 : Set (E →L[ℝ] E)),
        IsOpen 𝒰 ∧ IsOpen 𝒲 ∧ x ∈ 𝒰 ∧ P ∈ 𝒲 ∧ ∀ θ ∈ 𝒰, ∀ P' ∈ 𝒲, (θ, gradSteps R P' 1 θ) ∈ S := by
  obtain ⟨P, hP, hPg⟩ := exists_metric h
  have e : gradSteps R P 1 x = y := by
    show x - P (gradient R x) = y
    rw [hPg, sub_sub_cancel]
  refine ⟨P, hP, e, fun S hS hy => ?_⟩
  have hc : Continuous fun z : E × (E →L[ℝ] E) => (z.1, z.1 - z.2 (gradient R z.1)) :=
    continuous_fst.prodMk (continuous_fst.sub
      (continuous_snd.clm_apply ((gradient_contDiff hR).continuous.comp continuous_fst)))
  obtain ⟨𝒰, 𝒲, h1, h2, h3, h4, h5⟩ := isOpen_prod_iff.1 (hS.preimage hc) x P (by
    show (x, x - P (gradient R x)) ∈ S
    rw [show x - P (gradient R x) = y from e]
    exact hy)
  exact ⟨𝒰, 𝒲, h1, h2, h3, h4, fun θ hθ P' hP' => h5 (Set.mk_mem_prod hθ hP')⟩

/-- The same with all coordinates changed by the step: the conditions `S₀` at the start and `S` after the step hold
for open sets of initial parameters and step matrices. -/
theorem step_open {ι : Type*} [Fintype ι] {R : EuclideanSpace ℝ ι → ℝ} (hR : ContDiff ℝ 2 R)
    {x y : EuclideanSpace ℝ ι} (h : 0 < ⟪gradient R x, x - y⟫_ℝ) {S₀ S : Set (EuclideanSpace ℝ ι)}
    (hS₀ : IsOpen S₀) (hx : x ∈ S₀) (hS : IsOpen S) (hy : y ∈ S) :
    ∃ (P : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) (𝒰 : Set (EuclideanSpace ℝ ι))
      (𝒲 : Set (EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)), IsStepMetric P ∧ IsOpen 𝒰 ∧ IsOpen 𝒲 ∧ x ∈ 𝒰 ∧
      P ∈ 𝒲 ∧ ∀ θ ∈ 𝒰, ∀ P' ∈ 𝒲, θ ∈ S₀ ∧ gradSteps R P' 1 θ ∈ S ∧ ∀ s, gradSteps R P' 1 θ s ≠ θ s := by
  classical
  obtain ⟨v, hv⟩ : ∃ v : EuclideanSpace ℝ ι, ∀ s, v s = if y s = x s then 1 else 0 :=
    ⟨(WithLp.equiv 2 (ι → ℝ)).symm fun s => if y s = x s then 1 else 0, fun s => rfl⟩
  have hc : Continuous fun t : ℝ => y + t • v := continuous_const.add (continuous_id.smul continuous_const)
  have h0 : y + (0 : ℝ) • v = y := by rw [zero_smul, add_zero]
  have h1 : (fun t : ℝ => y + t • v) ⁻¹' S ∈ 𝓝 (0 : ℝ) := (hS.preimage hc).mem_nhds (by
    show y + (0 : ℝ) • v ∈ S
    rwa [h0])
  have h2 : {t : ℝ | 0 < ⟪gradient R x, x - (y + t • v)⟫_ℝ} ∈ 𝓝 (0 : ℝ) :=
    (isOpen_lt continuous_const (continuous_const.inner (continuous_const.sub hc))).mem_nhds (by
      show 0 < ⟪gradient R x, x - (y + (0 : ℝ) • v)⟫_ℝ
      rwa [h0])
  obtain ⟨r, hr, hr'⟩ := Metric.mem_nhds_iff.1 (Filter.inter_mem h1 h2)
  obtain ⟨h3, h4⟩ := hr' (show r / 2 ∈ Metric.ball (0 : ℝ) r by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos (half_pos hr)]
    exact half_lt_self hr)
  have h5 : ∀ s, (y + (r / 2) • v) s ≠ x s := fun s => by
    show y s + r / 2 * v s ≠ x s
    rw [hv]
    by_cases hs : y s = x s
    · rw [if_pos hs, hs, mul_one]
      exact fun h' => (half_pos hr).ne' (by linarith)
    · rwa [if_neg hs, mul_zero, add_zero]
  obtain ⟨P, hP, -, hPS⟩ := step_to hR h4
  have hco : ∀ s, Continuous fun z : EuclideanSpace ℝ ι => z s := fun s =>
    (EuclideanSpace.proj (𝕜 := ℝ) s).continuous
  have hne : IsOpen {z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι | ∀ s, z.2 s ≠ z.1 s} := by
    rw [Set.setOf_forall]
    exact isOpen_iInter_of_finite fun s =>
      isOpen_ne_fun ((hco s).comp continuous_snd) ((hco s).comp continuous_fst)
  obtain ⟨𝒰, 𝒲, k1, k2, k3, k4, k5⟩ := hPS _
    (((hS₀.preimage continuous_fst).inter (hS.preimage continuous_snd)).inter hne) ⟨⟨hx, h3⟩, h5⟩
  exact ⟨P, 𝒰, 𝒲, hP, k1, k2, k3, k4, fun θ hθ P' hP' =>
    ⟨(k5 θ hθ P' hP').1.1, (k5 θ hθ P' hP').1.2, (k5 θ hθ P' hP').2⟩⟩

end Metric

/-! ### The logarithmic loss near zero logits -/

section Zero
variable {O : Type*} [Fintype O] [Nonempty O]

/-- The logits `t f(t)` leave zero with the velocity `f(0)`. -/
theorem nll_deriv (f : O → ℝ → ℝ) (hf : ∀ b, DifferentiableAt ℝ (f b) 0) (o : O) :
    HasDerivAt (fun t => -Real.log (softmax (fun b => t * f b t) o))
      ((∑ b, f b 0) / Fintype.card O - f o 0) 0 := by
  have h : ∀ b, HasDerivAt (fun t => t * f b t) (f b 0) 0 := fun b => by
    simpa using (hasDerivAt_id' (0 : ℝ)).mul (hf b).hasDerivAt
  have e : (fun t => -Real.log (softmax (fun b => t * f b t) o)) =
      fun t => Real.log (∑ b, Real.exp (t * f b t)) - t * f o t := by
    funext t
    rw [natcanc_log_softmax]
    ring
  have h1 : HasDerivAt (fun t => ∑ b, Real.exp (t * f b t)) (∑ b, Real.exp (0 * f b 0) * f b 0) 0 :=
    HasDerivAt.sum fun b _ => (h b).exp
  rw [e]
  refine ((h1.log (natcanc_Z_pos fun b => 0 * f b 0).ne').sub (h o)).congr_deriv ?_
  simp only [zero_mul, Real.exp_zero, one_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]

/-- The first-order change of the loss is at most the total one. -/
theorem nll_convex (l : O → ℝ) (o : O) : (∑ b, l b) / Fintype.card O - l o ≤
    -Real.log (softmax l o) - Real.log (Fintype.card O) := by
  have hn : (0 : ℝ) < Fintype.card O := Nat.cast_pos.2 Fintype.card_pos
  obtain ⟨a, ha⟩ : ∃ a, a = (∑ b, l b) / Fintype.card O := ⟨_, rfl⟩
  have h1 : Fintype.card O * Real.exp a ≤ ∑ b, Real.exp (l b) := by
    have h2 : (Fintype.card O : ℝ) ≤ ∑ b, Real.exp (l b - a) := by
      calc (Fintype.card O : ℝ) = ∑ b, (l b - a + 1) := by
            rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.sum_const,
              Finset.card_univ, nsmul_eq_mul, nsmul_eq_mul, ha, mul_div_cancel₀ _ hn.ne']
            ring
        _ ≤ _ := Finset.sum_le_sum fun b _ => Real.add_one_le_exp _
    calc Fintype.card O * Real.exp a ≤ (∑ b, Real.exp (l b - a)) * Real.exp a :=
          mul_le_mul_of_nonneg_right h2 (Real.exp_pos a).le
      _ = ∑ b, Real.exp (l b) := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun b _ => by rw [← Real.exp_add, sub_add_cancel]
  have h3 := Real.log_le_log (mul_pos hn (Real.exp_pos a)) h1
  rw [Real.log_mul hn.ne' (Real.exp_pos a).ne', Real.log_exp] at h3
  rw [natcanc_log_softmax, ← ha]
  linarith

end Zero

/-! ### The direction of descent from the zero output matrix -/

section Descent
variable {A O : Type} [Fintype A] [Fintype O] [Nonempty O] {d L : ℕ} {w : Fin L → ℕ}

/-- A natural loss of the transformer: a sum of logarithmic losses over the rows `(p i, o i)` with nonnegative
weights and a constant background. -/
def IsNaturalLoss (ε : ℝ) (R : ParSpace A O d L w → ℝ) {ι : Type} [Fintype ι] (c : ι → ℝ) (p : ι → List A)
    (o : ι → O) : Prop :=
  (∀ i, 0 ≤ c i) ∧ ∃ K : ℝ, ∀ θ, R θ =
    K + ∑ i, c i * -Real.log (softmax ((transformer ε (asTheta θ)).response (p i)) (o i))

theorem nll_contDiff {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {n : WithTop ℕ∞} {l : F → O → ℝ}
    (hl : ∀ o, ContDiff ℝ n fun y => l y o) (o : O) : ContDiff ℝ n fun y => softmax (l y) o :=
  (hl o).exp.div (ContDiff.sum fun b _ => (hl b).exp) fun y => (natcanc_Z_pos _).ne'

theorem IsNaturalLoss.contDiff {ε : ℝ} (hε : 0 < ε) {R : ParSpace A O d L w → ℝ} {ι : Type} [Fintype ι]
    {c : ι → ℝ} {p : ι → List A} {o : ι → O} (hR : IsNaturalLoss ε R c p o) {n : WithTop ℕ∞} : ContDiff ℝ n R := by
  classical
  obtain ⟨-, K, hK⟩ := hR
  rw [show R = _ from funext hK]
  exact contDiff_const.add (ContDiff.sum fun i _ => contDiff_const.mul
    ((nll_contDiff (fun b => response_contDiff hε coord_contDiff (p i) b) (o i)).log
      fun θ => (natcanc_softmax_pos _ _).ne').neg)

/-- From the zero output matrix the displacement to `(θ₁, U)` is a direction of descent if the output matrix `U`
reduces the loss already at the initial internal weights. -/
theorem descent_direction {ε : ℝ} (hε : 0 < ε) {R : ParSpace A O d L w → ℝ} {ι : Type} [Fintype ι] {c : ι → ℝ}
    {p : ι → List A} {o : ι → O} (hR : IsNaturalLoss ε R c p o) (θ₀ θ₁ : Theta A O d L w)
    (U : O → Fin (d + 1) → ℝ)
    (hlt : ∑ i, c i * -Real.log (softmax ((transformer ε (withOutput θ₀ U)).response (p i)) (o i)) <
      ∑ i, c i * Real.log (Fintype.card O)) :
    0 < ⟪gradient R (toPar (withOutput θ₀ 0)), toPar (withOutput θ₀ 0) - toPar (withOutput θ₁ U)⟫_ℝ := by
  have hdiff : Differentiable ℝ R := (hR.contDiff hε (n := 1)).differentiable le_rfl
  obtain ⟨hc, K, hK⟩ := hR
  obtain ⟨x, hx⟩ : ∃ x : ParSpace A O d L w, x = toPar (withOutput θ₀ 0) := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v : ParSpace A O d L w, v = toPar (withOutput θ₁ U) - x := ⟨_, rfl⟩
  obtain ⟨Θ, hΘ⟩ : ∃ Θ : ℝ → Theta A O d L w, Θ = fun t s => θ₀ s + t * (θ₁ s - θ₀ s) := ⟨_, rfl⟩
  have e1 : ∀ t : ℝ, asTheta (x + t • v) = withOutput (Θ t) (t • U) := by
    intro t
    rw [hv, hx, hΘ]
    funext z
    rcases z with z | z | z
    · rfl
    · show (0 : ℝ) + t * (U z.1 z.2 - 0) = t * U z.1 z.2
      ring
    · rfl
  have e2 : ∀ (t : ℝ) q b, (transformer ε (asTheta (x + t • v))).response q b =
      t * (transformer ε (withOutput (Θ t) U)).response q b := by
    intro t q b
    rw [e1, response_withOutput, response_withOutput, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => mul_assoc _ _ _
  have hs : ∀ s, ContDiff ℝ 1 fun t : ℝ => withOutput (Θ t) U s := by
    intro s
    have h1 : ∀ s, ContDiff ℝ 1 fun t : ℝ => Θ t s := fun s => by
      rw [hΘ]
      exact contDiff_const.add (contDiff_id.mul contDiff_const)
    rcases s with s | s | s
    · exact h1 (.inl s)
    · exact contDiff_const
    · exact h1 (.inr (.inr s))
  have hf : ∀ q b, DifferentiableAt ℝ (fun t : ℝ => (transformer ε (withOutput (Θ t) U)).response q b) 0 :=
    fun q b => (response_contDiff hε hs q b).differentiable le_rfl 0
  have h0 : withOutput (Θ 0) U = withOutput θ₀ U := by
    have : Θ 0 = θ₀ := by
      rw [hΘ]
      funext s
      show θ₀ s + 0 * (θ₁ s - θ₀ s) = θ₀ s
      ring
    rw [this]
  have h1 := line_first hdiff x v 0
  rw [zero_smul, add_zero] at h1
  have h2 : HasDerivAt (fun t : ℝ => R (x + t • v)) (∑ i, c i *
      ((∑ b, (transformer ε (withOutput (Θ 0) U)).response (p i) b) / Fintype.card O -
        (transformer ε (withOutput (Θ 0) U)).response (p i) (o i))) 0 := by
    have e : (fun t : ℝ => R (x + t • v)) = fun t => K + ∑ i, c i * -Real.log (softmax
        (fun b => t * (transformer ε (withOutput (Θ t) U)).response (p i) b) (o i)) := by
      funext t
      rw [hK]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [show (transformer ε (asTheta (x + t • v))).response (p i) = _ from funext (e2 t (p i))]
    rw [e]
    exact (HasDerivAt.sum fun i _ => (nll_deriv
      (fun b t => (transformer ε (withOutput (Θ t) U)).response (p i) b) (hf (p i)) (o i)).const_mul
        (c i)).const_add K
  have h3 := h1.unique h2
  rw [h0] at h3
  have h4 : ⟪gradient R x, v⟫_ℝ < 0 := by
    rw [h3]
    have h5 : ∀ i, (∑ b, (transformer ε (withOutput θ₀ U)).response (p i) b) / Fintype.card O -
        (transformer ε (withOutput θ₀ U)).response (p i) (o i) ≤
        -Real.log (softmax ((transformer ε (withOutput θ₀ U)).response (p i)) (o i)) -
          Real.log (Fintype.card O) := fun i => nll_convex _ _
    have h6 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => mul_le_mul_of_nonneg_left (h5 i) (hc i)
    have h7 : ∑ i, c i * (-Real.log (softmax ((transformer ε (withOutput θ₀ U)).response (p i)) (o i)) -
        Real.log (Fintype.card O)) = ∑ i, c i *
          -Real.log (softmax ((transformer ε (withOutput θ₀ U)).response (p i)) (o i)) -
            ∑ i, c i * Real.log (Fintype.card O) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => mul_sub _ _ _
    linarith
  rw [← hx, show x - toPar (withOutput θ₁ U) = -v by rw [hv, neg_sub], inner_neg_right]
  linarith

end Descent

end
end LTIntRelease.LTInt.Ch5
