/- Auxiliary lemmas for the proofs of Section 8.11 of the paper. They are not statements of the paper;
the statements are in `Section11.lean`. -/
import LTIntRelease.Chapter08.Section11.Definitions

namespace LTIntRelease.LTInt.Ch8
open Finset P04 Ch5 Filter Topology MeasureTheory
noncomputable section
universe u v w

/-! ### Theorem 788. Differential condition for the decrease of the defect -/

variable {Ω : Type u} [Fintype Ω] {A : Type u} [Fintype A] [DecidableEq A]
  {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The estimates at the smooth steps and the losses at the changes of route give the directed
estimate for the trajectory without its beginning of `t₀` steps. -/
theorem directed_of_routes {C : TrialCatalog.{u}} {Θ : Type v} (X : CatalogExecution C Θ)
    (W : ℕ → C.History → ExecutionWays.{w}) (θ : ℕ → Θ) (I : Set ℕ) (t₀ : ℕ) (a : ℝ)
    (r j : ℕ → ℝ) (ha : 0 < a) (hr : ∀ t, 0 ≤ r t) (hrs : Summable r)
    (hstep : ∀ t ∈ I, a * savingError X W θ t - r t ≤
      X.complement (θ (t + 1)) - X.complement (θ t))
    (hj : RouteLosses X W θ I t₀ a j) :
    DirectedDecrease X (fun t => W (t + t₀)) (fun t => θ (t + t₀)) a
      (fun t => routedRemainder I r j (t + t₀)) := by
  have hnn : ∀ t, 0 ≤ routedRemainder I r j t := fun t => by
    unfold routedRemainder
    split_ifs
    · exact hr t
    · exact hj.nonneg t
  have hle : ∀ t, routedRemainder I r j t ≤ r t + j t := fun t => by
    unfold routedRemainder
    split_ifs
    · linarith [hj.nonneg t]
    · linarith [hr t]
  have hsum : Summable (routedRemainder I r j) :=
    Summable.of_nonneg_of_le hnn hle (hrs.add hj.summable)
  refine ⟨ha, fun t => hnn _, (summable_nat_add_iff t₀).2 hsum, fun t => ?_⟩
  show a * savingError X W θ (t + t₀) - routedRemainder I r j (t + t₀) ≤
    X.complement (θ (t + 1 + t₀)) - X.complement (θ (t + t₀))
  have e : t + 1 + t₀ = t + t₀ + 1 := by omega
  rw [e]
  by_cases h : t + t₀ ∈ I
  · have h1 := hstep _ h
    unfold routedRemainder
    rw [if_pos h]
    exact h1
  · have h1 := hj.step _ (Nat.le_add_left t₀ t) h
    unfold CatalogExecution.defect at h1
    unfold routedRemainder
    rw [if_neg h]
    linarith

section Adjoint
variable {L : PredictionSetting Ω A E} {C : TrialCatalog.{u}} {X : CatalogExecution C E}
  [∀ i, CompleteSpace (X.Port i)] {θ : ℕ → E} {I : Set ℕ}
open ContinuousLinearMap (adjoint)

/-- A natural prefix has positive probability. -/
theorem gradeq_Xi_pos (L₁ : PredictionSetting Ω A E) {x : List A} (hx : x ∈ L₁.Ξ) :
    0 < L₁.P x := by
  unfold PredictionSetting.Ξ at hx
  exact (Finset.mem_filter.mp hx).2.1

/-- The probabilities of the next symbol after a natural prefix sum to one. -/
theorem gradeq_p_sum (L₁ : PredictionSetting Ω A E) {x : List A} (hx : x ∈ L₁.Ξ) :
    ∑ a, L₁.p x a = 1 := by
  classical
  unfold PredictionSetting.Ξ at hx
  have hx' : 0 < L₁.P x ∧ L₁.eos ∉ x := (Finset.mem_filter.mp hx).2
  have hs := P01R.cylP_sum_next L₁.μ L₁.Y L₁.eos
    (fun ω => by obtain ⟨w, hw, _⟩ := L₁.text_end ω; exact ⟨w, hw⟩) x hx'.2
  unfold PredictionSetting.p
  rw [← Finset.sum_div]
  show (∑ a, P01R.cylP L₁.μ L₁.Y (x ++ [a])) / P01R.cylP L₁.μ L₁.Y x = 1
  rw [← hs]
  exact div_self hx'.1.ne'

/-- The derivative of the log-sum-exp of the coordinates minus one coordinate. -/
theorem gradeq_lse_hasFDerivAt {ι : Type*} [Fintype ι] [Nonempty ι] {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (ℓ : ι → F → ℝ) (ℓ' : ι → F →L[ℝ] ℝ) (θ₁ : F)
    (h : ∀ a, HasFDerivAt (ℓ a) (ℓ' a) θ₁) (a : ι) :
    HasFDerivAt (fun z => Real.log (∑ b, Real.exp (ℓ b z)) - ℓ a z)
      ((∑ b, (Real.exp (ℓ b θ₁) / ∑ c, Real.exp (ℓ c θ₁)) • ℓ' b) - ℓ' a) θ₁ := by
  have hs : HasFDerivAt (fun z => ∑ b, Real.exp (ℓ b z)) (∑ b, Real.exp (ℓ b θ₁) • ℓ' b) θ₁ :=
    HasFDerivAt.sum (fun b _ => (h b).exp)
  have hpos : (∑ b, Real.exp (ℓ b θ₁)) ≠ 0 :=
    (Finset.sum_pos (fun b _ => Real.exp_pos _) Finset.univ_nonempty).ne'
  have h2 := (hs.log hpos).sub (h a)
  convert h2 using 1
  rw [Finset.smul_sum]
  congr 1
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [smul_smul, div_eq_inv_mul]

/-- The derivative of the logarithmic loss of a softmax coordinate. -/
theorem gradeq_loss_hasFDerivAt {ι : Type*} [Fintype ι] [Nonempty ι] {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (ℓ : ι → F → ℝ) (ℓ' : ι → F →L[ℝ] ℝ)
    (q : ι → F → ℝ) (θ₁ : F) (h : ∀ a, HasFDerivAt (ℓ a) (ℓ' a) θ₁)
    (hq : ∀ᶠ z in 𝓝 θ₁, ∀ a, q a z = Real.exp (ℓ a z) / ∑ b, Real.exp (ℓ b z)) (a : ι) :
    HasFDerivAt (fun z => -Real.log (q a z)) ((∑ b, q b θ₁ • ℓ' b) - ℓ' a) θ₁ := by
  have h1 := gradeq_lse_hasFDerivAt ℓ ℓ' θ₁ h a
  have hpos : ∀ z, 0 < ∑ b, Real.exp (ℓ b z) := fun z =>
    Finset.sum_pos (fun b _ => Real.exp_pos _) Finset.univ_nonempty
  have h2 : (fun z => -Real.log (q a z)) =ᶠ[𝓝 θ₁]
      fun z => Real.log (∑ b, Real.exp (ℓ b z)) - ℓ a z := by
    filter_upwards [hq] with z hz
    rw [hz a, Real.log_div (Real.exp_pos _).ne' (hpos z).ne', Real.log_exp]
    ring
  have h3 := h1.congr_of_eventuallyEq h2
  have hqθ : ∀ b, q b θ₁ = Real.exp (ℓ b θ₁) / ∑ c, Real.exp (ℓ c θ₁) :=
    fun b => hq.self_of_nhds b
  have : (∑ b, q b θ₁ • ℓ' b) = ∑ b, (Real.exp (ℓ b θ₁) / ∑ c, Real.exp (ℓ c θ₁)) • ℓ' b :=
    Finset.sum_congr rfl fun b _ => by rw [hqθ b]
  rw [this]
  exact h3

/-- The arithmetic of a single row in the gradient identity. -/
theorem gradeq_row_arith {ι : Type*} [Fintype ι] (s : ℝ) (hs : 0 < s) (p q m : ι → ℝ)
    (hp : ∑ a, p a = 1) :
    s ^ 2 * ∑ a, p a * ((∑ b, q b * (s⁻¹ * m b)) - s⁻¹ * m a) =
      ∑ a, m a * (s * (q a - p a)) := by
  obtain ⟨X₀, hX⟩ : ∃ X₀, X₀ = ∑ b, q b * (s⁻¹ * m b) := ⟨_, rfl⟩
  rw [← hX]
  have hX' : X₀ = s⁻¹ * ∑ b, q b * m b := by
    rw [hX, Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => by ring
  have h1 : ∑ a, p a * (X₀ - s⁻¹ * m a) = X₀ - s⁻¹ * ∑ a, p a * m a := by
    have : ∀ a, p a * (X₀ - s⁻¹ * m a) = p a * X₀ - s⁻¹ * (p a * m a) := fun a => by ring
    simp_rw [this]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hp, one_mul, ← Finset.mul_sum]
  have h2 : ∑ a, m a * (s * (q a - p a)) = s * (∑ a, q a * m a) - s * ∑ a, p a * m a := by
    have : ∀ a, m a * (s * (q a - p a)) = s * (q a * m a) - s * (p a * m a) := fun a => by ring
    simp_rw [this]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  rw [h1, h2, hX']
  field_simp
  ring

/-- The value of the derivative of a natural logit. -/
theorem gradeq_dlogit_apply (L₁ : PredictionSetting Ω A E) (t : E →L[ℝ] NaturalSpace L₁)
    (x : L₁.Ξ) (a : A) (v : E) :
    gradeq_dlogit L₁ t x a v = (Real.sqrt (L₁.P x.1))⁻¹ * (t v) x a := rfl

/-- Each natural logit is differentiable when the table of the weighted logits is. -/
theorem gradeq_logit_hasFDerivAt (L₁ : PredictionSetting Ω A E)
    (logit : E → L₁.Ξ → A → ℝ) (t : E →L[ℝ] NaturalSpace L₁) (θ₁ : E)
    (hA : HasFDerivAt (logitTable L₁ logit) t θ₁) (x : L₁.Ξ) (a : A) :
    HasFDerivAt (fun z => logit z x a) (gradeq_dlogit L₁ t x a) θ₁ := by
  have hP : 0 < L₁.P x.1 := gradeq_Xi_pos L₁ x.2
  have hs : Real.sqrt (L₁.P x.1) ≠ 0 := (Real.sqrt_pos.2 hP).ne'
  have hc : HasFDerivAt (fun z => (logitTable L₁ logit z) x a)
      (((EuclideanSpace.proj a).comp
        (PiLp.proj 2 (fun _ : L₁.Ξ => EuclideanSpace ℝ A) x)).comp t) θ₁ :=
    ((EuclideanSpace.proj a).comp
      (PiLp.proj 2 (fun _ : L₁.Ξ => EuclideanSpace ℝ A) x)).hasFDerivAt.comp θ₁ hA
  have h2 := hc.const_mul (Real.sqrt (L₁.P x.1))⁻¹
  convert h2 using 1
  funext z
  show logit z x a = (Real.sqrt (L₁.P x.1))⁻¹ * (Real.sqrt (L₁.P x.1) * logit z x a)
  field_simp

/-- The derivative of the expected risk through the logits. -/
theorem gradeq_risk_hasFDerivAt (L₁ : PredictionSetting Ω A E)
    (logit : E → L₁.Ξ → A → ℝ)
    (hsoft : ∀ z ∈ L₁.Θ, ∀ (x : L₁.Ξ) a,
      L₁.q z x.1 a = Real.exp (logit z x a) / ∑ b, Real.exp (logit z x b))
    (t : E →L[ℝ] NaturalSpace L₁) (θ₁ : E) (hθ₁ : θ₁ ∈ L₁.Θ)
    (hA : HasFDerivAt (logitTable L₁ logit) t θ₁) :
    HasFDerivAt L₁.R (∑ x : L₁.Ξ, L₁.P x.1 • ∑ a, L₁.p x.1 a •
      ((∑ b, L₁.q θ₁ x.1 b • gradeq_dlogit L₁ t x b) - gradeq_dlogit L₁ t x a)) θ₁ := by
  haveI : Nonempty A := ⟨L₁.eos⟩
  have hR : L₁.R =ᶠ[𝓝 θ₁]
      fun z => ∑ x : L₁.Ξ, L₁.P x.1 * ∑ a, L₁.p x.1 a * -Real.log (L₁.q z x.1 a) := by
    filter_upwards [L₁.Θ_open.mem_nhds hθ₁] with z hz
    rw [(risk_over_prefixes L₁ z hz).1]
    exact (Finset.sum_coe_sort L₁.Ξ
      (fun x => L₁.P x * ∑ a, L₁.p x a * -Real.log (L₁.q z x a))).symm
  refine HasFDerivAt.congr_of_eventuallyEq ?_ hR
  refine HasFDerivAt.sum (fun x _ => ?_)
  have hq : ∀ᶠ z in 𝓝 θ₁, ∀ a, L₁.q z x.1 a =
      Real.exp (logit z x a) / ∑ b, Real.exp (logit z x b) := by
    filter_upwards [L₁.Θ_open.mem_nhds hθ₁] with z hz a using hsoft z hz x a
  have hl : ∀ a, HasFDerivAt (fun z => logit z x a) (gradeq_dlogit L₁ t x a) θ₁ := fun a =>
    gradeq_logit_hasFDerivAt L₁ logit t θ₁ hA x a
  have hloss := fun a => gradeq_loss_hasFDerivAt (fun a z => logit z x a)
    (fun a => gradeq_dlogit L₁ t x a) (fun a z => L₁.q z x.1 a) θ₁ hl hq a
  exact (HasFDerivAt.sum (fun a _ => (hloss a).const_mul (L₁.p x.1 a))).const_mul (L₁.P x.1)

/-- The gradient of the risk is `A* z`. -/
theorem gradeq_main (L₁ : PredictionSetting Ω A E)
    (logit : E → L₁.Ξ → A → ℝ)
    (hsoft : ∀ z ∈ L₁.Θ, ∀ (x : L₁.Ξ) a,
      L₁.q z x.1 a = Real.exp (logit z x a) / ∑ b, Real.exp (logit z x b))
    (t : E →L[ℝ] NaturalSpace L₁) (θ₁ : E) (hθ₁ : θ₁ ∈ L₁.Θ)
    (hA : HasFDerivAt (logitTable L₁ logit) t θ₁) :
    gradient L₁.R θ₁ = ContinuousLinearMap.adjoint t (naturalError L₁ θ₁) := by
  have hd := gradeq_risk_hasFDerivAt L₁ logit hsoft t θ₁ hθ₁ hA
  have hg : HasGradientAt L₁.R (ContinuousLinearMap.adjoint t (naturalError L₁ θ₁)) θ₁ := by
    rw [hasGradientAt_iff_hasFDerivAt]
    convert hd using 1
    ext v
    rw [InnerProductSpace.toDual_apply, ContinuousLinearMap.adjoint_inner_left]
    simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.sub_apply, smul_eq_mul, gradeq_dlogit_apply]
    have hin : @inner ℝ (NaturalSpace L₁) _ (naturalError L₁ θ₁) (t v) =
        ∑ x : L₁.Ξ, ∑ a, (t v) x a * (Real.sqrt (L₁.P x.1) * (L₁.q θ₁ x.1 a - L₁.p x.1 a)) := by
      simp [PiLp.inner_apply, naturalError]
    rw [hin]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hP : 0 < L₁.P x.1 := gradeq_Xi_pos L₁ x.2
    have hs : 0 < Real.sqrt (L₁.P x.1) := Real.sqrt_pos.2 hP
    have := gradeq_row_arith (Real.sqrt (L₁.P x.1)) hs (L₁.p x.1) (L₁.q θ₁ x.1)
      (fun a => (t v) x a) (gradeq_p_sum L₁ x.2)
    rw [Real.sq_sqrt hP.le] at this
    exact this.symm
  exact hg.gradient

/-- The equality `g = ∇R = A* z` that follows from Lemma 451. -/
theorem TrialGeometry.gradient_eq (g : TrialGeometry L X θ I) (t : ℕ) (ht : t ∈ I)
    (hθ : θ t ∈ L.Θ) :
    gradient L.R (θ t) = adjoint (g.Az t) (naturalError L (θ t)) := by
  exact gradeq_main L g.logit g.softmax (g.Az t) (θ t) hθ (g.hAz t ht)

/-- The saving at execution is nonnegative. -/
theorem diffcond_saving_nonneg (W₁ : ExecutionWays.{w}) : 0 ≤ W₁.saving := by
  unfold ExecutionWays.saving
  split_ifs
  · exact le_max_right _ _
  · exact le_rfl

/-- The weighted blocks of the vector of discrepancies are the weighted error of the catalog. -/
theorem diffcond_wb_Y {C₁ : TrialCatalog.{u}} {Θ : Type v} (X₁ : CatalogExecution C₁ Θ)
    (G : C₁.History → ℝ) (θ₁ : Θ) :
    weightedBlocks G (X₁.Y θ₁) = ∑ h, C₁.μ h * G h * X₁.e θ₁ h := by
  unfold weightedBlocks
  refine Finset.sum_congr rfl fun h _ => ?_
  have hh : ∑ j, ‖(X₁.Y θ₁) ⟨h, j⟩‖ ^ 2 = C₁.μ h * X₁.e θ₁ h := by
    unfold CatalogExecution.e
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hw : 0 ≤ C₁.weight ⟨h, j⟩ := (mul_pos (C₁.μ_pos h) (C₁.lam_pos h j)).le
    simp only [CatalogExecution.Y, WithLp.equiv_symm_pi_apply, norm_smul, mul_pow,
      Real.norm_eq_abs, sq_abs, Real.sq_sqrt hw]
    simp only [TrialCatalog.weight]
    ring
  rw [hh]
  ring

end Adjoint

/-! ### Corollary 789. Limiting defect under directed decrease -/

/-- The saving at execution is nonnegative. -/
theorem limiting_saving_nonneg (W : ExecutionWays.{w}) : 0 ≤ W.saving := by
  unfold ExecutionWays.saving
  split_ifs
  · exact le_max_right _ _
  · exact le_rfl

/-- The mean square of the discrepancy of a history is nonnegative. -/
theorem limiting_e_nonneg {C : TrialCatalog.{u}} {Θ : Type v} (X : CatalogExecution C Θ)
    (θ : Θ) (h : C.History) : 0 ≤ X.e θ h :=
  Finset.sum_nonneg fun j _ => mul_nonneg (C.lam_pos h j).le (sq_nonneg _)

/-- The mean square of the discrepancy of a history is at most one. -/
theorem limiting_e_le_one {C : TrialCatalog.{u}} {Θ : Type v} (X : CatalogExecution C Θ)
    (θ : Θ) (h : C.History) : X.e θ h ≤ 1 := by
  calc X.e θ h ≤ ∑ j, C.lam h j := Finset.sum_le_sum fun j _ => by
        have h1 : ‖X.y θ ⟨h, j⟩‖ ≤ 1 :=
          (TrialResult.discrepancy_norm_sq (W := X.Outcome ⟨h, j⟩)
            (E := X.Port ⟨h, j⟩)).2.2.2.2 (X.accounted θ ⟨h, j⟩)
        exact mul_le_of_le_one_right (C.lam_pos h j).le (pow_le_one₀ (norm_nonneg _) h1)
    _ = 1 := C.lam_sum h

/-- The error of the catalog weighted by the saving is nonnegative. -/
theorem limiting_savingError_nonneg {C : TrialCatalog.{u}} {Θ : Type v}
    (X : CatalogExecution C Θ) (W : ℕ → C.History → ExecutionWays.{w}) (θ : ℕ → Θ) (t : ℕ) :
    0 ≤ savingError X W θ t :=
  Finset.sum_nonneg fun h _ => mul_nonneg (mul_nonneg (C.μ_pos h).le
    (limiting_saving_nonneg _)) (limiting_e_nonneg X _ h)

/-- The geometric bound with a summable remainder tends to zero. -/
theorem limiting_conv_tends_zero (β d₀ : ℝ) (r : ℕ → ℝ) (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hd : 0 ≤ d₀) (hr : ∀ n, 0 ≤ r n) (hrs : Summable r) :
    Tendsto (fun t => β ^ t * d₀ + ∑ j ∈ range t, β ^ (t - 1 - j) * r j) atTop (𝓝 0) := by
  refine P07.Asymptotic.contraction_tends_zero
    (fun t => β ^ t * d₀ + ∑ j ∈ range t, β ^ (t - 1 - j) * r j) r β hβ0 hβ1 ?_ hr hrs ?_
  · intro t
    exact add_nonneg (mul_nonneg (pow_nonneg hβ0 _) hd)
      (Finset.sum_nonneg fun j _ => mul_nonneg (pow_nonneg hβ0 _) (hr j))
  · intro n
    refine le_of_eq ?_
    show β ^ (n + 1) * d₀ + ∑ j ∈ range (n + 1), β ^ (n + 1 - 1 - j) * r j =
      β * (β ^ n * d₀ + ∑ j ∈ range n, β ^ (n - 1 - j) * r j) + r n
    rw [Finset.sum_range_succ]
    have hs : ∑ j ∈ range n, β ^ (n + 1 - 1 - j) * r j =
        β * ∑ j ∈ range n, β ^ (n - 1 - j) * r j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj' := Finset.mem_range.mp hj
      have hh : n + 1 - 1 - j = (n - 1 - j) + 1 := by omega
      rw [hh, pow_succ]
      ring
    have hz : n + 1 - 1 - n = 0 := by omega
    rw [hs, hz, pow_zero, one_mul, pow_succ]
    ring

/-- Items 1-6 of Corollary 789 along one trajectory. -/
theorem limiting_defect_trajectory {C : TrialCatalog.{u}} {Θ : Type v}
    (X : CatalogExecution C Θ) (W : ℕ → C.History → ExecutionWays.{w}) (θ : ℕ → Θ) (a : ℝ)
    (r : ℕ → ℝ) (hD : DirectedDecrease X W θ a r) : LimitingConclusions X W θ a r := by
  have ha := hD.a_pos
  have hr := hD.r_nonneg
  have hrs := hD.r_summable
  have hS : ∀ t, 0 ≤ savingError X W θ t := fun t => limiting_savingError_nonneg X W θ t
  have hCle : ∀ t, X.complement (θ t) ≤ 1 := fun t =>
    (CatalogExecution.defect_eq_norm_sq X (θ t)).2.2.2
  have hstep : ∀ n, X.complement (θ (n + 1)) - X.complement (θ n) ≥
      a * savingError X W θ n - r n := fun n => hD.step n
  obtain ⟨cInf, hc⟩ := P07.Asymptotic.directed_composition_converges
    (fun t => X.complement (θ t)) (savingError X W θ) r a ha hCle hS hr hrs hstep
  have hsum : Summable (savingError X W θ) :=
    P07.Asymptotic.directed_summable (fun t => X.complement (θ t)) (savingError X W θ) r a ha hCle
      hS hr hrs hstep
  have hS0 : Tendsto (savingError X W θ) atTop (𝓝 0) := hsum.tendsto_atTop_zero
  have htot : cInf - X.complement (θ 0) ≥ a * ∑' n, savingError X W θ n - ∑' n, r n :=
    P07.Asymptotic.directed_total_gain (fun t => X.complement (θ t)) (savingError X W θ) r a cInf
      hsum hrs hc hstep
  have hcle : cInf ≤ 1 := le_of_tendsto' hc hCle
  have hlim : ∀ h, 0 < liminf (fun t => ((W t h).saving : EReal)) atTop →
      Tendsto (fun t => X.e (θ t) h) atTop (𝓝 0) := by
    intro h hpos
    obtain ⟨g0, hg0a, hg0b⟩ := EReal.lt_iff_exists_real_btwn.mp hpos
    have hg0 : 0 < g0 := by exact_mod_cast hg0a
    have hev : ∀ᶠ t in atTop, (g0 : EReal) < ((W t h).saving : EReal) :=
      Filter.eventually_lt_of_lt_liminf hg0b
    have hev' : ∀ᶠ t in atTop, g0 ≤ (W t h).saving :=
      hev.mono fun t ht => (EReal.coe_lt_coe_iff.mp ht).le
    exact P07.Asymptotic.covered_history_from_advantage C.μ (fun t h => (W t h).saving)
      (fun t h => X.e (θ t) h) (fun h => (C.μ_pos h).le) (fun t h => limiting_saving_nonneg _)
      (fun t h => limiting_e_nonneg X _ h) h g0 (C.μ_pos h) hg0 hev' hS0
  have hmass : ∀ A : Finset C.History, (∀ h ∈ A, Tendsto (fun t => X.e (θ t) h) atTop (𝓝 0)) →
      ∑ h ∈ A, C.μ h ≤ cInf := fun A hA =>
    P07.Asymptotic.covered_mass_limit C.μ (fun t h => X.e (θ t) h) A (fun h => (C.μ_pos h).le)
      (fun t h => limiting_e_le_one X (θ t) h) hA cInf hc
  unfold LimitingConclusions
  refine ⟨cInf, ⟨hc, hsum, ?_⟩, hlim, ?_, ?_, ?_, ?_⟩
  · rw [le_div_iff₀ ha]
    linarith
  · exact hmass _ fun h hh => hlim h (Finset.mem_filter.mp hh).2
  · intro hall
    refine le_antisymm hcle ?_
    have := hmass univ fun h _ => hlim h (hall h)
    rwa [C.μ_sum] at this
  · intro hlt
    show 1 - cInf < 1 - X.complement (θ 0)
    nlinarith
  · intro g₀ hg₀ hg a' ha' haa' hag
    have hβ0 : 0 ≤ 1 - a' * g₀ := by linarith
    have hβ1 : 1 - a' * g₀ < 1 := by nlinarith [mul_pos ha' hg₀]
    have hDnn : ∀ t, 0 ≤ X.defect (θ t) := fun t => by
      rw [(CatalogExecution.defect_eq_norm_sq X (θ t)).1]; positivity
    have hSD : ∀ t, g₀ * X.defect (θ t) ≤ savingError X W θ t := fun t => by
      rw [(CatalogExecution.defect_eq_norm_sq X (θ t)).2.1]
      exact P07.Asymptotic.uniform_advantage_controls_defect C.μ (fun h => (W t h).saving)
        (fun h => X.e (θ t) h) g₀ (fun h => (C.μ_pos h).le)
        (fun h => limiting_e_nonneg X _ h) (fun h => hg t h)
    have hDstep : ∀ n, X.defect (θ (n + 1)) ≤ (1 - a' * g₀) * X.defect (θ n) + r n := fun n => by
      have h1 := hD.step n
      have h3 : a' * savingError X W θ n ≤ a * savingError X W θ n :=
        mul_le_mul_of_nonneg_right haa' (hS n)
      have h4 : a' * (g₀ * X.defect (θ n)) ≤ a' * savingError X W θ n :=
        mul_le_mul_of_nonneg_left (hSD n) ha'.le
      have e1 : X.defect (θ (n + 1)) = 1 - X.complement (θ (n + 1)) := rfl
      have e2 : X.defect (θ n) = 1 - X.complement (θ n) := rfl
      rw [e1]
      rw [e2] at h4 ⊢
      nlinarith
    refine ⟨fun t => P07.Asymptotic.contraction_convolution (fun t => X.defect (θ t)) r
      (1 - a' * g₀) hβ0 hDstep t, ?_⟩
    exact limiting_conv_tends_zero (1 - a' * g₀) (X.defect (θ 0)) r hβ0 hβ1 (hDnn 0) hr hrs

/-! ### Proposition 790. Directed contract -/

section Contract
variable {L : PredictionSetting Ω A E} {C : TrialCatalog.{u}} {X : CatalogExecution C E}
  [∀ i, CompleteSpace (X.Port i)] {θ : ℕ → E} {I : Set ℕ}
open ContinuousLinearMap (adjoint)

/-- A natural prefix has positive probability. -/
theorem contract_Xi_pos (L₁ : PredictionSetting Ω A E) {x : List A} (hx : x ∈ L₁.Ξ) :
    0 < L₁.P x := by
  unfold PredictionSetting.Ξ at hx
  exact (Finset.mem_filter.mp hx).2.1

/-- The probabilities of the next symbol after a natural prefix sum to one. -/
theorem contract_p_sum (L₁ : PredictionSetting Ω A E) {x : List A} (hx : x ∈ L₁.Ξ) :
    ∑ a, L₁.p x a = 1 := by
  classical
  unfold PredictionSetting.Ξ at hx
  have hx' : 0 < L₁.P x ∧ L₁.eos ∉ x := (Finset.mem_filter.mp hx).2
  have hs := P01R.cylP_sum_next L₁.μ L₁.Y L₁.eos
    (fun ω => by obtain ⟨w, hw, _⟩ := L₁.text_end ω; exact ⟨w, hw⟩) x hx'.2
  unfold PredictionSetting.p
  rw [← Finset.sum_div]
  show (∑ a, P01R.cylP L₁.μ L₁.Y (x ++ [a])) / P01R.cylP L₁.μ L₁.Y x = 1
  rw [← hs]
  exact div_self hx'.1.ne'

/-- The descent lemma for the squared norm of the discrepancy along one step. -/
theorem contract_descent_abs {E₁ V : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
    [CompleteSpace E₁] [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    (Y : E₁ → V) (U : E₁ →L[ℝ] V) (x gv : E₁) (η M : ℝ) (hη : 0 < η) (hM : 0 ≤ M)
    (hU : HasFDerivAt Y U x)
    (hsm : ∀ z ∈ segment ℝ x (x - η • gv), DifferentiableAt ℝ (fun z => ‖Y z‖ ^ 2) z)
    (hlip : ∀ z ∈ segment ℝ x (x - η • gv), ∀ z' ∈ segment ℝ x (x - η • gv),
      ‖gradient (fun z => ‖Y z‖ ^ 2) z - gradient (fun z => ‖Y z‖ ^ 2) z'‖ ≤ M * ‖z - z'‖) :
    ‖Y (x - η • gv)‖ ^ 2 ≤ ‖Y x‖ ^ 2 -
      η * @inner ℝ E₁ _ ((2 : ℝ) • (ContinuousLinearMap.adjoint U) (Y x)) gv +
        M / 2 * η ^ 2 * ‖gv‖ ^ 2 := by
  have hpt : ∀ s ∈ Set.Icc (0 : ℝ) η, x - s • gv ∈ segment ℝ x (x - η • gv) := by
    intro s hs
    rw [segment_eq_image']
    refine ⟨s / η, ⟨div_nonneg hs.1 hη.le, (div_le_one hη).mpr hs.2⟩, ?_⟩
    dsimp only
    have h1 : x - η • gv - x = -(η • gv) := by abel
    rw [h1, smul_neg, smul_smul, div_mul_cancel₀ s hη.ne']
    abel
  have hxm : x ∈ segment ℝ x (x - η • gv) := left_mem_segment ℝ _ _
  have hg0 : gradient (fun z => ‖Y z‖ ^ 2) x =
      (2 : ℝ) • (ContinuousLinearMap.adjoint U) (Y x) :=
    (P07.Asymptotic.testing_gradient Y U x hU).gradient
  have key := P07.Asymptotic.directional_descent (fun z => ‖Y z‖ ^ 2)
    (gradient (fun z => ‖Y z‖ ^ 2)) x gv η M hη hM
    (fun s hs => (hsm _ (hpt s hs)).hasGradientAt)
    (fun s hs => hlip _ (hpt s hs) _ hxm)
  rw [hg0] at key
  exact key

/-- Two vectors that are close to a positive multiple of each other. -/
theorem contract_close_abs {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] (a x : F)
    (lam δ : ℝ) (hδ : 0 ≤ δ) (hlt : δ < lam) (h : ‖a - lam • x‖ ≤ δ * ‖x‖) :
    (lam - δ) / (lam + δ) ^ 2 * ‖a‖ ^ 2 ≤ @inner ℝ F _ a x ∧ (lam - δ) * ‖x‖ ≤ ‖a‖ := by
  have hlam : 0 < lam := lt_of_le_of_lt hδ hlt
  have hx := norm_nonneg x
  have hnl : ‖lam • x‖ = lam * ‖x‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hlam]
  have hup : ‖a‖ ≤ (lam + δ) * ‖x‖ := by
    have h2 : ‖a‖ ≤ ‖lam • x‖ + ‖a - lam • x‖ := by
      calc ‖a‖ = ‖lam • x + (a - lam • x)‖ := by rw [add_sub_cancel]
        _ ≤ _ := norm_add_le _ _
    nlinarith
  have hlow : (lam - δ) * ‖x‖ ≤ ‖a‖ := by
    have h2 : ‖lam • x‖ ≤ ‖a‖ + ‖a - lam • x‖ := by
      calc ‖lam • x‖ = ‖a - (a - lam • x)‖ := by rw [sub_sub_cancel]
        _ ≤ _ := norm_sub_le _ _
    nlinarith
  refine ⟨?_, hlow⟩
  have hi : (lam - δ) * ‖x‖ ^ 2 ≤ @inner ℝ F _ a x := by
    have e : @inner ℝ F _ a x = lam * ‖x‖ ^ 2 + @inner ℝ F _ (a - lam • x) x := by
      rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq]; ring
    have h3 := abs_real_inner_le_norm (a - lam • x) x
    have h4 := mul_le_mul_of_nonneg_right h hx
    have h5 := neg_abs_le (@inner ℝ F _ (a - lam • x) x)
    nlinarith
  have hsq : ‖a‖ ^ 2 ≤ (lam + δ) ^ 2 * ‖x‖ ^ 2 := by
    have := pow_le_pow_left₀ (norm_nonneg a) hup 2
    nlinarith
  have hpos : 0 < (lam + δ) ^ 2 := by positivity
  rw [div_mul_eq_mul_div, div_le_iff₀ hpos]
  have h6 := mul_le_mul_of_nonneg_left hsq (sub_nonneg.2 hlt.le)
  nlinarith

/-- A symmetric operator whose quadratic form is bounded by `r` has norm at most `r` on a
subspace invariant under it. -/
theorem contract_sym_norm_abs {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    (S : Submodule ℝ G) (N : G →ₗ[ℝ] G) (hS : ∀ v ∈ S, N v ∈ S)
    (hsym : ∀ v ∈ S, ∀ w ∈ S, @inner ℝ G _ (N v) w = @inner ℝ G _ v (N w)) (r : ℝ)
    (hr : ∀ v ∈ S, |@inner ℝ G _ (N v) v| ≤ r * ‖v‖ ^ 2) :
    ∀ v ∈ S, ‖N v‖ ≤ r * ‖v‖ := by
  intro v hv
  obtain ⟨w, hw⟩ : ∃ w, w = N v := ⟨_, rfl⟩
  have hwS : w ∈ S := hw ▸ hS v hv
  rw [← hw]
  obtain ⟨a, ha⟩ : ∃ a, a = ‖v‖ := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = ‖w‖ := ⟨_, rfl⟩
  have ha0 : 0 ≤ a := ha ▸ norm_nonneg _
  have hb0 : 0 ≤ b := hb ▸ norm_nonneg _
  rw [← ha, ← hb]
  rcases ha0.eq_or_lt with h0 | hapos
  · have : v = 0 := norm_eq_zero.mp (ha ▸ h0.symm)
    have hwz : w = 0 := by rw [hw, this, map_zero]
    rw [← h0, hb, hwz, norm_zero]
    simp
  rcases hb0.eq_or_lt with h0 | hbpos
  · have hr0 : 0 ≤ r := by
      have h1 := hr v hv
      have h2 := abs_nonneg (@inner ℝ G _ (N v) v)
      have h3 : 0 ≤ r * ‖v‖ ^ 2 := le_trans h2 h1
      exact nonneg_of_mul_nonneg_left h3 (by rw [← ha]; positivity)
    rw [← h0]
    positivity
  have hp : b • v + a • w ∈ S := S.add_mem (S.smul_mem _ hv) (S.smul_mem _ hwS)
  have hm : b • v - a • w ∈ S := S.sub_mem (S.smul_mem _ hv) (S.smul_mem _ hwS)
  have h1 := hr _ hp
  have h2 := hr _ hm
  have hpar := parallelogram_law_with_norm ℝ (b • v) (a • w)
  have hnx : ‖b • v‖ = b * a := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hb0, ha]
  have hny : ‖a • w‖ = a * b := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ha0, hb]
  have hQ2 : @inner ℝ G _ (N v) w = b ^ 2 := by
    rw [← hw, real_inner_self_eq_norm_sq, hb]
  have hQ3 : @inner ℝ G _ (N w) v = b ^ 2 := by
    rw [hsym w hwS v hv, ← hw, real_inner_self_eq_norm_sq, hb]
  have e1 : @inner ℝ G _ (N (b • v + a • w)) (b • v + a • w) =
      b * b * @inner ℝ G _ (N v) v + b * a * @inner ℝ G _ (N v) w +
        a * b * @inner ℝ G _ (N w) v + a * a * @inner ℝ G _ (N w) w := by
    simp only [map_add, map_smul, inner_add_left, inner_add_right, real_inner_smul_left,
      real_inner_smul_right]
    ring
  have e2 : @inner ℝ G _ (N (b • v - a • w)) (b • v - a • w) =
      b * b * @inner ℝ G _ (N v) v - b * a * @inner ℝ G _ (N v) w -
        a * b * @inner ℝ G _ (N w) v + a * a * @inner ℝ G _ (N w) w := by
    simp only [map_sub, map_smul, inner_sub_left, inner_sub_right, real_inner_smul_left,
      real_inner_smul_right]
    ring
  rw [e1, hQ2, hQ3] at h1
  rw [e2, hQ2, hQ3] at h2
  rw [hnx, hny] at hpar
  have hA := (abs_le.mp h1).2
  have hB := (abs_le.mp h2).1
  have hsum : ‖b • v + a • w‖ ^ 2 + ‖b • v - a • w‖ ^ 2 = 4 * a ^ 2 * b ^ 2 := by
    nlinarith [hpar]
  have hrs : r * ‖b • v + a • w‖ ^ 2 + r * ‖b • v - a • w‖ ^ 2 = r * (4 * a ^ 2 * b ^ 2) := by
    rw [← hsum]; ring
  have key : a * b ^ 2 * b ≤ a * b ^ 2 * (r * a) := by nlinarith
  exact le_of_mul_le_mul_left key (by positivity)

/-- The action of the adjoint of the differential on a vector of a block. -/
theorem contract_form_abs {E₁ F₁ G₁ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
    [CompleteSpace E₁] [NormedAddCommGroup F₁] [InnerProductSpace ℝ F₁] [CompleteSpace F₁]
    [NormedAddCommGroup G₁] [InnerProductSpace ℝ G₁] [CompleteSpace G₁]
    (A₁ : E₁ →L[ℝ] G₁) (U₁ : E₁ →L[ℝ] F₁) (Lc : G₁ →L[ℝ] F₁) (S : Submodule ℝ G₁)
    (Hs : G₁ →ₗ[ℝ] G₁) (d : ℝ)
    (hL : ∀ v ∈ S, ∀ v' ∈ S, @inner ℝ F₁ _ (Lc v) (Lc v') = d ^ 2 * @inner ℝ G₁ _ v v')
    (hD : ∀ w, ∃ y ∈ S, U₁ w = Lc y ∧ ∀ v ∈ S, @inner ℝ G₁ _ v y = @inner ℝ G₁ _ (Hs v) (A₁ w)) :
    ∀ v ∈ S, ContinuousLinearMap.adjoint U₁ (Lc v) =
      d ^ 2 • ContinuousLinearMap.adjoint A₁ (Hs v) := by
  intro v hv
  apply ext_inner_right ℝ
  intro w
  obtain ⟨y, hy, hUw, hyv⟩ := hD w
  rw [ContinuousLinearMap.adjoint_inner_left, hUw, hL v hv y hy, hyv v hv, real_inner_smul_left,
    ContinuousLinearMap.adjoint_inner_left]

/-- The approximation by a positive multiple on a block. -/
theorem contract_scaled_abs {E₁ G₁ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
    [CompleteSpace E₁] [NormedAddCommGroup G₁] [InnerProductSpace ℝ G₁] [CompleteSpace G₁]
    (A₁ : E₁ →L[ℝ] G₁) (S : Submodule ℝ G₁) (Hs : G₁ →ₗ[ℝ] G₁) (d μ M σ Λ : ℝ)
    (hσ : 0 < σ) (hHS : ∀ v ∈ S, Hs v ∈ S)
    (hsym : ∀ v ∈ S, ∀ w ∈ S, @inner ℝ G₁ _ (Hs v) w = @inner ℝ G₁ _ v (Hs w))
    (hq : ∀ v ∈ S, μ * ‖v‖ ^ 2 ≤ @inner ℝ G₁ _ (Hs v) v ∧ @inner ℝ G₁ _ (Hs v) v ≤ M * ‖v‖ ^ 2)
    (hA : ∀ v ∈ S, σ * ‖v‖ ≤ ‖ContinuousLinearMap.adjoint A₁ v‖ ∧
      ‖ContinuousLinearMap.adjoint A₁ v‖ ≤ Λ * ‖v‖) :
    ∀ v ∈ S, ‖d ^ 2 • ContinuousLinearMap.adjoint A₁ (Hs v) -
        (d ^ 2 * (μ + M) / 2) • ContinuousLinearMap.adjoint A₁ v‖ ≤
      d ^ 2 * (Λ / σ) * (M - μ) / 2 * ‖ContinuousLinearMap.adjoint A₁ v‖ := by
  intro v hv
  rcases (norm_nonneg v).eq_or_lt with h0 | hvpos
  · have : v = 0 := norm_eq_zero.mp h0.symm
    subst this
    simp
  have hqv := hq v hv
  have hAv := hA v hv
  have hv2 : 0 < ‖v‖ ^ 2 := by positivity
  have hμM : μ ≤ M := le_of_mul_le_mul_right (hqv.1.trans hqv.2) hv2
  have hσΛ : σ ≤ Λ := le_of_mul_le_mul_right (hAv.1.trans hAv.2) hvpos
  have hΛ : 0 < Λ := lt_of_lt_of_le hσ hσΛ
  have hr0 : 0 ≤ (M - μ) / 2 := by linarith
  let N : G₁ →ₗ[ℝ] G₁ := Hs - ((μ + M) / 2) • LinearMap.id
  have hNv : ∀ x, N x = Hs x - ((μ + M) / 2) • x := fun x => rfl
  have hNS : ∀ x ∈ S, N x ∈ S := fun x hx => by
    rw [hNv]; exact S.sub_mem (hHS x hx) (S.smul_mem _ hx)
  have hNsym : ∀ x ∈ S, ∀ y ∈ S, @inner ℝ G₁ _ (N x) y = @inner ℝ G₁ _ x (N y) := by
    intro x hx y hy
    rw [hNv, hNv, inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
      hsym x hx y hy]
  have hNr : ∀ x ∈ S, |@inner ℝ G₁ _ (N x) x| ≤ (M - μ) / 2 * ‖x‖ ^ 2 := by
    intro x hx
    have hqx := hq x hx
    rw [hNv, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
    rw [abs_le]
    constructor <;> nlinarith [hqx.1, hqx.2]
  have hN := contract_sym_norm_abs S N hNS hNsym ((M - μ) / 2) hNr v hv
  have e : d ^ 2 • ContinuousLinearMap.adjoint A₁ (Hs v) -
      (d ^ 2 * (μ + M) / 2) • ContinuousLinearMap.adjoint A₁ v =
      d ^ 2 • ContinuousLinearMap.adjoint A₁ (N v) := by
    rw [mul_div_assoc, hNv, map_sub, map_smul, smul_sub, smul_smul]
  rw [e, norm_smul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg d)]
  have h1 : ‖ContinuousLinearMap.adjoint A₁ (N v)‖ ≤ Λ * ‖N v‖ := (hA _ (hNS v hv)).2
  have h2 : Λ * ‖N v‖ ≤ Λ * ((M - μ) / 2 * ‖v‖) := mul_le_mul_of_nonneg_left hN hΛ.le
  have h3 : Λ * ((M - μ) / 2 * ‖v‖) ≤
      (Λ / σ) * (M - μ) / 2 * ‖ContinuousLinearMap.adjoint A₁ v‖ := by
    have h4 : σ * ‖v‖ ≤ ‖ContinuousLinearMap.adjoint A₁ v‖ := hAv.1
    have h5 : 0 ≤ (Λ / σ) * ((M - μ) / 2) := by positivity
    have h6 := mul_le_mul_of_nonneg_left h4 h5
    have h7 : (Λ / σ) * ((M - μ) / 2) * (σ * ‖v‖) = Λ * ((M - μ) / 2 * ‖v‖) := by
      field_simp
      ring
    calc Λ * ((M - μ) / 2 * ‖v‖) = (Λ / σ) * ((M - μ) / 2) * (σ * ‖v‖) := h7.symm
      _ ≤ (Λ / σ) * ((M - μ) / 2) * ‖ContinuousLinearMap.adjoint A₁ v‖ := h6
      _ = _ := by ring
  have h8 : 0 ≤ d ^ 2 := sq_nonneg d
  calc d ^ 2 * ‖ContinuousLinearMap.adjoint A₁ (N v)‖ ≤
        d ^ 2 * ((Λ / σ) * (M - μ) / 2 * ‖ContinuousLinearMap.adjoint A₁ v‖) :=
          mul_le_mul_of_nonneg_left (h1.trans (h2.trans h3)) h8
    _ = _ := by ring

/-- The lower bound for the norm of the image of a block vector. -/
theorem contract_lower_abs {E₁ G₁ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
    [CompleteSpace E₁] [NormedAddCommGroup G₁] [InnerProductSpace ℝ G₁] [CompleteSpace G₁]
    (A₁ : E₁ →L[ℝ] G₁) (S : Submodule ℝ G₁) (Hs : G₁ →ₗ[ℝ] G₁) (d μ σ : ℝ)
    (hμ : 0 < μ) (hσ : 0 < σ) (hHS : ∀ v ∈ S, Hs v ∈ S)
    (hq : ∀ v ∈ S, μ * ‖v‖ ^ 2 ≤ @inner ℝ G₁ _ (Hs v) v)
    (hA : ∀ v ∈ S, σ * ‖v‖ ≤ ‖ContinuousLinearMap.adjoint A₁ v‖) :
    ∀ v ∈ S, d ^ 2 * σ * μ * ‖v‖ ≤ ‖d ^ 2 • ContinuousLinearMap.adjoint A₁ (Hs v)‖ := by
  intro v hv
  rcases (norm_nonneg v).eq_or_lt with h0 | hvpos
  · rw [← h0]; simp
  have h1 : μ * ‖v‖ ≤ ‖Hs v‖ := by
    have h2 := real_inner_le_norm (Hs v) v
    have h3 := hq v hv
    by_contra hlt
    push_neg at hlt
    nlinarith [mul_lt_mul_of_pos_right hlt hvpos]
  have h4 := hA _ (hHS v hv)
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg d)]
  have h5 : σ * (μ * ‖v‖) ≤ ‖ContinuousLinearMap.adjoint A₁ (Hs v)‖ :=
    (mul_le_mul_of_nonneg_left h1 hσ.le).trans h4
  have h6 := mul_le_mul_of_nonneg_left h5 (sq_nonneg d)
  calc d ^ 2 * σ * μ * ‖v‖ = d ^ 2 * (σ * (μ * ‖v‖)) := by ring
    _ ≤ _ := h6

/-- The scalar residual estimate through the orthogonal projection onto a block. -/
theorem contract_scalar_abs {E₁ G₁ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
    [CompleteSpace E₁] [NormedAddCommGroup G₁] [InnerProductSpace ℝ G₁] [CompleteSpace G₁]
    (A₁ : E₁ →L[ℝ] G₁) (S : Submodule ℝ G₁) [S.HasOrthogonalProjection] (d σ bt : ℝ)
    (hσ : 0 < σ) (a r : G₁) (ha : a ∈ S)
    (hA : σ * ‖a‖ ≤ ‖ContinuousLinearMap.adjoint A₁ a‖)
    (hP : ‖S.orthogonalProjection (A₁ (ContinuousLinearMap.adjoint A₁ r))‖ ≤ σ * bt) :
    |@inner ℝ E₁ _ (d ^ 2 • ContinuousLinearMap.adjoint A₁ a) (ContinuousLinearMap.adjoint A₁ r)| ≤
      bt * ‖d ^ 2 • ContinuousLinearMap.adjoint A₁ a‖ := by
  have hbt : 0 ≤ bt := by
    have := norm_nonneg (S.orthogonalProjection (A₁ (ContinuousLinearMap.adjoint A₁ r)))
    by_contra hlt
    push_neg at hlt
    nlinarith [mul_neg_of_pos_of_neg hσ hlt]
  set w := A₁ (ContinuousLinearMap.adjoint A₁ r) with hw
  have hin : @inner ℝ E₁ _ (ContinuousLinearMap.adjoint A₁ a) (ContinuousLinearMap.adjoint A₁ r) =
      @inner ℝ G₁ _ a ↑(S.orthogonalProjection w) := by
    rw [ContinuousLinearMap.adjoint_inner_left, ← hw]
    have h0 : @inner ℝ G₁ _ a (w - ↑(S.orthogonalProjection w)) = 0 :=
      Submodule.inner_right_of_mem_orthogonal ha
        (Submodule.sub_orthogonalProjection_mem_orthogonal w)
    rw [inner_sub_right, sub_eq_zero] at h0
    exact h0
  have h1 : |@inner ℝ G₁ _ a ↑(S.orthogonalProjection w)| ≤ ‖a‖ * (σ * bt) := by
    refine (abs_real_inner_le_norm _ _).trans ?_
    have h := mul_le_mul_of_nonneg_left hP (norm_nonneg a)
    exact h
  rw [real_inner_smul_left, hin, abs_mul, abs_of_nonneg (sq_nonneg d), norm_smul,
    Real.norm_eq_abs, abs_of_nonneg (sq_nonneg d)]
  have h2 : bt * (σ * ‖a‖) ≤ bt * ‖ContinuousLinearMap.adjoint A₁ a‖ :=
    mul_le_mul_of_nonneg_left hA hbt
  have h3 := mul_le_mul_of_nonneg_left h1 (sq_nonneg d)
  calc d ^ 2 * |@inner ℝ G₁ _ a ↑(S.orthogonalProjection w)| ≤ d ^ 2 * (‖a‖ * (σ * bt)) := h3
    _ = d ^ 2 * (bt * (σ * ‖a‖)) := by ring
    _ ≤ d ^ 2 * (bt * ‖ContinuousLinearMap.adjoint A₁ a‖) :=
        mul_le_mul_of_nonneg_left h2 (sq_nonneg d)
    _ = _ := by ring

/-- A scaled isometry on a vector scales its squared norm. -/
theorem contract_norm_sq_of_inner {F₁ G₁ : Type*} [NormedAddCommGroup F₁] [InnerProductSpace ℝ F₁]
    [NormedAddCommGroup G₁] [InnerProductSpace ℝ G₁] (Lc : G₁ →L[ℝ] F₁) (d : ℝ) (v : G₁)
    (h : @inner ℝ F₁ _ (Lc v) (Lc v) = d ^ 2 * @inner ℝ G₁ _ v v) :
    ‖Lc v‖ ^ 2 = d ^ 2 * ‖v‖ ^ 2 := by
  rwa [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h

/-- The weighted blocks of a vector are at most `Gmax` times its squared norm. -/
theorem contract_wb_le {C₁ : TrialCatalog.{u}} {Θ : Type v} {X₁ : CatalogExecution C₁ Θ}
    (G : C₁.History → ℝ) (Gmax : ℝ) (hG : ∀ h, 0 ≤ G h ∧ G h ≤ Gmax) (u : X₁.Space) :
    weightedBlocks G u ≤ Gmax * ‖u‖ ^ 2 := by
  have hn : ‖u‖ ^ 2 = ∑ h, ∑ j, ‖u ⟨h, j⟩‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_sigma]
  rw [hn, Finset.mul_sum]
  unfold weightedBlocks
  exact Finset.sum_le_sum fun h _ =>
    mul_le_mul_of_nonneg_right (hG h).2 (Finset.sum_nonneg fun j _ => sq_nonneg _)

/-- The derivative of a softmax coordinate. -/
theorem contract_softmax_hasFDerivAt {ι : Type*} [Fintype ι] [Nonempty ι] {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (ℓ : ι → F → ℝ) (ℓ' : ι → F →L[ℝ] ℝ)
    (q : ι → F → ℝ) (θ₁ : F) (h : ∀ a, HasFDerivAt (ℓ a) (ℓ' a) θ₁)
    (hq : ∀ᶠ z in 𝓝 θ₁, ∀ a, q a z = Real.exp (ℓ a z) / ∑ b, Real.exp (ℓ b z)) (a : ι) :
    HasFDerivAt (q a) (q a θ₁ • (ℓ' a - ∑ b, q b θ₁ • ℓ' b)) θ₁ := by
  have hs : HasFDerivAt (fun z => ∑ b, Real.exp (ℓ b z)) (∑ b, Real.exp (ℓ b θ₁) • ℓ' b) θ₁ :=
    HasFDerivAt.sum (fun b _ => (h b).exp)
  have hpos : ∀ z, 0 < ∑ b, Real.exp (ℓ b z) := fun z =>
    Finset.sum_pos (fun b _ => Real.exp_pos _) Finset.univ_nonempty
  have h2 := ((h a).sub (hs.log (hpos θ₁).ne')).exp
  have h3 : (q a) =ᶠ[𝓝 θ₁] fun z => Real.exp (ℓ a z - Real.log (∑ b, Real.exp (ℓ b z))) := by
    filter_upwards [hq] with z hz
    rw [hz a, Real.exp_sub, Real.exp_log (hpos z)]
  have h4 := h2.congr_of_eventuallyEq h3
  have hqθ : ∀ b, q b θ₁ = Real.exp (ℓ b θ₁) / ∑ c, Real.exp (ℓ c θ₁) :=
    fun b => hq.self_of_nhds b
  convert h4 using 1
  rw [hqθ a]
  have : (∑ b, q b θ₁ • ℓ' b) = (∑ c, Real.exp (ℓ c θ₁))⁻¹ • ∑ b, Real.exp (ℓ b θ₁) • ℓ' b := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [hqθ b, smul_smul, div_eq_inv_mul]
  rw [this, Real.exp_sub, Real.exp_log (hpos θ₁)]

/-- The value of the derivative of a natural logit. -/
theorem contract_dlogit_apply (L₁ : PredictionSetting Ω A E) (t : E →L[ℝ] NaturalSpace L₁)
    (x : L₁.Ξ) (a : A) (v : E) :
    contract_dlogit L₁ t x a v = (Real.sqrt (L₁.P x.1))⁻¹ * (t v) x a := rfl

/-- Each natural logit is differentiable when the table of the weighted logits is. -/
theorem contract_logit_hasFDerivAt (L₁ : PredictionSetting Ω A E)
    (logit : E → L₁.Ξ → A → ℝ) (t : E →L[ℝ] NaturalSpace L₁) (θ₁ : E)
    (hA : HasFDerivAt (logitTable L₁ logit) t θ₁) (x : L₁.Ξ) (a : A) :
    HasFDerivAt (fun z => logit z x a) (contract_dlogit L₁ t x a) θ₁ := by
  have hP : 0 < L₁.P x.1 := contract_Xi_pos L₁ x.2
  have hs : Real.sqrt (L₁.P x.1) ≠ 0 := (Real.sqrt_pos.2 hP).ne'
  have hc : HasFDerivAt (fun z => (logitTable L₁ logit z) x a)
      (((EuclideanSpace.proj a).comp
        (PiLp.proj 2 (fun _ : L₁.Ξ => EuclideanSpace ℝ A) x)).comp t) θ₁ :=
    ((EuclideanSpace.proj a).comp
      (PiLp.proj 2 (fun _ : L₁.Ξ => EuclideanSpace ℝ A) x)).hasFDerivAt.comp θ₁ hA
  have h2 := hc.const_mul (Real.sqrt (L₁.P x.1))⁻¹
  convert h2 using 1
  funext z
  show logit z x a = (Real.sqrt (L₁.P x.1))⁻¹ * (Real.sqrt (L₁.P x.1) * logit z x a)
  field_simp

/-- The arithmetic of a single row in the derivative of the natural error. -/
theorem contract_row_arith {ι : Type*} [Fintype ι] (s : ℝ) (hs : s ≠ 0) (q m : ι → ℝ) (a : ι) :
    s * (q a * (s⁻¹ * m a - ∑ b, q b * (s⁻¹ * m b))) = q a * (m a - ∑ b, q b * m b) := by
  have : ∑ b, q b * (s⁻¹ * m b) = s⁻¹ * ∑ b, q b * m b := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => by ring
  rw [this]
  field_simp

/-- The natural error is differentiable with the derivative given by the softmax Hessian. -/
theorem contract_naturalError_hasFDerivAt (L₁ : PredictionSetting Ω A E)
    (logit : E → L₁.Ξ → A → ℝ)
    (hsoft : ∀ z ∈ L₁.Θ, ∀ (x : L₁.Ξ) a,
      L₁.q z x.1 a = Real.exp (logit z x a) / ∑ b, Real.exp (logit z x b))
    (t : E →L[ℝ] NaturalSpace L₁) (θ₁ : E) (hθ₁ : θ₁ ∈ L₁.Θ)
    (hA : HasFDerivAt (logitTable L₁ logit) t θ₁) :
    HasFDerivAt (naturalError L₁)
      ((LinearMap.toContinuousLinearMap (softmaxHessian L₁ θ₁)).comp t) θ₁ := by
  haveI : Nonempty A := ⟨L₁.eos⟩
  rw [← hasFDerivWithinAt_univ, hasFDerivWithinAt_piLp 2]
  intro x
  rw [hasFDerivWithinAt_univ, ← hasFDerivWithinAt_univ, hasFDerivWithinAt_piLp 2]
  intro a
  rw [hasFDerivWithinAt_univ]
  have hP : 0 < L₁.P x.1 := contract_Xi_pos L₁ x.2
  have hs : Real.sqrt (L₁.P x.1) ≠ 0 := (Real.sqrt_pos.2 hP).ne'
  have hq : ∀ᶠ z in 𝓝 θ₁, ∀ a, L₁.q z x.1 a =
      Real.exp (logit z x a) / ∑ b, Real.exp (logit z x b) := by
    filter_upwards [L₁.Θ_open.mem_nhds hθ₁] with z hz a using hsoft z hz x a
  have hl : ∀ a, HasFDerivAt (fun z => logit z x a) (contract_dlogit L₁ t x a) θ₁ := fun a =>
    contract_logit_hasFDerivAt L₁ logit t θ₁ hA x a
  have hsm := contract_softmax_hasFDerivAt (fun a z => logit z x a)
    (fun a => contract_dlogit L₁ t x a) (fun a z => L₁.q z x.1 a) θ₁ hl hq a
  have h2 := (hsm.sub_const (L₁.p x.1 a)).const_mul (Real.sqrt (L₁.P x.1))
  refine h2.congr_fderiv ?_
  ext v
  simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.sum_apply, smul_eq_mul, contract_dlogit_apply]
  have := contract_row_arith (Real.sqrt (L₁.P x.1)) hs (L₁.q θ₁ x.1) (fun a => (t v) x a) a
  rw [this]
  rfl

/-- The block error is the restriction of the natural error. -/
theorem contract_blockError_eq (L₁ : PredictionSetting Ω A E) (Z : Set L₁.Ξ) (z : E) :
    blockError L₁ Z z = contract_restrict L₁ Z (naturalError L₁ z) := by
  ext x a
  by_cases hx : x ∈ Z <;> simp [blockError, contract_restrict, hx]

/-- The derivative of the block error. -/
theorem contract_blockError_hasFDerivAt (L₁ : PredictionSetting Ω A E) (Z : Set L₁.Ξ)
    (logit : E → L₁.Ξ → A → ℝ)
    (hsoft : ∀ z ∈ L₁.Θ, ∀ (x : L₁.Ξ) a,
      L₁.q z x.1 a = Real.exp (logit z x a) / ∑ b, Real.exp (logit z x b))
    (t : E →L[ℝ] NaturalSpace L₁) (θ₁ : E) (hθ₁ : θ₁ ∈ L₁.Θ)
    (hA : HasFDerivAt (logitTable L₁ logit) t θ₁) :
    HasFDerivAt (blockError L₁ Z)
      ((LinearMap.toContinuousLinearMap (contract_restrict L₁ Z)).comp
        ((LinearMap.toContinuousLinearMap (softmaxHessian L₁ θ₁)).comp t)) θ₁ := by
  have h := (LinearMap.toContinuousLinearMap (contract_restrict L₁ Z)).hasFDerivAt.comp θ₁
    (contract_naturalError_hasFDerivAt L₁ logit hsoft t θ₁ hθ₁ hA)
  have hfun : blockError L₁ Z =
      (LinearMap.toContinuousLinearMap (contract_restrict L₁ Z)) ∘ naturalError L₁ := by
    funext z
    exact contract_blockError_eq L₁ Z z
  rw [hfun]
  exact h

/-- The inner product of two natural tables. -/
theorem contract_inner_eq (L₁ : PredictionSetting Ω A E) (v w : NaturalSpace L₁) :
    @inner ℝ (NaturalSpace L₁) _ v w = ∑ x : L₁.Ξ, ∑ a, w x a * v x a := by
  simp [PiLp.inner_apply]

/-- The value of the softmax Hessian. -/
theorem contract_hess_apply (L₁ : PredictionSetting Ω A E) (θ₁ : E) (v : NaturalSpace L₁)
    (x : L₁.Ξ) (a : A) :
    (softmaxHessian L₁ θ₁ v) x a = L₁.q θ₁ x.1 a * (v x a - ∑ b, L₁.q θ₁ x.1 b * v x b) := rfl

/-- The rows of the image of the softmax Hessian are centered. -/
theorem contract_hess_rowsum (L₁ : PredictionSetting Ω A E) (θ₁ : E) (hθ₁ : θ₁ ∈ L₁.Θ)
    (v : NaturalSpace L₁) (x : L₁.Ξ) : ∑ a, (softmaxHessian L₁ θ₁ v) x a = 0 := by
  simp only [contract_hess_apply]
  have hq := L₁.q_sum θ₁ hθ₁ x.1
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hq, one_mul, sub_self]

/-- The softmax Hessian maps a centered block to itself. -/
theorem contract_hess_mem (L₁ : PredictionSetting Ω A E) (Z : Set L₁.Ξ) (θ₁ : E)
    (hθ₁ : θ₁ ∈ L₁.Θ) (v : NaturalSpace L₁) (hv : v ∈ centeredBlock L₁ Z) :
    softmaxHessian L₁ θ₁ v ∈ centeredBlock L₁ Z := by
  have hv' : (∀ x ∉ Z, v x = 0) ∧ ∀ x, ∑ a, v x a = 0 := hv
  refine ⟨fun x hx => ?_, fun x => contract_hess_rowsum L₁ θ₁ hθ₁ v x⟩
  have h0 : v x = 0 := hv'.1 x hx
  ext a
  simp [contract_hess_apply, h0]

/-- The softmax Hessian is symmetric. -/
theorem contract_hess_symm (L₁ : PredictionSetting Ω A E) (θ₁ : E) (v w : NaturalSpace L₁) :
    @inner ℝ (NaturalSpace L₁) _ (softmaxHessian L₁ θ₁ v) w =
      @inner ℝ (NaturalSpace L₁) _ v (softmaxHessian L₁ θ₁ w) := by
  rw [contract_inner_eq, contract_inner_eq]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [contract_hess_apply]
  obtain ⟨Sv, hSv⟩ : ∃ s, s = ∑ b, L₁.q θ₁ x.1 b * v x b := ⟨_, rfl⟩
  obtain ⟨Sw, hSw⟩ : ∃ s, s = ∑ b, L₁.q θ₁ x.1 b * w x b := ⟨_, rfl⟩
  rw [← hSv, ← hSw]
  have e1 : ∀ a, w x a * (L₁.q θ₁ x.1 a * (v x a - Sv)) =
      L₁.q θ₁ x.1 a * (v x a * w x a) - (L₁.q θ₁ x.1 a * w x a) * Sv := fun a => by ring
  have e2 : ∀ a, L₁.q θ₁ x.1 a * (w x a - Sw) * v x a =
      L₁.q θ₁ x.1 a * (v x a * w x a) - (L₁.q θ₁ x.1 a * v x a) * Sw := fun a => by ring
  have s1 : ∑ a, (L₁.q θ₁ x.1 a * w x a) * Sv = Sw * Sv := by
    rw [← Finset.sum_mul, hSw]
  have s2 : ∑ a, (L₁.q θ₁ x.1 a * v x a) * Sw = Sv * Sw := by
    rw [← Finset.sum_mul, hSv]
  simp_rw [e1, e2]
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, s1, s2]
  ring

/-- The restriction of a table with centered rows is a centered block. -/
theorem contract_restrict_mem (L₁ : PredictionSetting Ω A E) (Z : Set L₁.Ξ)
    (y : NaturalSpace L₁) (hy : ∀ x, ∑ a, y x a = 0) :
    contract_restrict L₁ Z y ∈ centeredBlock L₁ Z := by
  refine ⟨fun x hx => ?_, fun x => ?_⟩
  · ext a
    simp [contract_restrict, hx]
  · by_cases hx : x ∈ Z
    · simp [contract_restrict, hx, hy x]
    · simp [contract_restrict, hx]

/-- The restriction does not change the inner product with a vector of the block. -/
theorem contract_inner_restrict (L₁ : PredictionSetting Ω A E) (Z : Set L₁.Ξ)
    (v y : NaturalSpace L₁) (hv : v ∈ centeredBlock L₁ Z) :
    @inner ℝ (NaturalSpace L₁) _ v (contract_restrict L₁ Z y) =
      @inner ℝ (NaturalSpace L₁) _ v y := by
  have hv' : (∀ x ∉ Z, v x = 0) ∧ ∀ x, ∑ a, v x a = 0 := hv
  rw [contract_inner_eq, contract_inner_eq]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun a _ => ?_
  by_cases hx : x ∈ Z
  · simp [contract_restrict, hx]
  · have h0 : v x = 0 := hv'.1 x hx
    have : v x a = 0 := by simp [h0]
    simp [contract_restrict, hx, this]

/-- The rows of the natural error are centered. -/
theorem contract_naturalError_rowsum (L₁ : PredictionSetting Ω A E) (θ₁ : E)
    (hθ₁ : θ₁ ∈ L₁.Θ) (x : L₁.Ξ) : ∑ a, naturalError L₁ θ₁ x a = 0 := by
  show ∑ a, Real.sqrt (L₁.P x.1) * (L₁.q θ₁ x.1 a - L₁.p x.1 a) = 0
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, L₁.q_sum θ₁ hθ₁ x.1, contract_p_sum L₁ x.2, sub_self,
    mul_zero]

/-- The block error is a centered block. -/
theorem contract_blockError_mem (L₁ : PredictionSetting Ω A E) (Z : Set L₁.Ξ) (θ₁ : E)
    (hθ₁ : θ₁ ∈ L₁.Θ) : blockError L₁ Z θ₁ ∈ centeredBlock L₁ Z := by
  rw [contract_blockError_eq]
  exact contract_restrict_mem L₁ Z _ (contract_naturalError_rowsum L₁ θ₁ hθ₁)

/-- The gradient of the defect `D = ‖Y‖²` is `2 U* Y`. -/
theorem metric_gradient_D (g : TrialGeometry L X θ I) (t : ℕ) (ht : t ∈ I) :
    gradient (fun z => ‖X.Y z‖ ^ 2) (θ t) = (2 : ℝ) • adjoint (g.U t) (X.Y (θ t)) := by
  haveI : CompleteSpace E := FiniteDimensional.complete ℝ E
  exact (P07.Asymptotic.testing_gradient X.Y (g.U t) (θ t) (g.hU t ht)).gradient

/-- The gradient of the risk is `C Y + e`. -/
theorem metric_gradient_R (g : TrialGeometry L X θ I) (t : ℕ) (ht : t ∈ I) (hθ : θ t ∈ L.Θ) :
    gradient L.R (θ t) = g.contractMap t (X.Y (θ t)) + g.remainder t := by
  rw [g.gradient_eq t ht hθ]
  show adjoint (g.Az t) (naturalError L (θ t)) =
    adjoint (g.Az t) (g.T (X.Y (θ t))) + adjoint (g.Az t) (naturalError L (θ t) - g.T (X.Y (θ t)))
  rw [← map_add, add_sub_cancel]

/-- The adjoint of `T* A - U` is `C - U*`. -/
theorem metric_adjoint_sub (g : TrialGeometry L X θ I) (t : ℕ) (u : X.Space) :
    adjoint ((adjoint g.T).comp (g.Az t) - g.U t) u = g.contractMap t u - adjoint (g.U t) u := by
  rw [map_sub, ContinuousLinearMap.sub_apply, ContinuousLinearMap.adjoint_comp,
    ContinuousLinearMap.adjoint_adjoint]
  try rfl

/-- A vector close to `u` has the inner product with `u` bounded from below. -/
theorem metric_inner_lower {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] (u p : F) (ρ : ℝ) (hρ : ‖p - u‖ ≤ ρ * ‖u‖) :
    (1 - ρ) * ‖u‖ ^ 2 ≤ @inner ℝ F _ u p := by
  have h1 : @inner ℝ F _ u p = ‖u‖ ^ 2 + @inner ℝ F _ u (p - u) := by
    rw [inner_sub_right, real_inner_self_eq_norm_sq]; ring
  have h2 := abs_real_inner_le_norm u (p - u)
  have h3 := neg_abs_le (@inner ℝ F _ u (p - u))
  have h4 : ‖u‖ * ‖p - u‖ ≤ ‖u‖ * (ρ * ‖u‖) := mul_le_mul_of_nonneg_left hρ (norm_nonneg u)
  nlinarith

/-- The core estimate in the metric of the step: `P = Q* Q`, the step is `P (p + e) + n`. -/
theorem metric_core {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [CompleteSpace F] (Q : F →L[ℝ] F) (v p e n : F) (κ b m S : ℝ) (hκ : 0 < κ)
    (hp : κ * ‖Q v‖ ^ 2 ≤ @inner ℝ F _ (Q v) (Q p))
    (he : |@inner ℝ F _ (Q v) (Q e) + @inner ℝ F _ v n| ≤ b * ‖Q v‖) (hS : m * S ≤ ‖Q v‖ ^ 2) :
    κ * m * S - b ^ 2 / κ ≤ @inner ℝ F _ ((2 : ℝ) • v) (adjoint Q (Q (p + e)) + n) := by
  rw [real_inner_smul_left, inner_add_right, ContinuousLinearMap.adjoint_inner_right, map_add,
    inner_add_right]
  have hAM : 2 * b * ‖Q v‖ ≤ κ * ‖Q v‖ ^ 2 + b ^ 2 / κ := by
    have h : κ * ‖Q v‖ ^ 2 + b ^ 2 / κ - 2 * b * ‖Q v‖ = (κ * ‖Q v‖ - b) ^ 2 / κ := by
      field_simp
      ring
    have : 0 ≤ (κ * ‖Q v‖ - b) ^ 2 / κ := by positivity
    linarith
  have h1 := neg_abs_le (@inner ℝ F _ (Q v) (Q e) + @inner ℝ F _ v n)
  have h2 := mul_le_mul_of_nonneg_left hS hκ.le
  nlinarith

/-- The step decreases the defect to the first order: the estimate of the inner product of the
gradient of the defect and of the step. -/
theorem metric_directed (g : TrialGeometry L X θ I) {Q : ℕ → E →L[ℝ] E} {n : ℕ → E} (t : ℕ)
    (ht : t ∈ I) (hΘ : θ t ∈ L.Θ)
    (hstep : θ t - θ (t + 1) = adjoint (Q t) (Q t (gradient L.R (θ t))) + n t)
    (W : ℕ → C.History → ExecutionWays.{w}) (κ b m : ℝ) (hκ : 0 < κ)
    (hcons : κ * ‖Q t (adjoint (g.U t) (X.Y (θ t)))‖ ^ 2 ≤
      inner (Q t (adjoint (g.U t) (X.Y (θ t)))) (Q t (g.contractMap t (X.Y (θ t)))))
    (hrest : |(inner (Q t (adjoint (g.U t) (X.Y (θ t)))) (Q t (g.remainder t)) : ℝ) +
      inner (adjoint (g.U t) (X.Y (θ t))) (n t)| ≤ b * ‖Q t (adjoint (g.U t) (X.Y (θ t)))‖)
    (hS : m * weightedBlocks (fun h => (W t h).saving) (X.Y (θ t)) ≤
      ‖Q t (adjoint (g.U t) (X.Y (θ t)))‖ ^ 2) :
    κ * m * savingError X W θ t - b ^ 2 / κ ≤
      inner (gradient (fun z => ‖X.Y z‖ ^ 2) (θ t)) (θ t - θ (t + 1)) := by
  haveI : CompleteSpace E := FiniteDimensional.complete ℝ E
  rw [metric_gradient_D g t ht, hstep, metric_gradient_R g t ht hΘ]
  rw [diffcond_wb_Y] at hS
  exact metric_core (Q t) _ _ _ _ κ b m _ hκ hcons hrest hS

/-- The descent lemma for the defect along one step of an arbitrary method. -/
theorem metric_descent (g : TrialGeometry L X θ I) (t : ℕ) (ht : t ∈ I) :
    X.defect (θ (t + 1)) ≤ X.defect (θ t) -
      inner (gradient (fun z => ‖X.Y z‖ ^ 2) (θ t)) (θ t - θ (t + 1)) +
        g.M / 2 * ‖θ (t + 1) - θ t‖ ^ 2 := by
  haveI : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hstep : θ (t + 1) = θ t - (1 : ℝ) • (θ t - θ (t + 1)) := by rw [one_smul, sub_sub_cancel]
  have hsm := g.smooth t ht
  have hlip := g.lipschitz t ht
  rw [hstep] at hsm hlip
  have hdesc := contract_descent_abs X.Y (g.U t) (θ t) (θ t - θ (t + 1)) 1 g.M one_pos g.M_nonneg
    (g.hU t ht) hsm hlip
  rw [← hstep, norm_sub_rev (θ t), ← metric_gradient_D g t ht] at hdesc
  rw [(X.defect_eq_norm_sq (θ (t + 1))).1, (X.defect_eq_norm_sq (θ t)).1]
  linarith

/-- The change of the defect at one step of an arbitrary method. -/
theorem metric_step (g : TrialGeometry L X θ I) {Q : ℕ → E →L[ℝ] E} {n : ℕ → E}
    (hθ : StepMetric L θ I Q n) (t : ℕ) (ht : t ∈ I)
    (W : ℕ → C.History → ExecutionWays.{w}) (κ b m : ℝ) (hκ : 0 < κ)
    (hcons : κ * ‖Q t (adjoint (g.U t) (X.Y (θ t)))‖ ^ 2 ≤
      inner (Q t (adjoint (g.U t) (X.Y (θ t)))) (Q t (g.contractMap t (X.Y (θ t)))))
    (hrest : |(inner (Q t (adjoint (g.U t) (X.Y (θ t)))) (Q t (g.remainder t)) : ℝ) +
      inner (adjoint (g.U t) (X.Y (θ t))) (n t)| ≤ b * ‖Q t (adjoint (g.U t) (X.Y (θ t)))‖)
    (hS : m * weightedBlocks (fun h => (W t h).saving) (X.Y (θ t)) ≤
      ‖Q t (adjoint (g.U t) (X.Y (θ t)))‖ ^ 2) :
    X.defect (θ (t + 1)) - X.defect (θ t) ≤ -(κ * m * savingError X W θ t) + b ^ 2 / κ +
      g.M / 2 * ‖θ (t + 1) - θ t‖ ^ 2 := by
  have h1 := metric_directed g t ht (hθ.training.mem t) (hθ.step t ht) W κ b m hκ hcons hrest hS
  have h2 := metric_descent g t ht
  linarith

/-- The remainder of the directed estimate is nonnegative and summable. -/
theorem metric_remainder (g : TrialGeometry L X θ I) {Q : ℕ → E →L[ℝ] E} {n : ℕ → E}
    (hθ : StepMetric L θ I Q n) (κ : ℝ) (hκ : 0 < κ) (b : ℕ → ℝ)
    (hb : Summable (fun t => b t ^ 2)) :
    (∀ t, 0 ≤ b t ^ 2 / κ + g.M / 2 * ‖θ (t + 1) - θ t‖ ^ 2) ∧
      Summable (fun t => b t ^ 2 / κ + g.M / 2 * ‖θ (t + 1) - θ t‖ ^ 2) :=
  ⟨fun t => add_nonneg (div_nonneg (sq_nonneg _) hκ.le)
    (mul_nonneg (div_nonneg g.M_nonneg (by norm_num)) (sq_nonneg _)),
    (hb.div_const κ).add (hθ.energy.mul_left (g.M / 2))⟩

/-- Full gradient descent in the metric of the step: `Q_t = √η` and `n_t = 0`; the squared norm in
this metric is `η ‖v‖²`. -/
theorem descent_step_metric (L₁ : PredictionSetting Ω A E) (η Λ : ℝ) (θ₁ : ℕ → E)
    (h : L₁.SmoothTraining η Λ θ₁) :
    StepMetric L₁ θ₁ Set.univ (fun _ => Real.sqrt η • ContinuousLinearMap.id ℝ E) (fun _ => 0) ∧
      ∀ v : E, ‖(Real.sqrt η • ContinuousLinearMap.id ℝ E) v‖ ^ 2 = η * ‖v‖ ^ 2 := by
  haveI : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hη : 0 < η := h.step_pos
  have hs : Real.sqrt η * Real.sqrt η = η := Real.mul_self_sqrt hη.le
  obtain ⟨h1, h2⟩ := risk_decrease L₁ η θ₁
  refine ⟨⟨⟨h.mem⟩, (h1 (h2 Λ h).2.1).1.1, fun t _ => ?_⟩, fun v => ?_⟩
  · refine ext_inner_right ℝ fun v => ?_
    rw [add_zero, ContinuousLinearMap.adjoint_inner_left, h.step t]
    simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.id_apply, sub_sub_cancel,
      real_inner_smul_left, real_inner_smul_right]
    rw [← mul_assoc, hs]
  · rw [ContinuousLinearMap.smul_apply, ContinuousLinearMap.id_apply, norm_smul, mul_pow,
      Real.norm_eq_abs, sq_abs, Real.sq_sqrt hη.le]

/-- Part 1 of Proposition 790: the change of the defect and the directed estimate. -/
theorem contract_part1 (g : TrialGeometry L X θ I) :
    ∀ (Q : ℕ → E →L[ℝ] E) (n : ℕ → E), StepMetric L θ I Q n →
      ∀ (W : ℕ → C.History → ExecutionWays.{w}) (c m : ℝ) (b : ℕ → ℝ),
      DirectedContract g Q n W c m b →
      (∀ t ∈ I, X.defect (θ (t + 1)) - X.defect (θ t) ≤ -(c * m * savingError X W θ t) +
        b t ^ 2 / c + g.M / 2 * ‖θ (t + 1) - θ t‖ ^ 2) ∧
      ∀ (t₀ : ℕ) (j : ℕ → ℝ), RouteLosses X W θ I t₀ (c * m) j →
        let W' := fun t => W (t + t₀)
        let θ' := fun t => θ (t + t₀)
        let r := fun t => routedRemainder I (fun t => b t ^ 2 / c +
          g.M / 2 * ‖θ (t + 1) - θ t‖ ^ 2) j (t + t₀)
        DirectedDecrease X W' θ' (c * m) r ∧ LimitingConclusions X W' θ' (c * m) r := by
  intro Q n hθ W c m b hC
  have hc : 0 < c := hC.c_pos
  have hmain := fun t ht => metric_step g hθ t ht W c (b t) m hc (hC.consistent t ht)
    (hC.scalar t ht) (hC.changeable t ht)
  obtain ⟨hr0, hrs⟩ := metric_remainder g hθ c hc b hC.summable
  refine ⟨hmain, fun t₀ j hj => ?_⟩
  intro W' θ' r
  have hD : DirectedDecrease X W' θ' (c * m) r := by
    refine directed_of_routes X W θ I t₀ (c * m) _ j (mul_pos hc hC.m_pos) hr0 hrs
      (fun t ht => ?_) hj
    have := hmain t ht
    have e1 : X.complement (θ (t + 1)) = 1 - X.defect (θ (t + 1)) := by
      unfold CatalogExecution.defect; ring
    have e0 : X.complement (θ t) = 1 - X.defect (θ t) := by
      unfold CatalogExecution.defect; ring
    rw [e1, e0]
    linarith
  exact ⟨hD, limiting_defect_trajectory X W' θ' _ r hD⟩

/-- Part 2 of Proposition 790: closeness to a positively scaled map in the metric of the step. -/
theorem contract_part2 (g : TrialGeometry L X θ I) :
    ∀ (Q : E →L[ℝ] E) (t : ℕ) (u : X.Space) (lam δ : ℝ), 0 ≤ δ → δ < lam →
      ‖Q (adjoint (g.U t) u) - lam • Q (g.contractMap t u)‖ ≤ δ * ‖Q (g.contractMap t u)‖ →
      (lam - δ) / (lam + δ) ^ 2 * ‖Q (adjoint (g.U t) u)‖ ^ 2 ≤
          inner (Q (adjoint (g.U t) u)) (Q (g.contractMap t u)) ∧
        ∀ (G : C.History → ℝ) (m₀ : ℝ), m₀ * weightedBlocks G u ≤ ‖Q (g.contractMap t u)‖ ^ 2 →
          (lam - δ) ^ 2 * m₀ * weightedBlocks G u ≤ ‖Q (adjoint (g.U t) u)‖ ^ 2 := by
  intro Q t u lam δ hδ hlt hclose
  obtain ⟨h1, h2⟩ := contract_close_abs (Q (adjoint (g.U t) u)) (Q (g.contractMap t u)) lam δ hδ
    hlt hclose
  refine ⟨h1, fun G m₀ hm₀ => ?_⟩
  have h3 : ((lam - δ) * ‖Q (g.contractMap t u)‖) ^ 2 ≤ ‖Q (adjoint (g.U t) u)‖ ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg (by linarith) (norm_nonneg _)) h2 2
  have h4 := mul_le_mul_of_nonneg_left hm₀ (sq_nonneg (lam - δ))
  nlinarith

/-- The action of the adjoint of the differential on a vector of a natural block. -/
theorem contract_form (g : TrialGeometry L X θ I) (t : ℕ) (ht : t ∈ I) (hΘ : θ t ∈ L.Θ)
    (Z : Set L.Ξ)
    (Lc : NaturalSpace L →L[ℝ] X.Space) (d : ℝ)
    (hY : ∀ᶠ z in 𝓝 (θ t), X.Y z = Lc (blockError L Z z))
    (hL : ∀ v ∈ centeredBlock L Z, ∀ v' ∈ centeredBlock L Z,
      (inner (Lc v) (Lc v') : ℝ) = d ^ 2 * inner v v') :
    ∀ v ∈ centeredBlock L Z,
      adjoint (g.U t) (Lc v) = d ^ 2 • adjoint (g.Az t) (softmaxHessian L (θ t) v) := by
  have hblock := contract_blockError_hasFDerivAt L Z g.logit g.softmax (g.Az t) (θ t) hΘ
    (g.hAz t ht)
  have hU' : HasFDerivAt X.Y (Lc.comp ((LinearMap.toContinuousLinearMap
      (contract_restrict L Z)).comp ((LinearMap.toContinuousLinearMap
        (softmaxHessian L (θ t))).comp (g.Az t)))) (θ t) :=
    (Lc.hasFDerivAt.comp (θ t) hblock).congr_of_eventuallyEq hY
  have hUeq := (g.hU t ht).unique hU'
  have hD : ∀ w, ∃ y ∈ centeredBlock L Z, g.U t w = Lc y ∧
      ∀ v ∈ centeredBlock L Z, @inner ℝ (NaturalSpace L) _ v y =
        @inner ℝ (NaturalSpace L) _ (softmaxHessian L (θ t) v) (g.Az t w) := by
    intro w
    refine ⟨contract_restrict L Z (softmaxHessian L (θ t) (g.Az t w)),
      contract_restrict_mem L Z _ (contract_hess_rowsum L (θ t) hΘ _), ?_, ?_⟩
    · rw [hUeq]; rfl
    · intro v hv
      rw [contract_inner_restrict L Z v _ hv, contract_hess_symm]
  exact contract_form_abs (g.Az t) (g.U t) Lc (centeredBlock L Z)
    (softmaxHessian L (θ t)) d hL hD

/-- The contraction map on a vector of a natural block. -/
theorem contract_con (g : TrialGeometry L X θ I) (t : ℕ) (Z : Set L.Ξ)
    (Lc : NaturalSpace L →L[ℝ] X.Space)
    (hT : ∀ v ∈ centeredBlock L Z, g.T (Lc v) = v) :
    ∀ v ∈ centeredBlock L Z, g.contractMap t (Lc v) = adjoint (g.Az t) v := by
  intro v hv
  unfold TrialGeometry.contractMap
  simp [hT v hv]

/-- The adjoint of `A Q*` is `Q A*`. -/
theorem contract_metric_adjoint (g : TrialGeometry L X θ I) (Q : E →L[ℝ] E) (t : ℕ)
    (v : NaturalSpace L) :
    adjoint ((g.Az t).comp (adjoint Q)) v = Q (adjoint (g.Az t) v) := by
  rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint]
  rfl

/-- The closeness on a natural block to a positive multiple of the contraction map. -/
theorem contract_scaled_part (g : TrialGeometry L X θ I) (Q : E →L[ℝ] E) (t : ℕ)
    (hΘ : θ t ∈ L.Θ) (Z : Set L.Ξ)
    (Lc : NaturalSpace L →L[ℝ] X.Space) (d μ M σ Λ : ℝ) (hσ : 0 < σ)
    (hform : ∀ v ∈ centeredBlock L Z,
      adjoint (g.U t) (Lc v) = d ^ 2 • adjoint (g.Az t) (softmaxHessian L (θ t) v))
    (hcon : ∀ v ∈ centeredBlock L Z, g.contractMap t (Lc v) = adjoint (g.Az t) v)
    (hq : ∀ v ∈ centeredBlock L Z, μ * ‖v‖ ^ 2 ≤ inner (softmaxHessian L (θ t) v) v ∧
      inner (softmaxHessian L (θ t) v) v ≤ M * ‖v‖ ^ 2)
    (hA : ∀ v ∈ centeredBlock L Z, σ * ‖v‖ ≤ ‖Q (adjoint (g.Az t) v)‖ ∧
      ‖Q (adjoint (g.Az t) v)‖ ≤ Λ * ‖v‖) :
    ∀ v ∈ centeredBlock L Z,
      ‖Q (adjoint (g.U t) (Lc v)) - (d ^ 2 * (μ + M) / 2) • Q (g.contractMap t (Lc v))‖ ≤
        d ^ 2 * (Λ / σ) * (M - μ) / 2 * ‖Q (g.contractMap t (Lc v))‖ := by
  haveI : CompleteSpace E := FiniteDimensional.complete ℝ E
  intro v hv
  rw [hcon v hv, hform v hv, map_smul]
  have key := contract_scaled_abs ((g.Az t).comp (adjoint Q)) (centeredBlock L Z)
    (softmaxHessian L (θ t)) d μ M σ Λ hσ (contract_hess_mem L Z (θ t) hΘ)
    (fun v _ w _ => contract_hess_symm L (θ t) v w) hq
    (fun v hv => by rw [contract_metric_adjoint]; exact hA v hv) v hv
  simp only [contract_metric_adjoint] at key
  exact key

/-- The lower bound on a natural block. -/
theorem contract_lower_part (g : TrialGeometry L X θ I) (Q : E →L[ℝ] E) (t : ℕ)
    (hΘ : θ t ∈ L.Θ) (Z : Set L.Ξ)
    (Lc : NaturalSpace L →L[ℝ] X.Space) (d μ σ : ℝ) (hμ : 0 < μ) (hσ : 0 < σ)
    (hL : ∀ v ∈ centeredBlock L Z, ∀ v' ∈ centeredBlock L Z,
      (inner (Lc v) (Lc v') : ℝ) = d ^ 2 * inner v v')
    (hform : ∀ v ∈ centeredBlock L Z,
      adjoint (g.U t) (Lc v) = d ^ 2 • adjoint (g.Az t) (softmaxHessian L (θ t) v))
    (hq : ∀ v ∈ centeredBlock L Z, μ * ‖v‖ ^ 2 ≤ inner (softmaxHessian L (θ t) v) v)
    (hA : ∀ v ∈ centeredBlock L Z, σ * ‖v‖ ≤ ‖Q (adjoint (g.Az t) v)‖) :
    ∀ (G : C.History → ℝ) (Gmax : ℝ), 0 < Gmax → (∀ h, 0 ≤ G h ∧ G h ≤ Gmax) →
      ∀ v ∈ centeredBlock L Z,
        d ^ 2 * σ ^ 2 * μ ^ 2 / Gmax * weightedBlocks G (Lc v) ≤
          ‖Q (adjoint (g.U t) (Lc v))‖ ^ 2 := by
  haveI : CompleteSpace E := FiniteDimensional.complete ℝ E
  intro G Gmax hGmax hG v hv
  have hlow := contract_lower_abs ((g.Az t).comp (adjoint Q)) (centeredBlock L Z)
    (softmaxHessian L (θ t)) d μ σ hμ hσ (contract_hess_mem L Z (θ t) hΘ) hq
    (fun v hv => by rw [contract_metric_adjoint]; exact hA v hv) v hv
  rw [contract_metric_adjoint] at hlow
  rw [hform v hv, map_smul]
  have hwb := contract_wb_le G Gmax hG (Lc v)
  have hnorm : ‖Lc v‖ ^ 2 = d ^ 2 * ‖v‖ ^ 2 :=
    contract_norm_sq_of_inner Lc d v (hL v hv v hv)
  have h1 : d ^ 2 * σ ^ 2 * μ ^ 2 / Gmax * weightedBlocks G (Lc v) ≤
      d ^ 2 * σ ^ 2 * μ ^ 2 / Gmax * (Gmax * (d ^ 2 * ‖v‖ ^ 2)) :=
    mul_le_mul_of_nonneg_left (by rw [← hnorm]; exact hwb) (by positivity)
  have h2 : d ^ 2 * σ ^ 2 * μ ^ 2 / Gmax * (Gmax * (d ^ 2 * ‖v‖ ^ 2)) =
      (d ^ 2 * σ * μ * ‖v‖) ^ 2 := by
    field_simp
    ring
  have h3 : (d ^ 2 * σ * μ * ‖v‖) ^ 2 ≤
      ‖d ^ 2 • Q (adjoint (g.Az t) (softmaxHessian L (θ t) v))‖ ^ 2 :=
    pow_le_pow_left₀ (by positivity) hlow 2
  linarith

/-- The scalar estimate of the remainder against the adjoint of the differential. -/
theorem contract_scalar_part (g : TrialGeometry L X θ I) (Q : E →L[ℝ] E) (t : ℕ)
    (hΘ : θ t ∈ L.Θ) (Z : Set L.Ξ)
    (Lc : NaturalSpace L →L[ℝ] X.Space) (d σ : ℝ) (hσ : 0 < σ)
    (hY : ∀ᶠ z in 𝓝 (θ t), X.Y z = Lc (blockError L Z z))
    (hT : ∀ v ∈ centeredBlock L Z, g.T (Lc v) = v)
    (hform : ∀ v ∈ centeredBlock L Z,
      adjoint (g.U t) (Lc v) = d ^ 2 • adjoint (g.Az t) (softmaxHessian L (θ t) v))
    (hA : ∀ v ∈ centeredBlock L Z, σ * ‖v‖ ≤ ‖Q (adjoint (g.Az t) v)‖) (bt : ℝ)
    (hP : ‖(centeredBlock L Z).orthogonalProjection (g.Az t (adjoint Q (Q (adjoint (g.Az t)
      (naturalError L (θ t) - blockError L Z (θ t))))))‖ ≤ σ * bt) :
    |(inner (Q (adjoint (g.U t) (X.Y (θ t)))) (Q (g.remainder t)) : ℝ)| ≤
      bt * ‖Q (adjoint (g.U t) (X.Y (θ t)))‖ := by
  haveI : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hY0 : X.Y (θ t) = Lc (blockError L Z (θ t)) := hY.self_of_nhds
  have hv0 := contract_blockError_mem L Z (θ t) hΘ
  have hTY : g.T (X.Y (θ t)) = blockError L Z (θ t) := by rw [hY0]; exact hT _ hv0
  have hrem : g.remainder t =
      adjoint (g.Az t) (naturalError L (θ t) - blockError L Z (θ t)) := by
    unfold TrialGeometry.remainder
    rw [hTY]
  rw [hY0, hform _ hv0, hrem, map_smul]
  have key := contract_scalar_abs ((g.Az t).comp (adjoint Q)) (centeredBlock L Z) d σ bt hσ
    (softmaxHessian L (θ t) (blockError L Z (θ t)))
    (naturalError L (θ t) - blockError L Z (θ t)) (contract_hess_mem L Z (θ t) hΘ _ hv0)
    (by rw [contract_metric_adjoint]; exact hA _ (contract_hess_mem L Z (θ t) hΘ _ hv0))
    (by rw [contract_metric_adjoint]; exact hP)
  simp only [contract_metric_adjoint] at key
  exact key

/-! ### Lemma 792. Rank restriction -/

/-- The lower estimate of the rank restriction for one vector. -/
theorem rank_lower_abs {E₁ F₁ G₁ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
    [CompleteSpace E₁] [NormedAddCommGroup F₁] [InnerProductSpace ℝ F₁] [CompleteSpace F₁]
    [NormedAddCommGroup G₁] [InnerProductSpace ℝ G₁] [CompleteSpace G₁]
    (Q : E₁ →L[ℝ] E₁) (A₁ : E₁ →L[ℝ] G₁) (T₁ : F₁ →L[ℝ] G₁) (U₁ : E₁ →L[ℝ] F₁) (ρ m g₀ w : ℝ)
    (hρ1 : ρ < 1) (hm : 0 < m) (hg : 0 < g₀) (u : F₁)
    (hB : ‖Q (ContinuousLinearMap.adjoint ((ContinuousLinearMap.adjoint T₁).comp A₁ - U₁) u)‖ ≤
      ρ * ‖Q (ContinuousLinearMap.adjoint U₁ u)‖)
    (hU : m * w ≤ ‖Q (ContinuousLinearMap.adjoint U₁ u)‖ ^ 2) (hw : g₀ * ‖u‖ ^ 2 ≤ w) :
    (1 - ρ) * Real.sqrt (m * g₀) * ‖u‖ ≤ ‖Q (ContinuousLinearMap.adjoint A₁ (T₁ u))‖ := by
  have hdec : ContinuousLinearMap.adjoint ((ContinuousLinearMap.adjoint T₁).comp A₁ - U₁) u =
      ContinuousLinearMap.adjoint A₁ (T₁ u) - ContinuousLinearMap.adjoint U₁ u := by
    rw [map_sub, ContinuousLinearMap.adjoint_comp]
    simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.adjoint_adjoint]
  rw [hdec, map_sub] at hB
  have h1 := norm_sub_norm_le (Q (ContinuousLinearMap.adjoint U₁ u))
    (Q (ContinuousLinearMap.adjoint A₁ (T₁ u)))
  rw [norm_sub_rev] at h1
  have hs : Real.sqrt (m * g₀) * ‖u‖ ≤ ‖Q (ContinuousLinearMap.adjoint U₁ u)‖ := by
    by_contra hlt
    push_neg at hlt
    have hsq := Real.mul_self_sqrt (mul_pos hm hg).le
    have h2 := mul_self_lt_mul_self (norm_nonneg _) hlt
    have h3 : m * (g₀ * ‖u‖ ^ 2) ≤ m * w := mul_le_mul_of_nonneg_left hw hm.le
    nlinarith [sq_nonneg ‖u‖]
  have h4 : (1 - ρ) * ‖Q (ContinuousLinearMap.adjoint U₁ u)‖ ≤
      ‖Q (ContinuousLinearMap.adjoint A₁ (T₁ u))‖ := by
    nlinarith
  have h5 : 0 ≤ 1 - ρ := by linarith
  calc (1 - ρ) * Real.sqrt (m * g₀) * ‖u‖ = (1 - ρ) * (Real.sqrt (m * g₀) * ‖u‖) := by ring
    _ ≤ (1 - ρ) * ‖Q (ContinuousLinearMap.adjoint U₁ u)‖ := mul_le_mul_of_nonneg_left hs h5
    _ ≤ _ := h4

/-- The dimension count and the trivial intersection with the kernel of `T`. -/
theorem rank_dim_abs {E₁ F₁ G₁ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
    [FiniteDimensional ℝ E₁] [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
    [NormedAddCommGroup G₁] [InnerProductSpace ℝ G₁] [FiniteDimensional ℝ G₁]
    (Q : E₁ →L[ℝ] E₁) (A₁ : E₁ →L[ℝ] G₁) (T₁ : F₁ →L[ℝ] G₁) (Ep : Submodule ℝ F₁) (κ : ℝ)
    (hκ : 0 < κ) (hlow : ∀ u ∈ Ep, κ * ‖u‖ ≤ ‖Q (ContinuousLinearMap.adjoint A₁ (T₁ u))‖) :
    Module.finrank ℝ Ep ≤ Module.finrank ℝ (LinearMap.range A₁.toLinearMap) ∧
      Ep ⊓ LinearMap.ker T₁.toLinearMap = ⊥ := by
  have hzero : ∀ u ∈ Ep, ContinuousLinearMap.adjoint A₁ (T₁ u) = 0 → u = 0 := by
    intro u hu h0
    have := hlow u hu
    rw [h0, map_zero, norm_zero] at this
    have hn : ‖u‖ ≤ 0 := by
      by_contra hlt
      push_neg at hlt
      nlinarith
    exact norm_le_zero_iff.mp hn
  refine ⟨?_, ?_⟩
  · set K : Submodule ℝ G₁ := LinearMap.range A₁.toLinearMap with hK
    let φ : Ep →ₗ[ℝ] K :=
      ((K.orthogonalProjection).toLinearMap.comp T₁.toLinearMap).domRestrict Ep
    have hinj : Function.Injective φ := by
      refine (injective_iff_map_eq_zero φ).mpr fun u hu => ?_
      have hu0 : K.orthogonalProjection (T₁ u) = 0 := hu
      have hsplit : ContinuousLinearMap.adjoint A₁
          (T₁ u - ↑(K.orthogonalProjection (T₁ u))) = 0 := by
        apply ext_inner_right ℝ
        intro w
        rw [ContinuousLinearMap.adjoint_inner_left, inner_zero_left]
        exact Submodule.inner_left_of_mem_orthogonal (⟨w, rfl⟩ : A₁ w ∈ K)
          (Submodule.sub_orthogonalProjection_mem_orthogonal (T₁ u))
      rw [hu0, Submodule.coe_zero, sub_zero] at hsplit
      exact Subtype.ext (hzero u u.2 hsplit)
    exact LinearMap.finrank_le_finrank_of_injective hinj
  · rw [Submodule.eq_bot_iff]
    rintro u ⟨hu, hk⟩
    have hTu : T₁ u = 0 := hk
    exact hzero u hu (by rw [hTu, map_zero])

/-- The weighted blocks of the vector of discrepancies are the weighted error of the catalog. -/
theorem rank_wb_Y {C₁ : TrialCatalog.{u}} {Θ : Type v} (X₁ : CatalogExecution C₁ Θ)
    (G : C₁.History → ℝ) (θ₁ : Θ) :
    weightedBlocks G (X₁.Y θ₁) = ∑ h, C₁.μ h * G h * X₁.e θ₁ h := by
  unfold weightedBlocks
  refine Finset.sum_congr rfl fun h _ => ?_
  have hh : ∑ j, ‖(X₁.Y θ₁) ⟨h, j⟩‖ ^ 2 = C₁.μ h * X₁.e θ₁ h := by
    unfold CatalogExecution.e
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hw : 0 ≤ C₁.weight ⟨h, j⟩ := (mul_pos (C₁.μ_pos h) (C₁.lam_pos h j)).le
    simp only [CatalogExecution.Y, WithLp.equiv_symm_pi_apply, norm_smul, mul_pow,
      Real.norm_eq_abs, sq_abs, Real.sq_sqrt hw]
    simp only [TrialCatalog.weight]
    ring
  rw [hh]
  ring

end Contract
end
end LTIntRelease.LTInt.Ch8
