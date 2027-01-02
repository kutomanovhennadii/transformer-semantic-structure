/- Chapter 5, Section 5.1 of the paper: "Training and the trained transformer".
Definitions 446, 447, Lemma 449, Definition 450, Lemmas 451, 452, Definition 453. -/
import LTIntRelease.Chapter05.Section01.Lemmas

namespace LTIntRelease.LTInt.Ch5
open Finset P01R P04 Filter Topology
noncomputable section
universe u v

/-! ### Definition 446. Prediction of the next symbol -/

/- Definition 446: `PredictionSetting` in `Section01/Definitions.lean`. -/

namespace PredictionSetting
variable {Ω : Type u} [Fintype Ω] {A : Type u} [Fintype A] [DecidableEq A]
  {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  (L : PredictionSetting Ω A E)

/-! ### Definition 447. Expected risk and excess risk -/

/- Definition 447: `textLoss`, `R`, `p`, `RB`, `excess`, `excessOver` in
`Section01/Definitions.lean`. -/

/-! ### Definition 450. Training -/

/- Definition 450: `Training`, `SufficientDecrease`, `GradientDescent` in
`Section01/Definitions.lean`. -/

/-! ### Definition 453. Trained transformer -/

/- Definition 453: `IsTrained` in `Section01/Definitions.lean`. -/

end PredictionSetting
variable {Ω : Type u} [Fintype Ω] {A : Type u} [Fintype A] [DecidableEq A]
  {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ### Lemma 449. Decomposition of the risk over prefixes -/

/-- Lemma 449. Decomposition of the risk over prefixes. -/
theorem risk_over_prefixes (L : PredictionSetting Ω A E) (θ : E) (hθ : θ ∈ L.Θ) :
    L.R θ = ∑ x ∈ L.Ξ, L.P x * ∑ a, L.p x a * -Real.log (L.q θ x a) ∧
    L.excess θ = ∑ x ∈ L.Ξ, L.P x * finiteKL (L.p x) (L.q θ x) ∧
    ∑ x ∈ L.Ξ, L.P x = ∑ ω, L.μ ω * (L.Y ω).length := by
  refine ⟨risk_R_eq L θ, risk_excess_eq L θ hθ, ?_⟩
  · rw [actual_expected_length L.μ L.Y]
    have h := risk_edges_regroup L (fun _ => (1 : ℝ))
    simp only [mul_one] at h
    rw [h]
    refine Finset.sum_congr rfl (fun x hx => ?_)
    classical
    obtain ⟨_, he⟩ := (risk_mem_Xi L x).mp hx
    exact cylP_sum_next L.μ L.Y L.eos
      (fun ω => by obtain ⟨w, hw, _⟩ := L.text_end ω; exact ⟨w, hw⟩) x he

/-! ### Lemma 451. Gradient as a sum over repetitions -/

/-- Lemma 451. Gradient as a sum over repetitions. A corpus of `M` independent texts is a
function `c : Fin M → Ω` with the product weight. -/
theorem gradient_over_repetitions (L : PredictionSetting Ω A E) (θ : E) (hθ : θ ∈ L.Θ) :
    (gradient L.R θ = ∑ ω, L.μ ω • gradient (fun z => L.textLoss z (L.Y ω)) θ ∧
      gradient L.R θ = ∑ x ∈ L.Ξ, L.P x • ∑ a, L.p x a •
        gradient (fun z => -Real.log (L.q z x a)) θ) ∧
    (∀ M : ℕ, 0 < M → ∑ c : Fin M → Ω, (∏ i, L.μ (c i)) •
      ((M : ℝ)⁻¹ • ∑ i, gradient (fun z => L.textLoss z (L.Y (c i))) θ) = gradient L.R θ) ∧
    ∀ (M : ℕ) (x : List A), open Classical in
      ∑ c : Fin M → Ω, (∏ i, L.μ (c i)) *
        ((univ.filter fun i => x <+: L.Y (c i)).card : ℝ) = M * L.P x := by
  have hA : gradient L.R θ = ∑ ω, L.μ ω • gradient (fun z => L.textLoss z (L.Y ω)) θ :=
    gradrep_gradient_sum univ L.μ (fun ω z => L.textLoss z (L.Y ω)) θ
      (fun ω _ => gradrep_textLoss_diff L hθ _)
  refine ⟨⟨hA, ?_⟩, ?_, ?_⟩
  · have hev : L.R =ᶠ[𝓝 θ]
        (fun z => ∑ x ∈ L.Ξ, L.P x * ∑ a, L.p x a * -Real.log (L.q z x a)) := by
      filter_upwards [L.Θ_open.mem_nhds hθ] with z hz
      exact (risk_over_prefixes L z hz).1
    rw [hev.gradient_eq]
    refine (gradrep_gradient_sum L.Ξ L.P
      (fun x z => ∑ a, L.p x a * -Real.log (L.q z x a)) θ ?_).trans ?_
    · intro x _
      exact DifferentiableAt.sum (fun a _ => (gradrep_loss_diff L hθ x a).const_mul _)
    · refine Finset.sum_congr rfl (fun x _ => ?_)
      rw [gradrep_gradient_sum univ (L.p x) (fun a z => -Real.log (L.q z x a)) θ
        (fun a _ => gradrep_loss_diff L hθ x a)]
  · intro M hM
    have hmean : ∀ i : Fin M, ∑ c : Fin M → Ω, (∏ k, L.μ (c k)) •
        gradient (fun z => L.textLoss z (L.Y (c i))) θ = gradient L.R θ := by
      intro i
      rw [hA]
      exact gradrep_pi_mean_vec L.μ L.μ_sum M i
        (fun ω => gradient (fun z => L.textLoss z (L.Y ω)) θ)
    calc ∑ c : Fin M → Ω, (∏ i, L.μ (c i)) •
          ((M : ℝ)⁻¹ • ∑ i, gradient (fun z => L.textLoss z (L.Y (c i))) θ)
        = ∑ c : Fin M → Ω, (M : ℝ)⁻¹ • ∑ i, (∏ k, L.μ (c k)) •
            gradient (fun z => L.textLoss z (L.Y (c i))) θ := by
          refine Finset.sum_congr rfl (fun c _ => ?_)
          rw [smul_comm, Finset.smul_sum]
      _ = (M : ℝ)⁻¹ • ∑ i : Fin M, ∑ c : Fin M → Ω, (∏ k, L.μ (c k)) •
            gradient (fun z => L.textLoss z (L.Y (c i))) θ := by
          rw [← Finset.smul_sum, Finset.sum_comm]
      _ = gradient L.R θ := by
          rw [Finset.sum_congr rfl (fun i _ => hmean i), Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
            inv_mul_cancel₀ (Nat.cast_pos.mpr hM).ne', one_smul]
  · intro M x
    classical
    have h1 : ∀ c : Fin M → Ω, ((univ.filter fun i => x <+: L.Y (c i)).card : ℝ) =
        ∑ i, (if x <+: L.Y (c i) then (1 : ℝ) else 0) := by
      intro c
      rw [Finset.card_filter]
      push_cast
      rfl
    calc ∑ c : Fin M → Ω, (∏ i, L.μ (c i)) *
          ((univ.filter fun i => x <+: L.Y (c i)).card : ℝ)
        = ∑ c : Fin M → Ω, ∑ i, (∏ k, L.μ (c k)) *
            (if x <+: L.Y (c i) then (1 : ℝ) else 0) := by
          refine Finset.sum_congr rfl (fun c _ => ?_)
          rw [h1, Finset.mul_sum]
      _ = ∑ i : Fin M, ∑ c : Fin M → Ω, (∏ k, L.μ (c k)) *
            (if x <+: L.Y (c i) then (1 : ℝ) else 0) := Finset.sum_comm
      _ = ∑ _i : Fin M, L.P x := by
          refine Finset.sum_congr rfl (fun i _ => ?_)
          rw [gradrep_pi_mean L.μ L.μ_sum M i (fun ω => if x <+: L.Y ω then (1 : ℝ) else 0)]
          unfold PredictionSetting.P cylP cyl
          rw [Finset.sum_filter]
          exact Finset.sum_congr rfl (fun ω _ => by by_cases h : x <+: L.Y ω <;> simp [h])
      _ = M * L.P x := by simp

/-! ### Lemma 452. Decrease of the risk under training -/

/-- A sufficient decrease of the risk bounds the sum of the squared lengths of the steps. -/
theorem sufficient_decrease_energy {E₁ : Type*} [NormedAddCommGroup E₁] (R : E₁ → ℝ) (θ₁ : ℕ → E₁)
    (η m : ℝ) (hη : 0 < η) (hm : ∀ t, m ≤ R (θ₁ t))
    (hR : ∀ t, R (θ₁ (t + 1)) ≤ R (θ₁ t) - ‖θ₁ (t + 1) - θ₁ t‖ ^ 2 / (2 * η)) :
    Summable (fun t => ‖θ₁ (t + 1) - θ₁ t‖ ^ 2) ∧
      ∑' t, ‖θ₁ (t + 1) - θ₁ t‖ ^ 2 ≤ 2 * η * (R (θ₁ 0) - m) := by
  have h2 : 0 < 2 * η := by positivity
  have hpart : ∀ n, ∑ t ∈ range n, ‖θ₁ (t + 1) - θ₁ t‖ ^ 2 ≤ 2 * η * (R (θ₁ 0) - R (θ₁ n)) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ]
      have h3 : ‖θ₁ (n + 1) - θ₁ n‖ ^ 2 ≤ 2 * η * (R (θ₁ n) - R (θ₁ (n + 1))) := by
        have := hR n
        rw [← div_le_iff₀' h2]
        linarith
      nlinarith
  have hbound : ∀ n, ∑ t ∈ range n, ‖θ₁ (t + 1) - θ₁ t‖ ^ 2 ≤ 2 * η * (R (θ₁ 0) - m) := fun n =>
    (hpart n).trans (mul_le_mul_of_nonneg_left (by linarith [hm n]) h2.le)
  exact ⟨summable_of_sum_range_le (fun t => sq_nonneg _) hbound,
    Real.tsum_le_of_sum_range_le (fun t => sq_nonneg _) hbound⟩

/-- Lemma 452. Decrease of the risk under training. -/
theorem risk_decrease (L : PredictionSetting Ω A E) (η : ℝ) (θ : ℕ → E) :
    (L.SufficientDecrease η θ →
      -- 1. the sum of the squared lengths of the steps is finite
      (Summable (fun t => ‖θ (t + 1) - θ t‖ ^ 2) ∧
        ∑' t, ‖θ (t + 1) - θ t‖ ^ 2 ≤ 2 * η * (L.R (θ 0) - L.RB)) ∧
      -- 2. the gradient bounded by the length of the step
      ∀ c : ℝ, (∀ t, η * ‖gradient L.R (θ t)‖ ≤ c * ‖θ (t + 1) - θ t‖) →
        (Summable (fun t => ‖gradient L.R (θ t)‖ ^ 2) ∧
          ∑' t, ‖gradient L.R (θ t)‖ ^ 2 ≤ 2 * c ^ 2 * (L.R (θ 0) - L.RB) / η) ∧
        Tendsto (fun t => gradient L.R (θ t)) atTop (𝓝 0) ∧
        ∀ θ' ∈ L.Θ, MapClusterPt θ' atTop θ → gradient L.R θ' = 0) ∧
    -- 3. full gradient descent satisfies both conditions with the same `η` and `c = 1`
    ∀ Λ : ℝ, L.SmoothTraining η Λ θ →
      (∀ t, L.R (θ (t + 1)) ≤ L.R (θ t) - η / 2 * ‖gradient L.R (θ t)‖ ^ 2) ∧
      L.SufficientDecrease η θ ∧ ∀ t, ‖θ (t + 1) - θ t‖ = η * ‖gradient L.R (θ t)‖ := by
  refine ⟨fun h => ?_, fun Λ h => ?_⟩
  · have hη : 0 < η := h.step_pos
    have hB : ∀ n, L.RB ≤ L.R (θ n) := by
      intro n
      have := excess_nonneg L (θ n) (h.mem n)
      unfold PredictionSetting.excess at this
      linarith
    obtain ⟨hs, hle⟩ := sufficient_decrease_energy L.R θ η L.RB hη hB h.decrease
    refine ⟨⟨hs, hle⟩, fun c hc => ?_⟩
    have hsq : ∀ t, ‖gradient L.R (θ t)‖ ^ 2 ≤ (c / η) ^ 2 * ‖θ (t + 1) - θ t‖ ^ 2 := by
      intro t
      have h1 : ‖gradient L.R (θ t)‖ ≤ c / η * ‖θ (t + 1) - θ t‖ := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hη]
        linarith [hc t]
      calc ‖gradient L.R (θ t)‖ ^ 2 ≤ (c / η * ‖θ (t + 1) - θ t‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) h1 2
        _ = (c / η) ^ 2 * ‖θ (t + 1) - θ t‖ ^ 2 := mul_pow _ _ _
    have hg : Summable (fun t => ‖gradient L.R (θ t)‖ ^ 2) :=
      Summable.of_nonneg_of_le (fun t => sq_nonneg _) hsq (hs.mul_left _)
    have hz : Tendsto (fun t => ‖gradient L.R (θ t)‖ ^ 2) atTop (𝓝 0) := hg.tendsto_atTop_zero
    refine ⟨⟨hg, ?_⟩, ?_, ?_⟩
    · calc ∑' t, ‖gradient L.R (θ t)‖ ^ 2 ≤ ∑' t, (c / η) ^ 2 * ‖θ (t + 1) - θ t‖ ^ 2 :=
            hg.tsum_le_tsum hsq (hs.mul_left _)
        _ = (c / η) ^ 2 * ∑' t, ‖θ (t + 1) - θ t‖ ^ 2 := tsum_mul_left
        _ ≤ (c / η) ^ 2 * (2 * η * (L.R (θ 0) - L.RB)) :=
            mul_le_mul_of_nonneg_left hle (sq_nonneg _)
        _ = 2 * c ^ 2 * (L.R (θ 0) - L.RB) / η := by
            field_simp
            ring
    · rw [tendsto_zero_iff_norm_tendsto_zero]
      have := (Real.continuous_sqrt.tendsto 0).comp hz
      simpa [Function.comp_def, Real.sqrt_sq_eq_abs] using this
    · intro θ' hθ' hcl
      obtain ⟨u, hu, hlim⟩ := TopologicalSpace.FirstCountableTopology.tendsto_subseq hcl
      exact limit_stationary (gradient L.R) θ θ' u hu.tendsto_atTop hlim
        (risk_gradient_continuousAt L θ' hθ') hz
  · have hη : 0 < η := h.step_pos
    have hmem : ∀ t, θ t ∈ L.Θ := h.mem
    have hstep := h.step
    obtain ⟨D, _, hDΘ, hseg, hlip⟩ := h.lipschitz
    have hΛη : Λ * η ≤ 1 := by
      have := (le_div_iff₀ h.Λ_pos).mp h.step_le
      linarith
    have hB : ∀ n, L.RB ≤ L.R (θ n) := by
      intro n
      have := excess_nonneg L (θ n) (hmem n)
      unfold PredictionSetting.excess at this
      linarith
    have hdesc : ∀ t, L.R (θ (t + 1)) ≤ L.R (θ t) - η / 2 * ‖gradient L.R (θ t)‖ ^ 2 := by
      intro t
      have hgs : gradientStep η (gradient L.R) (θ t) = θ (t + 1) := by
        unfold gradientStep
        rw [hstep t]
      have hpt : ∀ s ∈ Set.Icc (0 : ℝ) η, θ t - s • gradient L.R (θ t) ∈ D := by
        intro s hs
        apply hseg t
        rw [segment_eq_image']
        refine ⟨s / η, ⟨div_nonneg hs.1 hη.le, (div_le_one hη).mpr hs.2⟩, ?_⟩
        dsimp only
        rw [hstep t]
        have h1 : θ t - η • gradient L.R (θ t) - θ t = -(η • gradient L.R (θ t)) := by abel
        rw [h1, smul_neg, smul_smul, div_mul_cancel₀ s hη.ne']
        abel
      have hθD : θ t ∈ D := hseg t (left_mem_segment ℝ _ _)
      have key := gradient_descent_step L.R (gradient L.R) (θ t) η Λ hη h.Λ_pos.le hΛη
        (fun s hs => risk_hasGradientAt L _ (hDΘ (hpt s hs)))
        (fun s hs => hlip _ (hpt s hs) _ hθD)
      rw [hgs] at key
      exact key
    have hlen : ∀ t, ‖θ (t + 1) - θ t‖ = η * ‖gradient L.R (θ t)‖ := by
      intro t
      have e : θ (t + 1) - θ t = -(η • gradient L.R (θ t)) := by rw [hstep t]; abel
      rw [e, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos hη]
    refine ⟨hdesc, ⟨⟨hmem⟩, hη, fun t => ?_⟩, hlen⟩
    have e : ‖θ (t + 1) - θ t‖ ^ 2 / (2 * η) = η / 2 * ‖gradient L.R (θ t)‖ ^ 2 := by
      rw [hlen t]
      field_simp
      ring
    rw [e]
    exact hdesc t

end
end LTIntRelease.LTInt.Ch5
