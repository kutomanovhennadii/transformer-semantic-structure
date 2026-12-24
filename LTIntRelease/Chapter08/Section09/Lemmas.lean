/- Auxiliary lemmas for the proofs of Section 8.9 of the paper. They are not statements of the paper;
the statements are in `Section09.lean`. -/
import LTIntRelease.Chapter08.Section09.Definitions

namespace LTIntRelease.LTInt.Ch8
open Finset P04 Ch5 Filter Topology
noncomputable section
universe u v
variable {Ω : Type u} [Fintype Ω] {A : Type u} [Fintype A] [DecidableEq A]
  {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {U : SemanticHierarchy Ω}

/-! ### Theorem 777. Gradient training under a comparison of the cost of acquisition -/

/-- The expected risk is continuously differentiable on `Θ`. -/
theorem acquisition_risk_contDiffOn (L : PredictionSetting Ω A E) : ContDiffOn ℝ 1 L.R L.Θ := by
  show ContDiffOn ℝ 1 (fun θ => ∑ ω, L.μ ω * L.textLoss θ (L.Y ω)) L.Θ
  refine ContDiffOn.sum (fun ω _ => ?_)
  refine contDiffOn_const.mul ?_
  show ContDiffOn ℝ 1 (fun θ => ∑ i : Fin (L.Y ω).length,
    -Real.log (L.q θ ((L.Y ω).take i) ((L.Y ω).get i))) L.Θ
  exact ContDiffOn.sum (fun i _ =>
    ((L.q_smooth _ _).log (fun z hz => (L.q_pos z hz _ _).ne')).neg)

/-- The expected risk has a gradient at each point of `Θ`. -/
theorem acquisition_risk_hasGradientAt (L : PredictionSetting Ω A E) (θ : E) (hθ : θ ∈ L.Θ) :
    HasGradientAt L.R (gradient L.R θ) θ :=
  (((acquisition_risk_contDiffOn L).contDiffAt (L.Θ_open.mem_nhds hθ)).differentiableAt
    le_rfl).hasGradientAt

/-- The law vector is continuous in the first law. -/
theorem acquisition_lawVector_continuous {W : Type u} [Fintype W] {E' : Type v}
    [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] (p : W → ℝ) :
    Continuous (fun q : W → ℝ => (lawVector q p : DiscrepancySpace W E')) := by
  unfold lawVector
  refine (WithLp.prod_continuous_equiv_symm 2 _ _).comp (Continuous.prodMk ?_ continuous_const)
  refine (WithLp.prod_continuous_equiv_symm 2 _ _).comp (Continuous.prodMk ?_ continuous_const)
  exact (PiLp.continuous_equiv_symm 2 _).comp
    (continuous_pi fun a => ((continuous_apply a).sub continuous_const).div_const _)

/-- The model law of a natural row is continuous on the admissible domain. -/
theorem acquisition_modelLaw_continuousOn {L : PredictionSetting Ω A E} (r : NaturalRow L U)
    (a : r.Outcome) : ContinuousOn (fun θ => r.modelLaw θ a) L.Θ := by
  cases r with
  | nextSymbol x => exact (L.q_smooth x.1 a).continuousOn
  | continuation x =>
    show ContinuousOn (fun θ => L.modelLaw θ x.1 a) L.Θ
    unfold PredictionSetting.modelLaw
    exact continuousOn_finset_prod _ fun i _ => (L.q_smooth _ _).continuousOn
  | variant k x =>
    show ContinuousOn (fun θ => ∑ w, L.modelLaw θ x.1 w * L.interpretationAt U k x.1 w a) L.Θ
    refine continuousOn_finset_sum _ fun w _ => ContinuousOn.mul ?_ continuousOn_const
    unfold PredictionSetting.modelLaw
    exact continuousOn_finset_prod _ fun i _ => (L.q_smooth _ _).continuousOn

/-- The block of the natural part on a trial without a natural row. -/
theorem acquisition_naturalBlock_none {L : PredictionSetting Ω A E} {C : TrialCatalog.{u}}
    {X : CatalogExecution C E} (N : NaturalReading L U X) (θ : E) (i : C.Index)
    (h : N.row i = none) : N.naturalBlock θ i = 0 := by
  unfold NaturalReading.naturalBlock
  split
  · rfl
  · rename_i r heq
    rw [h] at heq
    exact absurd heq (by simp)

/-- The block of the natural part on a trial with the natural row `r`. -/
theorem acquisition_naturalBlock_some {L : PredictionSetting Ω A E} {C : TrialCatalog.{u}}
    {X : CatalogExecution C E} (N : NaturalReading L U X) (θ : E) (i : C.Index)
    (r : NaturalRow L U) (h : N.row i = some r) :
    N.naturalBlock θ i = Real.sqrt (C.weight i) •
      lawVector (fun a => r.modelLaw θ (N.outcome i r h a))
        (fun a => r.languageLaw (N.outcome i r h a)) := by
  unfold NaturalReading.naturalBlock
  split
  · rename_i heq
    rw [h] at heq
    exact absurd heq (by simp)
  · rename_i r' heq
    have h2 : some r = some r' := h.symm.trans heq
    have hr := Option.some.inj h2
    subst hr
    rfl

/-- The natural part of the vector of trials is continuous on the admissible domain: the
model law of a natural row is a finite product of the continuous predictions of the model. -/
theorem naturalPart_continuousOn {L : PredictionSetting Ω A E} {C : TrialCatalog.{u}}
    {X : CatalogExecution C E} (N : NaturalReading L U X) : ContinuousOn N.naturalPart L.Θ := by
  unfold NaturalReading.naturalPart
  refine (PiLp.continuous_equiv_symm 2 _).comp_continuousOn ?_
  refine continuousOn_pi.2 fun i => ?_
  rcases hr : N.row i with _ | r
  · exact continuousOn_const.congr fun θ _ => acquisition_naturalBlock_none N θ i hr
  · have hq : ContinuousOn (fun θ => fun a => r.modelLaw θ (N.outcome i r hr a)) L.Θ :=
      continuousOn_pi.2 fun a => acquisition_modelLaw_continuousOn r (N.outcome i r hr a)
    exact (((acquisition_lawVector_continuous _).comp_continuousOn hq).const_smul _).congr
      fun θ _ => acquisition_naturalBlock_some N θ i r hr

/-- The distance of two iterates is at most the sum of the steps between them. -/
theorem acquisition_norm_sub_le_sum (θ : ℕ → E) {l T : ℕ} (hT : l ≤ T) :
    ‖θ T - θ l‖ ≤ ∑ t ∈ Finset.Ico l T, ‖θ (t + 1) - θ t‖ :=
  calc ‖θ T - θ l‖ = dist (θ l) (θ T) := by rw [dist_eq_norm, norm_sub_rev]
    _ ≤ ∑ t ∈ Finset.Ico l T, dist (θ t) (θ (t + 1)) := dist_le_Ico_sum_dist θ hT
    _ = ∑ t ∈ Finset.Ico l T, ‖θ (t + 1) - θ t‖ :=
      Finset.sum_congr rfl fun t _ => by rw [dist_eq_norm, norm_sub_rev]

/-- The complement is one minus the squared norm of the vector of discrepancies. -/
theorem acquisition_complement_eq {C : TrialCatalog.{u}} {Θ : Type v} (X : CatalogExecution C Θ)
    (θ : Θ) : X.complement θ = 1 - ‖X.Y θ‖ ^ 2 := by
  have := (X.defect_eq_norm_sq θ).1
  unfold CatalogExecution.defect at this
  linarith

section AcquisitionHelpers
variable {L : PredictionSetting Ω A E} {C : TrialCatalog.{u}} {X : CatalogExecution C E}
  {N : NaturalReading L U X} {η Λ d J K : ℝ} {D : Set E} {θ : ℕ → E} {l : ℕ}

/-- The factor `q = 1 - η/(2K)` lies in `[0,1)`. -/
theorem acquisition_q_bounds (h : AcquisitionComparison N η Λ d J K D θ l) :
    0 ≤ 1 - η / (2 * K) ∧ 1 - η / (2 * K) < 1 := by
  have hK := h.K_pos
  have hη := h.step_pos
  constructor
  · have : η / (2 * K) ≤ 1 := (div_le_one (by positivity)).2 h.rate
    linarith
  · have : 0 < η / (2 * K) := by positivity
    linarith

/-- At a point of the domain the squared gradient is at least `(excess - d)/K`: Cauchy's
inequality with the correction of the cost of acquisition. -/
theorem acquisition_gradient_sq_ge (h : AcquisitionComparison N η Λ d J K D θ l) (z : E)
    (hz : z ∈ D) : (L.excess z - d) / K ≤ ‖gradient L.R z‖ ^ 2 := by
  have hK := h.K_pos
  have hΘ : z ∈ L.Θ := h.admissible hz
  have hℓ : 0 ≤ L.excess z - d := sub_nonneg.2 (h.level z hz)
  rcases hℓ.eq_or_lt with h0 | hpos
  · rw [← h0, zero_div]
    positivity
  · obtain ⟨u, hu1, hu2⟩ := h.progress z hz hpos
    have hg := acquisition_risk_hasGradientAt L z hΘ
    have hf : fderiv ℝ L.R z u = @inner ℝ E _ (gradient L.R z) u := by
      rw [hg.hasFDerivAt.fderiv]
      simp [InnerProductSpace.toDual_apply]
    rw [hf] at hu1
    have h1 : L.excess z - d ≤ ‖gradient L.R z‖ * ‖u‖ := by
      have := real_inner_le_norm (-gradient L.R z) u
      rw [inner_neg_left, norm_neg] at this
      linarith
    have h2 : (L.excess z - d) ^ 2 ≤ ‖gradient L.R z‖ ^ 2 * (K * (L.excess z - d)) :=
      calc (L.excess z - d) ^ 2 ≤ (‖gradient L.R z‖ * ‖u‖) ^ 2 := pow_le_pow_left₀ hpos.le h1 2
        _ = ‖gradient L.R z‖ ^ 2 * ‖u‖ ^ 2 := mul_pow _ _ _
        _ ≤ ‖gradient L.R z‖ ^ 2 * (K * (L.excess z - d)) :=
          mul_le_mul_of_nonneg_left hu2 (sq_nonneg _)
    rw [div_le_iff₀ hK]
    have h3 : (L.excess z - d) * (L.excess z - d) ≤
        (‖gradient L.R z‖ ^ 2 * K) * (L.excess z - d) := by nlinarith
    exact le_of_mul_le_mul_right h3 hpos

/-- One step of the gradient descent from a point of the ball: the point stays in `D`, the excess
over `d` stays nonnegative, it is multiplied by at most `q`, and the length of the step is
bounded by the decrease of the square root of the excess. -/
theorem acquisition_step (h : AcquisitionComparison N η Λ d J K D θ l) (z : E)
    (hz : z ∈ Metric.closedBall (θ l) (4 * Real.sqrt (K * (L.excess (θ l) - d)))) :
    z - η • gradient L.R z ∈ D ∧ 0 ≤ L.excess z - d ∧
    0 ≤ L.excess (z - η • gradient L.R z) - d ∧
    L.excess (z - η • gradient L.R z) - d ≤ (1 - η / (2 * K)) * (L.excess z - d) ∧
    η * ‖gradient L.R z‖ ≤ 4 * Real.sqrt K *
      (Real.sqrt (L.excess z - d) - Real.sqrt (L.excess (z - η • gradient L.R z) - d)) := by
  have hK := h.K_pos
  have hη := h.step_pos
  have hzD : z ∈ D := interior_subset (h.ball hz)
  have hz'D := h.margin z hz
  have hℓ : 0 ≤ L.excess z - d := sub_nonneg.2 (h.level z hzD)
  have hℓ' : 0 ≤ L.excess (z - η • gradient L.R z) - d := sub_nonneg.2 (h.level _ hz'D)
  have hΛη : Λ * η ≤ 1 := by
    have := (le_div_iff₀ h.Λ_pos).mp h.step_le
    linarith
  have hpt : ∀ s ∈ Set.Icc (0 : ℝ) η, z - s • gradient L.R z ∈ D := by
    intro s hs
    apply h.convex.segment_subset hzD hz'D
    rw [segment_eq_image']
    refine ⟨s / η, ⟨div_nonneg hs.1 hη.le, (div_le_one hη).mpr hs.2⟩, ?_⟩
    show z + (s / η) • (z - η • gradient L.R z - z) = z - s • gradient L.R z
    have h1 : z - η • gradient L.R z - z = -(η • gradient L.R z) := by abel
    rw [h1, smul_neg, smul_smul, div_mul_cancel₀ s hη.ne']
    abel
  have hdesc : L.R (z - η • gradient L.R z) ≤ L.R z - η / 2 * ‖gradient L.R z‖ ^ 2 := by
    have key := gradient_descent_step L.R (gradient L.R) z η Λ hη h.Λ_pos.le hΛη
      (fun s hs => acquisition_risk_hasGradientAt L _ (h.admissible (hpt s hs)))
      (fun s hs => h.lipschitz _ (hpt s hs) _ hzD)
    unfold gradientStep at key
    exact key
  have hex : L.excess (z - η • gradient L.R z) - d ≤
      L.excess z - d - η / 2 * ‖gradient L.R z‖ ^ 2 := by
    unfold PredictionSetting.excess
    linarith
  have hgs := acquisition_gradient_sq_ge h z hzD
  have hqs : L.excess (z - η • gradient L.R z) - d ≤ (1 - η / (2 * K)) * (L.excess z - d) := by
    have e : (1 - η / (2 * K)) * (L.excess z - d) =
        (L.excess z - d) - η / 2 * ((L.excess z - d) / K) := by ring
    have := mul_le_mul_of_nonneg_left hgs (by positivity : 0 ≤ η / 2)
    linarith
  refine ⟨hz'D, hℓ, hℓ', hqs, ?_⟩
  have hs : 0 < Real.sqrt K := Real.sqrt_pos.2 hK
  have hsq : Real.sqrt K ^ 2 = K := Real.sq_sqrt hK.le
  have ha : Real.sqrt (L.excess z - d) ^ 2 = L.excess z - d := Real.sq_sqrt hℓ
  have hb : Real.sqrt (L.excess (z - η • gradient L.R z) - d) ^ 2 =
      L.excess (z - η • gradient L.R z) - d := Real.sq_sqrt hℓ'
  have hb0 := Real.sqrt_nonneg (L.excess (z - η • gradient L.R z) - d)
  have hba : Real.sqrt (L.excess (z - η • gradient L.R z) - d) ≤ Real.sqrt (L.excess z - d) :=
    Real.sqrt_le_sqrt (by nlinarith [sq_nonneg ‖gradient L.R z‖])
  have haG : Real.sqrt (L.excess z - d) ≤ ‖gradient L.R z‖ * Real.sqrt K := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    rw [mul_pow, hsq]
    exact (div_le_iff₀ hK).1 hgs
  rcases (norm_nonneg (gradient L.R z)).eq_or_lt with hG | hG
  · rw [← hG, mul_zero]
    exact mul_nonneg (by positivity) (sub_nonneg.2 hba)
  · have e1 : η / 2 * ‖gradient L.R z‖ ^ 2 ≤
        (Real.sqrt (L.excess z - d) - Real.sqrt (L.excess (z - η • gradient L.R z) - d)) *
          (Real.sqrt (L.excess z - d) + Real.sqrt (L.excess (z - η • gradient L.R z) - d)) := by
      nlinarith [ha, hb, hex]
    have e2 : (Real.sqrt (L.excess z - d) -
          Real.sqrt (L.excess (z - η • gradient L.R z) - d)) *
        (Real.sqrt (L.excess z - d) + Real.sqrt (L.excess (z - η • gradient L.R z) - d)) ≤
        (Real.sqrt (L.excess z - d) - Real.sqrt (L.excess (z - η • gradient L.R z) - d)) *
          (2 * (‖gradient L.R z‖ * Real.sqrt K)) :=
      mul_le_mul_of_nonneg_left (by linarith) (sub_nonneg.2 hba)
    have e3 : (η * ‖gradient L.R z‖) * ‖gradient L.R z‖ ≤
        (4 * Real.sqrt K * (Real.sqrt (L.excess z - d) -
          Real.sqrt (L.excess (z - η • gradient L.R z) - d))) * ‖gradient L.R z‖ := by
      nlinarith [e1, e2]
    exact le_of_mul_le_mul_right e3 hG

/-- The iterates from the step `l` stay in the ball, the lengths of the steps are bounded by the
decrease of the square root of the excess, and the excess over `d` decreases geometrically. -/
theorem acquisition_aux (h : AcquisitionComparison N η Λ d J K D θ l) :
    ∀ T, l ≤ T →
      θ T ∈ Metric.closedBall (θ l) (4 * Real.sqrt (K * (L.excess (θ l) - d))) ∧
      ∑ t ∈ Finset.Ico l T, ‖θ (t + 1) - θ t‖ ≤
        4 * Real.sqrt K *
          (Real.sqrt (L.excess (θ l) - d) - Real.sqrt (L.excess (θ T) - d)) ∧
      L.excess (θ T) - d ≤ (1 - η / (2 * K)) ^ (T - l) * (L.excess (θ l) - d) := by
  have hK := h.K_pos
  have hq := acquisition_q_bounds h
  intro T hT
  induction T, hT using Nat.le_induction with
  | base =>
    refine ⟨Metric.mem_closedBall_self (by positivity), ?_, ?_⟩
    · simp
    · simp
  | succ T hT ih =>
    obtain ⟨hmem, hsum, hqT⟩ := ih
    have hs := acquisition_step h (θ T) hmem
    rw [← h.step T hT] at hs
    obtain ⟨-, hℓ, hℓ', hqs, hlen⟩ := hs
    have hnorm : ‖θ (T + 1) - θ T‖ = η * ‖gradient L.R (θ T)‖ := by
      rw [h.step T hT]
      have e : θ T - η • gradient L.R (θ T) - θ T = -(η • gradient L.R (θ T)) := by abel
      rw [e, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos h.step_pos]
    have hsum' : ∑ t ∈ Finset.Ico l (T + 1), ‖θ (t + 1) - θ t‖ ≤
        4 * Real.sqrt K *
          (Real.sqrt (L.excess (θ l) - d) - Real.sqrt (L.excess (θ (T + 1)) - d)) := by
      rw [Finset.sum_Ico_succ_top hT, hnorm]
      nlinarith [hsum, hlen]
    refine ⟨?_, hsum', ?_⟩
    · rw [Metric.mem_closedBall]
      have h1 := acquisition_norm_sub_le_sum θ (show l ≤ T + 1 by omega)
      have h2 := Real.sqrt_nonneg (L.excess (θ (T + 1)) - d)
      have h3 := Real.sqrt_nonneg K
      rw [dist_eq_norm, Real.sqrt_mul hK.le]
      nlinarith [h1, hsum', h2, h3]
    · have e : T + 1 - l = (T - l) + 1 := by omega
      rw [e, pow_succ]
      calc L.excess (θ (T + 1)) - d ≤ (1 - η / (2 * K)) * (L.excess (θ T) - d) := hqs
        _ ≤ (1 - η / (2 * K)) * ((1 - η / (2 * K)) ^ (T - l) * (L.excess (θ l) - d)) :=
          mul_le_mul_of_nonneg_left hqT hq.1
        _ = (1 - η / (2 * K)) ^ (T - l) * (1 - η / (2 * K)) * (L.excess (θ l) - d) := by ring

/-- The iterates from the step `l` stay in the closed ball. -/
theorem acquisition_mem (h : AcquisitionComparison N η Λ d J K D θ l) (T : ℕ) (hT : l ≤ T) :
    θ T ∈ Metric.closedBall (θ l) (4 * Real.sqrt (K * (L.excess (θ l) - d))) :=
  (acquisition_aux h T hT).1

/-- The length of the path from the step `l` to the step `T` is at most
`4 √K (√L_l - √L_T)`. -/
theorem acquisition_path_length (h : AcquisitionComparison N η Λ d J K D θ l) (T : ℕ)
    (hT : l ≤ T) :
    ∑ t ∈ Finset.Ico l T, ‖θ (t + 1) - θ t‖ ≤
      4 * Real.sqrt K *
        (Real.sqrt (L.excess (θ l) - d) - Real.sqrt (L.excess (θ T) - d)) :=
  (acquisition_aux h T hT).2.1

/-- The excess over `d` decreases at least geometrically with the factor `q`. -/
theorem acquisition_excess_le (h : AcquisitionComparison N η Λ d J K D θ l) (T : ℕ)
    (hT : l ≤ T) :
    L.excess (θ T) - d ≤ (1 - η / (2 * K)) ^ (T - l) * (L.excess (θ l) - d) :=
  (acquisition_aux h T hT).2.2

/-- The iterates from the step `l` lie in the domain `D`. -/
theorem acquisition_mem_D (h : AcquisitionComparison N η Λ d J K D θ l) (T : ℕ) (hT : l ≤ T) :
    θ T ∈ D :=
  interior_subset (h.ball (acquisition_mem h T hT))

/-- The excess over `d` is nonnegative along the iterates from the step `l`. -/
theorem acquisition_level_nonneg (h : AcquisitionComparison N η Λ d J K D θ l) (T : ℕ)
    (hT : l ≤ T) : 0 ≤ L.excess (θ T) - d :=
  sub_nonneg.2 (h.level _ (acquisition_mem_D h T hT))

/-- The excess over `d` tends to zero. -/
theorem acquisition_excess_tendsto_zero (h : AcquisitionComparison N η Λ d J K D θ l) :
    Tendsto (fun T => L.excess (θ T) - d) atTop (𝓝 0) := by
  have hq := acquisition_q_bounds h
  have hpow : Tendsto (fun T : ℕ => (1 - η / (2 * K)) ^ (T - l) * (L.excess (θ l) - d)) atTop
      (𝓝 0) := by
    have h1 := ((tendsto_pow_atTop_nhds_zero_of_lt_one hq.1 hq.2).comp
      (tendsto_sub_atTop_nat l)).mul_const (L.excess (θ l) - d)
    rw [zero_mul] at h1
    exact h1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hpow ?_ ?_
  · filter_upwards [eventually_ge_atTop l] with T hT using acquisition_level_nonneg h T hT
  · filter_upwards [eventually_ge_atTop l] with T hT using acquisition_excess_le h T hT

/-- Convergence of the iterates to a trained configuration of the excess `d` inside `D`. -/
theorem acquisition_limit (h : AcquisitionComparison N η Λ d J K D θ l) :
    ∃ θ' : E, Tendsto θ atTop (𝓝 θ') ∧ L.IsTrained η θ' ∧ L.excess θ' = d ∧
      θ' ∈ interior D := by
  haveI : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hK := h.K_pos
  have hsum : Summable (fun k : ℕ => dist (θ (l + k)) (θ (l + k + 1))) := by
    refine summable_of_sum_range_le
      (c := 4 * Real.sqrt K * Real.sqrt (L.excess (θ l) - d)) (fun k => dist_nonneg) (fun n => ?_)
    have e : ∑ k ∈ Finset.range n, dist (θ (l + k)) (θ (l + k + 1)) =
        ∑ t ∈ Finset.Ico l (l + n), ‖θ (t + 1) - θ t‖ := by
      rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
      exact Finset.sum_congr rfl fun k _ => by rw [dist_eq_norm, norm_sub_rev]
    rw [e]
    have h1 := acquisition_path_length h (l + n) (by omega)
    have h2 := Real.sqrt_nonneg (L.excess (θ (l + n)) - d)
    have h3 := Real.sqrt_nonneg K
    nlinarith [h1, h2, h3]
  obtain ⟨θ', hθ'⟩ := cauchySeq_tendsto_of_complete
    (cauchySeq_of_summable_dist (f := fun k => θ (l + k)) hsum)
  have hshift : Tendsto (fun n => θ (n + l)) atTop (𝓝 θ') := by
    have e : (fun n => θ (n + l)) = fun n => θ (l + n) := funext fun n => by rw [Nat.add_comm]
    rw [e]
    exact hθ'
  have hlim : Tendsto θ atTop (𝓝 θ') := (tendsto_add_atTop_iff_nat l).1 hshift
  have hball : θ' ∈ Metric.closedBall (θ l) (4 * Real.sqrt (K * (L.excess (θ l) - d))) :=
    Metric.isClosed_closedBall.mem_of_tendsto hlim
      (eventually_atTop.2 ⟨l, fun T hT => acquisition_mem h T hT⟩)
  have hint : θ' ∈ interior D := h.ball hball
  have hΘ : θ' ∈ L.Θ := h.admissible (interior_subset hint)
  have hcont : Tendsto (fun T => L.excess (θ T)) atTop (𝓝 (L.excess θ')) := by
    have hR := ((acquisition_risk_contDiffOn L).continuousOn.continuousAt
      (L.Θ_open.mem_nhds hΘ))
    exact (hR.tendsto.comp hlim).sub_const L.RB
  have hex : L.excess θ' - d = 0 :=
    tendsto_nhds_unique (hcont.sub_const d) (acquisition_excess_tendsto_zero h)
  have hex' : L.excess θ' = d := by linarith
  refine ⟨θ', hlim, ⟨hΘ, ⟨fun k => θ (k + l), ⟨h.step_pos, fun k => ?_, fun k => ?_⟩, hshift⟩,
    ?_⟩, hex', hint⟩
  · exact h.admissible (acquisition_mem_D h (k + l) (by omega))
  · show θ (k + 1 + l) = θ (k + l) - η • gradient L.R (θ (k + l))
    have e : k + 1 + l = (k + l) + 1 := by omega
    rw [e]
    exact h.step (k + l) (by omega)
  · show ∀ᶠ z in 𝓝 θ', L.R θ' ≤ L.R z
    filter_upwards [mem_interior_iff_mem_nhds.1 hint] with z hz
    have := h.level z hz
    unfold PredictionSetting.excess at this hex'
    linarith

/-- The vector of discrepancies at a point of the domain is bounded by the bound of Theorem 777. -/
theorem acquisition_Y_bound (h : AcquisitionComparison N η Λ d J K D θ l) (T : ℕ) (hT : l ≤ T) :
    ‖X.Y (θ T)‖ ≤ acquisitionBound N d J K (θ l) +
      (Real.sqrt N.kappa - 4 * Real.sqrt (K / J)) * Real.sqrt (L.excess (θ T) - d) := by
  have hK := h.K_pos
  have hJ := h.J_pos
  have hTD : θ T ∈ D := acquisition_mem_D h T hT
  have hlD : θ l ∈ D := acquisition_mem_D h l le_rfl
  have hTΘ : θ T ∈ L.Θ := h.admissible hTD
  obtain ⟨⟨hκ, hnat⟩, -, -⟩ := natural_part_of_defect N
  have hL0 := acquisition_level_nonneg h T hT
  have hX : ‖N.naturalPart (θ T)‖ ≤
      Real.sqrt (N.kappa * d) + Real.sqrt N.kappa * Real.sqrt (L.excess (θ T) - d) := by
    have h1 := hnat (θ T) hTΘ
    have hA : 0 ≤ Real.sqrt (N.kappa * d) := Real.sqrt_nonneg _
    have hB : 0 ≤ Real.sqrt N.kappa * Real.sqrt (L.excess (θ T) - d) :=
      mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    have hA2 : Real.sqrt (N.kappa * d) ^ 2 = N.kappa * d :=
      Real.sq_sqrt (mul_nonneg hκ h.d_nonneg)
    have hB2 : (Real.sqrt N.kappa * Real.sqrt (L.excess (θ T) - d)) ^ 2 =
        N.kappa * (L.excess (θ T) - d) := by
      rw [mul_pow, Real.sq_sqrt hκ, Real.sq_sqrt hL0]
    by_contra hcon
    push_neg at hcon
    have h2 := mul_self_lt_mul_self (add_nonneg hA hB) hcon
    nlinarith [mul_nonneg hA hB]
  have hV : ‖N.residualPart (θ T)‖ ≤ ‖N.residualPart (θ l)‖ + 4 * Real.sqrt (K / J) *
      (Real.sqrt (L.excess (θ l) - d) - Real.sqrt (L.excess (θ T) - d)) := by
    have h1 := h.residual (θ T) hTD (θ l) hlD
    have h2 : ‖θ T - θ l‖ ≤ 4 * Real.sqrt K *
        (Real.sqrt (L.excess (θ l) - d) - Real.sqrt (L.excess (θ T) - d)) :=
      (acquisition_norm_sub_le_sum θ hT).trans (acquisition_path_length h T hT)
    have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 1 / Real.sqrt J)
    have h4 : ‖N.residualPart (θ T)‖ - ‖N.residualPart (θ l)‖ ≤
        ‖N.residualPart (θ T) - N.residualPart (θ l)‖ := norm_sub_norm_le _ _
    have e : 1 / Real.sqrt J * (4 * Real.sqrt K *
        (Real.sqrt (L.excess (θ l) - d) - Real.sqrt (L.excess (θ T) - d))) =
        4 * Real.sqrt (K / J) *
          (Real.sqrt (L.excess (θ l) - d) - Real.sqrt (L.excess (θ T) - d)) := by
      rw [Real.sqrt_div hK.le]
      ring
    linarith
  have hY : X.Y (θ T) = N.naturalPart (θ T) + N.residualPart (θ T) := by
    unfold NaturalReading.residualPart
    abel
  calc ‖X.Y (θ T)‖ ≤ ‖N.naturalPart (θ T)‖ + ‖N.residualPart (θ T)‖ := by
        rw [hY]
        exact norm_add_le _ _
    _ ≤ _ := by
        unfold acquisitionBound
        nlinarith [hX, hV]

/-- The square root of the defect along the iterates from the step `l` (estimate (growth)). -/
theorem acquisition_sqrt_defect (h : AcquisitionComparison N η Λ d J K D θ l) (T : ℕ)
    (hT : l ≤ T) :
    Real.sqrt (X.defect (θ T)) ≤ acquisitionBound N d J K (θ l) +
      (Real.sqrt N.kappa - 4 * Real.sqrt (K / J)) * Real.sqrt (L.excess (θ T) - d) := by
  rw [(X.defect_eq_norm_sq (θ T)).1, Real.sqrt_sq (norm_nonneg _)]
  exact acquisition_Y_bound h T hT

/-- The vector of discrepancies converges along the iterates. -/
theorem acquisition_Y_tendsto (h : AcquisitionComparison N η Λ d J K D θ l) {θ' : E}
    (hlim : Tendsto θ atTop (𝓝 θ')) (hint : θ' ∈ interior D) :
    Tendsto (fun T => X.Y (θ T)) atTop (𝓝 (N.naturalPart θ' + N.residualPart θ')) := by
  have hJ := h.J_pos
  have hΘ : θ' ∈ L.Θ := h.admissible (interior_subset hint)
  have hnat : Tendsto (fun T => N.naturalPart (θ T)) atTop (𝓝 (N.naturalPart θ')) :=
    ((naturalPart_continuousOn N).continuousAt (L.Θ_open.mem_nhds hΘ)).tendsto.comp hlim
  have hV : Tendsto (fun T => N.residualPart (θ T)) atTop (𝓝 (N.residualPart θ')) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have h1 : Tendsto (fun T => (1 / Real.sqrt J) * ‖θ T - θ'‖) atTop (𝓝 0) := by
      have := (tendsto_iff_norm_sub_tendsto_zero.1 hlim).const_mul (1 / Real.sqrt J)
      rw [mul_zero] at this
      exact this
    refine squeeze_zero' (Eventually.of_forall fun T => norm_nonneg _) ?_ h1
    filter_upwards [eventually_ge_atTop l] with T hT
    exact h.residual _ (acquisition_mem_D h T hT) _ (interior_subset hint)
  have e : (fun T => X.Y (θ T)) =
      fun T => N.naturalPart (θ T) + N.residualPart (θ T) := by
    funext T
    unfold NaturalReading.residualPart
    abel
  rw [e]
  exact hnat.add hV

/-- The limit of the complement exists and is at least `1 - F²`. -/
theorem acquisition_complement_limit (h : AcquisitionComparison N η Λ d J K D θ l) :
    ∃ cInf : ℝ, Tendsto (fun T => X.complement (θ T)) atTop (𝓝 cInf) ∧
      1 - acquisitionBound N d J K (θ l) ^ 2 ≤ cInf := by
  obtain ⟨θ', hlim, -, -, hint⟩ := acquisition_limit h
  have hY := acquisition_Y_tendsto h hlim hint
  refine ⟨1 - ‖N.naturalPart θ' + N.residualPart θ'‖ ^ 2, ?_, ?_⟩
  · exact (((hY.norm).pow 2).const_sub 1).congr fun T => (acquisition_complement_eq X (θ T)).symm
  · have hz := acquisition_excess_tendsto_zero h
    have hsq : Tendsto (fun T => Real.sqrt (L.excess (θ T) - d)) atTop (𝓝 0) := by
      have := (Real.continuous_sqrt.tendsto 0).comp hz
      rw [Real.sqrt_zero] at this
      exact this
    have hR : Tendsto (fun T => acquisitionBound N d J K (θ l) +
        (Real.sqrt N.kappa - 4 * Real.sqrt (K / J)) * Real.sqrt (L.excess (θ T) - d)) atTop
        (𝓝 (acquisitionBound N d J K (θ l) +
          (Real.sqrt N.kappa - 4 * Real.sqrt (K / J)) * 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.mul hsq)
    have hle := le_of_tendsto_of_tendsto hY.norm hR
      (by filter_upwards [eventually_ge_atTop l] with T hT using acquisition_Y_bound h T hT)
    rw [mul_zero, add_zero] at hle
    have := pow_le_pow_left₀ (norm_nonneg _) hle 2
    linarith

end AcquisitionHelpers

/-- The limit value of `𝒞` in Theorem 777 is at least `1 - F²`: in the limit `‖Y_∞‖ ≤ F`. -/
theorem limit_complement_ge {L : PredictionSetting Ω A E} {C : TrialCatalog.{u}}
    {X : CatalogExecution C E} (N : NaturalReading L U X) (η Λ d J K : ℝ) (D : Set E)
    (θ : ℕ → E) (l : ℕ) (h : AcquisitionComparison N η Λ d J K D θ l) (cInf : ℝ)
    (hc : Tendsto (fun T => X.complement (θ T)) atTop (𝓝 cInf)) :
    1 - acquisitionBound N d J K (θ l) ^ 2 ≤ cInf := by
  obtain ⟨c0, hc0, hge⟩ := acquisition_complement_limit h
  rw [tendsto_nhds_unique hc hc0]
  exact hge

/-! ### Lemma 778. Progress condition through the gradient -/

/-- The derivative of a differentiable function is the inner product with its gradient. -/
theorem progress_fderiv_apply (R : E → ℝ) (z : E) (hR : DifferentiableAt ℝ R z) (u : E) :
    fderiv ℝ R z u = @inner ℝ E _ (gradient R z) u := by
  rw [hR.hasGradientAt.hasFDerivAt.fderiv]
  simp [InnerProductSpace.toDual_apply]

/-- Against a vector of a subspace a vector acts as its orthogonal projection onto the subspace. -/
theorem progress_inner_projection (S : Submodule ℝ E) (g u : E) (hu : u ∈ S) :
    @inner ℝ E _ g u = @inner ℝ E _ (S.orthogonalProjection g : E) u := by
  have h := S.orthogonalProjection_inner_eq_zero g u hu
  rw [inner_sub_left] at h
  linarith

end
end LTIntRelease.LTInt.Ch8
