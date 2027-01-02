/- Chapter 8, Section 8.9 of the paper: "Cost of Acquisition and an Estimate of the Defect".
Theorem 777, Lemma 778. -/
import LTIntRelease.Chapter08.Section09.Lemmas

namespace LTIntRelease.LTInt.Ch8
open Finset P04 Ch5 Filter Topology
noncomputable section
universe u v
variable {Ω : Type u} [Fintype Ω] {A : Type u} [Fintype A] [DecidableEq A]
  {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {U : SemanticHierarchy Ω}

/-! ### Theorem 777. Training under a comparison of the cost of acquisition -/

/-- Theorem 777. Training under a comparison of the cost of acquisition. The training is given by a
method that sufficiently decreases the risk; `descent_acquisition` in `Section09/Lemmas.lean` shows that
full gradient descent is such a method with `c = 1`. -/
theorem training_under_acquisition_cost {L : PredictionSetting Ω A E} {C : TrialCatalog.{u}}
    {X : CatalogExecution C E} (N : NaturalReading L U X) (η c d J K : ℝ) (D : Set E)
    (θ : ℕ → E) (l : ℕ) (h : AcquisitionComparison N η c d J K D θ l) :
    let q := 1 - η / (2 * K)
    let s := 4 * Real.sqrt (K / J)
    let F := acquisitionBound N d J K (θ l)
    -- 1. convergence to a trained configuration and the two estimates
    ((∃ θ' : E, Tendsto θ atTop (𝓝 θ') ∧ L.IsTrained θ' ∧ L.excess θ' = d) ∧
      ∀ T, l ≤ T → L.excess (θ T) - d ≤ q ^ (T - l) * (L.excess (θ l) - d) ∧
        Real.sqrt (X.defect (θ T)) ≤
          F + (Real.sqrt N.kappa - s) * Real.sqrt (L.excess (θ T) - d)) ∧
    -- 2. for `s < √κ` the bound decreases with `L_T`; an explicit nonincreasing bound
    (s < Real.sqrt N.kappa →
      StrictMonoOn (fun r => F + (Real.sqrt N.kappa - s) * Real.sqrt r) (Set.Ici 0) ∧
      (∀ T, l ≤ T → Real.sqrt (X.defect (θ T)) ≤ F + (Real.sqrt N.kappa - s) *
        (Real.sqrt (q ^ (T - l)) * Real.sqrt (L.excess (θ l) - d))) ∧
      ∀ T T', l ≤ T → T ≤ T' →
        F + (Real.sqrt N.kappa - s) *
            (Real.sqrt (q ^ (T' - l)) * Real.sqrt (L.excess (θ l) - d)) ≤
          F + (Real.sqrt N.kappa - s) *
            (Real.sqrt (q ^ (T - l)) * Real.sqrt (L.excess (θ l) - d))) ∧
    -- 3. the limit of `𝒞` exists
    ∃ cInf : ℝ, Tendsto (fun T => X.complement (θ T)) atTop (𝓝 cInf) ∧
      -- 4. a strict decrease of the defect between the start and the limit
      (F < ‖N.naturalPart (θ l)‖ - ‖N.residualPart (θ l)‖ →
        (‖N.naturalPart (θ l)‖ - ‖N.residualPart (θ l)‖) ^ 2 - F ^ 2 ≤
            cInf - X.complement (θ l) ∧
          0 < (‖N.naturalPart (θ l)‖ - ‖N.residualPart (θ l)‖) ^ 2 - F ^ 2) := by
  dsimp only
  obtain ⟨θ', hlim, htr, hex, -⟩ := acquisition_limit h
  have hq := acquisition_q_bounds h
  obtain ⟨cInf, hc, hcge⟩ := acquisition_complement_limit h
  refine ⟨⟨⟨θ', hlim, htr, hex⟩, fun T hT =>
    ⟨acquisition_excess_le h T hT, acquisition_sqrt_defect h T hT⟩⟩, ?_, cInf, hc, ?_⟩
  · intro hlt
    have hc0 : 0 < Real.sqrt N.kappa - 4 * Real.sqrt (K / J) := sub_pos.2 hlt
    refine ⟨?_, ?_, ?_⟩
    · intro a ha b hb hab
      have h1 := Real.sqrt_lt_sqrt (Set.mem_Ici.1 ha) hab
      have h2 := mul_lt_mul_of_pos_left h1 hc0
      show _ + _ * Real.sqrt a < _ + _ * Real.sqrt b
      linarith
    · intro T hT
      have h1 := acquisition_sqrt_defect h T hT
      have h2 : Real.sqrt (L.excess (θ T) - d) ≤
          Real.sqrt ((1 - η / (2 * K)) ^ (T - l)) * Real.sqrt (L.excess (θ l) - d) := by
        rw [← Real.sqrt_mul (pow_nonneg hq.1 _)]
        exact Real.sqrt_le_sqrt (acquisition_excess_le h T hT)
      have h3 := mul_le_mul_of_nonneg_left h2 hc0.le
      linarith
    · intro T T' hT hTT'
      have h1 : (1 - η / (2 * K)) ^ (T' - l) ≤ (1 - η / (2 * K)) ^ (T - l) :=
        pow_le_pow_of_le_one hq.1 hq.2.le (by omega)
      have h2 := Real.sqrt_le_sqrt h1
      have h3 := mul_le_mul_of_nonneg_right h2 (Real.sqrt_nonneg (L.excess (θ l) - d))
      have h4 := mul_le_mul_of_nonneg_left h3 hc0.le
      linarith
  · intro hF
    have hF0 : 0 ≤ acquisitionBound N d J K (θ l) := by
      unfold acquisitionBound
      positivity
    have hnat : N.naturalPart (θ l) = X.Y (θ l) - N.residualPart (θ l) := by
      unfold NaturalReading.residualPart
      abel
    have hn : ‖N.naturalPart (θ l)‖ ≤ ‖X.Y (θ l)‖ + ‖N.residualPart (θ l)‖ := by
      rw [hnat]
      exact norm_sub_le _ _
    have hsq := pow_le_pow_left₀ (hF0.trans hF.le) (show ‖N.naturalPart (θ l)‖ -
      ‖N.residualPart (θ l)‖ ≤ ‖X.Y (θ l)‖ by linarith) 2
    have hCl := acquisition_complement_eq X (θ l)
    have hpos := mul_pos (sub_pos.2 hF)
      (by linarith : 0 < ‖N.naturalPart (θ l)‖ - ‖N.residualPart (θ l)‖ +
        acquisitionBound N d J K (θ l))
    constructor
    · nlinarith
    · nlinarith

/-! ### Lemma 778. Progress condition through the gradient -/

/-- Lemma 778 for `c = 1`. -/
theorem progress_iff_gradient_one (R : E → ℝ) (z : E) (hR : DifferentiableAt ℝ R z)
    (S : Submodule ℝ E) (l K : ℝ) (hl : 0 < l) (hK : 0 < K) :
    (∃ u ∈ S, fderiv ℝ R z u ≤ -l ∧ ‖u‖ ^ 2 ≤ K * l) ↔
      l / K ≤ ‖S.orthogonalProjection (gradient R z)‖ ^ 2 := by
  have hnorm : ‖S.orthogonalProjection (gradient R z)‖ =
      ‖(S.orthogonalProjection (gradient R z) : E)‖ := rfl
  have hmem : (S.orthogonalProjection (gradient R z) : E) ∈ S :=
    (S.orthogonalProjection (gradient R z)).2
  rw [hnorm]
  set w : E := (S.orthogonalProjection (gradient R z) : E) with hw
  constructor
  · rintro ⟨u, hu, h1, h2⟩
    rw [progress_fderiv_apply R z hR u, progress_inner_projection S _ u hu] at h1
    have h3 : l ≤ ‖w‖ * ‖u‖ := by
      have := real_inner_le_norm (-w) u
      rw [inner_neg_left, norm_neg] at this
      linarith
    have h4 : l ^ 2 ≤ ‖w‖ ^ 2 * (K * l) :=
      calc l ^ 2 ≤ (‖w‖ * ‖u‖) ^ 2 := pow_le_pow_left₀ hl.le h3 2
        _ = ‖w‖ ^ 2 * ‖u‖ ^ 2 := mul_pow _ _ _
        _ ≤ ‖w‖ ^ 2 * (K * l) := mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
    rw [div_le_iff₀ hK]
    have h5 : l * l ≤ (‖w‖ ^ 2 * K) * l := by nlinarith
    exact le_of_mul_le_mul_right h5 hl
  · intro h
    have hKl : l ≤ ‖w‖ ^ 2 * K := (div_le_iff₀ hK).1 h
    have hn : 0 < ‖w‖ ^ 2 := lt_of_lt_of_le (div_pos hl hK) h
    have hu : (-(l / ‖w‖ ^ 2)) • w ∈ S := S.smul_mem _ hmem
    refine ⟨_, hu, ?_, ?_⟩
    · rw [progress_fderiv_apply R z hR, progress_inner_projection S _ _ hu, inner_smul_right,
        real_inner_self_eq_norm_sq]
      have e : -(l / ‖w‖ ^ 2) * ‖w‖ ^ 2 = -l := by field_simp
      exact le_of_eq e
    · rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
      have e : (-(l / ‖w‖ ^ 2)) ^ 2 * ‖w‖ ^ 2 = l ^ 2 / ‖w‖ ^ 2 := by
        field_simp
        ring
      rw [e, div_le_iff₀ hn]
      nlinarith

/-- Lemma 778. Progress condition through the gradient. `S` is the linear subspace of admissible
corrections and `c` is the constant of the estimate of the gradient by the length of the step. -/
theorem progress_iff_gradient (R : E → ℝ) (z : E) (hR : DifferentiableAt ℝ R z)
    (S : Submodule ℝ E) (l K c : ℝ) (hl : 0 < l) (hK : 0 < K) (hc : 0 < c) :
    (∃ u ∈ S, fderiv ℝ R z u ≤ -l ∧ c ^ 2 * ‖u‖ ^ 2 ≤ K * l) ↔
      c ^ 2 * l / K ≤ ‖S.orthogonalProjection (gradient R z)‖ ^ 2 := by
  have hc2 : 0 < c ^ 2 := by positivity
  have h := progress_iff_gradient_one R z hR S l (K / c ^ 2) hl (by positivity)
  have e1 : l / (K / c ^ 2) = c ^ 2 * l / K := by
    field_simp
    ring
  have e2 : ∀ u : E, ‖u‖ ^ 2 ≤ K / c ^ 2 * l ↔ c ^ 2 * ‖u‖ ^ 2 ≤ K * l := by
    intro u
    rw [div_mul_eq_mul_div, le_div_iff₀ hc2, mul_comm (‖u‖ ^ 2)]
  rw [e1] at h
  simpa only [e2] using h

end
end LTIntRelease.LTInt.Ch8
