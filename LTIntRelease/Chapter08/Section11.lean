/- Chapter 8, Section 8.11 of the paper: "Directed Change of the Homomorphism Defect".
Theorem 788, Corollary 789, Proposition 790, Lemma 792. -/
import LTIntRelease.Chapter08.Section11.Lemmas

namespace LTIntRelease.LTInt.Ch8
open Finset P04 Ch5 Filter Topology MeasureTheory
noncomputable section
universe u v w

/-! ### The error weighted by the saving and the directed estimate -/

/-! ### Theorem 788. Differential condition for the decrease of the defect -/

variable {Ω : Type u} [Fintype Ω] {A : Type u} [Fintype A] [DecidableEq A]
  {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
section Adjoint
variable {L : PredictionSetting Ω A E} {C : TrialCatalog.{u}} {X : CatalogExecution C E}
  [∀ i, CompleteSpace (X.Port i)] {θ : ℕ → E} {I : Set ℕ}
open ContinuousLinearMap (adjoint)

/-- Theorem 788. Differential condition for the decrease of the defect. Here
`w = z - T Y`, `B = T* A - U` and the estimates are required, at the steps under consideration
`t ∈ I`, for the vector of actual discrepancies `u = Y_t`. On a smooth segment the directed estimate
holds step by step; for a piecewise smooth route the beginning of `t₀` steps is discarded, and the
separately proved losses `j` at the changes of route enter the remainder. -/
theorem differential_condition (g : TrialGeometry L X θ I) (η Λ : ℝ)
    (hθ : L.SmoothTraining η Λ θ) (W : ℕ → C.History → ExecutionWays.{w})
    (ρ m : ℝ) (hρ : 0 ≤ ρ) (hρ1 : ρ < 1) (hm : 0 < m) (b : ℕ → ℝ)
    (hB : ∀ t ∈ I, ‖adjoint ((adjoint g.T).comp (g.Az t) - g.U t) (X.Y (θ t))‖ ≤
      ρ * ‖adjoint (g.U t) (X.Y (θ t))‖)
    (hU : ∀ t ∈ I, m * weightedBlocks (fun h => (W t h).saving) (X.Y (θ t)) ≤
      ‖adjoint (g.U t) (X.Y (θ t))‖ ^ 2)
    (hw : ∀ t ∈ I, ‖adjoint (g.Az t) (naturalError L (θ t) - g.T (X.Y (θ t)))‖ ≤ b t)
    (hb : Summable (fun t => b t ^ 2)) :
    let a := η * (1 - ρ) * m
    let r := fun t => η * b t ^ 2 / (1 - ρ) + g.M * η ^ 2 / 2 * ‖gradient L.R (θ t)‖ ^ 2
    -- the directed estimate at the smooth steps
    (0 < a ∧ (∀ t, 0 ≤ r t) ∧ Summable r ∧ ∀ t ∈ I, a * savingError X W θ t - r t ≤
      X.complement (θ (t + 1)) - X.complement (θ t)) ∧
    -- piecewise smooth routes
    ∀ (t₀ : ℕ) (j : ℕ → ℝ), RouteLosses X W θ I t₀ a j →
      DirectedDecrease X (fun t => W (t + t₀)) (fun t => θ (t + t₀)) a
        (fun t => routedRemainder I r j (t + t₀)) := by
  intro a r
  suffices hmain : 0 < a ∧ (∀ t, 0 ≤ r t) ∧ Summable r ∧ ∀ t ∈ I, a * savingError X W θ t - r t ≤
      X.complement (θ (t + 1)) - X.complement (θ t) from
    ⟨hmain, fun t₀ j hj => directed_of_routes X W θ I t₀ a r j hmain.1 hmain.2.1 hmain.2.2.1
      hmain.2.2.2 hj⟩
  have hη : 0 < η := hθ.step_pos
  have hρ' : 0 < 1 - ρ := by linarith
  have hM : 0 ≤ g.M := g.M_nonneg
  have hsum : Summable (fun t => ‖gradient L.R (θ t)‖ ^ 2) :=
    (risk_decrease L η Λ θ hθ).2.1.1
  refine ⟨mul_pos (mul_pos hη hρ') hm, fun t => ?_,
    P07.Asymptotic.remainder_summable b (fun n => ‖gradient L.R (θ n)‖) η ρ g.M hb hsum,
    fun t ht => ?_⟩
  · exact add_nonneg (div_nonneg (mul_nonneg hη.le (sq_nonneg _)) hρ'.le)
      (mul_nonneg (div_nonneg (mul_nonneg hM (sq_nonneg η)) (by norm_num)) (sq_nonneg _))
  have hstep : θ (t + 1) = θ t - η • gradient L.R (θ t) := hθ.step t
  have hge := TrialGeometry.gradient_eq g t ht (hθ.mem t)
  have hdesc := diffcond_descent_abs X.Y (g.U t) (θ t) (gradient L.R (θ t)) η g.M hη hM
    (g.hU t ht) (by rw [← hstep]; exact g.smooth t ht) (by rw [← hstep]; exact g.lipschitz t ht)
  rw [← hstep] at hdesc
  have hS0 : 0 ≤ savingError X W θ t :=
    Finset.sum_nonneg fun h _ => mul_nonneg (mul_nonneg (C.μ_pos h).le
      (diffcond_saving_nonneg _))
      (Finset.sum_nonneg fun j _ => mul_nonneg (C.lam_pos h j).le (sq_nonneg _))
  have hco : m * savingError X W θ t ≤ ‖adjoint (g.U t) (X.Y (θ t))‖ ^ 2 := by
    have := hU t ht
    rwa [diffcond_wb_Y] at this
  have halign := P07.Asymptotic.directed_alignment_operators (g.Az t) g.T (g.U t)
    (naturalError L (θ t)) (X.Y (θ t)) ρ m (savingError X W θ t) (b t) hρ hρ1 hm.le hS0
    (hB t ht) (hw t ht) hco
  have halign' : (1 - ρ) * m * savingError X W θ t - b t ^ 2 / (1 - ρ) ≤
      @inner ℝ E _ ((2 : ℝ) • adjoint (g.U t) (X.Y (θ t))) (gradient L.R (θ t)) := by
    rw [hge]; exact halign
  have key := P07.Asymptotic.directed_growth_step (‖X.Y (θ t)‖ ^ 2) (‖X.Y (θ (t + 1))‖ ^ 2) η ρ m
    (savingError X W θ t) (b t) g.M ‖gradient L.R (θ t)‖
    (@inner ℝ E _ ((2 : ℝ) • adjoint (g.U t) (X.Y (θ t))) (gradient L.R (θ t))) hη halign' hdesc
  have e1 : X.complement (θ (t + 1)) = 1 - ‖X.Y (θ (t + 1))‖ ^ 2 := by
    have := (CatalogExecution.defect_eq_norm_sq X (θ (t + 1))).1
    unfold CatalogExecution.defect at this
    linarith
  have e0 : X.complement (θ t) = 1 - ‖X.Y (θ t)‖ ^ 2 := by
    have := (CatalogExecution.defect_eq_norm_sq X (θ t)).1
    unfold CatalogExecution.defect at this
    linarith
  show η * (1 - ρ) * m * savingError X W θ t -
    (η * b t ^ 2 / (1 - ρ) + g.M * η ^ 2 / 2 * ‖gradient L.R (θ t)‖ ^ 2) ≤ _
  rw [e1, e0]
  linarith [key]

end Adjoint

/-! ### Corollary 789. Limiting defect under directed decrease -/

/-- Corollary 789. Limiting defect under directed decrease. -/
theorem limiting_defect {C : TrialCatalog.{u}} {Θ : Type v} (X : CatalogExecution C Θ) :
    (∀ (W : ℕ → C.History → ExecutionWays.{w}) (θ : ℕ → Θ) (a : ℝ) (r : ℕ → ℝ),
      DirectedDecrease X W θ a r → LimitingConclusions X W θ a r) ∧
    -- 7. all conditions on one event of starts
    ∀ {S : Type w} [MeasurableSpace S] (ν : Measure S) [IsProbabilityMeasure ν]
      (W : S → ℕ → C.History → ExecutionWays.{w}) (θ : S → ℕ → Θ) (a : S → ℝ)
      (r : S → ℕ → ℝ) (δ : ℝ),
      ENNReal.ofReal (1 - δ) ≤ ν {s | DirectedDecrease X (W s) (θ s) (a s) (r s)} →
        ENNReal.ofReal (1 - δ) ≤ ν {s | LimitingConclusions X (W s) (θ s) (a s) (r s)} := by
  refine ⟨fun W θ a r hD => limiting_defect_trajectory X W θ a r hD, ?_⟩
  intro S _ ν _ W θ a r δ h
  exact h.trans (measure_mono fun s hs => limiting_defect_trajectory X _ _ _ _ hs)

/-! ### Proposition 790. Directed contract -/

section Contract
variable {L : PredictionSetting Ω A E} {C : TrialCatalog.{u}} {X : CatalogExecution C E}
  [∀ i, CompleteSpace (X.Port i)] {θ : ℕ → E} {I : Set ℕ}
open ContinuousLinearMap (adjoint)

/-- Proposition 790. Directed contract. -/
theorem directed_contract (g : TrialGeometry L X θ I) :
    -- 1. the change of the defect at a step, the directed estimate and Corollary 789
    (∀ (η Λ : ℝ) (_ : L.SmoothTraining η Λ θ) (W : ℕ → C.History → ExecutionWays.{w})
      (c m : ℝ) (b : ℕ → ℝ), DirectedContract g W c m b →
      (∀ t ∈ I, X.defect (θ (t + 1)) - X.defect (θ t) ≤ -(η * c * m * savingError X W θ t) +
        η * b t ^ 2 / c + g.M * η ^ 2 / 2 * ‖gradient L.R (θ t)‖ ^ 2) ∧
      ∀ (t₀ : ℕ) (j : ℕ → ℝ), RouteLosses X W θ I t₀ (η * c * m) j →
        let W' := fun t => W (t + t₀)
        let θ' := fun t => θ (t + t₀)
        let r := fun t => routedRemainder I (fun t => η * b t ^ 2 / c +
          g.M * η ^ 2 / 2 * ‖gradient L.R (θ t)‖ ^ 2) j (t + t₀)
        DirectedDecrease X W' θ' (η * c * m) r ∧ LimitingConclusions X W' θ' (η * c * m) r) ∧
    -- 2. closeness to a positively scaled map
    (∀ (t : ℕ) (u : X.Space) (lam δ : ℝ), 0 ≤ δ → δ < lam →
      ‖adjoint (g.U t) u - lam • g.contractMap t u‖ ≤ δ * ‖g.contractMap t u‖ →
      (lam - δ) / (lam + δ) ^ 2 * ‖adjoint (g.U t) u‖ ^ 2 ≤
          inner (adjoint (g.U t) u) (g.contractMap t u) ∧
        ∀ (G : C.History → ℝ) (m₀ : ℝ), m₀ * weightedBlocks G u ≤ ‖g.contractMap t u‖ ^ 2 →
          (lam - δ) ^ 2 * m₀ * weightedBlocks G u ≤ ‖adjoint (g.U t) u‖ ^ 2) ∧
    -- 3. a natural block `Y = L z_Z`
    ∀ t ∈ I, ∀ (_ : θ t ∈ L.Θ) (Z : Set L.Ξ) (Lc : NaturalSpace L →L[ℝ] X.Space) (d : ℝ),
      0 < d → (∀ᶠ z in 𝓝 (θ t), X.Y z = Lc (blockError L Z z)) →
      (∀ v ∈ centeredBlock L Z, ∀ v' ∈ centeredBlock L Z,
        (inner (Lc v) (Lc v') : ℝ) = d ^ 2 * inner v v') →
      (∀ v ∈ centeredBlock L Z, g.T (Lc v) = v) →
      (∀ v ∈ centeredBlock L Z, g.contractMap t (Lc v) = adjoint (g.Az t) v ∧
        adjoint (g.U t) (Lc v) = d ^ 2 • adjoint (g.Az t) (softmaxHessian L (θ t) v)) ∧
      ∀ (μ M σ Λ : ℝ), 0 < μ → 0 < σ →
        (∀ v ∈ centeredBlock L Z, μ * ‖v‖ ^ 2 ≤ inner (softmaxHessian L (θ t) v) v ∧
          inner (softmaxHessian L (θ t) v) v ≤ M * ‖v‖ ^ 2) →
        (∀ v ∈ centeredBlock L Z, σ * ‖v‖ ≤ ‖adjoint (g.Az t) v‖ ∧
          ‖adjoint (g.Az t) v‖ ≤ Λ * ‖v‖) →
        (∀ v ∈ centeredBlock L Z,
          ‖adjoint (g.U t) (Lc v) - (d ^ 2 * (μ + M) / 2) • g.contractMap t (Lc v)‖ ≤
            d ^ 2 * (Λ / σ) * (M - μ) / 2 * ‖g.contractMap t (Lc v)‖) ∧
        (∀ (G : C.History → ℝ) (Gmax : ℝ), 0 < Gmax → (∀ h, 0 ≤ G h ∧ G h ≤ Gmax) →
          ∀ v ∈ centeredBlock L Z,
            d ^ 2 * σ ^ 2 * μ ^ 2 / Gmax * weightedBlocks G (Lc v) ≤
              ‖adjoint (g.U t) (Lc v)‖ ^ 2) ∧
        -- 4. the interaction with the other labeled samples `B`
        ∀ bt : ℝ, ‖(centeredBlock L Z).orthogonalProjection (g.Az t (adjoint (g.Az t)
              (naturalError L (θ t) - blockError L Z (θ t))))‖ ≤ σ * bt →
          |(inner (adjoint (g.U t) (X.Y (θ t))) (g.remainder t) : ℝ)| ≤
            bt * ‖adjoint (g.U t) (X.Y (θ t))‖ := by
  refine ⟨contract_part1 g, contract_part2 g, ?_⟩
  intro t ht hΘ Z Lc d hd hY hL hT
  have hform := contract_form g t ht hΘ Z Lc d hY hL
  have hcon := contract_con g t Z Lc hT
  refine ⟨fun v hv => ⟨hcon v hv, hform v hv⟩, ?_⟩
  intro μ M σ Λ hμ hσ hq hA
  exact ⟨contract_scaled_part g t hΘ Z Lc d μ M σ Λ hσ hform hcon hq hA,
    contract_lower_part g t hΘ Z Lc d μ σ hμ hσ hL hform (fun v hv => (hq v hv).1)
      (fun v hv => (hA v hv).1),
    fun bt hP => contract_scalar_part g t hΘ Z Lc d σ hσ hY hT hform
      (fun v hv => (hA v hv).1) bt hP⟩

/-! ### Lemma 792. Rank restriction -/

/-- Lemma 792. Rank restriction. -/
theorem rank_restriction (g : TrialGeometry L X θ I) :
    (∀ (t : ℕ) (G : C.History → ℝ) (ρ m g₀ : ℝ), 0 ≤ ρ → ρ < 1 → 0 < m → 0 < g₀ →
      -- the estimates are verified on the space of trials `E_Y`
      ∀ EY : Submodule ℝ X.Space,
      (∀ u ∈ EY, ‖adjoint ((adjoint g.T).comp (g.Az t) - g.U t) u‖ ≤
        ρ * ‖adjoint (g.U t) u‖) →
      (∀ u ∈ EY, m * weightedBlocks G u ≤ ‖adjoint (g.U t) u‖ ^ 2) →
      ∀ Ep : Submodule ℝ X.Space, Ep ≤ EY →
        (∀ u ∈ Ep, g₀ * ‖u‖ ^ 2 ≤ weightedBlocks G u) →
        -- 1. the lower estimate
        (∀ u ∈ Ep, (1 - ρ) * Real.sqrt (m * g₀) * ‖u‖ ≤ ‖adjoint (g.Az t) (g.T u)‖) ∧
        -- 2. the dimension and the kernel of `T`
        Module.finrank ℝ Ep ≤ Module.finrank ℝ (LinearMap.range (g.Az t).toLinearMap) ∧
        Module.finrank ℝ (LinearMap.range (g.Az t).toLinearMap) ≤ Module.finrank ℝ E ∧
        Ep ⊓ LinearMap.ker g.T.toLinearMap = ⊥) ∧
    -- 3. the directed contract
    ∀ (W : ℕ → C.History → ExecutionWays.{w}) (c m : ℝ) (b : ℕ → ℝ),
      DirectedContract g W c m b → ∀ t ∈ I, 0 < savingError X W θ t →
        X.Y (θ t) ∉ LinearMap.ker g.T.toLinearMap := by
  refine ⟨?_, ?_⟩
  · intro t G ρ m g₀ _ hρ1 hm hg EY hB hU Ep hle hEp
    have hlow : ∀ u ∈ Ep, (1 - ρ) * Real.sqrt (m * g₀) * ‖u‖ ≤
        ‖adjoint (g.Az t) (g.T u)‖ := fun u hu =>
      rank_lower_abs (g.Az t) g.T (g.U t) ρ m g₀ _ hρ1 hm hg u
        (hB u (hle hu)) (hU u (hle hu)) (hEp u hu)
    have hκ : 0 < (1 - ρ) * Real.sqrt (m * g₀) :=
      mul_pos (by linarith) (Real.sqrt_pos.2 (mul_pos hm hg))
    obtain ⟨hdim, hker⟩ := rank_dim_abs (g.Az t) g.T Ep _ hκ hlow
    exact ⟨hlow, hdim, LinearMap.finrank_range_le _, hker⟩
  · intro W c m b hC t ht hS hker
    have hT : g.T (X.Y (θ t)) = 0 := LinearMap.mem_ker.mp hker
    have h1 := hC.consistent t ht
    have hCY : g.contractMap t (X.Y (θ t)) = 0 := by
      unfold TrialGeometry.contractMap
      simp [hT]
    rw [hCY, inner_zero_right] at h1
    have h2 : ‖adjoint (g.U t) (X.Y (θ t))‖ ^ 2 ≤ 0 := by
      have := hC.c_pos
      nlinarith [sq_nonneg ‖adjoint (g.U t) (X.Y (θ t))‖]
    have h3 := hC.changeable t ht
    rw [rank_wb_Y] at h3
    have h4 : savingError X W θ t = ∑ h, C.μ h * (W t h).saving * X.e (θ t) h := rfl
    rw [← h4] at h3
    nlinarith [hC.m_pos]

end Contract
end
end LTIntRelease.LTInt.Ch8
