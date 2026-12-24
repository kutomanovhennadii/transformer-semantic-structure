/- Section G.4 (Rank, Directional Effect and Joint Law): Propositions 830, 831, 833, 834, 835, 837. -/
import LTIntRelease.AppendixG.Section04.Lemmas
import LTIntRelease.Chapter06.Core.LegacyPosteriorActualRisk
import LTIntRelease.Chapter06.Core.LegacyPosteriorSimplexReading

namespace LTIntRelease.LTInt.AppG
open Finset Ch6
noncomputable section
universe u v w

/-! ### Proposition 830. Group intervention -/

/-- Proposition 830 (Group intervention). `Y` is the natural response and `Y⁻` the response after deletion of the group
`H`; `Y₀` and `Y₀⁻` are the responses after deletion of the whole independent context group, before and after deletion
of `H`; both are constant in the context `c`.
1. The projection of the four-term difference of the two interventions equals `Q (Y - Y⁻)`.
2. Let the table `Z'` of an earlier boundary differ from `Z = Y - Y⁻` in the projection by at most `ε_tr`. A lower
   bound `b` for the scalar product of `Q Z` with a unit direction `e` gives the bound `b - ε_tr` for `Q Z'`. -/
theorem group_intervention {X C S₀ : Type u} [Fintype X] [Fintype C] {μ : X → ℝ} {S : X → S₀} {r : ℕ}
    (H : SemanticSpace μ S r) (hμ : ∀ x, 0 ≤ μ x) (ν : C → ℝ) (hν : ∀ c, 0 ≤ ν c) (hν1 : ∑ c, ν c = 1) {W : Type v}
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] (Y Ym Y₀ Y₀m : X → C → W) (h₀ : ∀ x c c', Y₀ x c = Y₀ x c')
    (h₀m : ∀ x c c', Y₀m x c = Y₀m x c') :
    H.Q ν (Y - Ym - Y₀ + Y₀m) = H.Q ν (Y - Ym) ∧
    ∀ (e Z' : X → C → W) (b ε : ℝ), tableNorm μ ν e = 1 → tableNorm μ ν (H.Q ν (Y - Ym) - H.Q ν Z') ≤ ε →
      b ≤ tableInner μ ν e (H.Q ν (Y - Ym)) → b - ε ≤ tableInner μ ν e (H.Q ν Z') := by
  constructor
  · have h1 : ∀ B : X → C → W, (∀ x c c', B x c = B x c') → H.Q ν B = 0 := by
      intro B hB
      have h2 : ∀ x c c', H.proj B x c' = H.proj B x c := by
        intro x c c'
        simp only [SemanticSpace.proj, Finset.sum_apply, Pi.smul_apply]
        exact sum_congr rfl fun j _ => congrArg _ (sum_congr rfl fun y _ => by rw [hB y c' c])
      funext x c
      show H.proj B x c - ∑ c', ν c' • H.proj B x c' = 0
      rw [sum_congr rfl fun c' _ => by rw [h2 x c c'], ← sum_smul, hν1, one_smul, sub_self]
    have h3 : Y - Ym - Y₀ + Y₀m = (Y - Ym) + (Y₀m - Y₀) := by abel
    rw [h3, joint_gap_Q_add, h1 (Y₀m - Y₀) fun x c c' => by
      show Y₀m x c - Y₀ x c = Y₀m x c' - Y₀ x c'
      rw [h₀m x c c', h₀ x c c'], add_zero]
  · intro e Z' b ε he hε hb
    have h1 := price_tableInner_le μ ν hμ hν e (H.Q ν (Y - Ym) - H.Q ν Z')
    rw [price_tableInner_sub_right, he, one_mul] at h1
    linarith

/-! ### Proposition 831. What reading accuracy forces -/

/-- Proposition 831 (What reading accuracy forces). `X` is the operator of centered coordinates of the state, `W` the
operator of the actual rows of the head and `T` the target operator, `s > 0` its smallest singular value on the
orthogonal complement of the kernel. If `‖X W - T‖ < s`, the rank of `X` is at least the dimension of the orthogonal
complement of the kernel of `T`; for a target without a kernel it is at least the dimension of the whole domain. -/
theorem reading_accuracy_forces_rank {E F G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [NormedAddCommGroup G]
    [NormedSpace ℝ G] (X : G →L[ℝ] F) (W : E →L[ℝ] G) (T : E →L[ℝ] F) {s : ℝ}
    (hT : ∀ x ∈ (LinearMap.ker T.toLinearMap)ᗮ, s * ‖x‖ ≤ ‖T x‖) (h : ‖X.comp W - T‖ < s) :
    Module.finrank ℝ (LinearMap.ker T.toLinearMap)ᗮ ≤ Module.finrank ℝ (LinearMap.range X.toLinearMap) ∧
    (LinearMap.ker T.toLinearMap = ⊥ →
      Module.finrank ℝ E ≤ Module.finrank ℝ (LinearMap.range X.toLinearMap)) := by
  have h1 : Module.finrank ℝ (LinearMap.ker T.toLinearMap)ᗮ ≤ Module.finrank ℝ (LinearMap.range X.toLinearMap) := by
    obtain ⟨K, hK⟩ : ∃ K : Submodule ℝ E, K = (LinearMap.ker T.toLinearMap)ᗮ := ⟨_, rfl⟩
    rw [← hK] at hT ⊢
    refine P05.pattern_rank_factor_lower X (W.comp K.subtypeL) (T.comp K.subtypeL) s ‖X.comp W - T‖ h
      (fun x => hT x.1 x.2) ?_
    have h2 : X.comp (W.comp K.subtypeL) - T.comp K.subtypeL = (X.comp W - T).comp K.subtypeL :=
      ContinuousLinearMap.ext fun x => rfl
    rw [h2]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    exact mul_le_of_le_one_right (norm_nonneg _) (Submodule.norm_subtypeL_le K)
  refine ⟨h1, fun hker => ?_⟩
  rw [hker, Submodule.bot_orthogonal_eq_top, finrank_top] at h1
  exact h1

/-! ### Proposition 833. Information about the role -/

open P01R P05 in
/-- Proposition 833 (Information about the role). The role `S` is determined by the full input `X` and the known
arguments `C`; for given `X`, `C` the law of the response `Y` does not depend on the additional code `Z`. If the
prediction `q` from `Z`, `C` has the excess logarithmic risk at most `Δ` relative to `H(Y | X, C)`, then
`I(S; Z | C) ≥ I(S; Y | C) - Δ`. -/
theorem information_about_the_role {Ω 𝒮 𝒴 𝒵 𝒳 𝒞 : Type*} [Fintype Ω] [Fintype 𝒮] [DecidableEq 𝒮] [Fintype 𝒴]
    [DecidableEq 𝒴] [Fintype 𝒵] [DecidableEq 𝒵] [Fintype 𝒳] [DecidableEq 𝒳] [Fintype 𝒞] [DecidableEq 𝒞] (μ : Ω → ℝ)
    (hμ : ∀ ω, 0 ≤ μ ω) (S : Ω → 𝒮) (Y : Ω → 𝒴) (Z : Ω → 𝒵) (X : Ω → 𝒳) (C : Ω → 𝒞)
    (hS : ∀ ω ω', X ω = X ω' → C ω = C ω' → S ω = S ω') (hY : CondIndep μ Y Z fun ω => (X ω, C ω))
    (q : 𝒵 × 𝒞 → 𝒴 → ℝ) (hq : ∀ t y, 0 ≤ q t y) (hq1 : ∀ t, ∑ y, q t y = 1)
    (hpos : ∀ ω, 0 < μ ω → 0 < q (Z ω, C ω) (Y ω)) {Δ : ℝ}
    (hΔ : ∑ ω, μ ω * -Real.log (q (Z ω, C ω) (Y ω)) - conditionalEnt μ Y (fun ω => (X ω, C ω)) ≤ Δ) :
    cmi μ S Y C - Δ ≤ cmi μ S Z C := by
  refine semantic_demand_risk_lower μ hμ S Y Z X C hS Δ ?_
  have h1 := conditionalEnt_le_loss μ hμ Y (fun ω => (Z ω, C ω)) q hq hq1 hpos
  have h2 : conditionalEnt μ Y (fun ω => (X ω, Z ω, C ω)) = conditionalEnt μ Y fun ω => (X ω, C ω) := by
    have h3 := (cmi_eq_zero_iff μ hμ Y Z fun ω => (X ω, C ω)).2 hY
    have e1 : ent μ (fun ω => (Y ω, X ω, Z ω, C ω)) = ent μ fun ω => (Y ω, Z ω, X ω, C ω) :=
      ent_congr μ fun ω ω' => by simp only [Prod.mk.injEq]; tauto
    have e2 : ent μ (fun ω => (X ω, Z ω, C ω)) = ent μ fun ω => (Z ω, X ω, C ω) :=
      ent_congr μ fun ω ω' => by simp only [Prod.mk.injEq]; tauto
    unfold cmi at h3
    unfold conditionalEnt
    rw [e1, e2]
    linarith
  rw [h2]
  linarith

/-! ### Proposition 834. Exact lower bound for known distances -/

/-- Proposition 834 (Exact lower bound for known distances). `P` is the finite set of arguments of the reader, `d` are
the upper bounds on the distances between the responses, `K p` is the closed constraint at the point `p` (the whole
space if the point is not constrained), and at least one constraint is bounded; the admissible set is nonempty. The
natural table `O`, and with it the direction `d_O` and the amplitude `a_O`, is fixed. The maximum of
`∑ p, ⟨w p, g p⟩` over the admissible responses is attained, and the smallest participation of the record over the
admissible responses equals `a_O` minus this maximum. -/
theorem exact_lower_bound_for_known_distances {X C S₀ : Type u} [Fintype X] [Fintype C] [Fintype S₀]
    (D : Contrasts X C S₀) {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {P : Type w} [Fintype P] (O : X → C → E) (hO : 0 < D.tnorm (D.Q O)) (arg : X → C → P) (d : P → P → ℝ)
    (K : P → Set E) (hK : ∀ p, IsClosed (K p)) (p₀ : P) (hb : Bornology.IsBounded (K p₀))
    (hne : (admissibleReaders K d).Nonempty) :
    ∃ g₀ ∈ admissibleReaders K d,
      (∀ g ∈ admissibleReaders K d,
        ∑ p, inner (𝕜 := ℝ) (load D O arg p) (g p) ≤ ∑ p, inner (𝕜 := ℝ) (load D O arg p) (g₀ p)) ∧
      IsLeast ((fun g => D.participation (readerResponse O arg g)) '' admissibleReaders K d)
        (D.tnorm (D.Q O) - ∑ p, inner (𝕜 := ℝ) (load D O arg p) (g₀ p)) := by
  have hcont : Continuous fun g : P → E => ∑ p, inner (𝕜 := ℝ) (load D O arg p) (g p) :=
    continuous_finset_sum _ fun p _ => continuous_const.inner (continuous_apply p)
  obtain ⟨g₀, hg₀, hmax⟩ := (admissible_compact K hK d p₀ hb).exists_isMaxOn hne hcont.continuousOn
  have h1 : ∀ g ∈ admissibleReaders K d,
      ∑ p, inner (𝕜 := ℝ) (load D O arg p) (g p) ≤ ∑ p, inner (𝕜 := ℝ) (load D O arg p) (g₀ p) :=
    fun g hg => hmax hg
  refine ⟨g₀, hg₀, h1, ⟨g₀, hg₀, participation_reader D O hO arg g₀⟩, ?_⟩
  rintro _ ⟨g, hg, rfl⟩
  show _ ≤ D.participation (readerResponse O arg g)
  rw [participation_reader D O hO arg g]
  exact sub_le_sub_left (h1 g hg) _

/-! ### Proposition 835. Recovery of the joint distribution -/

open P05 in
/-- Proposition 835 (Recovery of the joint distribution). In the context `c` the external law equals `K_c p(x)`, where
`p(x) = R x` is the joint posterior distribution of the roles. On the span of the differences of attainable `p` the
operator `K = (K_c)_c` has in the norm with the weights `ν` the lower singular bound `σ > 0`. Then there is one map
`rec` from predictions to distributions of the roles such that for any predictions `q` of mean excess `Δ` the
recovered `p̂(x) = rec (q x)` satisfies `E ‖p̂ - p‖² ≤ Δ / σ²`. -/
theorem recovery_of_the_joint_distribution {X C S Y : Type*} [Fintype X] [Nonempty X] [Fintype C] [Fintype S]
    [Fintype Y] [DecidableEq S] [DecidableEq C] [DecidableEq Y] (ν : C → ℝ) (hν : ∀ c, 0 ≤ ν c) (K : C → Y → S → ℝ)
    (hK0 : ∀ c y s, 0 ≤ K c y s) (hK1 : ∀ c s, ∑ y, K c y s = 1) (R : X → S → ℝ) (hR : ∀ x s, 0 ≤ R x s)
    (hR1 : ∀ x, ∑ s, R x s = 1) {σ : ℝ} (hσ : 0 < σ)
    (hK : ∀ v ∈ Submodule.span ℝ (Set.range fun p : X × X => posteriorVector (R p.1) - posteriorVector (R p.2)),
      σ * ‖v‖ ≤ ‖posteriorKernelLinear ν K v‖) :
    ∃ rec : (C → Y → ℝ) → EuclideanSpace ℝ S, (∀ q, rec q ∈ (posteriorSimplex : Set (EuclideanSpace ℝ S))) ∧
      ∀ (μ : X → ℝ), (∀ x, 0 ≤ μ x) → ∀ (q : X → C → Y → ℝ), (∀ x c y, 0 < q x c y) → (∀ x c, ∑ y, q x c y = 1) →
        ∀ Δ, posteriorActualExcess μ ν (fun x => posteriorKernelLaw K (R x)) q ≤ Δ →
          ∑ x, μ x * ‖rec (q x) - posteriorVector (R x)‖ ^ 2 ≤ Δ / σ ^ 2 := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  have hK' : ∀ v ∈ posteriorDifferenceSpan (R x₀) R, σ * ‖v‖ ≤ ‖posteriorKernelLinear ν K v‖ := by
    intro v hv
    refine hK v (Submodule.span_mono ?_ hv)
    rintro _ ⟨x, rfl⟩
    exact ⟨(x, x₀), rfl⟩
  have hN : (posteriorSimplex : Set (EuclideanSpace ℝ S)).Nonempty :=
    ⟨_, posterior_simplex_mem (R x₀) (hR x₀) (hR1 x₀)⟩
  choose π hπ hπ' using fun u : EuclideanSpace ℝ S => posterior_simplex_projection u hN
  refine ⟨fun q => π (posteriorRecovered ν K (R x₀) R (fun _ => q) σ hσ hK' x₀), fun q => hπ _, ?_⟩
  intro μ hμ q hq hq1 Δ hΔ
  have h1 := posterior_recovered_actual_risk μ ν K (R x₀) R q σ hσ hK' hμ hν hK0 hK1 hR hR1 hq hq1
  have h2 : ∑ x, μ x * ‖π (posteriorRecovered ν K (R x₀) R (fun _ => q x) σ hσ hK' x₀) - posteriorVector (R x)‖ ^ 2 ≤
      ∑ x, μ x * ‖posteriorRecovered ν K (R x₀) R q σ hσ hK' x - posteriorVector (R x)‖ ^ 2 := by
    refine sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (hμ x)
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    exact (hπ' (posteriorRecovered ν K (R x₀) R q σ hσ hK' x)).2 _ (posterior_simplex_mem (R x) (hR x) (hR1 x))
  exact h2.trans (h1.trans (div_le_div_of_nonneg_right hΔ (sq_nonneg σ)))

/-! ### Proposition 837. Cost of substitution in logarithmic risk -/

open P04 P05 in
/-- Proposition 837 (Cost of substitution in logarithmic risk). For a given argument of the bypass branch a recipient
`h` and a donor `k` are chosen independently with the common weights `w`; the complete replacement reproduces the
natural response of the donor, `response h k = p k`, the natural predictions are exact and the laws `p h` are
positive. With `p̄ = ∑ h, w h p h` the increase of the conditional risk equals
`∑ w_h w_k KL(p_h ‖ p_k) = ∑ w_h KL(p_h ‖ p̄) + ∑ w_k KL(p̄ ‖ p_k)`. -/
theorem cost_of_substitution {H Y : Type*} [Fintype H] [Fintype Y] (w : H → ℝ) (p : H → Y → ℝ) (hw : ∀ h, 0 < w h)
    (hw1 : ∑ h, w h = 1) (hp : ∀ h y, 0 < p h y) (hp1 : ∀ h, ∑ y, p h y = 1) (response : H → H → Y → ℝ)
    (hresponse : ∀ h k, response h k = p k) :
    ∑ h, ∑ k, w h * w k * (P04.crossEntropy (p h) (response h k) - P04.entropy (p h)) =
      ∑ h, ∑ k, w h * w k * P04.finiteKL (p h) (p k) ∧
    ∑ h, ∑ k, w h * w k * P04.finiteKL (p h) (p k) =
      ∑ h, w h * P04.finiteKL (p h) (fun y => ∑ h', w h' * p h' y) +
        ∑ k, w k * P04.finiteKL (fun y => ∑ h', w h' * p h' y) (p k) := by
  haveI : Nonempty H := by
    refine Classical.byContradiction fun hn => ?_
    rw [not_nonempty_iff] at hn
    rw [Finset.sum_of_isEmpty] at hw1
    exact zero_ne_one hw1
  exact ⟨natural_donor_risk_identity w p response hresponse hp hp1, natural_swap_KL w p hw hw1 hp hp1⟩

end
end LTIntRelease.LTInt.AppG
