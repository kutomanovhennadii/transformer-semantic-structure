/- Formation and reuse of semantic structures.
Related numbered paper statements: 478. -/
import LTIntRelease.Chapter06.Core.LegacyAccumulatedFormation

namespace LTIntRelease.LTInt.P05

open Finset Module LTIntRelease.LTInt.P04

open scoped BigOperators InnerProduct

noncomputable section

variable {X T E F G : Type} [Fintype X] [Fintype T] [Nonempty T] [DecidableEq T]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]

/- Paper statement 478 (partial). -/
theorem pattern_R6_to_R1 (μ : X → ℝ) (p q : X → T → ℝ)
    (hp : ∀ x t, 0 ≤ p x t) (hq : ∀ x t, 0 < q x t)
    (mp : ∀ x, ∑ t, p x t = 1) (mq : ∀ x, ∑ t, q x t = 1)
    (c : Fin 3 → T → ℝ) (p₀ μ₀ d j : ℝ) (hc : ∀ i, ∑ t, |c i t| ≤ 1)
    (hμ : 0 < μ₀) (hm : ∀ x, μ₀ ≤ μ x) (h₀ : 0 < p₀)
    (hd : 0 < d) (hj : 0 < j)
    (supp : ∀ i x t, c i t ≠ 0 → p₀ ≤ p x t)
    (small : (∑ x, μ x*finiteKL (p x) (q x)) ≤ 2*μ₀*(p₀/2)^2)
    (C : PiLp 2 (fun _ : X => ℝ) →L[ℝ] F) (hC : ∀ v, ‖C v‖ ≤ ‖v‖)
    (Z : G →L[ℝ] F) (W : EuclideanSpace ℝ (Fin 3) →L[ℝ] G)
    (A : EuclideanSpace ℝ (Fin 3) →L[ℝ] F) (iso : ∀ u, ‖A u‖ = ‖u‖) :
    let D := ∑ x, μ x*finiteKL (p x) (q x)
    let err := fun i x => ∑ t, c i t * (Real.log (q x t)-Real.log (p x t))
    let v := fun i => (if i = 2 then j else d)⁻¹ • C (weightedL2 μ (err i))
    let B := (2/p₀)*Real.sqrt (D/2)*Real.sqrt (2/d^2+1/j^2)
    (∀ u, (Z.comp W-A) u = ∑ i, u i • v i) →
    ‖Z.comp W-A‖ ≤ B ∧ (B < 1 → 3 ≤ finrank ℝ (LinearMap.range Z.toLinearMap)) := by
  intro D err v B rows
  have hD : 0 ≤ D := Finset.sum_nonneg fun x _ => mul_nonneg (hμ.trans_le (hm x)).le
    (le_trans (by positivity) (finite_pinsker _ _ (hp x) (hq x) (mp x) (mq x)))
  have hB : ‖Z.comp W-A‖ ≤ B := by
    apply pattern_R6_operator _ v D p₀ d j hD h₀ hd hj rows
    intro i
    have hi := pattern_weighted_contrast_risk μ p q hp hq mp mq (c i) 1 p₀ μ₀
      (hc i) hμ hm h₀ (supp i) small
    have hscale : 0 < (if i = 2 then j else d) := by split <;> assumption
    unfold v
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hscale),inv_mul_eq_div]
    apply div_le_div_of_nonneg_right _ hscale.le
    exact (hC _).trans (by simpa [err,D,weightedRMS] using hi)
  exact ⟨hB, fun h => by
    simpa using pattern_rank_orthonormal_targets Z W A iso (hB.trans_lt h)⟩

/- Paper statement 478 (partial). -/
theorem pattern_spectral_budget (D : G →L[ℝ] F) (W : E →L[ℝ] G)
    (T : E →L[ℝ] F) (Q : F →L[ℝ] F)
    (iso : ∀ x, ‖T x‖ = ‖x‖) (qt : ∀ x, Q (T x) = 0)
    (hq : ∀ v, ‖Q v‖ ≤ ‖v‖) {e : ℝ} (err : ‖D.comp W-T‖ ≤ e)
    (dim : finrank ℝ E ≤ finrank ℝ F) :
    ∃ (b : OrthonormalBasis (Fin (finrank ℝ F)) ℝ F)
      (d : Fin (finrank ℝ F) → ℝ) (s : Finset (Fin (finrank ℝ F))) (σ : ℝ),
      (∀ i, D (D.adjoint (b i)) = d i • b i) ∧ (∀ i, 0 ≤ d i) ∧
      s.card = finrank ℝ E ∧ (∀ i ∈ s, ∀ j ∉ s, d j ≤ d i) ∧
      0 ≤ σ ∧ (∀ i ∉ s, d i ≤ σ^2) ∧
      (s = univ ∧ σ = 0 ∨ ∃ j ∉ s, d j = σ^2) ∧
      (e+σ*‖W‖ < 1 → ‖Q.comp D‖ ≤ patternReadBudget D (e+σ*‖W‖) σ) := by
  obtain ⟨b,d,ev,hd⟩ := pattern_left_spectrum D
  obtain ⟨s,hs,top⟩ := pattern_top_indices d (finrank ℝ E) (by simpa using dim)
  obtain ⟨σ,hσ,tail,eq⟩ := pattern_tail_threshold s d hd
  exact ⟨b,d,s,σ,ev,hd,hs,top,hσ,tail,eq,fun h =>
    (pattern_leading_space_budget D W T Q iso qt hq err (patternLeftSpace b s)
      ((pattern_left_dimension b s).trans hs) (pattern_spectral_tail D b d ev s σ hσ tail) h).2⟩

end

end LTIntRelease.LTInt.P05

