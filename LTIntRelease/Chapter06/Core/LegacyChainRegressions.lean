/- Formation and reuse of semantic structures.
Related numbered paper statements: 348, 381, 385, 464, 478. -/
import LTIntRelease.Chapter06.Core.LegacyTrainingNeighborhoods

import LTIntRelease.Chapter06.Core.LegacyRiskToRank

import LTIntRelease.Chapter06.Core.LegacyFiniteCapacity

import LTIntRelease.Chapter06.Core.LegacyGroupBudget

namespace LTIntRelease.LTInt.P05

open LTIntRelease.Literature.ModernCausal.DenseHeads

open Finset

noncomputable section

/- Paper statement 385 (partial). -/
theorem regression_collision_at_zero {d r : ℕ}
    (x : V d) (out : Fin r ↪ Fin d) (i : ℕ) (s : ℝ) (hs : 0 < s) :
    semanticNode out x ((s/((i:ℝ)+1)) • (0 : V r)) = semanticNode out x 0 :=
  (semantic_changed_collision x out 0 i s hs).2 rfl

/- Paper statement 464 (partial). -/
theorem regression_exact_report_is_exception (a D : V 3) :
    semanticReportMinor a a D = 0 := by
  simp [semanticReportMinor,Matrix.det_fin_three]

/- Paper statement 348 (partial). -/
theorem regression_no_omitted_direction (d : Fin 3 → ℝ) (hd : ∀ i, 0 ≤ d i) :
    ∃ σ : ℝ, σ = 0 ∧ (∀ i ∉ (univ : Finset (Fin 3)), d i ≤ σ^2) := by
  obtain ⟨σ,_,h,he⟩ := pattern_tail_threshold univ d hd
  exact ⟨σ,by simpa using he,h⟩

/- Paper statement 478 (partial). -/
theorem regression_rank_strict_threshold :
    let X : ℝ →L[ℝ] ℝ := 0
    let T := ContinuousLinearMap.id ℝ ℝ
    ‖X-T‖ = 1 ∧ ¬ Function.Injective X := by
  intro X T
  refine ⟨by simp [X,T],fun hi => zero_ne_one (hi (show X 0 = X 1 from rfl))⟩

/- Paper statement 381 (partial). -/
theorem regression_zero_rho {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (y : E) (hy : 0 < ‖y‖) (B : ℝ) :
    0 < economicDirected y 0 := by
  have h := economic_general_directed_bound y 0 hy ‖y‖ B 0 le_rfl zero_lt_one
    (by simp) (by simp)
  exact hy.trans_le (by simpa using h)

/- Paper statement 381 (partial). -/
theorem regression_small_error_changes_target (e : ℝ) (he : 0 < e) :
    ∃ u v : ℝ → ℝ, (∀ x, |v x-u x| < e) ∧
      (∀ x, HasDerivAt u 1 x ∧ HasDerivAt v 1 x) ∧ v 0 ≠ u 0 := by
  refine ⟨id,fun x => x+e/2,?_,?_,?_⟩
  · intro x
    simpa [abs_of_pos (half_pos he)] using half_lt_self he
  · exact fun x => ⟨hasDerivAt_id x,(hasDerivAt_id' x).add_const (e/2)⟩
  · simpa using (half_pos he).ne'

end

end LTIntRelease.LTInt.P05

