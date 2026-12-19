/- Formation and reuse of semantic structures.
Related numbered paper statements: 348. -/
import LTIntRelease.Chapter06.Core.LegacyActualRankReaction

import LTIntRelease.Chapter06.Core.LegacyAdditiveResource

namespace LTIntRelease.LTInt.P05

open Module Finset

open scoped BigOperators

noncomputable section

variable {F E : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

def patternHistory (W₀ : Submodule ℝ F) (A : ℕ → Submodule ℝ F) : ℕ → Submodule ℝ F
  | 0 => W₀
  | n+1 => patternHistory W₀ A n ⊔ A n

/- Paper statement 348 (partial). -/
theorem pattern_first_nonaffine (W₀ : Submodule ℝ F) (A : ℕ → Submodule ℝ F)
    (Q : F →L[ℝ] F) (start : W₀ ≤ LinearMap.ker Q.toLinearMap)
    (m : ℕ) (out : ¬ patternHistory W₀ A m ≤ LinearMap.ker Q.toLinearMap) :
    ∃ i < m, patternHistory W₀ A i ≤ LinearMap.ker Q.toLinearMap ∧
      (∃ y ∈ A i, Q y ≠ 0) ∧ ¬ A i ≤ patternHistory W₀ A i := by
  induction m with
  | zero => exact (out start).elim
  | succ m ih =>
    by_cases h : patternHistory W₀ A m ≤ LinearMap.ker Q.toLinearMap
    · have ha : ¬ A m ≤ LinearMap.ker Q.toLinearMap :=
        fun h' => out (sup_le h h')
      refine ⟨m,Nat.lt_succ_self _,h,?_,fun h' => ha (h'.trans h)⟩
      by_contra! hn
      exact ha (fun y hy => hn y hy)
    · obtain ⟨i,hi,H⟩ := ih h
      exact ⟨i,Nat.lt_succ_of_lt hi,H⟩

/- Paper statement 348 (partial). -/
theorem pattern_sequential_birth {I : Type*} [Fintype I]
    (W₀ : Submodule ℝ F) (A : ℕ → Submodule ℝ F) (Q : F →L[ℝ] F)
    (start : W₀ ≤ LinearMap.ker Q.toLinearMap) (contract : ∀ y, ‖Q y‖ ≤ ‖y‖)
    (m : ℕ) (Y target : I → F) (read : ∀ i, Y i ∈ patternHistory W₀ A m)
    (err : patternColumnRMS (fun i => Y i-target i) <
      patternColumnRMS (fun i => Q (target i))) :
    ∃ i < m, patternHistory W₀ A i ≤ LinearMap.ker Q.toLinearMap ∧
      (∃ y ∈ A i, Q y ≠ 0) ∧ ¬ A i ≤ patternHistory W₀ A i := by
  apply pattern_first_nonaffine W₀ A Q start m
  intro h
  have hle : patternColumnRMS (fun i => Q (target i)) ≤
      patternColumnRMS (fun i => Y i-target i) := by
    apply Real.sqrt_le_sqrt
    apply sum_le_sum
    intro i _
    have hz : Q (Y i) = 0 := h (read i)
    have H := contract (Y i-target i)
    rw [map_sub,hz,zero_sub,norm_neg] at H
    exact pow_le_pow_left₀ (norm_nonneg _) H 2
  exact not_le_of_gt err hle

/- Paper statement 348 (partial). -/
theorem pattern_accumulated_rank (W₀ : Submodule ℝ F) (A : ℕ → Submodule ℝ F)
    (Q : F →L[ℝ] F) (start : W₀ ≤ LinearMap.ker Q.toLinearMap)
    (m : ℕ) (Y T : E →L[ℝ] F) (read : ∀ v, Y v ∈ patternHistory W₀ A m)
    (s : ℝ) (lower : ∀ v, s*‖v‖ ≤ ‖T v‖) (err : ‖Q.comp Y-T‖ < s) :
    let W := patternHistory W₀ A
    let d := fun i => finrank ℝ ((W i).map Q.toLinearMap)
    finrank ℝ E ≤ d m ∧ (∑ i ∈ range m, (d (i+1)-d i)) = d m := by
  intro W d
  have hi := pattern_lower_singular_injective (Q.comp Y) T s _ err lower le_rfl
  have hr : LinearMap.range (Q.comp Y).toLinearMap ≤ (W m).map Q.toLinearMap := by
    rintro _ ⟨x,rfl⟩
    exact ⟨Y x,read x,rfl⟩
  have hz : (W 0).map Q.toLinearMap = ⊥ := by
    apply le_bot_iff.mp
    rintro _ ⟨v,hv,rfl⟩
    exact (show Q v = 0 from start hv)
  have mono (i : ℕ) : d i ≤ d (i+1) := by
    apply Submodule.finrank_mono
    apply Submodule.map_mono
    exact le_sup_left
  constructor
  · rw [← LinearMap.finrank_range_of_inj (f := (Q.comp Y).toLinearMap) hi]
    exact Submodule.finrank_mono hr
  · suffices H : ∀ n, (∑ i ∈ range n, (d (i+1)-d i)) = d n from H m
    intro n
    induction n with
    | zero =>
      unfold d
      rw [hz]
      simp
    | succ n ih => rw [sum_range_succ,ih,Nat.add_sub_of_le (mono n)]

end

end LTIntRelease.LTInt.P05

