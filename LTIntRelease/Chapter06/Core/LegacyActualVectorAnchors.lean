/- Formation and reuse of semantic structures.
Related numbered paper statements: 481. -/
import LTIntRelease.Chapter06.Core.LegacyAnchoredKREquality

namespace LTIntRelease.LTInt.P05

open Finset Set

open scoped BigOperators RealInnerProductSpace InnerProductSpace

noncomputable section

section ActualLoad

variable {X C D E : Type*} [Fintype X] [Fintype C] [Fintype D] [DecidableEq D]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

-- Aggregate the actual complete deleted states; equal reached states
-- are the same D element. F is fixed on the original natural table.

def actualAnchorLoad (mu : X→ℝ) (nu : C→ℝ)
    (F : X→C→E) (deleted : X→C→D) (p : D) : E :=
  ∑ x,∑ c,if deleted x c=p then (mu x*nu c) • F x c else 0

theorem actual_anchor_objective_regroup (mu : X→ℝ) (nu : C→ℝ)
    (F : X→C→E) (deleted : X→C→D) (g : D→E) :
    anchoredReaderObjective (actualAnchorLoad mu nu F deleted) g=
      ∑ x,∑ c,(mu x*nu c)*⟪F x c,g (deleted x c)⟫_ℝ := by
  classical
  unfold anchoredReaderObjective actualAnchorLoad
  simp_rw [sum_inner]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro c _
  have he (p : D) :
      ⟪(if deleted x c=p then (mu x*nu c) • F x c else 0),g p⟫_ℝ=
      if p=deleted x c then (mu x*nu c)*⟪F x c,g (deleted x c)⟫_ℝ else 0 := by
    by_cases hp : p=deleted x c
    · subst p
      simp [real_inner_smul_left]
    · simp [hp,Ne.symm hp]
  simp_rw [he]
  simp

end ActualLoad

section VectorAnchors

variable {D E : Type*} [Fintype D] [DecidableEq D]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]

def anchoredVectorErrorSet (N : Finset D) (y : D→E)
    (err : D→ℝ) (d : D→D→ℝ) : Set (D→E) :=
  {v | (∀ n∈N,‖v n-y n‖≤err n) ∧ ∀ i j,‖v i-v j‖≤d i j}

theorem anchored_vector_error_compact (N : Finset D) (y : D→E)
    (err : D→ℝ) (d : D→D→ℝ) (n : D) (hn : n∈N) :
    IsCompact (anchoredVectorErrorSet N y err d) := by
  classical
  have hc : IsClosed (anchoredVectorErrorSet N y err d) := by
    have he : anchoredVectorErrorSet N y err d=
        (⋂ i:N,{v:D→E | ‖v i-y i‖≤err i})∩
          (⋂ i:D,⋂ j:D,{v:D→E | ‖v i-v j‖≤d i j}) := by
      ext v
      simp [anchoredVectorErrorSet,Subtype.forall]
    rw [he]
    exact (isClosed_iInter (fun i=>isClosed_le
      ((continuous_apply i.val).sub continuous_const).norm continuous_const)).inter
      (isClosed_iInter (fun i=>isClosed_iInter (fun j=>isClosed_le
        ((continuous_apply i).sub (continuous_apply j)).norm continuous_const)))
  have hb : anchoredVectorErrorSet N y err d⊆
      Set.pi Set.univ (fun i=>Metric.closedBall (y n) (d i n+err n)) := by
    intro v hv
    rw [Set.mem_pi]
    intro i _
    rw [Metric.mem_closedBall,dist_eq_norm]
    have h := norm_add_le (v i-v n) (v n-y n)
    rw [show v i-v n+(v n-y n)=v i-y n by abel] at h
    exact h.trans (add_le_add (hv.2 i n) (hv.1 n hn))
  exact (isCompact_univ_pi (fun i=>isCompact_closedBall (y n) _)).of_isClosed_subset hc hb

theorem anchored_vector_error_maximum (N : Finset D) (y w : D→E)
    (err : D→ℝ) (d : D→D→ℝ) (n : D) (hn : n∈N)
    (g : D→E) (hg : g∈anchoredVectorErrorSet N y err d) :
    ∃ v∈anchoredVectorErrorSet N y err d,
      ∀ u∈anchoredVectorErrorSet N y err d,anchoredReaderObjective w u≤anchoredReaderObjective w v := by
  have hc := anchored_vector_error_compact N y err d n hn
  have hcont : Continuous (anchoredReaderObjective w) := by
    unfold anchoredReaderObjective
    exact continuous_finset_sum _ (fun p _=>continuous_const.inner (continuous_apply p))
  obtain ⟨v,hv,hmax⟩ := hc.exists_isMaxOn ⟨g,hg⟩ hcont.continuousOn
  exact ⟨v,hv,fun u hu=>hmax hu⟩

/- Paper statement 481 (partial). -/
theorem actual_anchored_vector_certificate {X C : Type*} [Fintype X] [Fintype C]
    (N : Finset D) (y : D→E) (err : D→ℝ) (d : D→D→ℝ)
    (n : D) (hn : n∈N) (mu : X→ℝ) (nu : C→ℝ) (F : X→C→E)
    (deleted : X→C→D) (g : D→E) (hg : g∈anchoredVectorErrorSet N y err d)
    (a : ℝ) :
    ∃ v∈anchoredVectorErrorSet N y err d,
      (∀ u∈anchoredVectorErrorSet N y err d,
        anchoredReaderObjective (actualAnchorLoad mu nu F deleted) u≤
          anchoredReaderObjective (actualAnchorLoad mu nu F deleted) v) ∧
      a-anchoredReaderObjective (actualAnchorLoad mu nu F deleted) v≤
        a-∑ x,∑ c,(mu x*nu c)*⟪F x c,g (deleted x c)⟫_ℝ ∧
      (∃ u∈anchoredVectorErrorSet N y err d,
        a-∑ x,∑ c,(mu x*nu c)*⟪F x c,u (deleted x c)⟫_ℝ=
          a-anchoredReaderObjective (actualAnchorLoad mu nu F deleted) v) := by
  obtain ⟨v,hv,hmax⟩ := anchored_vector_error_maximum N y
    (actualAnchorLoad mu nu F deleted) err d n hn g hg
  refine ⟨v,hv,hmax,?_,⟨v,hv,?_⟩⟩
  · rw [← actual_anchor_objective_regroup]
    exact sub_le_sub_left (hmax g hg) a
  · rw [← actual_anchor_objective_regroup]

end VectorAnchors

end

end LTIntRelease.LTInt.P05

