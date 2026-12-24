/- Chapter 7, Section 7.2: auxiliary lemmas (replay, coordinates of the record, matrices of differences, minimal
coalitions). -/
import LTIntRelease.Chapter04.Section02
import LTIntRelease.Chapter07.Section02.Definitions

namespace LTIntRelease.LTInt.Ch7
open Finset
noncomputable section
universe u v w

section Replay
variable {n : ℕ} {V V' : Fin n → Type v} (G : Ch6.EventGraph n V) (M : Finset (Fin n)) (w u : ∀ k, V k)

theorem runWith_marked {k : Fin n} (h : k ∈ M) : runWith G M w u k = w k := by
  conv_lhs => rw [runWith]
  rw [if_pos h]

theorem runWith_initial {k : Fin n} (h : k ∉ M) (hi : k ∈ G.initial) : runWith G M w u k = u k := by
  conv_lhs => rw [runWith]
  rw [if_neg h, if_pos hi]

theorem runWith_event {k : Fin n} (h : k ∉ M) (hi : k ∉ G.initial) :
    runWith G M w u k = G.op k (runWith G M w u) := by
  conv_lhs => rw [runWith]
  rw [if_neg h, if_neg hi]
  exact G.op_local k _ _ fun j hj => dif_pos (G.parents_lt k j hj)

/-- Strong induction over the ports in the topological order. -/
theorem port_induction {p : Fin n → Prop} (h : ∀ k, (∀ j, j < k → p j) → p k) (k : Fin n) : p k := by
  have h1 : ∀ m : ℕ, ∀ k : Fin n, k.val = m → p k := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro k hk
      exact h k fun j hj => ih j.val (hk ▸ hj) j rfl
  exact h1 _ k rfl

/-- A change of coordinates transports every computation. -/
theorem runWith_changeCoordinates (T : ∀ k, V k ≃ V' k) (k : Fin n) :
    runWith (changeCoordinates G T) M (fun k => T k (w k)) (fun k => T k (u k)) k = T k (runWith G M w u k) := by
  induction k using port_induction with
  | h k ih =>
    by_cases hM : k ∈ M
    · rw [runWith_marked _ _ _ _ hM, runWith_marked _ _ _ _ hM]
    · by_cases hi : k ∈ G.initial
      · rw [runWith_initial _ _ _ _ hM hi, runWith_initial (changeCoordinates G T) _ _ _ hM hi]
      · rw [runWith_event _ _ _ _ hM hi, runWith_event (changeCoordinates G T) _ _ _ hM hi]
        refine congrArg (T k) (G.op_local k _ _ fun j hj => ?_)
        exact (congrArg (T j).symm (ih j (G.parents_lt k j hj))).trans ((T j).symm_apply_apply _)

end Replay

theorem recordMap_apply {X : Type u} [Fintype X] {μ : X → ℝ} {S₀ : Type u} {S : X → S₀} {r : ℕ}
    (H : Ch6.SemanticSpace μ S r) {V : Type v} [AddCommGroup V] [Module ℝ V] (Z : X → V) (c : Fin r → ℝ) :
    recordMap H Z c = ∑ j, c j • ∑ y, (μ y * H.h j y) • Z y := by
  unfold recordMap
  rw [LinearMap.sum_apply]
  rfl

section Matrices
variable {D : Type u} [Fintype D] [DecidableEq D]

theorem diffMatrix_mulVec {Y : Type v} (X : D → Y) (f : D → ℝ) (q : {q : D × D // X q.1 = X q.2}) :
    (diffMatrix X).mulVec f q = f q.1.1 - f q.1.2 := by
  show ∑ e, ((if e = q.1.1 then (1 : ℝ) else 0) - if e = q.1.2 then 1 else 0) * f e = _
  simp only [sub_mul, ite_mul, one_mul, zero_mul, sum_sub_distrib, sum_ite_eq', mem_univ, if_true]

/-- A feature `B c` is constant on the classes of `X` if and only if `C_X B c = 0`. -/
theorem diffMatrix_zero_iff {Y : Type v} (X : D → Y) {p : ℕ} (B : Matrix D (Fin p) ℝ) (c : Fin p → ℝ) :
    (diffMatrix X * B).mulVec c = 0 ↔ B.mulVec c ∈ Ch4.factorAlgebra X := by
  rw [← Matrix.mulVec_mulVec]
  constructor
  · intro h a b hab
    exact sub_eq_zero.1 ((diffMatrix_mulVec X _ ⟨(a, b), hab⟩).symm.trans (congrFun h ⟨(a, b), hab⟩))
  · intro h
    funext q
    rw [diffMatrix_mulVec]
    exact sub_eq_zero.2 (h _ _ q.2)

theorem stacked_zero_iff {Y : Type v} {T : Type w} (R : D → Y) (P : D → T) {p : ℕ} (B : Matrix D (Fin p) ℝ)
    (c : Fin p → ℝ) :
    (Matrix.fromRows (diffMatrix R) (diffMatrix P) * B).mulVec c = 0 ↔
      B.mulVec c ∈ Ch4.factorAlgebra R ∧ B.mulVec c ∈ Ch4.factorAlgebra P := by
  rw [← diffMatrix_zero_iff, ← diffMatrix_zero_iff, ← Matrix.mulVec_mulVec, Matrix.fromRows_mulVec,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  constructor
  · exact fun h => ⟨funext fun q => congrFun h (Sum.inl q), funext fun q => congrFun h (Sum.inr q)⟩
  · rintro ⟨h1, h2⟩
    funext q
    rcases q with q | q
    · exact congrFun h1 q
    · exact congrFun h2 q

end Matrices

section Roles
variable {D : Type u} {ι : Type*} {Y : ι → Type v} {T : Type w} (I : ∀ i, D → Y i) (P : D → T)

theorem sufficient_iff_union (J : Set ι) :
    Ch4.SufficientCoalition I P J ↔ ⋃ i ∈ J, separates P (I i) = Ch4.targetPairs P := by
  rw [(Ch4.coalitions I P J).1]
  constructor
  · intro h
    refine Set.Subset.antisymm (Set.iUnion₂_subset fun i _ => Set.inter_subset_left) fun q hq => ?_
    obtain ⟨i, hi, hs⟩ := Set.mem_iUnion₂.1 (h hq)
    exact Set.mem_iUnion₂.2 ⟨i, hi, hq, hs⟩
  · intro h q hq
    rw [← h] at hq
    obtain ⟨i, hi, hs⟩ := Set.mem_iUnion₂.1 hq
    exact Set.mem_iUnion₂.2 ⟨i, hi, hs.2⟩

theorem singleton_sufficient_iff (i : ι) :
    Ch4.SufficientCoalition I P {i} ↔ separates P (I i) = Ch4.targetPairs P := by
  rw [sufficient_iff_union, Set.biUnion_singleton]

/-- A self-sufficient component is a minimal cover. -/
theorem singleton_minimal {i : ι} (hP : (Ch4.targetPairs P).Nonempty) (h : separates P (I i) = Ch4.targetPairs P) :
    Ch4.MinimalCoalition I P {i} := by
  refine ⟨(singleton_sufficient_iff I P i).2 h, fun J hJ hs => ?_⟩
  rw [Set.ssubset_singleton_iff.1 hJ, sufficient_iff_union, Set.biUnion_empty] at hs
  exact hP.ne_empty hs.symm

/-- A minimal cover with two or more components contains no self-sufficient component. -/
theorem not_self_of_minimal {i : ι} {J : Set ι} (hJ : Ch4.MinimalCoalition I P J) (hi : i ∈ J) (hn : J.Nontrivial) :
    separates P (I i) ≠ Ch4.targetPairs P := fun h =>
  hJ.2 {i} (Set.ssubset_iff_subset_ne.2 ⟨Set.singleton_subset_iff.2 hi, fun e => by
    rw [← e] at hn
    exact Set.not_nontrivial_singleton hn⟩) ((singleton_sufficient_iff I P i).2 h)

/-- A member of a minimal cover separates a required pair. -/
theorem nonempty_of_minimal {i : ι} {J : Set ι} (hJ : Ch4.MinimalCoalition I P J) (hi : i ∈ J) :
    (separates P (I i)).Nonempty := by
  obtain ⟨q, hq, hs, _⟩ := ((Ch4.coalitions I P J).2.1 hJ).2 i hi
  exact ⟨q, hq, hs⟩

end Roles
end
end LTIntRelease.LTInt.Ch7
