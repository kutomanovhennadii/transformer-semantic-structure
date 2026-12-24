/- Helper lemmas of Section 3.5 "Regularity and the limits of classification" (Chapter 3): the joint
continuous lift of a parametric action (Proposition 289). -/
import Mathlib
import LTIntRelease.Chapter03.Section05.Definitions

namespace LTIntRelease.LTInt.Ch3
noncomputable section
open Topology

section Lift
variable {A Θ : Type*} [TopologicalSpace A] [MetricSpace Θ] {D : ℕ}

/-- Proposition 289, Item 1: the extended map `(θ, x) ↦ (θ, P θ x)` is proper: in the preimage of a
compact set the parameters stay in a compact set and `x` is bounded. -/
theorem lift_isProperMap (P : Θ → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (hP : Continuous (fun z : Θ × EuclideanSpace ℝ (Fin D) => P z.1 z.2))
    (hbd : ∀ K : Set Θ, IsCompact K → ∃ M, ∀ θ ∈ K, ∀ x, ‖P θ x - x‖ ≤ M) :
    IsProperMap (fun z : Θ × EuclideanSpace ℝ (Fin D) => (z.1, P z.1 z.2)) := by
  have hc : Continuous (fun z : Θ × EuclideanSpace ℝ (Fin D) => (z.1, P z.1 z.2)) :=
    continuous_fst.prodMk hP
  rw [isProperMap_iff_isCompact_preimage]
  refine ⟨hc, fun K hK => ?_⟩
  have hK1 : IsCompact (Prod.fst '' K) := hK.image continuous_fst
  have hK2 : IsCompact (Prod.snd '' K) := hK.image continuous_snd
  obtain ⟨M, hM⟩ := hbd _ hK1
  obtain ⟨R, hR⟩ := hK2.isBounded.subset_closedBall 0
  refine (hK1.prod (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin D)) (R + M))).of_isClosed_subset
    (hK.isClosed.preimage hc) ?_
  intro z hz
  refine ⟨⟨_, hz, rfl⟩, ?_⟩
  have h1 : ‖P z.1 z.2‖ ≤ R := by simpa using hR ⟨_, hz, rfl⟩
  have h2 := hM z.1 ⟨_, hz, rfl⟩ z.2
  have h3 : ‖z.2‖ ≤ ‖P z.1 z.2‖ + ‖P z.1 z.2 - z.2‖ := by
    calc ‖z.2‖ = ‖P z.1 z.2 - (P z.1 z.2 - z.2)‖ := by simp
      _ ≤ _ := norm_sub_le _ _
  simpa using (by linarith : ‖z.2‖ ≤ R + M)

/-- Proposition 289, Item 1: the extended map and its product with the identity of the group are
quotient maps. -/
theorem lift_isQuotientMap (P : Θ → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (hP : Continuous (fun z : Θ × EuclideanSpace ℝ (Fin D) => P z.1 z.2))
    (hPs : ∀ θ, Function.Surjective (P θ))
    (hbd : ∀ K : Set Θ, IsCompact K → ∃ M, ∀ θ ∈ K, ∀ x, ‖P θ x - x‖ ≤ M) :
    IsQuotientMap (fun z : A × Θ × EuclideanSpace ℝ (Fin D) => (z.1, z.2.1, P z.2.1 z.2.2)) := by
  have hpr : IsProperMap (Prod.map (id : A → A) (fun z : Θ × EuclideanSpace ℝ (Fin D) => (z.1, P z.1 z.2))) :=
    isProperMap_id.prodMap (lift_isProperMap P hP hbd)
  have hc : Continuous (fun z : A × Θ × EuclideanSpace ℝ (Fin D) => (z.1, z.2.1, P z.2.1 z.2.2)) :=
    continuous_fst.prodMk (continuous_snd.fst.prodMk (hP.comp continuous_snd))
  have hs : Function.Surjective (fun z : A × Θ × EuclideanSpace ℝ (Fin D) => (z.1, z.2.1, P z.2.1 z.2.2)) := by
    rintro ⟨a, θ, y⟩
    obtain ⟨x, rfl⟩ := hPs θ y
    exact ⟨(a, θ, x), rfl⟩
  exact hpr.isClosedMap.isQuotientMap hc hs

/-- Proposition 289: the whole statement (see `joint_continuous_lift` in `Section05.lean`). -/
theorem joint_lift_main [Group A] (P : Θ → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (hP : Continuous (fun z : Θ × EuclideanSpace ℝ (Fin D) => P z.1 z.2))
    (hPs : ∀ θ, Function.Surjective (P θ))
    (hbd : ∀ K : Set Θ, IsCompact K → ∃ M, ∀ θ ∈ K, ∀ x, ‖P θ x - x‖ ≤ M)
    (T : A → Θ → Θ) (hTc : Continuous (fun z : A × Θ => T z.1 z.2))
    (hT : ∀ a b θ, T (a * b) θ = T a (T b θ))
    (hfib : ∀ a θ x y, P θ x = P θ y → P (T a θ) x = P (T a θ) y) :
    (∃ C : A → Θ → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D),
      (∀ a θ x, C a θ (P θ x) = P (T a θ) x) ∧
      (∀ C' : A → Θ → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D),
        (∀ a θ x, C' a θ (P θ x) = P (T a θ) x) → C' = C) ∧
      Continuous (fun z : A × Θ × EuclideanSpace ℝ (Fin D) => C z.1 z.2.1 z.2.2)) ∧
    (∀ C : A → Θ → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D),
      (∀ a θ x, C a θ (P θ x) = P (T a θ) x) →
        ∀ a b θ, C (a * b) θ = C a (T b θ) ∘ C b θ) := by
  classical
  refine ⟨?_, ?_⟩
  · let C : A → Θ → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D) :=
      fun a θ z => P (T a θ) (Classical.choose (hPs θ z))
    have hC : ∀ a θ x, C a θ (P θ x) = P (T a θ) x := by
      intro a θ x
      exact hfib a θ _ _ (Classical.choose_spec (hPs θ (P θ x)))
    refine ⟨C, hC, ?_, ?_⟩
    · intro C' hC'
      funext a θ z
      obtain ⟨x, rfl⟩ := hPs θ z
      rw [hC', hC]
    · have hq := lift_isQuotientMap (A := A) P hP hPs hbd
      rw [hq.continuous_iff]
      have : ((fun z : A × Θ × EuclideanSpace ℝ (Fin D) => C z.1 z.2.1 z.2.2) ∘
          (fun z : A × Θ × EuclideanSpace ℝ (Fin D) => (z.1, z.2.1, P z.2.1 z.2.2))) =
          fun z => P (T z.1 z.2.1) z.2.2 := by
        funext z
        exact hC _ _ _
      rw [this]
      exact hP.comp ((hTc.comp (continuous_fst.prodMk (continuous_snd.fst))).prodMk
        (continuous_snd.snd))
  · intro C hC a b θ
    funext z
    obtain ⟨x, rfl⟩ := hPs θ z
    simp only [Function.comp_apply]
    rw [hC, hC, hC, hT]

end Lift

end

end LTIntRelease.LTInt.Ch3
