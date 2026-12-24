/- Helper lemmas of Section 3.5 "Regularity and the limits of classification" (Chapter 3): the residual
steps `x ↦ x + p x` on `ℝ^D` (Propositions 279 and 281). -/
import Mathlib
import LTIntRelease.Chapter03.Section05.Definitions

namespace LTIntRelease.LTInt.Ch3
noncomputable section
open scoped ContDiff
open Topology

section Residual
variable {D : ℕ}

/-- Proposition 279, Item 1, properness: a continuous map with a bounded increment is proper. -/
theorem residual_isProperMap (p : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (hp : Continuous p) (M : ℝ) (hM : ∀ x, ‖p x‖ ≤ M) : IsProperMap (fun x => x + p x) := by
  have hc : Continuous (fun x => x + p x) := continuous_id.add hp
  rw [isProperMap_iff_isCompact_preimage]
  refine ⟨hc, fun K hK => ?_⟩
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
  refine (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin D)) (R + M)).of_isClosed_subset
    (hK.isClosed.preimage hc) ?_
  intro x hx
  have h1 : ‖x + p x‖ ≤ R := by simpa using hR hx
  have h2 : ‖x‖ ≤ ‖x + p x‖ + ‖p x‖ := by
    calc ‖x‖ = ‖(x + p x) - p x‖ := by simp
      _ ≤ ‖x + p x‖ + ‖p x‖ := norm_sub_le _ _
  have := hM x
  simpa using (by linarith : ‖x‖ ≤ R + M)

/-- Proposition 279, Item 1, surjectivity: by Brouwer's theorem (the hypothesis `hB`) applied to the map
`x ↦ y - p x` of the closed ball of radius `M` around `y`. -/
theorem residual_surjective (hB : BrouwerFixedPointTheorem D)
    (p : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (hp : Continuous p) (M : ℝ) (hM : ∀ x, ‖p x‖ ≤ M) : Function.Surjective (fun x => x + p x) := by
  intro y
  obtain ⟨x, -, hx⟩ := hB y M (fun x => y - p x) (continuous_const.sub hp) (by
    intro x _
    simpa [Metric.mem_closedBall, dist_eq_norm] using hM x)
  refine ⟨x, ?_⟩
  have h2 : y - p x = x := hx
  show x + p x = y
  calc x + p x = y - p x + p x := by rw [h2]
    _ = y := sub_add_cancel y _

/-- Proposition 279, Item 1: a quotient map. -/
theorem residual_isQuotientMap (hB : BrouwerFixedPointTheorem D)
    (p : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (hp : Continuous p) (M : ℝ) (hM : ∀ x, ‖p x‖ ≤ M) : IsQuotientMap (fun x => x + p x) :=
  (residual_isProperMap p hp M hM).isClosedMap.isQuotientMap (continuous_id.add hp)
    (residual_surjective hB p hp M hM)

/-- Proposition 279, Item 2: a finite composition of steps with a bounded increment. -/
theorem residual_comp_list (ps : List (EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)))
    (h : ∀ p ∈ ps, Continuous p ∧ ∃ M, ∀ x, ‖p x‖ ≤ M) :
    ∃ r : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D), Continuous r ∧
      (∃ M, ∀ x, ‖r x‖ ≤ M) ∧
      (ps.map (fun p => fun x => x + p x)).foldr (· ∘ ·) id = fun x => x + r x := by
  induction ps with
  | nil => exact ⟨fun _ => 0, continuous_const, ⟨0, fun _ => by simp⟩, by funext x; simp⟩
  | cons p ps ih =>
    obtain ⟨hp, M, hM⟩ := h p (by simp)
    obtain ⟨r, hr, ⟨N, hN⟩, hrf⟩ := ih (fun q hq => h q (by simp [hq]))
    refine ⟨fun x => r x + p (x + r x), hr.add (hp.comp (continuous_id.add hr)),
      ⟨N + M, fun x => ?_⟩, ?_⟩
    · exact (norm_add_le _ _).trans (add_le_add (hN x) (hM _))
    · funext x
      simp only [List.map_cons, List.foldr_cons]
      rw [hrf]
      simp only [Function.comp]
      abel

/-- Proposition 279, Item 3: the displacement of the homeomorphism. -/
theorem residual_displacement (p q : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (hpM : ∃ M, ∀ x, ‖p x‖ ≤ M) (hqM : ∃ M, ∀ x, ‖q x‖ ≤ M)
    (hsurj : Function.Surjective (fun x => x + p x))
    (C : EuclideanSpace ℝ (Fin D) ≃ₜ EuclideanSpace ℝ (Fin D))
    (hC : ∀ x, x + q x = C (x + p x)) (z : EuclideanSpace ℝ (Fin D)) :
    ‖C z - z‖ ≤ (⨆ x, ‖p x‖) + ⨆ x, ‖q x‖ := by
  obtain ⟨M, hM⟩ := hpM
  obtain ⟨N, hN⟩ := hqM
  obtain ⟨x, rfl⟩ := hsurj z
  rw [← hC x]
  have e : x + q x - (x + p x) = q x - p x := by abel
  rw [e]
  have h1 : ‖p x‖ ≤ ⨆ x, ‖p x‖ :=
    le_ciSup (f := fun x => ‖p x‖) ⟨M, by rintro _ ⟨y, rfl⟩; exact hM y⟩ x
  have h2 : ‖q x‖ ≤ ⨆ x, ‖q x‖ :=
    le_ciSup (f := fun x => ‖q x‖) ⟨N, by rintro _ ⟨y, rfl⟩; exact hN y⟩ x
  calc ‖q x - p x‖ ≤ ‖q x‖ + ‖p x‖ := norm_sub_le _ _
    _ ≤ _ := by linarith

/-- Proposition 281, Item 1: the two-sided estimates for a contraction. -/
theorem residual_contraction_bounds (p : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (κ : NNReal) (hp : LipschitzWith κ p) (x y : EuclideanSpace ℝ (Fin D)) :
    (1 - (κ : ℝ)) * ‖x - y‖ ≤ ‖(x + p x) - (y + p y)‖ ∧
      ‖(x + p x) - (y + p y)‖ ≤ (1 + (κ : ℝ)) * ‖x - y‖ := by
  have h := hp.dist_le_mul x y
  rw [dist_eq_norm, dist_eq_norm] at h
  have e : (x + p x) - (y + p y) = (x - y) + (p x - p y) := by abel
  rw [e]
  have h1 := norm_add_le (x - y) (p x - p y)
  have h2 := norm_sub_norm_le (x - y) (-(p x - p y))
  rw [sub_neg_eq_add, norm_neg] at h2
  constructor <;> nlinarith [norm_nonneg (x - y), norm_nonneg (p x - p y)]

/-- Proposition 281, Item 1: `P` is a homeomorphism for a contraction `p`. -/
theorem residual_contraction_homeo (p : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (κ : NNReal) (hκ : κ < 1) (hp : LipschitzWith κ p) :
    ∃ e : EuclideanSpace ℝ (Fin D) ≃ₜ EuclideanSpace ℝ (Fin D), ∀ x, e x = x + p x := by
  have hc : Continuous (fun x => x + p x) := continuous_id.add hp.continuous
  have hinj : Function.Injective (fun x => x + p x) := by
    intro x y hxy
    have h := (residual_contraction_bounds p κ hp x y).1
    have h0 : (x + p x) - (y + p y) = 0 := sub_eq_zero.mpr hxy
    rw [h0, norm_zero] at h
    have hk : (0 : ℝ) < 1 - κ := by
      have : (κ : ℝ) < 1 := by exact_mod_cast hκ
      linarith
    have : ‖x - y‖ ≤ 0 := by
      by_contra hne
      push_neg at hne
      nlinarith
    exact sub_eq_zero.mp (norm_le_zero_iff.mp this)
  have hsurj : Function.Surjective (fun x => x + p x) := by
    intro y
    have hg : ContractingWith κ (fun x => y - p x) := by
      refine ⟨hκ, LipschitzWith.of_dist_le_mul fun a b => ?_⟩
      rw [dist_sub_left]
      exact hp.dist_le_mul a b
    have hfix := hg.fixedPoint_isFixedPt
    refine ⟨ContractingWith.fixedPoint _ hg, ?_⟩
    have : y - p (ContractingWith.fixedPoint _ hg) = ContractingWith.fixedPoint _ hg := hfix
    show ContractingWith.fixedPoint _ hg + p (ContractingWith.fixedPoint _ hg) = y
    calc _ = y - p (ContractingWith.fixedPoint _ hg) + p (ContractingWith.fixedPoint _ hg) := by
          rw [this]
      _ = y := sub_add_cancel y _
  have hcl : IsClosedMap (fun x => x + p x) := by
    have hanti : AntilipschitzWith (1 - κ)⁻¹ (fun x => x + p x) := by
      refine AntilipschitzWith.of_le_mul_dist fun x y => ?_
      have h := (residual_contraction_bounds p κ hp x y).1
      rw [dist_eq_norm, dist_eq_norm]
      have hk : (0 : ℝ) < 1 - κ := by
        have : (κ : ℝ) < 1 := by exact_mod_cast hκ
        linarith
      have hk' : ((1 - κ)⁻¹ : NNReal) = ((1 - (κ : ℝ))⁻¹ : ℝ) := by
        rw [NNReal.coe_inv, NNReal.coe_sub hκ.le]; simp
      rw [hk']
      rw [inv_mul_eq_div, le_div_iff₀ hk]
      linarith
    exact (hanti.isClosedEmbedding (LipschitzWith.id.add hp).uniformContinuous).isClosedMap
  exact ⟨(Equiv.ofBijective _ ⟨hinj, hsurj⟩).toHomeomorphOfContinuousClosed hc hcl, fun x => rfl⟩

end Residual

end

end LTIntRelease.LTInt.Ch3
