/- Training risk and causal use.
In the paper: Section 5.7.
Related paper statements: Theorem 519, Theorem 521, Theorem 523. -/
import Mathlib

open scoped InnerProductSpace

namespace LTIntRelease.LTInt.P04

section

variable {U V E : Type*} [AddCommGroup U] [Module ℝ U]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [AddCommGroup E] [Module ℝ E]

-- L is the left inverse of the actual full-column-rank head.
-- In the analytical instantiation L=W⁺ and L*L=(WW*)⁺.

/- Paper: Theorem 519 "Number of constraints" (Section 5.7). -/
theorem gram_exact_fit (W : V →ₗ[ℝ] E) (L : E →ₗ[ℝ] V)
    (J : U →ₗ[ℝ] V) (T : U →ₗ[ℝ] E)
    (hL : ∀ v, L (W v) = v) (hT : ∀ u, T u = W (J u)) :
    ∀ u v, ⟪J u,J v⟫_ℝ = ⟪L (T u),L (T v)⟫_ℝ := by
  intro u v
  rw [hT u,hT v,hL (J u),hL (J v)]

-- Algebraic surjectivity of the symmetric metric variation, with no
-- upstream interpolation or FFN rank condition. Riesz representation
-- and the derivative of W ↦ W⁺ are separate analytical steps.

/- Paper: Theorem 519 "Number of constraints" (Section 5.7). -/
theorem gram_variation_surjective (K : U →ₗ[ℝ] V) (L : V →ₗ[ℝ] U)
    (hL : ∀ u, L (K u) = u)
    (S : U →ₗ[ℝ] U →ₗ[ℝ] ℝ)
    (hS : ∀ u v, S u v = S v u) :
    ∃ B : V → V → ℝ,
      (∀ x y z, B (x+y) z = B x z + B y z) ∧
      (∀ a : ℝ, ∀ x y, B (a • x) y = a*B x y) ∧
      (∀ x y, B x y = B y x) ∧
      (∀ u v, B (K u) (K v) + B (K v) (K u) = S u v) := by
  refine ⟨fun x y => S (L x) (L y)/2, ?_, ?_, ?_, ?_⟩
  · intro x y z
    simp only [map_add, LinearMap.add_apply]
    ring
  · intro a x y
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
    ring
  · intro x y
    change S (L x) (L y) / 2 = S (L y) (L x) / 2
    rw [hS (L x) (L y)]
  · intro u v
    change S (L (K u)) (L (K v)) / 2 + S (L (K v)) (L (K u)) / 2 = S u v
    rw [hL u,hL v,hS v u]
    ring

end

-- Entrywise bilinear defect identity and bound. Frobenius
-- aggregation and the risk-to-logit estimate are in the proof in the paper.

/- Paper: Theorem 521 "Information about the metric" (Section 5.7). -/
theorem gram_entry_defect {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (x y u v : V) :
    |⟪x,y⟫_ℝ-⟪u,v⟫_ℝ| ≤ ‖x-u‖*‖y‖ + ‖u‖*‖y-v‖ := by
  have heq : ⟪x,y⟫_ℝ-⟪u,v⟫_ℝ = ⟪x-u,y⟫_ℝ+⟪u,y-v⟫_ℝ := by
    rw [inner_sub_left,inner_sub_right]
    ring
  rw [heq]
  exact (abs_add_le _ _).trans
    (add_le_add (abs_real_inner_le_norm _ _) (abs_real_inner_le_norm _ _))

-- Positive-risk branch. hvar is the conditional Gaussian
-- relative-entropy bound before variance substitution, derived from
-- the explicit Q_sigma in the proof in the paper, not the final theorem.

/- Paper: Theorem 521 "Information about the metric" (Section 5.7);
   Theorem 523 "Local acquisition of information" (Section 5.7). -/
theorem gaussian_reference_scale (s K risk density err cost : ℝ)
    (hs : 0 < s) (hK : 0 < K) (hr : 0 < risk) (hm : 0 < density)
    (he : err ≤ K*risk)
    (hvar : -(s/2)*Real.log (2*Real.pi*(K*risk/s)) -
      err/(2*(K*risk/s))-Real.log density ≤ cost) :
    (s/2)*Real.log (1/risk) -
      ((s/2)*(Real.log (2*Real.pi*K/s)+1)+Real.log density) ≤ cost := by
  have hden : 0 < 2*(K*risk/s) := by positivity
  have hfrac : err/(2*(K*risk/s)) ≤ s/2 :=
    (div_le_iff₀ hden).2 (by
      calc
        err ≤ K*risk := he
        _ = (s/2)*(2*(K*risk/s)) := by field_simp [ne_of_gt hs]; ring)
  have heq : 2*Real.pi*(K*risk/s) = (2*Real.pi*K/s)*risk := by ring
  have hc : 0 < 2*Real.pi*K/s := by positivity
  rw [heq, Real.log_mul (ne_of_gt hc) (ne_of_gt hr)] at hvar
  rw [Real.log_div (by norm_num : (1:ℝ) ≠ 0) (ne_of_gt hr), Real.log_one]
  nlinarith only [hvar,hfrac]

end LTIntRelease.LTInt.P04

