/- Formation and reuse of semantic structures.
Related numbered paper statements: 477. -/
import LTIntRelease.Chapter06.Core.PhysicalQ

import LTIntRelease.Chapter06.Core.LegacyActualRankReaction

namespace LTIntRelease.LTInt.P05

open scoped BigOperators

noncomputable section

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G]

def semanticBH (E₁ E₂ L e₁ e₂ δ₁ δ₂ δH : ℝ) : ℝ :=
  (E₁ + E₂ + L * (e₁ + e₂) + δ₁ + δ₂)/2 + δH

/- Paper statement 477 (partial). -/
theorem semantic_group_budget (A : E →L[ℝ] F) (p m v : E)
    (y y' T D r₁ r₂ rH del : F) (E₁ E₂ L e₁ e₂ δ₁ δ₂ δH : ℝ)
    (hA : ‖A‖ ≤ L) (hp : ‖p-v‖ ≤ e₁) (hm : ‖m+v‖ ≤ e₂)
    (hy : ‖y-T‖ ≤ E₁) (hy' : ‖y'+T‖ ≤ E₂)
    (f₁ : y = A p + D + r₁) (f₂ : y' = A m + D + r₂)
    (fH : del = D + rH)
    (h₁ : ‖r₁‖ ≤ δ₁) (h₂ : ‖r₂‖ ≤ δ₂) (hH : ‖rH‖ ≤ δH) :
    ‖del‖ ≤ semanticBH E₁ E₂ L e₁ e₂ δ₁ δ₂ δH := by
  have hL := (norm_nonneg A).trans hA
  have he : ‖p+m‖ ≤ e₁+e₂ := by
    rw [show p+m = (p-v)+(m+v) by abel]
    exact (norm_add_le _ _).trans (add_le_add hp hm)
  have hY : ‖y+y'‖ ≤ E₁+E₂ := by
    rw [show y+y' = (y-T)+(y'+T) by abel]
    exact (norm_add_le _ _).trans (add_le_add hy hy')
  have hx := (A.le_opNorm (p+m)).trans (mul_le_mul hA he (norm_nonneg _) hL)
  have hD : (2:ℝ) • D = (y+y') - A (p+m) - (r₁+r₂) := by
    rw [f₁,f₂,map_add,two_smul]; abel
  have hb := (norm_sub_le ((y+y') - A (p+m)) (r₁+r₂)).trans (add_le_add
    ((norm_sub_le _ _).trans (add_le_add hY hx)) ((norm_add_le _ _).trans (add_le_add h₁ h₂)))
  rw [← hD,norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ) < 2)] at hb
  rw [fH]
  unfold semanticBH
  linarith [norm_add_le D rH]

/- Paper statement 477 (partial). -/
theorem semantic_group_margin (y del T : F) (s E₁ B ε : ℝ)
    (hs : s ≤ ‖T‖) (hy : ‖y-T‖ ≤ E₁) (hd : ‖del‖ ≤ B)
    (hε : 0 ≤ ε) (gap : ε < s-E₁-B) :
    0 < ‖y‖ ∧ ε < directedUse y del := by
  have ht : s ≤ ‖y‖ + E₁ := hs.trans (by
    calc
      ‖T‖ = ‖y-(y-T)‖ := by rw [sub_sub_cancel]
      _ ≤ _ := (norm_sub_le _ _).trans (add_le_add le_rfl hy))
  obtain ⟨ha,hj,_⟩ := directed_use_positive_of_budget y del B hd (by linarith)
  exact ⟨ha,by linarith⟩

/- Paper statement 477 (partial). -/
theorem semantic_collective_signal {I : Type} [Fintype I]
    (T : F) (C : I → G) (s : ℝ) (hs : 0 ≤ s)
    (h : ∀ i, s ≤ ‖C i‖) (eq : ‖T‖^2 = ∑ i, ‖C i‖^2) :
    Real.sqrt (Fintype.card I) * s ≤ ‖T‖ := by
  have he : (Fintype.card I:ℝ) * s^2 ≤ ‖T‖^2 := by
    rw [eq]
    simpa using (Finset.sum_le_sum (s := Finset.univ)
      (fun i _ => pow_le_pow_left₀ hs (h i) 2))
  have hp := Real.sqrt_le_sqrt he
  rwa [Real.sqrt_mul (by positivity),Real.sqrt_sq hs,Real.sqrt_sq (norm_nonneg T)] at hp

/- Paper statement 477 (partial). -/
theorem semantic_uniform_group (y del T : F) (π : E → F →L[ℝ] G)
    (s E₁ B ε : ℝ) (hπ : ∀ f, ‖f‖ = 1 → ‖π f‖ ≤ 1)
    (hT : ∀ f, ‖f‖ = 1 → s ≤ ‖π f T‖)
    (hy : ‖y-T‖ ≤ E₁) (hd : ‖del‖ ≤ B)
    (hε : 0 ≤ ε) (gap : ε < s-E₁-B) :
    ∀ f, ‖f‖ = 1 → ε < directedUse (π f y) (π f del) := by
  intro f hf
  have h (v : F) : ‖π f v‖ ≤ ‖v‖ :=
    ((π f).le_opNorm v).trans (mul_le_of_le_one_left (norm_nonneg _) (hπ f hf))
  exact (semantic_group_margin _ _ _ s E₁ B ε (hT f hf)
    (by rw [← map_sub]; exact (h _).trans hy) ((h _).trans hd) hε gap).2

end

end LTIntRelease.LTInt.P05

