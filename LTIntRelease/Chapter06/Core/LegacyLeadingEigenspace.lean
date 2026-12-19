/- Formation and reuse of semantic structures.
Related numbered paper statements: 478. -/
import LTIntRelease.Chapter06.Core.LegacyPatternHS

import Mathlib.Analysis.InnerProductSpace.Spectrum

import Mathlib.Analysis.InnerProductSpace.Adjoint

import Mathlib.Analysis.InnerProductSpace.Projection

namespace LTIntRelease.LTInt.P05

open Finset Module

open scoped BigOperators RealInnerProductSpace InnerProduct InnerProductSpace

noncomputable section

variable {I E F : Type*} [Fintype I] [DecidableEq I]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

theorem pattern_top_indices (d : I → ℝ) (k : ℕ) (hk : k ≤ Fintype.card I) :
    ∃ s : Finset I, s.card = k ∧ ∀ i ∈ s, ∀ j ∉ s, d j ≤ d i := by
  obtain ⟨a,_,ha⟩ := Finset.exists_subset_card_eq
    (s := (univ : Finset I)) (by simpa using hk : k ≤ (univ : Finset I).card)
  have hn : (univ.powersetCard k : Finset (Finset I)).Nonempty :=
    ⟨a,mem_powersetCard.mpr ⟨subset_univ _,ha⟩⟩
  obtain ⟨s,hs,hmax⟩ := exists_max_image _ (fun t => ∑ i ∈ t, d i) hn
  have hc := (mem_powersetCard.mp hs).2
  refine ⟨s,hc,?_⟩
  intro i hi j hj
  have hj' : j ∉ s.erase i := fun h => hj (mem_of_mem_erase h)
  have hcard : (insert j (s.erase i)).card = k := by
    rw [card_insert_of_not_mem hj',card_erase_of_mem hi]
    have := card_pos.mpr (show s.Nonempty from ⟨i,hi⟩)
    omega
  have H := hmax (insert j (s.erase i)) (mem_powersetCard.mpr ⟨subset_univ _,hcard⟩)
  rw [sum_insert hj'] at H
  linarith [add_sum_erase s d hi]

def patternProjection (L : Submodule ℝ F) : F →L[ℝ] F :=
  L.subtypeL.comp L.orthogonalProjection

theorem pattern_projection_contracts (L : Submodule ℝ F) (v : F) :
    ‖patternProjection L v‖ ≤ ‖v‖ := by
  change ‖L.orthogonalProjection v‖ ≤ ‖v‖
  exact (L.orthogonalProjection.le_opNorm v).trans
    (mul_le_of_le_one_left (norm_nonneg _) (Submodule.orthogonalProjection_norm_le L))

/- Paper statement 478 (partial). -/
theorem pattern_left_spectrum (D : E →L[ℝ] F) :
    ∃ (b : OrthonormalBasis (Fin (finrank ℝ F)) ℝ F) (d : Fin (finrank ℝ F) → ℝ),
      (∀ i, D (D.adjoint (b i)) = d i • b i) ∧ ∀ i, 0 ≤ d i := by
  let T := (D.comp D.adjoint).toLinearMap
  have sym : T.IsSymmetric := by
    intro x y
    change ⟪D (D.adjoint x),y⟫_ℝ = ⟪x,D (D.adjoint y)⟫_ℝ
    rw [← D.adjoint_inner_right,← D.adjoint_inner_left]
  let b := sym.eigenvectorBasis rfl
  let d := sym.eigenvalues rfl
  have ev (i) : D (D.adjoint (b i)) = d i • b i := by
    exact sym.apply_eigenvectorBasis rfl i
  refine ⟨b,d,ev,?_⟩
  intro i
  have H := D.adjoint_inner_right (D.adjoint (b i)) (b i)
  rw [ev,real_inner_smul_left,real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq,b.orthonormal.norm_eq_one,one_pow,mul_one] at H
  exact (sq_nonneg _).trans_eq H

def patternLeftSpace (b : OrthonormalBasis I ℝ F) (s : Finset I) : Submodule ℝ F :=
  Submodule.span ℝ (Set.range (fun i : s => b i))

theorem pattern_left_dimension (b : OrthonormalBasis I ℝ F) (s : Finset I) :
    finrank ℝ (patternLeftSpace b s) = s.card := by
  have hi := (b.orthonormal.comp (fun i : s => (i : I)) Subtype.val_injective).linearIndependent
  simpa [patternLeftSpace, Function.comp_def] using finrank_span_eq_card hi

/- Paper statement 478 (partial). -/
theorem pattern_spectral_tail (D : E →L[ℝ] F)
    (b : OrthonormalBasis I ℝ F) (d : I → ℝ)
    (ev : ∀ i, D (D.adjoint (b i)) = d i • b i) (s : Finset I)
    (σ : ℝ) (hs : 0 ≤ σ) (tail : ∀ i ∉ s, d i ≤ σ^2) :
    ‖(ContinuousLinearMap.id ℝ F-patternProjection (patternLeftSpace b s)).comp D‖ ≤ σ := by
  let L := patternLeftSpace b s
  have aux (y : F) (hy : y ∈ Lᗮ) : ‖D.adjoint y‖ ≤ σ*‖y‖ := by
    have hsq : ‖D.adjoint y‖^2 ≤ σ^2*‖y‖^2 := by
      rw [← real_inner_self_eq_norm_sq, D.adjoint_inner_right,
        ← b.sum_inner_mul_inner (D (D.adjoint y)) y, ← b.sum_sq_norm_inner y, mul_sum]
      apply sum_le_sum
      intro i _
      by_cases hi : i ∈ s
      · have hz : ⟪b i,y⟫_ℝ = 0 :=
          hy _ (Submodule.subset_span ⟨⟨i,hi⟩,rfl⟩)
        simp [hz]
      · have hE : ⟪D (D.adjoint y),b i⟫_ℝ = d i * ⟪b i,y⟫_ℝ := by
          rw [← D.adjoint_inner_right, D.adjoint_inner_left, ev, real_inner_smul_right,
            real_inner_comm y]
        rw [hE,Real.norm_eq_abs,sq_abs,mul_assoc,← pow_two]
        exact mul_le_mul_of_nonneg_right (tail i hi) (sq_nonneg _)
    rw [← mul_pow] at hsq
    nlinarith [mul_nonneg hs (norm_nonneg y)]
  apply ContinuousLinearMap.opNorm_le_bound _ hs
  intro x
  let y := D x-patternProjection L (D x)
  have hy : y ∈ Lᗮ := Submodule.sub_orthogonalProjection_mem_orthogonal (K := L) (D x)
  have ho : ⟪patternProjection L (D x),y⟫_ℝ = 0 := hy _ (L.orthogonalProjection (D x)).property
  have he : ‖y‖^2 = ⟪x,D.adjoint y⟫_ℝ := by
    rw [D.adjoint_inner_right,← real_inner_self_eq_norm_sq]
    nth_rw 1 [show D x = y+patternProjection L (D x) by dsimp [y]; abel]
    rw [inner_add_left,ho,add_zero]
  have h := (real_inner_le_norm x (D.adjoint y)).trans
    (mul_le_mul_of_nonneg_left (aux y hy) (norm_nonneg x))
  change ‖y‖ ≤ σ*‖x‖
  by_cases hz : ‖y‖ = 0
  · rw [hz]; positivity
  apply le_of_mul_le_mul_right _ (lt_of_le_of_ne (norm_nonneg y) (Ne.symm hz))
  nlinarith

theorem pattern_tail_threshold (s : Finset I) (d : I → ℝ) (hd : ∀ i, 0 ≤ d i) :
    ∃ σ : ℝ, 0 ≤ σ ∧ (∀ i ∉ s, d i ≤ σ^2) ∧
      (s = univ ∧ σ = 0 ∨ ∃ j ∉ s, d j = σ^2) := by
  by_cases h : s = univ
  · exact ⟨0,le_rfl,by simp [h],Or.inl ⟨h,rfl⟩⟩
  have hn : (univ \ s).Nonempty := by
    by_contra hempty
    apply h
    ext i
    simp only [mem_univ, iff_true]
    exact Classical.byContradiction (fun hi => hempty ⟨i,by simp [hi]⟩)
  obtain ⟨j,hj,hmax⟩ := exists_max_image _ d hn
  refine ⟨Real.sqrt (d j),Real.sqrt_nonneg _,?_,Or.inr ⟨j,(mem_sdiff.mp hj).2,?_⟩⟩
  · rw [Real.sq_sqrt (hd j)]
    exact fun i hi => hmax i (by simp [hi])
  · rw [Real.sq_sqrt (hd j)]

end

end LTIntRelease.LTInt.P05

