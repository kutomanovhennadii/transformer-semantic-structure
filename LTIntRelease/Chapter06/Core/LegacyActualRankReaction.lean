/- Formation and reuse of semantic structures.
Related numbered paper statements: 478. -/
import LTIntRelease.Chapter06.Core.LegacyLeadingEigenspace

import LTIntRelease.Chapter06.Core.LegacyActualContrast

namespace LTIntRelease.LTInt.P05

open Finset Module

open scoped BigOperators RealInnerProductSpace

noncomputable section

variable {E F G I : Type*} [Fintype I]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]

def patternReadBudget (D : G →L[ℝ] F) (e η : ℝ) : ℝ :=
  η + min 1 (e/(1-e))*‖D‖

theorem pattern_actual_projection_bound (D : G →L[ℝ] F) (T A : E →L[ℝ] F)
    (Q : F →L[ℝ] F) (L : Submodule ℝ F)
    (e η : ℝ) (iso : ∀ x, ‖T x‖ = ‖x‖) (qt : ∀ x, Q (T x) = 0)
    (hq : ∀ v, ‖Q v‖ ≤ ‖v‖) (err : ‖A-T‖ ≤ e) (he : e < 1)
    (mem : ∀ x, A x ∈ L) (dim : finrank ℝ L ≤ finrank ℝ E)
    (tail : ‖(ContinuousLinearMap.id ℝ F-patternProjection L).comp D‖ ≤ η) :
    LinearMap.range A.toLinearMap = L ∧ ‖Q.comp D‖ ≤ patternReadBudget D e η := by
  have hinj := pattern_lower_singular_injective A T 1 e he
    (fun x => by rw [one_mul,iso]) err
  have heq : LinearMap.range A.toLinearMap = L := by
    apply Submodule.eq_of_le_of_finrank_le
    · rintro _ ⟨x,rfl⟩; exact mem x
    · rw [LinearMap.finrank_range_of_inj hinj]; exact dim
  have hle (v : F) : ∃ x, A x = patternProjection L v := by
    change patternProjection L v ∈ LinearMap.range A.toLinearMap
    rw [heq]
    exact (L.orthogonalProjection v).property
  have h0 := (norm_nonneg _).trans err
  have leak := pattern_projection_leak A T (patternProjection L) Q e h0 he
    iso err (pattern_projection_contracts L) hq qt hle
  exact ⟨heq,pattern_remaining_reader_bound D _ Q _ η
    (le_min zero_le_one (div_nonneg h0 (sub_nonneg.mpr he.le))) hq leak tail⟩

/- Paper statement 478 (partial). -/
theorem pattern_lower_space_budget (D : G →L[ℝ] F) (W : E →L[ℝ] G)
    (T : E →L[ℝ] F) (Q : F →L[ℝ] F)
    (iso : ∀ x, ‖T x‖ = ‖x‖) (qt : ∀ x, Q (T x) = 0)
    (hq : ∀ v, ‖Q v‖ ≤ ‖v‖) {e : ℝ} (err : ‖D.comp W-T‖ ≤ e) (he : e < 1) :
    let L := LinearMap.range (D.comp W).toLinearMap
    let η := ‖(ContinuousLinearMap.id ℝ F-patternProjection L).comp D‖
    ‖Q.comp D‖ ≤ patternReadBudget D e η := by
  intro L η
  exact (pattern_actual_projection_bound D T (D.comp W) Q L e η iso qt hq err he
    (fun x => ⟨x,rfl⟩) (LinearMap.finrank_range_le _) le_rfl).2

theorem pattern_leading_space_budget (D : G →L[ℝ] F) (W : E →L[ℝ] G)
    (T : E →L[ℝ] F) (Q : F →L[ℝ] F)
    (iso : ∀ x, ‖T x‖ = ‖x‖) (qt : ∀ x, Q (T x) = 0)
    (hq : ∀ v, ‖Q v‖ ≤ ‖v‖) {e : ℝ} (err : ‖D.comp W-T‖ ≤ e)
    (L : Submodule ℝ F) (dim : finrank ℝ L = finrank ℝ E)
    {σ : ℝ} (tail : ‖(ContinuousLinearMap.id ℝ F-patternProjection L).comp D‖ ≤ σ)
    (small : e+σ*‖W‖ < 1) :
    LinearMap.range ((patternProjection L).comp (D.comp W)).toLinearMap = L ∧
    ‖Q.comp D‖ ≤ patternReadBudget D (e+σ*‖W‖) σ :=
  pattern_actual_projection_bound D T _ Q L _ _ iso qt hq
    (pattern_projected_lower_error D W T _ e σ err tail) small
    (fun x => (L.orthogonalProjection _).property) dim.le tail

/- Paper statement 478 (partial). -/
theorem pattern_both_directed_bounds (X D : G →L[ℝ] F) (Q : F →L[ℝ] F)
    (w : I → G) (BL BS : ℝ) (hl : ‖Q.comp D‖ ≤ BL) (hs : ‖Q.comp D‖ ≤ BS)
    (ha : 0 < patternColumnRMS (fun i => Q (X (w i)))) :
    let a := patternColumnRMS (fun i => Q (X (w i)))
    let j := economicDirected (patternColumnVector (fun i => Q (X (w i))))
      (patternColumnVector (fun i => Q (D (w i))))
    a-min BL BS*patternColumnRMS w ≤ j ∧
      ∀ debit : ℝ, min BL BS*patternColumnRMS w+debit < a → debit < j := by
  have H := pattern_actual_hs_directed X D Q w _ (le_min hl hs) ha
  exact ⟨H,fun _ _ => by linarith⟩

/- Paper statement 478 (partial). -/
theorem pattern_exact_deleted_rank (D : G →L[ℝ] F) (W : E →L[ℝ] G)
    (Q : F →L[ℝ] F) (iso : ∀ x, ‖D (W x)‖ = ‖x‖)
    (qt : ∀ x, Q (D (W x)) = 0)
    (dim : finrank ℝ (LinearMap.range D.toLinearMap) ≤ finrank ℝ E) :
    ∀ v, Q (D v) = 0 := by
  have hi : Function.Injective (D.comp W) := by
    intro x y h
    apply sub_eq_zero.mp
    apply norm_eq_zero.mp
    rw [← iso,map_sub,map_sub,show D (W x) = D (W y) from h,sub_self,norm_zero]
  have eq : LinearMap.range (D.comp W).toLinearMap = LinearMap.range D.toLinearMap := by
    apply Submodule.eq_of_le_of_finrank_le
    · rintro _ ⟨x,rfl⟩; exact ⟨W x,rfl⟩
    · rw [LinearMap.finrank_range_of_inj hi]; exact dim
  intro v
  have hm : D v ∈ LinearMap.range (D.comp W).toLinearMap := eq.symm ▸
    (show D v ∈ LinearMap.range D.toLinearMap from ⟨v,rfl⟩)
  obtain ⟨x,hx⟩ := hm
  rw [← hx]; exact qt x

theorem pattern_R6_operator (A : EuclideanSpace ℝ (Fin 3) →L[ℝ] F)
    (v : Fin 3 → F) (D p d j : ℝ) (hD : 0 ≤ D) (hp : 0 < p)
    (hd : 0 < d) (hj : 0 < j)
    (applyA : ∀ x, A x = ∑ i, (x i) • v i)
    (cols : ∀ i, ‖v i‖ ≤ (2/p)*Real.sqrt (D/2)/(if i = 2 then j else d)) :
    ‖A‖ ≤ (2/p)*Real.sqrt (D/2)*Real.sqrt (2/d^2+1/j^2) := by
  let c := (2/p)*Real.sqrt (D/2)
  have hc : 0 ≤ c := by unfold c; positivity
  have hs : patternColumnRMS v ≤ c*Real.sqrt (2/d^2+1/j^2) := by
    have h : patternColumnRMS v ^ 2 ≤ (c*Real.sqrt (2/d^2+1/j^2))^2 := by
      rw [pattern_column_rms_sq,mul_pow,Real.sq_sqrt (by positivity)]
      calc
        _ ≤ ∑ i : Fin 3, (c/(if i=2 then j else d))^2 :=
          sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (cols i) 2
        _ = _ := by simp +decide [Fin.sum_univ_succ]; ring
    have hn : 0 ≤ c*Real.sqrt (2/d^2+1/j^2) := by positivity
    nlinarith
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro x
  rw [applyA,mul_comm _ ‖x‖]
  have h := pattern_column_combination_error v (fun i => x i)
  simpa only [EuclideanSpace.norm_eq,Real.norm_eq_abs,sq_abs,c] using
    h.trans (mul_le_mul_of_nonneg_left hs (Real.sqrt_nonneg _))

end

end LTIntRelease.LTInt.P05

