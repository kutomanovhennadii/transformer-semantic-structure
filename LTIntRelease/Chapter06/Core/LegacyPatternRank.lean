/- Formation and reuse of semantic structures.
In the paper: Section 6.4; Appendix G.4.
Related paper statements: Proposition 605, Proposition 831. -/
import LTIntRelease.Chapter06.Core.ReuseGraph

import Mathlib

namespace LTIntRelease.LTInt.P05

open scoped BigOperators

noncomputable section

section Rank

variable {E F G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

-- The source space is the independently chosen singular subspace,
-- not a new decoder fitted after the intervention.

theorem pattern_lower_singular_injective (A T : E →L[ℝ] F)
    (s e : ℝ) (hes : e<s)
    (hT : ∀ x,s*‖x‖≤‖T x‖) (hAT : ‖A-T‖≤e) :
    Function.Injective A := by
  have hlow (x : E) : (s-e)*‖x‖≤‖A x‖ := by
    have h := (A-T).le_opNorm x
    have h' : ‖A x-T x‖≤e*‖x‖ :=
      (by simpa using h : ‖A x-T x‖≤‖A-T‖*‖x‖).trans
        (mul_le_mul_of_nonneg_right hAT (norm_nonneg x))
    have ht := norm_sub_le (A x) (A x-T x)
    have he : A x-(A x-T x)=T x := by abel
    rw [he] at ht
    linarith [hT x]
  intro x y hxy
  have hz := hlow (x-y)
  rw [map_sub,hxy,sub_self,norm_zero] at hz
  have hn : ‖x-y‖=0 := by
    by_contra h
    have H := mul_pos (sub_pos.mpr hes) (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h))
    linarith
  exact sub_eq_zero.mp (norm_eq_zero.mp hn)

/- Paper: Proposition 605 "First formation" (Section 6.4);
   Proposition 831 "What reading accuracy forces" (Appendix G.4). -/
theorem pattern_rank_factor_lower [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (X : G →L[ℝ] F) (W : E →L[ℝ] G) (T : E →L[ℝ] F)
    (s e : ℝ) (hes : e<s) (hT : ∀ x,s*‖x‖≤‖T x‖)
    (hAT : ‖X.comp W-T‖≤e) :
    Module.finrank ℝ E≤Module.finrank ℝ (LinearMap.range X.toLinearMap) := by
  let A := X.comp W
  have hi := pattern_lower_singular_injective A T s e hes hT hAT
  have hR : LinearMap.range A.toLinearMap≤LinearMap.range X.toLinearMap := by
    rintro y ⟨x,rfl⟩
    exact ⟨W x,rfl⟩
  rw [← LinearMap.finrank_range_of_inj (f:=A.toLinearMap) hi]
  exact Submodule.finrank_mono hR

-- The rank bound uses the direct sum of independently orthonormal target
-- columns as E, with s=1. The restricted construction takes E in the orthogonal
-- complement of the target kernel and use its smallest singular value.

/- Paper: Proposition 831 "What reading accuracy forces" (Appendix G.4). -/
theorem pattern_rank_orthonormal_targets [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (X : G →L[ℝ] F) (W : E →L[ℝ] G) (T : E →L[ℝ] F)
    (hT : ∀ x,‖T x‖=‖x‖) (h : ‖X.comp W-T‖<1) :
    Module.finrank ℝ E≤Module.finrank ℝ (LinearMap.range X.toLinearMap) :=
  pattern_rank_factor_lower X W T 1 _ h
    (fun x=>by rw [one_mul,hT]) le_rfl

-- Exact lower readouts A0; T is orthonormal and Q T=0.
-- P is the orthogonal projection onto im A0. Its contraction and
-- range are stated separately to match the chosen physical metric.

/- Paper: Proposition 831 "What reading accuracy forces" (Appendix G.4). -/
theorem pattern_projection_leak (A T : E →L[ℝ] F) (P Q : F →L[ℝ] F)
    (e : ℝ) (he : 0≤e) (he1 : e<1)
    (hT : ∀ x,‖T x‖=‖x‖) (hAT : ‖A-T‖≤e)
    (hP : ∀ v,‖P v‖≤‖v‖) (hQ : ∀ v,‖Q v‖≤‖v‖)
    (hQT : ∀ x,Q (T x)=0)
    (hRange : ∀ v,∃ x,A x=P v) :
    ‖Q.comp P‖≤ min 1 (e/(1-e)) := by
  apply le_min
  · apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro v
    simpa using (hQ (P v)).trans (hP v)
  · have hd : 0<1-e := sub_pos.mpr he1
    apply ContinuousLinearMap.opNorm_le_bound _ (div_nonneg he hd.le)
    intro v
    obtain ⟨x,hx⟩ := hRange v
    have herr : ‖A x-T x‖≤e*‖x‖ :=
      (by simpa using (A-T).le_opNorm x :
        ‖A x-T x‖≤‖A-T‖*‖x‖).trans
          (mul_le_mul_of_nonneg_right hAT (norm_nonneg x))
    have ht := norm_sub_le (A x) (A x-T x)
    rw [show A x-(A x-T x)=T x by abel,hT,hx] at ht
    have hx' : ‖x‖≤‖v‖/(1-e) := by
      apply (le_div_iff₀ hd).mpr
      rw [hx] at herr
      linarith [hP v]
    change ‖Q (P v)‖≤_
    rw [← hx,show Q (A x)=Q (A x-T x) by rw [map_sub,hQT,sub_zero]]
    exact (hQ _).trans (herr.trans
      ((mul_le_mul_of_nonneg_left hx' he).trans_eq (by ring)))

/- Paper: Proposition 831 "What reading accuracy forces" (Appendix G.4). -/
theorem pattern_remaining_reader_bound (X : G →L[ℝ] F) (P Q : F →L[ℝ] F)
    (b eta : ℝ) (hb : 0≤b)
    (hQ : ∀ v,‖Q v‖≤‖v‖)
    (hQP : ‖Q.comp P‖≤b)
    (hrem : ‖(ContinuousLinearMap.id ℝ F-P).comp X‖≤eta) :
    ‖Q.comp X‖≤eta+b*‖X‖ := by
  have heta : 0≤eta := (norm_nonneg _).trans hrem
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro x
  have hp : ‖Q (P (X x))‖≤b*‖X x‖ :=
    ((Q.comp P).le_opNorm (X x)).trans
      (mul_le_mul_of_nonneg_right hQP (norm_nonneg _))
  have hr : ‖X x-P (X x)‖≤eta*‖x‖ :=
    (by simpa using ((ContinuousLinearMap.id ℝ F-P).comp X).le_opNorm x :
      ‖X x-P (X x)‖≤‖(ContinuousLinearMap.id ℝ F-P).comp X‖*‖x‖).trans
      (mul_le_mul_of_nonneg_right hrem (norm_nonneg _))
  change ‖Q (X x)‖≤_
  rw [show Q (X x)=Q (X x-P (X x))+Q (P (X x)) by
    rw [map_sub]; abel]
  calc
    _≤‖Q (X x-P (X x))‖+‖Q (P (X x))‖ := norm_add_le _ _
    _≤eta*‖x‖+b*‖X x‖ := add_le_add ((hQ _).trans hr) hp
    _≤eta*‖x‖+b*(‖X‖*‖x‖) :=
      add_le_add_left (mul_le_mul_of_nonneg_left (X.le_opNorm x) hb) _
    _=_ := by ring

-- Use the actual chosen leading singular-space projector.
-- No approximation of the physical operator is introduced.

/- Paper: Proposition 831 "What reading accuracy forces" (Appendix G.4). -/
theorem pattern_projected_lower_error (X : G →L[ℝ] F) (W : E →L[ℝ] G)
    (T : E →L[ℝ] F) (P : F →L[ℝ] F) (e sigma : ℝ)
    (he : ‖X.comp W-T‖≤e)
    (hs : ‖(ContinuousLinearMap.id ℝ F-P).comp X‖≤sigma) :
    ‖P.comp (X.comp W)-T‖≤e+sigma*‖W‖ := by
  let R := (ContinuousLinearMap.id ℝ F-P).comp X
  have h : P.comp (X.comp W)-T=(X.comp W-T)-R.comp W := by
    ext x
    simp [R]
  rw [h]
  exact (norm_sub_le _ _).trans (add_le_add he
    ((ContinuousLinearMap.opNorm_comp_le R W).trans
      (mul_le_mul_of_nonneg_right hs (norm_nonneg W))))

end Rank

end

end LTIntRelease.LTInt.P05

