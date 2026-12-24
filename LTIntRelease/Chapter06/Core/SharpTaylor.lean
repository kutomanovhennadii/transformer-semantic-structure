/- Formation and reuse of semantic structures.
In the paper: Section 6.7.
Related paper statements: Proposition 642. -/
import LTIntRelease.Chapter06.Core.ProjectionBridge
import Mathlib.Analysis.Calculus.Deriv.MeanValue

namespace LTIntRelease.LTInt.P05
open Set
open scoped BigOperators RealInnerProductSpace InnerProductSpace
noncomputable section

-- Scalar comparison lemma: integrate a nonpositive derivative using
-- the mean-value theorem on the closed segment. Includes endpoints.
theorem interval_compare (f d : ℝ→ℝ) (T : ℝ) (hT : 0≤T)
    (hd : ∀ t∈Icc 0 T,HasDerivAt f (d t) t)
    (hn : ∀ t∈Icc 0 T,d t≤0) :
    f T≤f 0 := by
  have hc : ContinuousOn f (Icc 0 T) :=
    fun t ht=>(hd t ht).continuousAt.continuousWithinAt
  have ha : AntitoneOn f (Icc 0 T) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) hc
    · intro t ht
      exact (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [(hd t (interior_subset ht)).deriv]
      exact hn t (interior_subset ht)
  exact ha ⟨le_rfl,hT⟩ ⟨hT,le_rfl⟩ hT

-- Sharp 1/2, not the coarser n! remainder in the pinned vector theorem.
theorem scalar_second_remainder_upper (f f1 f2 : ℝ→ℝ) (M T : ℝ)
    (hT : 0≤T)
    (h1 : ∀ t∈Icc 0 T,HasDerivAt f (f1 t) t)
    (h2 : ∀ t∈Icc 0 T,HasDerivAt f1 (f2 t) t)
    (hb : ∀ t∈Icc 0 T,f2 t≤M) :
    f T-f 0-T*f1 0≤M*T^2/2 := by
  have hfirst : ∀ t∈Icc 0 T,f1 t≤f1 0+M*t := by
    intro t ht
    have H := interval_compare (fun u=>f1 u-M*u) (fun u=>f2 u-M) t ht.1
      (fun u hu=>by
        have h := (h2 u ⟨hu.1,hu.2.trans ht.2⟩).sub
          ((hasDerivAt_id u).const_mul M)
        simpa using h)
      (fun u hu=>sub_nonpos.mpr (hb u ⟨hu.1,hu.2.trans ht.2⟩))
    dsimp only at H
    linarith
  have H := interval_compare
    (fun u=>f u-u*f1 0-M/2*u^2)
    (fun u=>f1 u-f1 0-M*u) T hT
    (fun u hu=>by
      have hq : HasDerivAt (fun v:ℝ=>M/2*v^2) (M*u) u := by
        convert ((hasDerivAt_id u).pow 2).const_mul (M/2) using 1 <;> simp <;> ring
      simpa only [one_mul] using ((h1 u hu).sub ((hasDerivAt_id u).mul_const (f1 0))).sub hq)
    (fun u hu=>by dsimp only; linarith [hfirst u hu])
  dsimp only at H
  nlinarith

theorem scalar_third_remainder_upper (f f1 f2 f3 : ℝ→ℝ) (M T : ℝ)
    (hT : 0≤T)
    (h1 : ∀ t∈Icc 0 T,HasDerivAt f (f1 t) t)
    (h2 : ∀ t∈Icc 0 T,HasDerivAt f1 (f2 t) t)
    (h3 : ∀ t∈Icc 0 T,HasDerivAt f2 (f3 t) t)
    (hb : ∀ t∈Icc 0 T,f3 t≤M) :
    f T-f 0-T*f1 0-T^2/2*f2 0≤M*T^3/6 := by
  have hfirst : ∀ t∈Icc 0 T,f1 t-f1 0-t*f2 0≤M*t^2/2 := by
    intro t ht
    exact scalar_second_remainder_upper f1 f2 f3 M t ht.1
      (fun u hu=>h2 u ⟨hu.1,hu.2.trans ht.2⟩)
      (fun u hu=>h3 u ⟨hu.1,hu.2.trans ht.2⟩)
      (fun u hu=>hb u ⟨hu.1,hu.2.trans ht.2⟩)
  have H := interval_compare
    (fun u=>f u-u*f1 0-f2 0/2*u^2-M/6*u^3)
    (fun u=>f1 u-f1 0-f2 0*u-M/2*u^2) T hT
    (fun u hu=>by
      have hq : HasDerivAt (fun v:ℝ=>f2 0/2*v^2) (f2 0*u) u := by
        convert ((hasDerivAt_id u).pow 2).const_mul (f2 0/2) using 1 <;> simp <;> ring
      have hc : HasDerivAt (fun v:ℝ=>M/6*v^3) (M/2*u^2) u := by
        convert ((hasDerivAt_id u).pow 3).const_mul (M/6) using 1 <;> simp <;> ring
      simpa only [one_mul] using (((h1 u hu).sub ((hasDerivAt_id u).mul_const (f1 0))).sub hq).sub hc)
    (fun u hu=>by nlinarith [hfirst u hu])
  dsimp only at H
  nlinarith

section Hilbert
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

-- Test the actual vector remainder in its own direction. This derives
-- the exact Hilbert-norm remainder from the scalar comparison above.
/- Paper: Proposition 642 "Which moments are preserved" (Section 6.7). -/
theorem sharp_second_remainder (f f1 f2 : ℝ→H) (M T : ℝ)
    (hM : 0≤M) (hT : 0≤T)
    (h1 : ∀ t∈Icc 0 T,HasDerivAt f (f1 t) t)
    (h2 : ∀ t∈Icc 0 T,HasDerivAt f1 (f2 t) t)
    (hb : ∀ t∈Icc 0 T,‖f2 t‖≤M) :
    ‖f T-f 0-T • f1 0‖≤M*T^2/2 := by
  let r := f T-f 0-T • f1 0
  change ‖r‖≤_
  by_cases hz : r=0
  · rw [hz,norm_zero]
    positivity
  let e := ‖r‖⁻¹ • r
  let L := InnerProductSpace.toDual ℝ H e
  have hr : 0<‖r‖ := norm_pos_iff.mpr hz
  have he : ‖e‖=1 := by
    dsimp [e]
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr),inv_mul_cancel₀ hr.ne']
  have hLr : L r=‖r‖ := by
    dsimp [L,e]
    rw [real_inner_smul_left,real_inner_self_eq_norm_sq]
    field_simp [hr.ne'] <;> ring
  have Hs := scalar_second_remainder_upper
    (fun t=>L (f t)) (fun t=>L (f1 t)) (fun t=>L (f2 t)) M T hT
    (fun t ht=>(L.hasFDerivAt).comp_hasDerivAt t (h1 t ht))
    (fun t ht=>(L.hasFDerivAt).comp_hasDerivAt t (h2 t ht))
    (fun t ht=>by
      change ⟪e,f2 t⟫_ℝ≤M
      have H := real_inner_le_norm e (f2 t)
      rw [he,one_mul] at H
      exact H.trans (hb t ht))
  have hx : L r=L (f T)-L (f 0)-T*L (f1 0) := by
    dsimp [r]
    simp [map_sub,map_smul,smul_eq_mul]
  rw [← hx,hLr] at Hs
  exact Hs

/- Paper: Proposition 642 "Which moments are preserved" (Section 6.7). -/
theorem sharp_third_remainder (f f1 f2 f3 : ℝ→H) (M T : ℝ)
    (hM : 0≤M) (hT : 0≤T)
    (h1 : ∀ t∈Icc 0 T,HasDerivAt f (f1 t) t)
    (h2 : ∀ t∈Icc 0 T,HasDerivAt f1 (f2 t) t)
    (h3 : ∀ t∈Icc 0 T,HasDerivAt f2 (f3 t) t)
    (hb : ∀ t∈Icc 0 T,‖f3 t‖≤M) :
    ‖f T-f 0-T • f1 0-(T^2/2) • f2 0‖≤M*T^3/6 := by
  let r := f T-f 0-T • f1 0-(T^2/2) • f2 0
  change ‖r‖≤_
  by_cases hz : r=0
  · rw [hz,norm_zero]
    positivity
  let e := ‖r‖⁻¹ • r
  let L := InnerProductSpace.toDual ℝ H e
  have hr : 0<‖r‖ := norm_pos_iff.mpr hz
  have he : ‖e‖=1 := by
    dsimp [e]
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr),inv_mul_cancel₀ hr.ne']
  have hLr : L r=‖r‖ := by
    dsimp [L,e]
    rw [real_inner_smul_left,real_inner_self_eq_norm_sq]
    field_simp [hr.ne'] <;> ring
  have Hs := scalar_third_remainder_upper
    (fun t=>L (f t)) (fun t=>L (f1 t)) (fun t=>L (f2 t)) (fun t=>L (f3 t))
    M T hT
    (fun t ht=>(L.hasFDerivAt).comp_hasDerivAt t (h1 t ht))
    (fun t ht=>(L.hasFDerivAt).comp_hasDerivAt t (h2 t ht))
    (fun t ht=>(L.hasFDerivAt).comp_hasDerivAt t (h3 t ht))
    (fun t ht=>by
      change ⟪e,f3 t⟫_ℝ≤M
      have H := real_inner_le_norm e (f3 t)
      rw [he,one_mul] at H
      exact H.trans (hb t ht))
  have hx : L r=L (f T)-L (f 0)-T*L (f1 0)-(T^2/2)*L (f2 0) := by
    dsimp [r]
    simp [map_sub,map_smul,smul_eq_mul]
  rw [← hx,hLr] at Hs
  exact Hs

end Hilbert
end
end LTIntRelease.LTInt.P05
