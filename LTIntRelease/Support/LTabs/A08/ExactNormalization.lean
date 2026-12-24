/- Shared formal support for the paper results.
In the paper: Section 1.3.
Related paper statements: Proposition 37, Proposition 38. -/
import LTIntRelease.Support.LTabs.A08.Complements
import Mathlib

namespace LTIntRelease.LTabs.A08
noncomputable section
variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/- Paper: Proposition 37 "Exact pairs for RMS normalization" (Section 1.3). -/
theorem rms_zero_iff (q : E → ℝ) (C D : E ≃ₗ[ℝ] E)
    (hne : ∃ x : E, x ≠ 0) (hq : ∀ x, 0 ≤ q x) (hp : ∀ x, x ≠ 0 → 0 < q x)
    (hhom : ∀ (t : ℝ) x, q (t • x) = t^2 * q x) :
    (∀ x, x ≠ 0 → radial q 0 (C x) = D (radial q 0 x)) ↔
      ∃ a : ℝ, 0 < a ∧ (∀ x, C x = a • D x) ∧ ∀ x, q (D x) = q x := by
  refine ⟨radial_zero_necessary q C D hne hp hhom,?_⟩
  rintro ⟨a,ha,hc,hd⟩ x _
  rw [hc,radial_scale_zero q hq hhom a ha]
  simp [radial,hd]

/-- A single scale transports the range onto itself, and preserves the kernel
in both directions. This also covers the positive-offset case with scale one. -/
theorem projection_transport (P : E →ₗ[ℝ] E) (C D : E ≃ₗ[ℝ] E)
    (a : ℝ) (ha : 0 < a) (h : ∀ x, P (C x) = a • D (P x)) :
    (∀ x, P (C x) = 0 ↔ P x = 0) ∧
    (∀ y, D y ∈ LinearMap.range P ↔ y ∈ LinearMap.range P) := by
  constructor
  · intro x; rw [h]; simp [ha.ne']
  · intro y
    constructor
    · rintro ⟨x,hx⟩
      refine ⟨a • C.symm x,?_⟩
      apply D.injective
      rw [map_smul,map_smul,← h,C.apply_symm_apply,hx]
    · rintro ⟨x,rfl⟩
      exact ⟨a⁻¹ • C x,by rw [map_smul,h,inv_smul_smul₀ ha.ne']⟩

/- Paper: Proposition 38 "Exact pairs for normalization with centering" (Section 1.3). -/
theorem centered_positive_iff (P : E →ₗ[ℝ] E) (C D : E ≃ₗ[ℝ] E)
    (q : E → ℝ) (ε : ℝ) (he : 0 < ε) (hq : ∀ x, 0 ≤ q x)
    (h2 : ∀ x, q ((2:ℝ) • x) = 4*q x) :
    (∀ x, radial q ε (P (C x)) = D (radial q ε (P x))) ↔
    (∀ x, P (C x) = D (P x)) ∧
    (∀ y, D y ∈ LinearMap.range P ↔ y ∈ LinearMap.range P) ∧
    ∀ y ∈ LinearMap.range P, q (D y) = q y := by
  erw [radial_pair_pos_iff q ε he hq h2 (P.comp C.toLinearMap) P D]
  constructor
  · rintro ⟨hc,hm⟩
    have h : ∀ x, P (C x) = D (P x) := fun x => LinearMap.congr_fun hc x
    refine ⟨h,(projection_transport P C D 1 one_pos (by simpa using h)).2,?_⟩
    rintro _ ⟨x,rfl⟩
    rw [← h]; exact hm x
  · rintro ⟨h,_,hm⟩
    refine ⟨LinearMap.ext h,?_⟩
    intro x
    change q (P (C x)) = _
    rw [h]; exact hm _ ⟨x,rfl⟩

/- Paper: Proposition 38 "Exact pairs for normalization with centering" (Section 1.3). -/
theorem centered_zero_iff (P : E →ₗ[ℝ] E) (C D : E ≃ₗ[ℝ] E)
    (proj : ∀ x, P (P x) = P x) (hne : ∃ y : LinearMap.range P, y ≠ 0)
    (q : E → ℝ) (hq : ∀ x, 0 ≤ q x) (hp : ∀ x, x ≠ 0 → 0 < q x)
    (hom : ∀ (t : ℝ) x, q (t • x) = t^2 * q x) :
    ((∀ x, P (C x) = 0 ↔ P x = 0) ∧
      ∀ x, P x ≠ 0 → radial q 0 (P (C x)) = D (radial q 0 (P x))) ↔
    ((∀ x, P (C x) = 0 ↔ P x = 0) ∧
      (∀ y, D y ∈ LinearMap.range P ↔ y ∈ LinearMap.range P) ∧
      ∃ a : ℝ, 0 < a ∧ ∀ y ∈ LinearMap.range P, P (C y) = a • D y ∧ q (D y) = q y) := by
  have red (hk : ∀ x, P (C x) = 0 ↔ P x = 0) (x : E) : P (C (P x)) = P (C x) := by
    have e := (hk (P x - x)).mpr (by rw [map_sub,proj,sub_self])
    rwa [map_sub,map_sub,sub_eq_zero] at e
  constructor
  · rintro ⟨hk,h⟩
    let R := LinearMap.range P
    let A := D.symm.toLinearMap.comp (P.comp C.toLinearMap)
    have ray : ∀ y : R, y ≠ 0 → ∃ a : ℝ, 0 < a ∧ A y = a • (y:E) := by
      intro y hy
      have py : P y = y := by obtain ⟨y,x,rfl⟩ := y; exact proj x
      have hy0 : (y:E) ≠ 0 := fun he => hy (Subtype.ext he)
      have h1 := hp (P (C y)) (fun he => hy0 (py.symm.trans ((hk y).mp he)))
      have h2 := hp _ hy0
      have e := h y (py.symm ▸ hy0)
      rw [py,radial,radial,map_smul,add_zero,add_zero] at e
      have he := clear_radial_den _ _ (Real.sqrt_pos.mpr h1).ne' (Real.sqrt_pos.mpr h2).ne' _ _ e
      refine ⟨(Real.sqrt (q y))⁻¹ * Real.sqrt (q (P (C y))),by positivity,?_⟩
      apply D.injective
      change D (D.symm (P (C y))) = _
      rw [D.apply_symm_apply,map_smul,mul_smul,← he,inv_smul_smul₀ (Real.sqrt_pos.mpr h2).ne']
    have mem : ∀ y : R, A y ∈ R := by
      intro y
      by_cases hy : y = 0
      · subst y; simp
      obtain ⟨a,_,ha⟩ := ray y hy
      rw [ha]; exact R.smul_mem _ y.property
    let B := (A.comp R.subtype).codRestrict R mem
    obtain ⟨a,ha,he⟩ := positive_ray_scalar B hne (fun y hy => by
      obtain ⟨a,hp,he⟩ := ray y hy
      exact ⟨a,hp,Subtype.ext he⟩)
    have eq : ∀ y ∈ R, P (C y) = a • D y := by
      intro y hy
      have hy' : D.symm (P (C y)) = a • y := congrArg Subtype.val (he ⟨y,hy⟩)
      simpa using congrArg D hy'
    have e : ∀ x, P (C x) = a • D (P x) := fun x => (red hk x).symm.trans (eq _ ⟨x,rfl⟩)
    refine ⟨hk,(projection_transport P C D a ha e).2,a,ha,fun y hy => ⟨eq y hy,?_⟩⟩
    obtain ⟨x,rfl⟩ := hy
    by_cases hx : P x = 0
    · rw [hx,map_zero]
    have hd : D (P x) ≠ 0 := by simpa
    have hn := h x hx
    rw [e,radial_scale_zero q hq hom a ha,radial,radial,map_smul,add_zero,add_zero] at hn
    have hs := clear_radial_den _ _ (Real.sqrt_pos.mpr (hp _ hd)).ne'
      (Real.sqrt_pos.mpr (hp _ hx)).ne' _ _ hn
    have hz := sub_eq_zero.mpr hs
    rw [← sub_smul,smul_eq_zero] at hz
    have heq := congrArg (fun r : ℝ => r^2) (sub_eq_zero.mp (hz.resolve_right hd))
    simpa [Real.sq_sqrt (hq _)] using heq.symm
  · rintro ⟨hk,_,a,ha,he⟩
    refine ⟨hk,fun x _ => ?_⟩
    obtain ⟨e,hq'⟩ := he (P x) ⟨x,rfl⟩
    rw [← red hk x,e,radial_scale_zero q hq hom a ha]
    simp [radial,hq']

theorem centered_empty_domain (P : E →ₗ[ℝ] E) (h : ∀ x, P x = 0) :
    {x | P x ≠ 0} = ∅ := by ext x; simp [h]


/- Paper: Proposition 38 "Exact pairs for normalization with centering" (Section 1.3). -/
def centerProjection (d : ℕ) : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ) where
  toFun x i := x i - (∑ j, x j) / d
  map_add' x y := by ext; simp [Finset.sum_add_distrib]; ring
  map_smul' a x := by ext; simp [← Finset.mul_sum]; ring

/- Paper: Proposition 38 "Exact pairs for normalization with centering" (Section 1.3). -/
def meanSquare {d : ℕ} (x : Fin d → ℝ) := (∑ j, x j ^ 2) / d

/- Paper: Proposition 38 "Exact pairs for normalization with centering" (Section 1.3). -/
theorem mean_square_properties {d : ℕ} (hd : 0 < d) :
    (∀ x : Fin d → ℝ, 0 ≤ meanSquare x) ∧
    (∀ x : Fin d → ℝ, x ≠ 0 → 0 < meanSquare x) ∧
    (∀ (a : ℝ) (x : Fin d → ℝ), meanSquare (a • x) = a^2 * meanSquare x) := by
  refine ⟨fun x => by unfold meanSquare; positivity,?_,?_⟩
  · intro x hx
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
    exact div_pos (Finset.sum_pos' (fun _ _ => sq_nonneg _)
      ⟨i,Finset.mem_univ _,sq_pos_of_ne_zero hi⟩) (by positivity)
  · intro a x
    simp [meanSquare,mul_pow,← Finset.mul_sum,mul_div_assoc]

/- Paper: Proposition 38 "Exact pairs for normalization with centering" (Section 1.3). -/
theorem center_idempotent {d : ℕ} (hd : 0 < d) (x : Fin d → ℝ) :
    centerProjection d (centerProjection d x) = centerProjection d x := by
  have hd' : (d:ℝ) ≠ 0 := by positivity
  have he : ∑ i, centerProjection d x i = 0 := by
    simp [centerProjection,Finset.sum_sub_distrib,Finset.sum_const,mul_div_cancel₀ _ hd']
  ext i
  change centerProjection d x i - (∑ j, centerProjection d x j)/d = _
  rw [he,zero_div,sub_zero]

/- Paper: Proposition 38 "Exact pairs for normalization with centering" (Section 1.3). -/
theorem centered_nontrivial {d : ℕ} (hd : 2 ≤ d) :
    ∃ y : LinearMap.range (centerProjection d), y ≠ 0 := by
  let i : Fin d := ⟨0,by omega⟩
  let j : Fin d := ⟨1,by omega⟩
  have hn : j ≠ i := by simp [i,j]
  let x : Fin d → ℝ := Pi.single i 1
  refine ⟨⟨centerProjection d x,⟨x,rfl⟩⟩,?_⟩
  intro hz
  have h0 : centerProjection d x = 0 := congrArg Subtype.val hz
  have e : centerProjection d x i - centerProjection d x j = 1 := by
    change x i - _ - (x j - _) = _
    simp [x,hn]
  rw [h0] at e
  norm_num at e

/- Paper: Proposition 38 "Exact pairs for normalization with centering" (Section 1.3). -/
theorem centered_one_empty :
    {x | centerProjection 1 x ≠ 0} = ∅ := by
  apply centered_empty_domain
  intro x
  ext i
  fin_cases i
  simp [centerProjection]

end
end LTIntRelease.LTabs.A08
