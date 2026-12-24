/- Shared formal support for the paper results.
In the paper: Section 1.3.
Related paper statements: Proposition 37, Proposition 38. -/
import LTIntRelease.Support.LTabs.A08.Mechanisms

namespace LTIntRelease.LTabs.A08
noncomputable section
section Radial
variable {E P : Type*} [AddCommGroup E] [Module ℝ E]
  [AddCommGroup P] [Module ℝ P]

/- Paper: Proposition 37 "Exact pairs for RMS normalization" (Section 1.3);
   Proposition 38 "Exact pairs for normalization with centering" (Section 1.3). -/
def radial (q : E → ℝ) (eps : ℝ) (x : E) : E :=
  (Real.sqrt (q x+eps))⁻¹ • x

theorem clear_radial_den (a b : ℝ) (ha : a≠0) (hb : b≠0) (u v : E)
    (h : a⁻¹ • u = b⁻¹ • v) : b • u = a • v := by
  have h1 : (a*b)*a⁻¹=b := by field_simp [ha] <;> ring
  have h2 : (a*b)*b⁻¹=a := by field_simp [hb]
  have e := congrArg (fun z : E => (a*b) • z) h
  simpa only [smul_smul, h1, h2] using e

theorem cancel_nonzero_smul (a : ℝ) (ha : a≠0) (u v : E)
    (h : a • u = a • v) : u=v := by
  have h' := congrArg (fun z : E => a⁻¹ • z) h
  simpa [smul_smul, ha] using h'

theorem radial_squares_identify (r s eps : ℝ) (hr : 0≤r) (hs : 0≤s) (he : 0<eps)
    (h : Real.sqrt (4*s+eps) * Real.sqrt (r+eps) =
      Real.sqrt (s+eps) * Real.sqrt (4*r+eps)) : r=s := by
  have h' := congrArg (fun x : ℝ => x^2) h
  dsimp only at h'
  rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity : 0≤4*s+eps),
    Real.sq_sqrt (by positivity : 0≤r+eps), Real.sq_sqrt (by positivity : 0≤s+eps),
    Real.sq_sqrt (by positivity : 0≤4*r+eps)] at h'
  have hp : eps*(r-s)=0 := by nlinarith only [h']
  exact sub_eq_zero.mp ((mul_eq_zero.mp hp).resolve_left he.ne')

/- Paper: Proposition 37 "Exact pairs for RMS normalization" (Section 1.3). -/
/-- Exact positive-epsilon criterion for linear preprocessing, including centering.
The quadratic size is an explicit argument, not a fixed normalization formula. -/
theorem radial_pair_pos_iff (q : E → ℝ) (eps : ℝ) (he : 0<eps)
    (hq : ∀ x, 0≤q x) (hq2 : ∀ x, q ((2:ℝ) • x)=4*q x)
    (U V : P →ₗ[ℝ] E) (C : E ≃ₗ[ℝ] E) :
    (∀ x, radial q eps (U x)=C (radial q eps (V x))) ↔
      U=C.toLinearMap.comp V ∧ ∀ x, q (U x)=q (V x) := by
  constructor
  · intro h
    have hpt : ∀ x, U x=C (V x) ∧ q (U x)=q (V x) := by
      intro x
      let a := Real.sqrt (q (U x)+eps)
      let b := Real.sqrt (q (V x)+eps)
      let a₂ := Real.sqrt (4*q (U x)+eps)
      let b₂ := Real.sqrt (4*q (V x)+eps)
      have ha : 0<a := Real.sqrt_pos.2 (add_pos_of_nonneg_of_pos (hq _) he)
      have hb : 0<b := Real.sqrt_pos.2 (add_pos_of_nonneg_of_pos (hq _) he)
      have ha₂ : 0<a₂ := Real.sqrt_pos.2 (add_pos_of_nonneg_of_pos
        (mul_nonneg (by norm_num) (hq _)) he)
      have hb₂ : 0<b₂ := Real.sqrt_pos.2 (add_pos_of_nonneg_of_pos
        (mul_nonneg (by norm_num) (hq _)) he)
      have h1 : b • U x=a • C (V x) := by
        apply clear_radial_den a b ha.ne' hb.ne'
        simpa only [radial, map_smul] using h x
      by_cases hv : V x=0
      · have hu : U x=0 := by
          rw [hv, map_zero, smul_zero] at h1
          exact (smul_eq_zero.mp h1).resolve_left hb.ne'
        simp [hu,hv]
      · have hw : C (V x)≠0 := by
          intro hh
          apply hv
          exact C.injective (hh.trans (map_zero C).symm)
        have he2 : a₂⁻¹ • ((2:ℝ) • U x)=
            b₂⁻¹ • ((2:ℝ) • C (V x)) := by
          simpa only [radial, map_smul, hq2] using h ((2:ℝ) • x)
        have he2' := clear_radial_den a₂ b₂ ha₂.ne' hb₂.ne' _ _ he2
        have h2 : b₂ • U x=a₂ • C (V x) := by
          apply cancel_nonzero_smul (2:ℝ) (by norm_num)
          simpa only [smul_smul, mul_comm (2:ℝ)] using he2'
        have hcross : (b₂*a) • C (V x)=(b*a₂) • C (V x) := by
          calc
            _ = b₂ • (a • C (V x)) := by rw [smul_smul]
            _ = b₂ • (b • U x) := congrArg (fun z:E => b₂ • z) h1.symm
            _ = b • (b₂ • U x) := by simp [smul_smul,mul_comm]
            _ = b • (a₂ • C (V x)) := congrArg (fun z:E => b • z) h2
            _ = _ := by rw [smul_smul]
        have hz : (b₂*a-b*a₂) • C (V x)=0 := by rw [sub_smul,hcross,sub_self]
        have hc : b₂*a=b*a₂ :=
          sub_eq_zero.mp ((smul_eq_zero.mp hz).resolve_right hw)
        have hq' : q (U x)=q (V x) :=
          radial_squares_identify _ _ eps (hq _) (hq _) he hc
        have hab : a=b := by dsimp [a,b]; rw [hq']
        rw [hab] at h1
        exact ⟨cancel_nonzero_smul b hb.ne' _ _ h1,hq'⟩
    refine ⟨?_,fun x => (hpt x).2⟩
    ext x
    exact (hpt x).1
  · rintro ⟨hU,hq'⟩ x
    unfold radial
    rw [map_smul,hq' x]
    exact congrArg (fun z:E => (Real.sqrt (q (V x)+eps))⁻¹ • z)
      (congrArg (fun L:P→ₗ[ℝ] E => L x) hU)

theorem radial_pos_iff (q : E → ℝ) (eps : ℝ) (he : 0<eps)
    (hq : ∀ x, 0≤q x) (hq2 : ∀ x, q ((2:ℝ) • x)=4*q x)
    (C C' : E ≃ₗ[ℝ] E) :
    (∀ x, radial q eps (C x)=C' (radial q eps x)) ↔
      C=C' ∧ ∀ x,q (C x)=q x := by
  have h := radial_pair_pos_iff q eps he hq hq2 C.toLinearMap LinearMap.id C'
  constructor
  · intro heq
    obtain ⟨hl,hn⟩ := h.mp heq
    refine ⟨?_,hn⟩
    ext x
    exact congrArg (fun L:E→ₗ[ℝ] E => L x) hl
  · rintro ⟨rfl,hn⟩ x
    unfold radial
    rw [map_smul,hn x]

theorem radial_scale_zero (q : E → ℝ) (hq : ∀ x, 0≤q x)
    (hhom : ∀ (t:ℝ) x, q (t • x)=t^2*q x)
    (l₀ : ℝ) (hl : 0<l₀) (x : E) :
    radial q 0 (l₀ • x)=radial q 0 x := by
  by_cases hx : q x=0
  · simp [radial,hhom,hx]
  have hpos : 0<q x := lt_of_le_of_ne (hq x) (Ne.symm hx)
  have hs : Real.sqrt (l₀^2*q x)=l₀*Real.sqrt (q x) := by
    rw [Real.sqrt_mul (sq_nonneg l₀),Real.sqrt_sq_eq_abs,abs_of_pos hl]
  unfold radial
  rw [hhom,add_zero,add_zero,hs,smul_smul]
  have hn : Real.sqrt (q x)≠0 := (Real.sqrt_pos.2 hpos).ne'
  have hh : (l₀*Real.sqrt (q x))⁻¹*l₀=(Real.sqrt (q x))⁻¹ := by
    field_simp [hl.ne',hn]
  rw [hh]

end Radial
end
end LTIntRelease.LTabs.A08
