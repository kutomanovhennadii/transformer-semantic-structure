/- Shared formal support for the paper results. -/
import LTIntRelease.Support.LTabs.A08.Factorization
import LTIntRelease.Support.LTabs.A08.Normalization

namespace LTIntRelease.LTabs.A08
noncomputable section

section Complete
variable {G P Y Z : Type*} [Group G] [MulAction G P]

/-- With an invariant I, the two requirements of the completeness criterion are
also necessary on the announced comparison subset. -/
theorem complete_factor_on_iff (I : P → Z) (F : P → Y) (H : Z → Y)
    (S : Set P) (hI : Invariant (G:=G) I) (hf : ∀ p ∈ S,F p=H (I p)) :
    (∀ p ∈ S,∀ q ∈ S,F p=F q ↔ orbitRel (G:=G) p q) ↔
      Set.InjOn H (I '' S) ∧
      (∀ p ∈ S,∀ q ∈ S,I p=I q ↔ orbitRel (G:=G) p q) := by
  constructor
  · intro h
    refine ⟨?_,?_⟩
    · rintro z ⟨p,hp,rfl⟩ w ⟨q,hq,rfl⟩ he
      have horb := (h p hp q hq).1 ((hf p hp).trans (he.trans (hf q hq).symm))
      exact orbit_in_fiber I hI horb
    · intro p hp q hq
      refine ⟨?_,orbit_in_fiber I hI⟩
      intro he
      apply (h p hp q hq).1
      rw [hf p hp,hf q hq,he]
  · rintro ⟨hi,hc⟩ p hp q hq
    exact complete_factor_on I F H S hf hi hc p q hp hq
end Complete

section Tangents
variable {E K F : Type*} [AddCommGroup E] [Module ℝ E]
  [AddCommGroup K] [Module ℝ K] [AddCommGroup F] [Module ℝ F]

/-- The two observed nonzero shifts R and R² suffice under full factor ranks.
This is the shifted version of the abstract differential factorization. -/
theorem differential_relative_two (X U : K →ₗ[ℝ] F) (Y V : E →ₗ[ℝ] K)
    (R : K ≃ₗ[ℝ] K) (hx : Function.Injective X) (hy : Function.Surjective Y)
    (h0 : U.comp (R.toLinearMap.comp Y)+X.comp (R.toLinearMap.comp V)=0)
    (h1 : U.comp (R.toLinearMap.comp (R.toLinearMap.comp Y))+
      X.comp (R.toLinearMap.comp (R.toLinearMap.comp V))=0) :
    ∃! G : K →ₗ[ℝ] K,U=X.comp G ∧ V=-(G.comp Y) ∧
      G.comp R.toLinearMap=R.toLinearMap.comp G := by
  have hy' : Function.Surjective (R.toLinearMap.comp Y) := R.surjective.comp hy
  obtain ⟨G,⟨hU,hV,hR⟩,huniq⟩ := differential_two_actions
    X U (R.toLinearMap.comp Y) (R.toLinearMap.comp V) R hx hy' h0 h1
  have hv : V=-(G.comp Y) := by
    ext z
    apply R.injective
    have he := congrArg (fun L:E→ₗ[ℝ] K=>L z) hV
    have hc := congrArg (fun L:K→ₗ[ℝ] K=>L (Y z)) hR
    change R (V z)=-(G (R (Y z))) at he
    change G (R (Y z))=R (G (Y z)) at hc
    change R (V z)=R (-(G (Y z)))
    rw [map_neg,he,hc]
  refine ⟨G,⟨hU,hv,hR⟩,?_⟩
  intro H hH
  apply huniq H
  refine ⟨hH.1,?_,hH.2.2⟩
  ext z
  have hc := congrArg (fun L:K→ₗ[ℝ] K=>L (Y z)) hH.2.2
  change H (R (Y z))=R (H (Y z)) at hc
  rw [hH.2.1]
  change R (-(H (Y z)))=-(H (R (Y z)))
  rw [map_neg,hc]

theorem relative_tangent_converse (X : K →ₗ[ℝ] F) (Y : E →ₗ[ℝ] K)
    (R G : K →ₗ[ℝ] K) (hc : G.comp R=R.comp G) :
    (X.comp G).comp (R.comp Y)+X.comp (R.comp (-(G.comp Y)))=0 := by
  ext z
  have h := congrArg (fun L:K→ₗ[ℝ] K=>L (Y z)) hc
  change G (R (Y z))=R (G (Y z)) at h
  change X (G (R (Y z)))+X (R (-(G (Y z))))=0
  rw [h,map_neg,map_neg,add_neg_cancel]

end Tangents

section Rays
variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- A linear map preserving every nonzero positive ray is a positive scalar
multiple of the identity. This is independent of the choice of quadratic size. -/
theorem positive_ray_scalar (A : E →ₗ[ℝ] E) (hne : ∃ x:E,x≠0)
    (h : ∀ x:E,x≠0 → ∃ a:ℝ,0<a ∧ A x=a • x) :
    ∃ a:ℝ,0<a ∧ ∀ x:E,A x=a • x := by
  obtain ⟨x₀,hx₀⟩ := hne
  obtain ⟨a,ha,hA⟩ := h x₀ hx₀
  refine ⟨a,ha,?_⟩
  intro x
  by_cases hs : ∃ t:ℝ,x=t • x₀
  · obtain ⟨t,rfl⟩ := hs
    rw [map_smul,hA,smul_smul,smul_smul,mul_comm t a]
  · have hx : x≠0 := by
      intro he
      apply hs
      exact ⟨0,by simp [he]⟩
    have hsum : x+x₀≠0 := by
      intro he
      apply hs
      exact ⟨-1,by simpa using eq_neg_of_add_eq_zero_left he⟩
    obtain ⟨b,hb,hB⟩ := h x hx
    obtain ⟨c,hc,hC⟩ := h (x+x₀) hsum
    have he := hC
    rw [map_add,hA,hB,smul_add] at he
    have hsub : (b-c) • x=(c-a) • x₀ := by
      rw [sub_smul,sub_smul]
      calc
        b • x-c • x = (b • x+a • x₀)-(c • x+a • x₀) := by abel
        _ = (c • x+c • x₀)-(c • x+a • x₀) := by rw [he]
        _ = c • x₀-a • x₀ := by abel
    have hbc : b=c := by
      by_contra hne'
      have hd : b-c≠0 := sub_ne_zero.mpr hne'
      have hh := congrArg (fun z:E=>(b-c)⁻¹ • z) hsub
      apply hs
      refine ⟨(b-c)⁻¹*(c-a),?_⟩
      simpa [smul_smul,hd] using hh
    have hca : c=a := by
      rw [hbc,sub_self,zero_smul] at hsub
      exact sub_eq_zero.mp ((smul_eq_zero.mp hsub.symm).resolve_right hx₀)
    rw [hB,hbc,hca]

theorem radial_zero_ray (q : E→ℝ) (C C' : E≃ₗ[ℝ] E)
    (hq : ∀ x:E,x≠0 → 0<q x)
    (h : ∀ x:E,x≠0 → radial q 0 (C x)=C' (radial q 0 x))
    (x:E) (hx:x≠0) :
    ∃ a:ℝ,0<a ∧ C'.symm (C x)=a • x := by
  have hCx : C x≠0 := by
    intro he
    exact hx (C.injective (he.trans (map_zero C).symm))
  let a := Real.sqrt (q (C x))
  let b := Real.sqrt (q x)
  have ha : 0<a := Real.sqrt_pos.2 (hq _ hCx)
  have hb : 0<b := Real.sqrt_pos.2 (hq _ hx)
  have he : a⁻¹ • C x=b⁻¹ • C' x := by simpa [radial] using h x hx
  have he' := clear_radial_den a b ha.ne' hb.ne' _ _ he
  have he'' := congrArg C'.symm he'
  have he''' : b • C'.symm (C x)=a • x := by simpa using he''
  have hh := congrArg (fun z:E=>b⁻¹ • z) he'''
  refine ⟨a/b,div_pos ha hb,?_⟩
  simpa [smul_smul,hb.ne',div_eq_mul_inv,mul_comm] using hh

/-- Necessity at zero epsilon. The positive scalar separates the change of
radial size from the remaining linear equivalence. -/
theorem radial_zero_necessary (q : E→ℝ) (C C' : E≃ₗ[ℝ] E)
    (hne : ∃ x:E,x≠0) (hq : ∀ x:E,x≠0 → 0<q x)
    (hhom : ∀ (t:ℝ) x,q (t • x)=t^2*q x)
    (h : ∀ x:E,x≠0 → radial q 0 (C x)=C' (radial q 0 x)) :
    ∃ a:ℝ,0<a ∧ (∀ x,C x=a • C' x) ∧ (∀ x,q (C' x)=q x) := by
  let A : E→ₗ[ℝ] E := C'.symm.toLinearMap.comp C.toLinearMap
  obtain ⟨a,ha,hA⟩ := positive_ray_scalar A hne (fun x hx=>radial_zero_ray q C C' hq h x hx)
  have hC : ∀ x:E,C x=a • C' x := by
    intro x
    have he := congrArg C' (hA x)
    simpa [A] using he
  refine ⟨a,ha,hC,?_⟩
  intro x
  by_cases hx:x=0
  · simp [hx]
  have hCx : C' x≠0 := by
    intro he
    exact hx (C'.injective (he.trans (map_zero C').symm))
  have he := h x hx
  rw [hC x,radial_scale_zero q (fun z=>by
    by_cases hz:z=0
    · have hzq := hhom 0 x
      simpa [hz] using le_of_eq hzq.symm
    · exact (hq z hz).le) hhom a ha] at he
  have hp : (Real.sqrt (q (C' x)))⁻¹ • C' x=
      (Real.sqrt (q x))⁻¹ • C' x := by simpa [radial] using he
  have hs : Real.sqrt (q x) • C' x=Real.sqrt (q (C' x)) • C' x :=
    clear_radial_den _ _ (Real.sqrt_pos.2 (hq _ hCx)).ne'
      (Real.sqrt_pos.2 (hq _ hx)).ne' _ _ hp
  have hz : (Real.sqrt (q x)-Real.sqrt (q (C' x))) • C' x=0 := by
    rw [sub_smul,hs,sub_self]
  have hroot := sub_eq_zero.mp ((smul_eq_zero.mp hz).resolve_right hCx)
  have hsq := congrArg (fun r:ℝ=>r^2) hroot
  dsimp only at hsq
  rw [Real.sq_sqrt (hq _ hx).le,Real.sq_sqrt (hq _ hCx).le] at hsq
  exact hsq.symm
end Rays
end
end LTIntRelease.LTabs.A08
