/- Operational factorization and semantic capacity.
In the paper: Section 3.3.
Related paper statements: Theorem 256. -/
import LTIntRelease.Chapter04.Core.Flag
import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.Dimension.Constructions

namespace LTIntRelease.LTInt.P03
noncomputable section
open Module

variable {W Y : Type*} [AddCommGroup W] [Module ℝ W]
  [FiniteDimensional ℝ W] [AddCommGroup Y] [Module ℝ Y]

-- After quotienting by the observed image of a partial domain,
-- its complementary domain produces exactly the entire quotient image.
theorem complement_read_range (r : W →ₗ[ℝ] Y)
    (T U : Submodule ℝ W) (hc : IsCompl T U) (D : Submodule ℝ Y)
    (hT : ∀ t : T, D.mkQ (r (t : W)) = 0) :
    LinearMap.range ((D.mkQ.comp r).comp U.subtype) =
      LinearMap.range (D.mkQ.comp r) := by
  apply le_antisymm
  · rintro z ⟨u,rfl⟩
    exact ⟨(u : W),rfl⟩
  · rintro z ⟨w,rfl⟩
    let e := Submodule.prodEquivOfIsCompl T U hc
    let a := e.symm w
    have hw : (a.1 : W)+(a.2 : W)=w := e.apply_symm_apply w
    refine ⟨a.2,?_⟩
    change D.mkQ (r (a.2 : W)) = D.mkQ (r w)
    rw [← hw,map_add,map_add,hT,zero_add]

-- A linear lift of the image of any reader. No rank assumption.
theorem reader_range_lift (r : W →ₗ[ℝ] Y) :
    ∃ l : LinearMap.range r →ₗ[ℝ] W, ∀ z, r (l z) = (z : Y) := by
  let K := LinearMap.ker r
  obtain ⟨U,hU⟩ := K.exists_isCompl
  let e := Submodule.quotientEquivOfIsCompl K U hU
  let l := U.subtype.comp (e.toLinearMap.comp r.quotKerEquivRange.symm.toLinearMap)
  refine ⟨l,?_⟩
  intro z
  have hq : K.mkQ (l z) = r.quotKerEquivRange.symm z := by
    change K.mkQ ((e (r.quotKerEquivRange.symm z) : U) : W) = _
    exact e.symm_apply_apply (r.quotKerEquivRange.symm z)
  calc
    r (l z) = (r.quotKerEquivRange (K.mkQ (l z)) : Y) := rfl
    _ = (z : Y) := by rw [hq,LinearEquiv.apply_symm_apply]

-- The actual read-preserving extension lemma used at EACH flag step.
-- Extends the prescribed partial isomorphism itself, not merely its orbit.
/- Paper: Theorem 256 "Complete marked flag invariant" (Section 3.3). -/
theorem extend_reader_equiv (r s : W →ₗ[ℝ] Y) (T T' : Submodule ℝ W)
    (c : T ≃ₗ[ℝ] T') (hr : LinearMap.range r = LinearMap.range s)
    (hc : ∀ t : T, s ((c t : T') : W) = r (t : W)) :
    ∃ e : W ≃ₗ[ℝ] W,
      (∀ t : T, e (t : W) = (c t : W)) ∧ ∀ w, s (e w) = r w := by
  obtain ⟨U,hU⟩ := T.exists_isCompl
  obtain ⟨U',hU'⟩ := T'.exists_isCompl
  let d := Submodule.prodEquivOfIsCompl T U hU
  let d' := Submodule.prodEquivOfIsCompl T' U' hU'
  have hdim : finrank ℝ U = finrank ℝ U' := by
    have h1 := d.finrank_eq
    have h2 := d'.finrank_eq
    have h3 := c.finrank_eq
    rw [Module.finrank_prod] at h1 h2
    omega
  let e0 : U ≃ₗ[ℝ] U' := LinearEquiv.ofFinrankEq (↥U) (↥U') hdim
  let rr := r.comp T.subtype
  let D := LinearMap.range rr
  have hrt (t : T) : D.mkQ (r (t : W)) = 0 := by
    change r (t : W) ∈ LinearMap.ker D.mkQ
    rw [Submodule.ker_mkQ]
    exact ⟨t,rfl⟩
  have hst (t : T') : D.mkQ (s (t : W)) = 0 := by
    obtain ⟨u,rfl⟩ := c.surjective t
    rw [hc]
    exact hrt u
  let G := (D.mkQ.comp r).comp U.subtype
  let G' := (D.mkQ.comp s).comp U'.subtype
  have hGG : LinearMap.range G = LinearMap.range G' := by
    change LinearMap.range ((D.mkQ.comp r).comp U.subtype) =
      LinearMap.range ((D.mkQ.comp s).comp U'.subtype)
    rw [complement_read_range r T U hU D hrt,
      complement_read_range s T' U' hU' D hst]
    apply le_antisymm
    · rintro z ⟨w,rfl⟩
      have hm : r w ∈ LinearMap.range s := by rw [← hr]; exact ⟨w,rfl⟩
      obtain ⟨v,hv⟩ := hm
      exact ⟨v,congrArg D.mkQ hv⟩
    · rintro z ⟨w,rfl⟩
      have hm : s w ∈ LinearMap.range r := by rw [hr]; exact ⟨w,rfl⟩
      obtain ⟨v,hv⟩ := hm
      exact ⟨v,congrArg D.mkQ hv⟩
  let F := G'.comp e0.toLinearMap
  have hFG : LinearMap.range F = LinearMap.range G := by
    rw [hGG]
    apply le_antisymm
    · rintro z ⟨u,rfl⟩
      exact ⟨e0 u,rfl⟩
    · rintro z ⟨u,rfl⟩
      exact ⟨e0.symm u,by change G' (e0 (e0.symm u)) = G' u; rw [e0.apply_symm_apply]⟩
  obtain ⟨e1,he1⟩ := equal_range_transport F G hFG
  let eu := e1.trans e0
  let delta := r.comp U.subtype - s.comp (U'.subtype.comp eu.toLinearMap)
  have hd (u : U) : delta u ∈ D := by
    change r (u : W)-s ((eu u : U') : W) ∈ D
    apply (sub_mem_iff_quot_eq D _ _).2
    exact he1 u
  obtain ⟨l,hl⟩ := reader_range_lift rr
  let corr := c.toLinearMap.comp (l.comp (delta.codRestrict D hd))
  have hcorr (u : U) : s ((corr u : T') : W) = delta u := by
    change s ((c (l ⟨delta u,hd u⟩) : T') : W) = delta u
    rw [hc]
    exact hl ⟨delta u,hd u⟩
  let k : (T × U) ≃ₗ[ℝ] (T' × U') :=
    { toFun := fun x => (c x.1+corr x.2,eu x.2)
      invFun := fun y => (c.symm (y.1-corr (eu.symm y.2)),eu.symm y.2)
      left_inv := by intro x; apply Prod.ext <;> simp
      right_inv := by intro x; apply Prod.ext <;> simp
      map_add' := by
        intro x y
        apply Prod.ext
        · change c (x.1+y.1)+corr (x.2+y.2) =
            (c x.1+corr x.2)+(c y.1+corr y.2)
          rw [map_add,map_add]
          abel
        · exact map_add eu x.2 y.2
      map_smul' := by
        intro a x
        apply Prod.ext
        · change c (a • x.1)+corr (a • x.2) = a • (c x.1+corr x.2)
          rw [map_smul,map_smul,smul_add]
        · exact map_smul eu a x.2 }
  let e := d.symm.trans (k.trans d')
  refine ⟨e,?_,?_⟩
  · intro t
    change d' (k (d.symm (t : W))) = (c t : W)
    rw [Submodule.prodEquivOfIsCompl_symm_apply_left]
    change ((c t+corr 0 : T') : W) + ((eu 0 : U') : W) = (c t : W)
    simp
  · intro w
    let a := d.symm w
    have hw : (a.1 : W)+(a.2 : W)=w := d.apply_symm_apply w
    change s (((c a.1+corr a.2 : T') : W)+((eu a.2 : U') : W)) = r w
    rw [show r w = r (a.1 : W)+r (a.2 : W) from by rw [← hw,map_add]]
    rw [map_add,show ((c a.1+corr a.2 : T') : W) = (c a.1 : W)+(corr a.2 : W) from rfl,map_add]
    change s ((c a.1 : T') : W)+s ((corr a.2 : T') : W)+
      s ((eu a.2 : U') : W) = r (a.1 : W)+r (a.2 : W)
    rw [hc,hcorr]
    change r (a.1 : W)+(r (a.2 : W)-s ((eu a.2 : U') : W))+
      s ((eu a.2 : U') : W) = r (a.1 : W)+r (a.2 : W)
    abel

end
end LTIntRelease.LTInt.P03
