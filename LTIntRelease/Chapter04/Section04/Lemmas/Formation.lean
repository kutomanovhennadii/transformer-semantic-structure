/- Helper lemmas for Theorem 368 (formation criterion and transport of the denominator). -/
import LTIntRelease.Chapter04.Section04.Definitions

namespace LTIntRelease.LTInt.Ch4
noncomputable section
open Module

section Formation

variable {H : Type*} [AddCommGroup H] [Module ℝ H]

/-- The dimension of `(U + V)/U` is `dim V - dim (V ∩ U)`. -/
theorem formation_finrank (U V : Submodule ℝ H) [FiniteDimensional ℝ V] :
    (finrank ℝ ↥((U ⊔ V).map U.mkQ) : ℤ) = finrank ℝ V - finrank ℝ ↥(V ⊓ U) := by
  have h0 : U.map U.mkQ = ⊥ := (P03.quotientImage_zero_iff U U).2 le_rfl
  have h1 : (U ⊔ V).map U.mkQ = V.map U.mkQ := by
    rw [Submodule.map_sup, h0, bot_sup_eq]
  rw [h1]
  let f : V →ₗ[ℝ] H ⧸ U := U.mkQ.domRestrict V
  have hr : LinearMap.range f = V.map U.mkQ := LinearMap.range_domRestrict _ _
  have hk : (LinearMap.ker f).map V.subtype = V ⊓ U := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      refine ⟨y.2, ?_⟩
      have : U.mkQ (y : H) = 0 := hy
      simpa using this
    · rintro ⟨hxV, hxU⟩
      refine ⟨⟨x, hxV⟩, ?_, rfl⟩
      change U.mkQ x = 0
      simpa using hxU
  have hker : finrank ℝ ↥(LinearMap.ker f) = finrank ℝ ↥(V ⊓ U) := by
    rw [← hk]
    exact (Submodule.finrank_map_subtype_eq V (LinearMap.ker f)).symm
  have key := LinearMap.finrank_range_add_finrank_ker f
  rw [hr, hker] at key
  omega

/-- If the hulls agree modulo `D₀`, the ancestral hulls agree. -/
theorem formation_hull_congr {N : Type*} (edge : N → N → Prop) (D₀ : Submodule ℝ H)
    (V V' : N → Submodule ℝ H) (h : ∀ i, V' i ⊔ D₀ = V i ⊔ D₀) (v : N) :
    ancestralHull edge D₀ V' v = ancestralHull edge D₀ V v := by
  have key : ∀ (A B : N → Submodule ℝ H), (∀ i, A i ⊔ D₀ = B i ⊔ D₀) →
      ancestralHull edge D₀ A v ≤ ancestralHull edge D₀ B v := by
    intro A B hAB
    unfold ancestralHull
    refine sup_le le_sup_left (iSup₂_le fun u hu => ?_)
    have h1 : A u ≤ B u ⊔ D₀ := by rw [← hAB u]; exact le_sup_left
    exact h1.trans (sup_le ((le_iSup₂ (f := fun u (_ : Relation.TransGen edge u v) => B u)
      u hu).trans le_sup_right) le_sup_left)
  exact le_antisymm (key V' V h) (key V V' (fun i => (h i).symm))

theorem formation_D₀_le_hull {N : Type*} (edge : N → N → Prop) (D₀ : Submodule ℝ H)
    (V : N → Submodule ℝ H) (v : N) : D₀ ≤ ancestralHull edge D₀ V v :=
  le_sup_left

/-- Transport of the numerator and of the formation module along an equality of denominators. -/
theorem formation_map_quotEquivOfEq (U U' V V' : Submodule ℝ H) (h : U' = U)
    (hW : U' ⊔ V' = U ⊔ V) :
    Submodule.map (Submodule.quotEquivOfEq _ _ h).toLinearMap ((U' ⊔ V').map U'.mkQ) =
      (U ⊔ V).map U.mkQ := by
  subst h
  have : (Submodule.quotEquivOfEq U' U' rfl).toLinearMap = LinearMap.id := by
    apply LinearMap.ext
    intro x
    induction x using Submodule.Quotient.induction_on with
    | _ z => rfl
  rw [this, hW, Submodule.map_id]

/-- Item 4 of Theorem 368: an invertible change of the table with shifts in `D₀` does not change
the hull modulo `D₀`. -/
theorem formation_hull_transport {D : Type*} {κ : Type*} [Fintype κ] [DecidableEq κ]
    (D₀ : Submodule ℝ (D → ℝ)) (Xt Xt' : κ → D → ℝ) (A : Matrix κ κ ℝ) (S : κ → D → ℝ)
    (hA : IsUnit A) (hS : ∀ k, S k ∈ D₀)
    (hX : ∀ k, Xt' k = ∑ l, A k l • Xt l + S k) :
    coordinateHull Xt' ⊔ D₀ = coordinateHull Xt ⊔ D₀ := by
  apply le_antisymm
  · refine sup_le ?_ le_sup_right
    refine Submodule.span_le.2 ?_
    rintro _ ⟨k, rfl⟩
    rw [hX k]
    refine Submodule.add_mem _ (Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ ?_)
      (Submodule.mem_sup_right (hS k))
    exact Submodule.mem_sup_left (Submodule.subset_span ⟨l, rfl⟩)
  · refine sup_le ?_ le_sup_right
    refine Submodule.span_le.2 ?_
    rintro _ ⟨l, rfl⟩
    obtain ⟨u, hu⟩ := hA
    set B : Matrix κ κ ℝ := ↑u⁻¹ with hB
    have hBA : B * A = 1 := by
      rw [hB, ← hu]; exact u.inv_mul
    have e1 : Xt l = ∑ m, (B * A) l m • Xt m := by
      rw [hBA]
      simp [Matrix.one_apply, ite_smul]
    have e2 : ∑ m, (B * A) l m • Xt m =
        ∑ k, B l k • Xt' k - ∑ k, B l k • S k := by
      have : ∑ k, B l k • Xt' k = ∑ k, B l k • (∑ m, A k m • Xt m) + ∑ k, B l k • S k := by
        simp only [hX, smul_add, Finset.sum_add_distrib]
      rw [this, add_sub_cancel_right]
      simp only [Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, mul_smul]
      rw [Finset.sum_comm]
    rw [e1, e2]
    refine Submodule.sub_mem _ (Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ ?_)
      (Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ ?_)
    · exact Submodule.mem_sup_left (Submodule.subset_span ⟨k, rfl⟩)
    · exact Submodule.mem_sup_right (hS k)

end Formation

end
end LTIntRelease.LTInt.Ch4
