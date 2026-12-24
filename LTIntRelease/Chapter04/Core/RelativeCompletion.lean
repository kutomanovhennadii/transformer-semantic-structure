/- Operational factorization and semantic capacity.
In the paper: Sections 3.4, 3.6, 4.2, 4.3, 4.4, 4.5, 4.6, 5.3.
Related paper statements: Definition 257, Proposition 258, Definition 292, Theorem 293,
  Theorem 296, Theorem 343, Proposition 364, Theorem 368, Theorem 376, Theorem 399, Theorem 418,
  Corollary 473. -/
import LTIntRelease.Chapter04.Core.FunctionalCompletion
import LTIntRelease.Chapter04.Core.Operator
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.Dimension.RankNullity

namespace LTIntRelease.LTInt.P03
noncomputable section
open Module

variable {H : Type*} [AddCommGroup H] [Module ℝ H]

/- Paper: Definition 257 "Relative affine structure of adjacent boundaries" (Section 3.4);
   Proposition 258 "Relative system of prefix quotients" (Section 3.4);
   Proposition 364 "Relative module and sufficiency of evaluation" (Section 4.3). -/
/-- The canonical transition between relative factors, represented by their
    images in the ambient quotients. U ≤ U', W ≤ W'; not assumed injective. -/
def relativeFlag_transition (U W U' W' : Submodule ℝ H)
    (hU : U ≤ U') (hW : W ≤ W') :
    W.map U.mkQ →ₗ[ℝ] W'.map U'.mkQ := by
  let f := U.mapQ U' (LinearMap.id : H →ₗ[ℝ] H) (by intro x hx; exact hU hx)
  refine (f.comp (W.map U.mkQ).subtype).codRestrict _ ?_
  intro z
  obtain ⟨w,hw,he⟩ := z.property
  refine ⟨w,hW hw,?_⟩
  change U'.mkQ w = f (z : H ⧸ U)
  rw [← he] <;> rfl

/- Paper: Proposition 258 "Relative system of prefix quotients" (Section 3.4). -/
@[simp] theorem relativeFlag_transition_apply (U W U' W' : Submodule ℝ H)
    (hU : U ≤ U') (hW : W ≤ W') (w : H) (hw : w ∈ W) :
    (relativeFlag_transition U W U' W' hU hW
      ⟨U.mkQ w,⟨w,hw,rfl⟩⟩ : H ⧸ U') = U'.mkQ w := rfl

-- Natural transitions compose on representatives, not merely by dimension.
/- Paper: Proposition 258 "Relative system of prefix quotients" (Section 3.4);
   Proposition 364 "Relative module and sufficiency of evaluation" (Section 4.3);
   Corollary 473 "Transfer along an actual transition" (Section 5.3). -/
theorem relativeFlag_transition_comp
    (U W U' W' U'' W'' : Submodule ℝ H)
    (hU : U ≤ U') (hW : W ≤ W') (hU' : U' ≤ U'') (hW' : W' ≤ W'') :
    (relativeFlag_transition U' W' U'' W'' hU' hW').comp
      (relativeFlag_transition U W U' W' hU hW) =
    relativeFlag_transition U W U'' W'' (hU.trans hU') (hW.trans hW') := by
  ext x
  obtain ⟨w,hw,he⟩ := x.property
  have hx : x = (⟨U.mkQ w,⟨w,hw,rfl⟩⟩ : W.map U.mkQ) :=
    Subtype.ext he.symm
  subst x
  rfl

private theorem transition_kernel_image (U W U' W' : Submodule ℝ H)
    (hU : U ≤ U') (hW : W ≤ W') :
    (LinearMap.ker (relativeFlag_transition U W U' W' hU hW)).map
      (W.map U.mkQ).subtype = (W ⊓ U').map U.mkQ := by
  apply le_antisymm
  · rintro z ⟨x,hx,rfl⟩
    obtain ⟨w,hw,he⟩ := x.property
    have he' : x = (⟨U.mkQ w,⟨w,hw,rfl⟩⟩ : W.map U.mkQ) :=
      Subtype.ext he.symm
    subst x
    have hz : relativeFlag_transition U W U' W' hU hW
        ⟨U.mkQ w,⟨w,hw,rfl⟩⟩ = 0 := hx
    have hz' : U'.mkQ w = 0 := congrArg Subtype.val hz
    have hu : w ∈ U' := by
      rw [← Submodule.ker_mkQ U']
      exact hz'
    exact ⟨w,⟨hw,hu⟩,rfl⟩
  · rintro z ⟨w,hw,rfl⟩
    refine ⟨⟨U.mkQ w,⟨w,hw.1,rfl⟩⟩,?_,rfl⟩
    change relativeFlag_transition U W U' W' hU hW
      ⟨U.mkQ w,⟨w,hw.1,rfl⟩⟩ = 0
    apply Subtype.ext
    change U'.mkQ w = 0
    have hu : w ∈ LinearMap.ker U'.mkQ := by
      rw [Submodule.ker_mkQ]; exact hw.2
    exact hu

/- Paper: Proposition 258 "Relative system of prefix quotients" (Section 3.4);
   Theorem 343 "Classification of accessible invariant structures" (Section 4.2);
   Proposition 364 "Relative module and sufficiency of evaluation" (Section 4.3);
   Theorem 368 "Formation criterion and transport of the denominator" (Section 4.4);
   Theorem 376 "Overlap and independent accessibility of coordinate supports" (Section 4.4);
   Corollary 473 "Transfer along an actual transition" (Section 5.3). -/
/-- Kernel and cokernel of the transition; both are represented by the
    corresponding images of the actual subspaces. -/
theorem relativeFlag_kernel_cokernel (U W U' W' : Submodule ℝ H)
    (hUW : U ≤ W) (hU'W' : U' ≤ W') (hU : U ≤ U') (hW : W ≤ W') :
    let q := relativeFlag_transition U W U' W' hU hW
    (LinearMap.ker q).map (W.map U.mkQ).subtype = (W ⊓ U').map U.mkQ ∧
    Nonempty ((W'.map U'.mkQ ⧸ LinearMap.range q) ≃ₗ[ℝ]
      W'.map (W ⊔ U').mkQ) := by
  dsimp only
  let q := relativeFlag_transition U W U' W' hU hW
  let p := relativeFlag_transition U' W' (W ⊔ U') W'
    (le_sup_right : U' ≤ W ⊔ U') le_rfl
  refine ⟨transition_kernel_image U W U' W' hU hW,?_⟩
  have hsurj : Function.Surjective p := by
    intro z
    obtain ⟨w,hw,he⟩ := z.property
    refine ⟨⟨U'.mkQ w,⟨w,hw,rfl⟩⟩,Subtype.ext ?_⟩
    exact he
  have hk : LinearMap.ker p = LinearMap.range q := by
    ext z
    constructor
    · intro hz
      obtain ⟨w,hw,he⟩ := z.property
      have hz0 : p z=0 := hz
      have hw0 : (W ⊔ U').mkQ w=0 := by
        have hZ : z = (⟨U'.mkQ w,⟨w,hw,rfl⟩⟩ : W'.map U'.mkQ) :=
          Subtype.ext he.symm
        rw [hZ] at hz0
        exact congrArg Subtype.val hz0
      have hwS : w ∈ W ⊔ U' := by
        rw [← Submodule.ker_mkQ (W ⊔ U')]; exact hw0
      obtain ⟨a,ha,b,hb,hab⟩ := Submodule.mem_sup.1 hwS
      refine ⟨⟨U.mkQ a,⟨a,ha,rfl⟩⟩,Subtype.ext ?_⟩
      change U'.mkQ a = (z : H ⧸ U')
      rw [← he,← hab,map_add]
      have hb0 : U'.mkQ b = 0 := by
        have h : b ∈ LinearMap.ker U'.mkQ := by rw [Submodule.ker_mkQ]; exact hb
        exact h
      rw [hb0,add_zero]
    · rintro ⟨x,rfl⟩
      obtain ⟨w,hw,he⟩ := x.property
      have hX : x = (⟨U.mkQ w,⟨w,hw,rfl⟩⟩ : W.map U.mkQ) :=
        Subtype.ext he.symm
      subst x
      change p (q ⟨U.mkQ w,⟨w,hw,rfl⟩⟩) = 0
      apply Subtype.ext
      change (W ⊔ U').mkQ w = 0
      have h : w ∈ LinearMap.ker (W ⊔ U').mkQ := by
        rw [Submodule.ker_mkQ]; exact Submodule.mem_sup_left hw
      exact h
  change Nonempty ((W'.map U'.mkQ ⧸ LinearMap.range q) ≃ₗ[ℝ]
    W'.map (W ⊔ U').mkQ)
  rw [← hk]
  exact ⟨p.quotKerEquivOfSurjective hsurj⟩

-- Rank-nullity for the image of a submodule in an ambient quotient.
private theorem finrank_quotient_image_add_inf [FiniteDimensional ℝ H]
    (U B : Submodule ℝ H) :
    finrank ℝ (U.map B.mkQ) + finrank ℝ ↥(U ⊓ B) = finrank ℝ U := by
  let f := B.mkQ.comp U.subtype
  have hR : LinearMap.range f = U.map B.mkQ := by
    ext z
    constructor
    · rintro ⟨u,rfl⟩; exact ⟨u,u.property,rfl⟩
    · rintro ⟨u,hu,rfl⟩; exact ⟨⟨u,hu⟩,rfl⟩
  have hK : (LinearMap.ker f).map U.subtype = U ⊓ B := by
    ext u
    constructor
    · rintro ⟨z,hz,rfl⟩
      refine ⟨z.property,?_⟩
      rw [← Submodule.ker_mkQ B]
      exact hz
    · intro hu
      refine ⟨⟨u,hu.1⟩,?_,rfl⟩
      change B.mkQ u = 0
      have hk : u ∈ LinearMap.ker B.mkQ := by rw [Submodule.ker_mkQ]; exact hu.2
      exact hk
  have hr := (LinearMap.ker f).finrank_quotient_add_finrank
  rw [f.quotKerEquivRange.finrank_eq,hR,
    ← Submodule.finrank_map_subtype_eq U (LinearMap.ker f),hK] at hr
  exact hr

private theorem observed_fiber_le {O X Y : Type*} (x : O → X) (y : O → Y)
    (r : X → Y) (hy : ∀ a, y a = r (x a)) :
    fiberSpace y ≤ fiberSpace x :=
  (fiber_le_iff y x).2 fun a b h => by rw [hy a,hy b,h]

/- Paper: Definition 292 "Quotient spaces" (Section 3.6);
   Theorem 293 "Completeness and nontriviality of the quotient spaces" (Section 3.6);
   Theorem 418 "Natural remainder and definability of the response" (Section 4.6). -/
/-- Full relative invariant for the BIJECTIVE reached-state comparison with
    a fixed observation. The affine residue is not asserted to be complete. -/
theorem relativeResidual_complete {O X X' Y : Type*}
    (x : O → X) (x' : O → X') (y : O → Y)
    (r : X → Y) (r' : X' → Y)
    (hy : ∀ a, y a = r (x a)) (hy' : ∀ a, y a = r' (x' a)) :
    (fiberSpace x).map (fiberSpace y).mkQ =
      (fiberSpace x').map (fiberSpace y).mkQ ↔ SameFibers x x' := by
  rw [quotientImage_complete _ _ _
    (observed_fiber_le x y r hy) (observed_fiber_le x' y r' hy'),
    fiber_eq_iff]

/- Paper: Definition 292 "Quotient spaces" (Section 3.6);
   Theorem 293 "Completeness and nontriviality of the quotient spaces" (Section 3.6). -/
/-- Exact dimension of the full relative residue on a finite label domain. -/
theorem relativeResidual_finrank {O X Y : Type*} [Finite O]
    (x : O → X) (y : O → Y) (r : X → Y) (hy : ∀ a, y a = r (x a)) :
    finrank ℝ ((fiberSpace x).map (fiberSpace y).mkQ) =
      Nat.card (Set.range x) - Nat.card (Set.range y) := by
  classical
  letI : Fintype O := Fintype.ofFinite O
  have h := finrank_quotient_image_add_inf (fiberSpace x) (fiberSpace y)
  rw [inf_eq_right.mpr (observed_fiber_le x y r hy),
    fiberSpace_finrank x,fiberSpace_finrank y] at h
  omega

/- Paper: Definition 292 "Quotient spaces" (Section 3.6);
   Theorem 293 "Completeness and nontriviality of the quotient spaces" (Section 3.6). -/
/-- Exact dimension of the affine relative residue; no completeness claim. -/
theorem affineResidual_finrank {O J Y : Type*} [Finite O]
    (x : O → J → ℝ) (y : O → Y) :
    finrank ℝ ((affineSpace x).map (fiberSpace y).mkQ) =
      finrank ℝ (affineSpace x) - finrank ℝ ↥(affineSpace x ⊓ fiberSpace y) := by
  classical
  letI : Fintype O := Fintype.ofFinite O
  have h := finrank_quotient_image_add_inf (affineSpace x) (fiberSpace y)
  omega

def collisionLabels {E : Type*} (a b c : E) (i : Fin 3) : E :=
  if i=0 then a else if i=1 then b else c

/- Paper: Theorem 296 "Irreversible local collision and equality of the external function" (Section 3.6). -/
/-- Two orders of the same identity and colliding operator yield equal
    terminal functions and inequivalent intermediate fibers.
    Both residues refer to the same three labels and fixed actual reader.
    The architecture-level realizability contract is a separate bridge. -/
theorem residual_collision_witness {E Y : Type*} (F : E → E) (r : E → Y)
    (a b c : E) (hab : a ≠ b) (ha : F a = a) (hb : F b = a)
    (hc : F c = c) (hr : r a ≠ r c) :
    let X := collisionLabels a b c
    let Z := F ∘ X
    let Yobs := r ∘ Z
    (id ∘ F = F ∘ id) ∧ ¬ SameFibers Z X ∧
      (fiberSpace X).map (fiberSpace Yobs).mkQ ≠ ⊥ ∧
      (fiberSpace Z).map (fiberSpace Yobs).mkQ = ⊥ := by
  dsimp only
  let X := collisionLabels a b c
  let Z := F ∘ X
  let O := r ∘ Z
  have hz01 : Z 0 = Z 1 := by simp [Z,X,collisionLabels,ha,hb]
  have hx01 : X 0 ≠ X 1 := by simpa [X,collisionLabels] using hab
  have ho01 : O 0 = O 1 := congrArg r hz01
  refine ⟨rfl,?_,?_,?_⟩
  · intro h
    exact hx01 ((h 0 1).1 hz01)
  · intro h
    have hle := (quotientImage_zero_iff (fiberSpace O) (fiberSpace X)).1 h
    exact hx01 ((fiber_le_iff X O).1 hle 0 1 ho01)
  · apply (quotientImage_zero_iff (fiberSpace O) (fiberSpace Z)).2
    apply (fiber_le_iff Z O).2
    intro i j h
    fin_cases i <;> fin_cases j <;>
      simp_all [O,Z,X,collisionLabels,ha,hb,hc,hr,Ne.symm hr]


/- Paper: Proposition 258 "Relative system of prefix quotients" (Section 3.4);
   Proposition 364 "Relative module and sufficiency of evaluation" (Section 4.3);
   Theorem 368 "Formation criterion and transport of the denominator" (Section 4.4);
   Theorem 399 "Stability of the relative space" (Section 4.5). -/
/-- Rank-nullity written as the dimension balance of a relative transition.
    Integer subtraction is essential when dimensions decrease. -/
theorem relativeFlag_rank_balance {A B : Type*}
    [AddCommGroup A] [Module ℝ A] [FiniteDimensional ℝ A]
    [AddCommGroup B] [Module ℝ B] [FiniteDimensional ℝ B] (q : A →ₗ[ℝ] B) :
    (finrank ℝ B : ℤ)-(finrank ℝ A : ℤ)=
      (finrank ℝ (B ⧸ LinearMap.range q) : ℤ)-(finrank ℝ (LinearMap.ker q) : ℤ) := by
  have hA := (LinearMap.ker q).finrank_quotient_add_finrank
  rw [q.quotKerEquivRange.finrank_eq] at hA
  have hB := (LinearMap.range q).finrank_quotient_add_finrank
  omega

end
end LTIntRelease.LTInt.P03
