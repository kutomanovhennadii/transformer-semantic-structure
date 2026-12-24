/- Operational factorization and semantic capacity.
In the paper: Sections 3.2, 3.6, 4.1, 4.2, 4.4, 4.5, 4.6.
Related paper statements: Definition 244, Lemma 250, Lemma 251, Corollary 295, Definition 307,
  Theorem 315, Proposition 317, Theorem 343, Theorem 368, Theorem 399, Theorem 418. -/
import LTIntRelease.Chapter04.Core.Core
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Mathlib.RingTheory.Adjoin.Basic
import Mathlib.LinearAlgebra.Isomorphisms

namespace LTIntRelease.LTInt.P03
noncomputable section
open Module

/- Paper: Definition 244 "Function spaces and the distinguishability relation" (Section 3.2). -/
/-- Functions on the attained states are exactly the functions constant on input fibers. -/
def fiberFunctionEquiv {O X : Type*} (x : O → X) :
    (Set.range x → ℝ) ≃ₗ[ℝ] fiberSpace x := by
  let L : (Set.range x → ℝ) →ₗ[ℝ] fiberSpace x :=
    { toFun := fun f => ⟨fun a => f ⟨x a, ⟨a,rfl⟩⟩,
        by intro a b h; exact congrArg f (Subtype.ext h)⟩
      map_add' := by intro f g; rfl
      map_smul' := by intro c f; rfl }
  refine LinearEquiv.ofBijective L ⟨?_,?_⟩
  · intro f g h
    funext z
    obtain ⟨a,ha⟩ := z.property
    have hz : z = (⟨x a,⟨a,rfl⟩⟩ : Set.range x) := Subtype.ext ha.symm
    subst z
    exact congrFun (congrArg Subtype.val h) a
  · intro f
    classical
    let pick (z : Set.range x) : O := Classical.choose z.property
    have hp (z : Set.range x) : x (pick z) = z.val := Classical.choose_spec z.property
    refine ⟨fun z => f.val (pick z),?_⟩
    apply Subtype.ext
    funext a
    exact f.property _ _ (hp ⟨x a,⟨a,rfl⟩⟩)

-- The same carrier as Core.fiberSpace, now equipped with pointwise multiplication.
/- Paper: Definition 244 "Function spaces and the distinguishability relation" (Section 3.2);
   Definition 307 "Observation factor" (Section 4.1). -/
def fiberAlgebra {O X : Type*} (x : O → X) : Subalgebra ℝ (O → ℝ) where
  carrier := fiberSpace x
  add_mem' := fun hf hg => (fiberSpace x).add_mem hf hg
  mul_mem' := by
    intro f g hf hg a b h
    exact congrArg₂ (· * ·) (hf a b h) (hg a b h)
  algebraMap_mem' := by intro c a b h; rfl

/- Paper: Lemma 250 "Algebra of distinctions" (Section 3.2);
   Theorem 418 "Natural remainder and definability of the response" (Section 4.6). -/
/-- Finite, fixed labels: coordinate functions generate all fiber-constant functions.
    An indicator is constructed by multiplying one separating factor for each
    other attained state. No linear general-position premise is used. -/
theorem fiberAlgebra_eq_adjoin {O J : Type*} [Finite O] (x : O → J → ℝ) :
    fiberAlgebra x = Algebra.adjoin ℝ (coordinates x) := by
  classical
  letI : Fintype (Set.range x) := Fintype.ofFinite _
  let S := Algebra.adjoin ℝ (coordinates x)
  have hc (j : J) : (fun a : O => x a j) ∈ S :=
    Algebra.subset_adjoin ⟨j,rfl⟩
  have hs : S ≤ fiberAlgebra x := by
    apply Algebra.adjoin_le
    rintro f ⟨j,rfl⟩ a b h
    exact congrFun h j
  have sep (z w : Set.range x) (h : w ≠ z) :
      ∃ j, z.val j ≠ w.val j := by
    by_cases hn : ∀ j, z.val j = w.val j
    · exact False.elim (h (Subtype.ext (funext hn).symm))
    · push_neg at hn
      exact hn
  have hind (z : Set.range x) :
      (fun a : O => if x a = z.val then (1 : ℝ) else 0) ∈ S := by
    let j (w : Set.range x) (h : w ≠ z) := Classical.choose (sep z w h)
    have hj (w : Set.range x) (h : w ≠ z) :
        z.val (j w h) ≠ w.val (j w h) :=
      Classical.choose_spec (sep z w h)
    let factor (w : Set.range x) : O → ℝ := fun a =>
      if h : w ≠ z then
        (x a (j w h) - w.val (j w h)) / (z.val (j w h) - w.val (j w h))
      else 1
    have hf (w : Set.range x) : factor w ∈ S := by
      by_cases h : w ≠ z
      · have hconst : (fun _ : O => w.val (j w h)) ∈ S :=
          S.algebraMap_mem _
        have hd := S.sub_mem (hc (j w h)) hconst
        have hsm := S.smul_mem hd ((z.val (j w h) - w.val (j w h))⁻¹)
        convert hsm using 1
        funext a
        simp [factor,h,div_eq_mul_inv,mul_comm]
      · have he : factor w = 1 := by
          funext a
          exact dif_neg h
        rw [he]
        exact S.one_mem
    have hp : (∏ w : Set.range x, factor w) ∈ S :=
      S.prod_mem fun w _ => hf w
    convert hp using 1
    funext a
    simp only [Finset.prod_apply]
    by_cases ha : x a = z.val
    · rw [if_pos ha]
      symm
      apply Finset.prod_eq_one
      intro w hw
      by_cases h : w ≠ z
      · simp [factor,h,ha,sub_ne_zero.mpr (hj w h)]
      · simp [factor,h]
    · rw [if_neg ha]
      symm
      let w : Set.range x := ⟨x a,⟨a,rfl⟩⟩
      have hw : w ≠ z := fun h => ha (congrArg Subtype.val h)
      apply Finset.prod_eq_zero (Finset.mem_univ w)
      simp [factor,hw,w]
  apply le_antisymm _ hs
  intro f hf
  let g : Set.range x → ℝ := (fiberFunctionEquiv x).symm ⟨f,hf⟩
  have hg (a : O) : g ⟨x a,⟨a,rfl⟩⟩ = f a := by
    have he := (fiberFunctionEquiv x).apply_symm_apply ⟨f,hf⟩
    exact congrFun (congrArg Subtype.val he) a
  have hsum : (∑ z : Set.range x, g z •
      (fun a : O => if x a = z.val then (1 : ℝ) else 0)) ∈ S :=
    S.sum_mem fun z _ => S.smul_mem (hind z) (g z)
  convert hsum using 1
  funext a
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  symm
  rw [Finset.sum_eq_single (⟨x a,⟨a,rfl⟩⟩ : Set.range x)]
  · simp [hg]
  · intro w hw hn
    have he : x a ≠ w.val := fun h => hn (Subtype.ext h.symm)
    simp [he]
  · simp

/- Paper: Lemma 250 "Algebra of distinctions" (Section 3.2);
   Theorem 315 "Finite form of the common factor and selection of a given class" (Section 4.1);
   Theorem 343 "Classification of accessible invariant structures" (Section 4.2);
   Theorem 399 "Stability of the relative space" (Section 4.5). -/
/-- Finite label domain; no injectivity or full-rank hypothesis. -/
theorem fiberSpace_finrank {O X : Type*} [Finite O] (x : O → X) :
    finrank ℝ (fiberSpace x) = Nat.card (Set.range x) := by
  classical
  letI : Fintype (Set.range x) := Fintype.ofFinite _
  rw [← (fiberFunctionEquiv x).finrank_eq,
    Module.finrank_fintype_fun_eq_card,Nat.card_eq_fintype_card]

/- Paper: Lemma 250 "Algebra of distinctions" (Section 3.2). -/
/-- The two upper bounds on the affine coordinate span. -/
theorem affineSpace_finrank_bounds {O J : Type*} [Finite O] [Fintype J]
    (x : O → J → ℝ) :
    finrank ℝ (affineSpace x) ≤
      min (1 + Fintype.card J) (Nat.card (Set.range x)) := by
  classical
  letI : Fintype O := Fintype.ofFinite O
  have he : coordinates x ∪ {1} =
      Set.range (fun j : Option J => match j with
        | none => (1 : O → ℝ)
        | some k => fun a => x a k) := by
    ext f
    constructor
    · rintro (⟨j,rfl⟩ | h)
      · exact ⟨some j,rfl⟩
      · have hf : f = 1 := h
        subst f
        exact ⟨none,rfl⟩
    · rintro ⟨j,rfl⟩
      cases j with
      | none => exact Or.inr rfl
      | some k => exact Or.inl ⟨k,rfl⟩
  apply le_min
  · unfold affineSpace
    rw [he]
    have h := finrank_range_le_card (R := ℝ)
      (fun j : Option J => match j with
        | none => (1 : O → ℝ)
        | some k => fun a => x a k)
    simpa [Nat.add_comm] using h
  · rw [← fiberSpace_finrank x]
    exact Submodule.finrank_mono (affine_le_fiber x)

/- Paper: Lemma 251 "Completeness of the invariant of reached bijections" (Section 3.2);
   Corollary 295 "Limit of a broad bijective comparison" (Section 3.6);
   Proposition 317 "Canonicity under compatibility with the graph" (Section 4.1). -/
/-- A family of reached bijections commutes with all adjacent truncations,
    with the SAME input labels at every level. -/
theorem prefix_range_equiv_complete {O X Y : ℕ → Type*}
    (x : ∀ i, O i → X i) (y : ∀ i, O i → Y i)
    (r : ∀ i,O (i+1) → O i)
    (p : ∀ i, X (i+1) → X i) (q : ∀ i, Y (i+1) → Y i)
    (hp : ∀ i a, p i (x (i+1) a) = x i (r i a))
    (hq : ∀ i a, q i (y (i+1) a) = y i (r i a))
    (N : ℕ) :
    (∀ i, i ≤ N → SameFibers (x i) (y i)) ↔
    ∃ e : ∀ i, i ≤ N → Set.range (x i) ≃ Set.range (y i),
      (∀ i hi a, e i hi ⟨x i a,⟨a,rfl⟩⟩ = ⟨y i a,⟨a,rfl⟩⟩) ∧
      (∀ i (hi : i+1 ≤ N) z,
        let a := e (i+1) hi z
        let b : Set.range (x i) :=
          ⟨p i z.val, by obtain ⟨w,hw⟩ := z.property
                         exact ⟨r i w,by rw [← hw,hp]⟩⟩
        (e i (by omega) b).val = q i a.val) := by
  classical
  constructor
  · intro h
    have hE : ∀ i (hi : i ≤ N), ∃ e : Set.range (x i) ≃ Set.range (y i),
        ∀ a, e ⟨x i a,⟨a,rfl⟩⟩ = ⟨y i a,⟨a,rfl⟩⟩ :=
      fun i hi => (rangeEquiv_iff (x i) (y i)).1 (h i hi)
    choose e he using hE
    refine ⟨e,he,?_⟩
    intro i hi z
    obtain ⟨a,ha⟩ := z.property
    have hz : z = (⟨x (i+1) a,⟨a,rfl⟩⟩ : Set.range (x (i+1))) :=
      Subtype.ext ha.symm
    subst z
    dsimp
    rw [he]
    have hb : (⟨p i (x (i+1) a), by exact ⟨r i a,(hp i a).symm⟩⟩ :
        Set.range (x i)) = ⟨x i (r i a),⟨r i a,rfl⟩⟩ := Subtype.ext (hp i a)
    rw [hb,he]
    exact (hq i a).symm
  · rintro ⟨e,he,_⟩ i hi
    exact (rangeEquiv_iff (x i) (y i)).2 ⟨e i hi,he i hi⟩

/- Paper: Corollary 295 "Limit of a broad bijective comparison" (Section 3.6). -/
/-- Conditional collapse of the reached-fiber invariant for injective tables. -/
theorem injective_fiber_comparison {O X Y : Type*} {x : O → X} {y : O → Y}
    (hx : Function.Injective x) (hy : Function.Injective y) :
    SameFibers x y := by
  intro a b
  exact ⟨fun h => congrArg y (hx h),fun h => congrArg x (hy h)⟩



def fiberIndicator {O X : Type*} [DecidableEq X] (x : O → X) (z : Set.range x) :
    O → ℝ := fun a => if x a=z.val then 1 else 0

/-- Minimal nonzero idempotent in the pointwise fiber algebra. For a
    commutative algebra this is the primitive-idempotent condition. -/
def PrimitiveFiberIdempotent {O X : Type*} (x : O → X) (e : O → ℝ) : Prop :=
  e∈fiberAlgebra x ∧ e*e=e ∧ e≠0 ∧
    ∀ f : O → ℝ, f∈fiberAlgebra x → f*f=f → f*e=f → f≠0 → f=e

private theorem idempotent_value_eq_zero_or_one {O : Type*} {e : O → ℝ}
    (h : e*e=e) (a : O) : e a=0 ∨ e a=1 := by
  have he : e a * e a=e a := congrFun h a
  have hz : e a*(e a-1)=0 := by nlinarith [he]
  rcases mul_eq_zero.mp hz with hz|hz
  · exact Or.inl hz
  · exact Or.inr (sub_eq_zero.mp hz)

private theorem nonzero_function_point {O : Type*} {e : O → ℝ} (h : e≠0) :
    ∃ a,e a≠0 := by
  by_contra! hn
  exact h (funext hn)

/- Paper: Lemma 250 "Algebra of distinctions" (Section 3.2);
   Theorem 315 "Finite form of the common factor and selection of a given class" (Section 4.1). -/
theorem primitiveFiberIdempotent_iff {O X : Type*} [DecidableEq X]
    (x : O → X) (e : O → ℝ) :
    PrimitiveFiberIdempotent x e ↔ ∃ z : Set.range x,e=fiberIndicator x z := by
  classical
  have hind (z : Set.range x) : fiberIndicator x z∈fiberAlgebra x := by
    intro a b h
    simp [fiberIndicator,h]
  have hid (z : Set.range x) : fiberIndicator x z*fiberIndicator x z=fiberIndicator x z := by
    funext a
    change (fiberIndicator x z a)*(fiberIndicator x z a)=fiberIndicator x z a
    by_cases h : x a=z.val <;> simp [fiberIndicator,h]
  have hn (z : Set.range x) : fiberIndicator x z≠0 := by
    intro he
    obtain ⟨a,ha⟩ := z.property
    have h0 := congrFun he a
    norm_num [fiberIndicator,ha] at h0
  constructor
  · rintro ⟨hmem,hid',hne,hmin⟩
    obtain ⟨a,ha⟩ := nonzero_function_point hne
    have hea : e a=1 := (idempotent_value_eq_zero_or_one hid' a).resolve_left ha
    let z : Set.range x := ⟨x a,⟨a,rfl⟩⟩
    have hprod : fiberIndicator x z*e=fiberIndicator x z := by
      funext b
      change fiberIndicator x z b*e b=fiberIndicator x z b
      by_cases hb : x b=x a
      · have heb : e b=e a := hmem b a hb
        simp [fiberIndicator,z,hb,heb,hea]
      · simp [fiberIndicator,z,hb]
    exact ⟨z,(hmin _ (hind z) (hid z) hprod (hn z)).symm⟩
  · rintro ⟨z,rfl⟩
    refine ⟨hind z,hid z,hn z,?_⟩
    intro f hf hfI hfprod hfne
    obtain ⟨a,ha⟩ := nonzero_function_point hfne
    have hfa : f a=1 := (idempotent_value_eq_zero_or_one hfI a).resolve_left ha
    have hclass : x a=z.val := by
      by_contra hbad
      have he := congrFun hfprod a
      change f a*fiberIndicator x z a=f a at he
      simp [fiberIndicator,hbad] at he
      exact ha he.symm
    funext b
    by_cases hb : x b=z.val
    · have hfb : f b=f a := hf b a (hb.trans hclass.symm)
      simp [fiberIndicator,hb,hfb,hfa]
    · have he := congrFun hfprod b
      change f b*fiberIndicator x z b=f b at he
      simp [fiberIndicator,hb] at he ⊢
      exact he.symm

/- Paper: Lemma 250 "Algebra of distinctions" (Section 3.2);
   Theorem 368 "Formation criterion and transport of the denominator" (Section 4.4). -/
/-- Appending one finite block adds at most its coefficient dimension
    to the affine span. The old span is not assumed to have full rank. -/
theorem affinePrefix_growth {H V : Type*}
    [AddCommGroup H] [Module ℝ H] [FiniteDimensional ℝ H]
    [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (D : Submodule ℝ H) (f : V →ₗ[ℝ] H) :
    finrank ℝ D≤finrank ℝ ↥(D ⊔ LinearMap.range f) ∧
    finrank ℝ ↥(D ⊔ LinearMap.range f)-finrank ℝ D≤finrank ℝ V := by
  let L : (D × V) →ₗ[ℝ] H :=
    D.subtype.comp (LinearMap.fst ℝ D V)+f.comp (LinearMap.snd ℝ D V)
  have hR : LinearMap.range L=D⊔LinearMap.range f := by
    ext z
    constructor
    · rintro ⟨p,rfl⟩
      exact Submodule.mem_sup.2 ⟨p.1,p.1.property,f p.2,⟨p.2,rfl⟩,rfl⟩
    · intro hz
      obtain ⟨a,ha,b,⟨v,rfl⟩,rfl⟩ := Submodule.mem_sup.1 hz
      exact ⟨(⟨a,ha⟩,v),rfl⟩
  have h := (LinearMap.ker L).finrank_quotient_add_finrank
  rw [L.quotKerEquivRange.finrank_eq,hR,Module.finrank_prod] at h
  have hd : finrank ℝ D≤finrank ℝ ↥(D ⊔ LinearMap.range f) :=
    Submodule.finrank_mono le_sup_left
  exact ⟨hd,by omega⟩


/- Paper: Lemma 250 "Algebra of distinctions" (Section 3.2). -/
/-- Adding the constant and taking the linear span does not change the
    unital algebra generated by the coordinates. -/
theorem fiberAlgebra_eq_affineAdjoin {O J : Type*} [Finite O] (x : O → J → ℝ) :
    fiberAlgebra x = Algebra.adjoin ℝ (affineSpace x : Set (O → ℝ)) := by
  rw [fiberAlgebra_eq_adjoin]
  apply le_antisymm
  · apply Algebra.adjoin_le
    intro f hf
    exact Algebra.subset_adjoin (Submodule.subset_span (Or.inl hf))
  · apply Algebra.adjoin_le
    let A := Algebra.adjoin ℝ (coordinates x)
    have h : affineSpace x ≤ A.toSubmodule := by
      apply Submodule.span_le.2
      intro f hf
      rcases hf with hc|h1
      · exact Algebra.subset_adjoin hc
      · have he : f=1 := h1
        rw [he]
        exact A.one_mem
    exact h

end
end LTIntRelease.LTInt.P03
