/- Operational factorization and semantic capacity.
In the paper: Sections 3.2, 3.3, 3.4, 3.6, 4.1, 4.2, 4.3, 4.4, 4.5, 4.6, 5.4, 5.8.
Related paper statements: Definition 244, Lemma 251, Lemma 254, Definition 257, Definition 292,
  Theorem 293, Proposition 294, Corollary 295, Definition 307, Theorem 312, Theorem 315,
  Proposition 317, Theorem 323, Theorem 347, Proposition 364, Theorem 368, Theorem 376,
  Definition 396, Theorem 399, Theorem 418, Proposition 481, Corollary 535. -/
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Tactic

namespace LTIntRelease.LTInt.P03
noncomputable section

/- Paper: Definition 244 "Function spaces and the distinguishability relation" (Section 3.2);
   Definition 307 "Observation factor" (Section 4.1). -/
def SameFibers {O X Y : Type*} (x : O → X) (y : O → Y) : Prop :=
  ∀ a b, x a = x b ↔ y a = y b

/- Paper: Lemma 251 "Completeness of the invariant of reached bijections" (Section 3.2);
   Theorem 312 "Common factor" (Section 4.1);
   Proposition 317 "Canonicity under compatibility with the graph" (Section 4.1);
   Proposition 481 "When computational contexts preserve operations" (Section 5.4). -/
theorem rangeEquiv_iff {O X Y : Type*} (x : O → X) (y : O → Y) :
    SameFibers x y ↔ ∃ e : Set.range x ≃ Set.range y,
      ∀ a, e ⟨x a, ⟨a,rfl⟩⟩ = ⟨y a, ⟨a,rfl⟩⟩ := by
  constructor
  · intro h
    classical
    let pick (z : Set.range x) : O := Classical.choose z.property
    have hp (z : Set.range x) : x (pick z) = z.val := Classical.choose_spec z.property
    let f (z : Set.range x) : Set.range y := ⟨y (pick z), ⟨pick z,rfl⟩⟩
    have hf (a : O) : f ⟨x a,⟨a,rfl⟩⟩ = ⟨y a,⟨a,rfl⟩⟩ := by
      apply Subtype.ext
      exact (h _ _).1 (hp _)
    have hi : Function.Injective f := by
      intro u v huv
      apply Subtype.ext
      rw [← hp u, ← hp v]
      exact (h _ _).2 (congrArg Subtype.val huv)
    have hs : Function.Surjective f := by
      intro v
      obtain ⟨a,ha⟩ := v.property
      refine ⟨⟨x a,⟨a,rfl⟩⟩,?_⟩
      rw [hf]
      exact Subtype.ext ha
    exact ⟨Equiv.ofBijective f ⟨hi,hs⟩,hf⟩
  · rintro ⟨e,he⟩ a b
    constructor
    · intro h
      have h' : (⟨x a,⟨a,rfl⟩⟩ : Set.range x) = ⟨x b,⟨b,rfl⟩⟩ := Subtype.ext h
      have he' := congrArg e h'
      rw [he a,he b] at he'
      exact congrArg Subtype.val he'
    · intro h
      have h' : (⟨y a,⟨a,rfl⟩⟩ : Set.range y) = ⟨y b,⟨b,rfl⟩⟩ := Subtype.ext h
      have he' : e ⟨x a,⟨a,rfl⟩⟩ = e ⟨x b,⟨b,rfl⟩⟩ := by rw [he a,he b]; exact h'
      exact congrArg Subtype.val (e.injective he')

/- Paper: Theorem 347 "Composition and loss of distinctions" (Section 4.3). -/
theorem prefix_agreement {O X X' Y Y' : Type*}
    (x : O → X) (y : O → Y) (p : X → X') (q : Y → Y')
    (c : X → Y) (c' : X' → Y')
    (h : ∀ a, c (x a) = y a)
    (h' : ∀ a, c' (p (x a)) = q (y a)) :
    ∀ z ∈ Set.range x, c' (p z) = q (c z) := by
  rintro z ⟨a,rfl⟩
  rw [h a,h' a]

/- Paper: Lemma 254 "Alignment of the reading" (Section 3.3);
   Proposition 317 "Canonicity under compatibility with the graph" (Section 4.1);
   Corollary 535 "External criterion" (Section 5.8). -/
theorem reader_iff {O X Y Z : Type*} (x : O → X) (c : X → Y)
    (r : X → Z) (s : Y → Z) :
    (∀ z ∈ Set.range x, s (c z) = r z) ↔
      (∀ a, s (c (x a)) = r (x a)) := by
  constructor
  · intro h a; exact h _ ⟨a,rfl⟩
  · rintro h z ⟨a,rfl⟩; exact h a

/- Paper: Definition 244 "Function spaces and the distinguishability relation" (Section 3.2);
   Definition 292 "Quotient spaces" (Section 3.6);
   Definition 307 "Observation factor" (Section 4.1). -/
def fiberSpace {O X : Type*} (x : O → X) : Submodule ℝ (O → ℝ) where
  carrier := {f | ∀ a b, x a = x b → f a = f b}
  zero_mem' := by intro a b h; rfl
  add_mem' := by intro f g hf hg a b h; exact congrArg₂ (· + ·) (hf a b h) (hg a b h)
  smul_mem' := by intro c f hf a b h; exact congrArg (fun t => c * t) (hf a b h)

/- Paper: Definition 244 "Function spaces and the distinguishability relation" (Section 3.2). -/
def coordinates {O J : Type*} (x : O → J → ℝ) : Set (O → ℝ) :=
  Set.range (fun j => fun a => x a j)

/- Paper: Definition 244 "Function spaces and the distinguishability relation" (Section 3.2);
   Definition 257 "Relative affine structure of adjacent boundaries" (Section 3.4);
   Definition 292 "Quotient spaces" (Section 3.6). -/
def affineSpace {O J : Type*} (x : O → J → ℝ) : Submodule ℝ (O → ℝ) :=
  Submodule.span ℝ (coordinates x ∪ {1})

theorem affine_le_fiber_iff {O J Y : Type*} (x : O → J → ℝ) (y : O → Y) :
    affineSpace x ≤ fiberSpace y ↔ ∀ a b, y a = y b → x a = x b := by
  constructor
  · intro h a b hab
    funext j
    have hj : (fun w => x w j) ∈ affineSpace x := Submodule.subset_span (Or.inl ⟨j,rfl⟩)
    exact h hj a b hab
  · intro h
    apply Submodule.span_le.2
    intro f hf
    rcases hf with ⟨j,rfl⟩ | hf
    · intro a b hab; exact congrFun (h a b hab) j
    · have hf' : f = 1 := hf
      subst f
      intro a b hab; rfl

/- Paper: Theorem 312 "Common factor" (Section 4.1);
   Theorem 323 "Joint reading" (Section 4.2);
   Theorem 347 "Composition and loss of distinctions" (Section 4.3). -/
theorem fiber_le_iff {O X Y : Type*} (x : O → X) (y : O → Y) :
    fiberSpace x ≤ fiberSpace y ↔ ∀ a b, y a = y b → x a = x b := by
  classical
  constructor
  · intro h a b hab
    let f : O → ℝ := fun w => if x w = x a then 1 else 0
    have hf : f ∈ fiberSpace x := by
      intro u v huv; simp [f,huv]
    have he := h hf a b hab
    by_contra hn
    simp [f,Ne.symm hn] at he
  · intro h f hf a b hab; exact hf a b (h a b hab)

/- Paper: Lemma 251 "Completeness of the invariant of reached bijections" (Section 3.2);
   Corollary 295 "Limit of a broad bijective comparison" (Section 3.6). -/
theorem fiber_eq_iff {O X Y : Type*} (x : O → X) (y : O → Y) :
    fiberSpace x = fiberSpace y ↔ SameFibers x y := by
  constructor
  · intro h a b
    exact ⟨(fiber_le_iff y x).1 h.ge a b,(fiber_le_iff x y).1 h.le a b⟩
  · intro h
    exact le_antisymm
      ((fiber_le_iff x y).2 fun a b => (h a b).2)
      ((fiber_le_iff y x).2 fun a b => (h a b).1)

theorem affine_le_fiber {O J : Type*} (x : O → J → ℝ) : affineSpace x ≤ fiberSpace x :=
  (affine_le_fiber_iff x x).2 fun _ _ h => h

/- Paper: Proposition 364 "Relative module and sufficiency of evaluation" (Section 4.3);
   Theorem 368 "Formation criterion and transport of the denominator" (Section 4.4);
   Theorem 376 "Overlap and independent accessibility of coordinate supports" (Section 4.4). -/
theorem quotientImage_zero_iff {H : Type*} [AddCommGroup H] [Module ℝ H]
    (B U : Submodule ℝ H) : U.map B.mkQ = ⊥ ↔ U ≤ B := by
  constructor
  · intro h u hu
    have hm : B.mkQ u ∈ U.map B.mkQ := ⟨u,hu,rfl⟩
    rw [h] at hm
    have hz : B.mkQ u = 0 := (Submodule.mem_bot ℝ).1 hm
    have hk : u ∈ LinearMap.ker B.mkQ := hz
    simpa only [Submodule.ker_mkQ] using hk
  · intro h
    apply le_antisymm _ bot_le
    rintro q ⟨u,hu,rfl⟩
    apply (Submodule.mem_bot ℝ).2
    have hk : u ∈ LinearMap.ker B.mkQ := by simpa only [Submodule.ker_mkQ] using h hu
    exact hk

/- Paper: Theorem 293 "Completeness and nontriviality of the quotient spaces" (Section 3.6);
   Proposition 364 "Relative module and sufficiency of evaluation" (Section 4.3);
   Definition 396 "Metric representation of a relative class" (Section 4.5);
   Theorem 418 "Natural remainder and definability of the response" (Section 4.6). -/
theorem quotientImage_complete {H : Type*} [AddCommGroup H] [Module ℝ H]
    (B U V : Submodule ℝ H) (hU : B ≤ U) (hV : B ≤ V) :
    U.map B.mkQ = V.map B.mkQ ↔ U = V := by
  constructor
  · intro h
    have he := congrArg (Submodule.comap B.mkQ) h
    simpa only [Submodule.comap_map_mkQ,sup_eq_right.mpr hU,sup_eq_right.mpr hV] using he
  · intro h; rw [h]

/- Paper: Theorem 293 "Completeness and nontriviality of the quotient spaces" (Section 3.6). -/
theorem relative_zero_iff {O J Y : Type*} (x : O → J → ℝ) (y : O → Y) :
    (affineSpace x).map (fiberSpace y).mkQ = ⊥ ↔
      (fiberSpace x).map (fiberSpace y).mkQ = ⊥ := by
  rw [quotientImage_zero_iff,quotientImage_zero_iff,affine_le_fiber_iff,fiber_le_iff]

/- Paper: Theorem 293 "Completeness and nontriviality of the quotient spaces" (Section 3.6). -/
theorem relative_nonzero_iff {O J Y : Type*} (x : O → J → ℝ) (y : O → Y) :
    (affineSpace x).map (fiberSpace y).mkQ ≠ ⊥ ↔ ∃ a b, y a = y b ∧ x a ≠ x b := by
  classical
  rw [ne_eq,quotientImage_zero_iff,affine_le_fiber_iff]
  push_neg
  rfl

def contrast {O Y : Type*} (y : O → Y) :
    (O → ℝ) →ₗ[ℝ] ({p : O × O // y p.1 = y p.2} → ℝ) where
  toFun f p := f p.val.1 - f p.val.2
  map_add' f g := by funext p; simp <;> ring
  map_smul' c f := by funext p; simp <;> ring

/- Paper: Theorem 293 "Completeness and nontriviality of the quotient spaces" (Section 3.6);
   Proposition 294 "Contrast operator" (Section 3.6);
   Theorem 315 "Finite form of the common factor and selection of a given class" (Section 4.1);
   Theorem 418 "Natural remainder and definability of the response" (Section 4.6). -/
theorem contrast_kernel {O Y : Type*} (y : O → Y) :
    LinearMap.ker (contrast y) = fiberSpace y := by
  ext f
  constructor
  · intro h a b hab
    have hz : contrast y f = 0 := h
    have hp := congrFun hz (⟨(a,b),hab⟩ : {p : O × O // y p.1 = y p.2})
    exact sub_eq_zero.mp hp
  · intro h
    change contrast y f = 0
    funext p
    exact sub_eq_zero.mpr (h _ _ p.property)

/- Paper: Proposition 364 "Relative module and sufficiency of evaluation" (Section 4.3);
   Theorem 376 "Overlap and independent accessibility of coordinate supports" (Section 4.4);
   Definition 396 "Metric representation of a relative class" (Section 4.5);
   Theorem 399 "Stability of the relative space" (Section 4.5). -/
theorem probe_criterion {H T : Type*} [AddCommGroup H] [Module ℝ H]
    [AddCommGroup T] [Module ℝ T] (U W : Submodule ℝ H)
    (e : H →ₗ[ℝ] T) (hUW : U ≤ W) :
    (∀ w ∈ W, e w ∈ U.map e → w ∈ U) ↔ W ⊓ LinearMap.ker e ≤ U := by
  constructor
  · intro h w hw
    exact h w hw.1 (by
      refine ⟨0,U.zero_mem,?_⟩
      rw [map_zero]
      exact hw.2.symm)
  · intro h w hw hwu
    obtain ⟨u,hu,he⟩ := hwu
    have hk : w-u ∈ LinearMap.ker e := by
      change e (w-u) = 0
      rw [map_sub,he,sub_self]
    have hd : w-u ∈ U := h ⟨W.sub_mem hw (hUW hu),hk⟩
    simpa using U.add_mem hd hu

end
end LTIntRelease.LTInt.P03
