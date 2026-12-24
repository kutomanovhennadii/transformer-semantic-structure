/- Operational factorization and semantic capacity.
In the paper: Sections 4.2, 4.6.
Related paper statements: Theorem 337, Theorem 343, Theorem 416. -/
import LTIntRelease.Chapter04.Core.OperationalFactor

namespace LTIntRelease.LTInt.P03
noncomputable section

-- Relation on the extended domain: direct reader fiber, or a bridge
-- via an old equivalence class. Old points carry their actual subtype.
/- Paper: Theorem 416 "Extension of factor systems" (Section 4.6). -/
def operationalExtensionSetoid {O : Type*} (D : Set O) (R : Setoid O)
    (J : Setoid D)
    (hOld : ∀ a b : D, R.r a.val b.val → J.r a b) : Setoid O where
  r x y := R.r x y ∨
    ∃ a b : D, R.r x a.val ∧ J.r a b ∧ R.r b.val y
  iseqv := by
    constructor
    · intro x
      exact Or.inl (R.iseqv.refl x)
    · intro x y h
      rcases h with h | ⟨a,b,hxa,hab,hby⟩
      · exact Or.inl (R.iseqv.symm h)
      · exact Or.inr ⟨b,a,R.iseqv.symm hby,J.iseqv.symm hab,R.iseqv.symm hxa⟩
    · intro x y z hxy hyz
      rcases hxy with h | ⟨a,b,hxa,hab,hby⟩
      · rcases hyz with h' | ⟨c,d,hyc,hcd,hdz⟩
        · exact Or.inl (R.iseqv.trans h h')
        · exact Or.inr ⟨c,d,R.iseqv.trans h hyc,hcd,hdz⟩
      · rcases hyz with h' | ⟨c,d,hyc,hcd,hdz⟩
        · exact Or.inr ⟨a,b,hxa,hab,R.iseqv.trans hby h'⟩
        · have hbc : J.r b c := hOld b c (R.iseqv.trans hby hyc)
          exact Or.inr ⟨a,d,hxa,J.iseqv.trans (J.iseqv.trans hab hbc) hcd,hdz⟩

/- Paper: Theorem 416 "Extension of factor systems" (Section 4.6). -/
theorem operationalExtension_old {O : Type*} (D : Set O) (R : Setoid O)
    (J : Setoid D) (hOld : ∀ a b : D, R.r a.val b.val → J.r a b)
    (a b : D) :
    (operationalExtensionSetoid D R J hOld).r a.val b.val ↔ J.r a b := by
  constructor
  · intro h
    rcases h with h | ⟨c,d,hac,hcd,hdb⟩
    · exact hOld a b h
    · exact J.iseqv.trans (J.iseqv.trans (hOld a c hac) hcd) (hOld d b hdb)
  · intro h
    exact Or.inr ⟨a,b,R.iseqv.refl a.val,h,R.iseqv.refl b.val⟩

/- Paper: Theorem 416 "Extension of factor systems" (Section 4.6). -/
theorem operationalExtension_least {O : Type*} (D : Set O) (R : Setoid O)
    (J : Setoid D) (hOld : ∀ a b : D, R.r a.val b.val → J.r a b)
    (E : Setoid O) (hR : R ≤ E)
    (hJ : ∀ a b : D, J.r a b → E.r a.val b.val) :
    operationalExtensionSetoid D R J hOld ≤ E := by
  intro x y h
  rcases h with h | ⟨a,b,hxa,hab,hby⟩
  · exact hR h
  · exact E.iseqv.trans (E.iseqv.trans (hR hxa) (hJ a b hab)) (hR hby)

-- Exact iff with independent prescribed target P and old J restriction.
/- Paper: Theorem 416 "Extension of factor systems" (Section 4.6). -/
theorem operationalExtension_iff {O : Type*} (D : Set O) (R P : Setoid O)
    (J : Setoid D) :
    (∃ E : Setoid O, R ≤ E ∧ E ≤ P ∧
      ∀ a b : D, E.r a.val b.val ↔ J.r a b) ↔
    (R ≤ P) ∧
    (∀ a b : D, R.r a.val b.val → J.r a b) ∧
    (∀ a b : D, J.r a b → P.r a.val b.val) := by
  constructor
  · rintro ⟨E,hR,hP,hJ⟩
    exact ⟨hR.trans hP,
      fun a b h => (hJ a b).1 (hR h),
      fun a b h => hP ((hJ a b).2 h)⟩
  · rintro ⟨hRP,hOld,hJP⟩
    refine ⟨operationalExtensionSetoid D R J hOld,?_,?_,
      operationalExtension_old D R J hOld⟩
    · intro x y h
      exact Or.inl h
    · exact operationalExtension_least D R J hOld P hRP hJP

-- Vector directions along which ALL multiples are unobservable.
-- This is a submodule for any function, without continuity.
def operationalTranslationSpace {V Y : Type*} [AddCommGroup V] [Module ℝ V]
    (f : V → Y) : Submodule ℝ V where
  carrier := {v | ∀ (t : ℝ) (x : V), f (x+t • v) = f x}
  zero_mem' := by intro t x; simp
  add_mem' := by
    intro u v hu hv t x
    rw [smul_add, ← add_assoc, hv t (x+t • u), hu t x]
  smul_mem' := by
    intro a v hv t x
    rw [smul_smul]
    exact hv (t*a) x

-- Full vector-space theorem; using identity plus all transformed invisible
-- directions avoids assuming that the index type itself is a group.
/- Paper: Theorem 337 "Orbit factor of an actual reading" (Section 4.2);
   Theorem 343 "Classification of accessible invariant structures" (Section 4.2). -/
theorem operationalSaturation_iff {V W Y G : Type*}
    [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    (A : V →ₗ[ℝ] W) (C : G → V ≃ₗ[ℝ] V) (b : G → V) (f : V → Y)
    (hf : ∀ g x, f (C g x + b g) = f x) :
    (∀ x y, A x = A y → f x = f y) ↔
      LinearMap.ker A ⊔ Submodule.span ℝ
        {z : V | ∃ g n, n ∈ LinearMap.ker A ∧ z = C g n}
      ≤ operationalTranslationSpace f := by
  constructor
  · intro h
    have hN : LinearMap.ker A ≤ operationalTranslationSpace f := by
      intro n hn t x
      apply h
      change A n = 0 at hn
      simp [map_add,map_smul,hn]
    apply sup_le hN
    apply Submodule.span_le.2
    rintro z ⟨g,n,hn,rfl⟩
    intro t x
    let y := (C g).symm (x-b g)
    have hy : C g y + b g = x := by
      simp [y,sub_add_cancel]
    have hy' : C g (y+t • n) + b g = x+t • C g n := by
      rw [map_add,map_smul,← hy]
      abel
    rw [← hy', hf, ← hy, hf]
    exact hN hn t y
  · intro h x y hxy
    have hn : x-y ∈ LinearMap.ker A := by
      change A (x-y) = 0
      rw [map_sub,hxy,sub_self]
    have hN : LinearMap.ker A ≤ operationalTranslationSpace f := le_trans le_sup_left h
    have ht : x-y ∈ operationalTranslationSpace f := hN hn
    have e := ht 1 y
    have he : y + (1 : ℝ) • (x-y) = x := by
      rw [one_smul]
      abel
    rw [he] at e
    exact e

end
end LTIntRelease.LTInt.P03
