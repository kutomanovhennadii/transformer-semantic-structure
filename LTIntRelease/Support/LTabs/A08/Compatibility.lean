/- Shared formal support for the paper results.
In the paper: Section 1.3.
Related paper statements: Theorem 35. -/
import LTIntRelease.Support.LTabs.A08.Core

namespace LTIntRelease.LTabs.A08
section Interfaces
variable {A B C P : Type*}

/- Paper: Theorem 35 "Compatible action on a computation" (Section 1.3). -/
def Compatible (M : P → A → B) (g : P ≃ P)
    (L : A ≃ A) (R : B ≃ B) : Prop :=
  ∀ p x, M (g p) (L x) = R (M p x)

theorem compatible_id (M : P → A → B) :
    Compatible M (Equiv.refl P) (Equiv.refl A) (Equiv.refl B) := fun _ _ => rfl

theorem compatible_trans (M : P → A → B) (g h : P ≃ P)
    (L L' : A ≃ A) (R R' : B ≃ B)
    (hg : Compatible M g L R) (hh : Compatible M h L' R') :
    Compatible M (g.trans h) (L.trans L') (R.trans R') := by
  intro p x
  change M (h (g p)) (L' (L x)) = R' (R (M p x))
  rw [hh, hg]

theorem compatible_inverse (M : P → A → B) (g : P ≃ P)
    (L : A ≃ A) (R : B ≃ B) (hg : Compatible M g L R) :
    Compatible M g.symm L.symm R.symm := by
  intro p x
  apply R.injective
  simpa using (hg (g.symm p) (L.symm x)).symm

/- Paper: Theorem 35 "Compatible action on a computation" (Section 1.3). -/
theorem compatible_chain (M : P → A → B) (N : P → B → C)
    (g : P ≃ P) (L : A ≃ A) (R : B ≃ B) (T : C ≃ C)
    (hm : Compatible M g L R) (hn : Compatible N g R T) :
    Compatible (fun p x => N p (M p x)) g L T := by
  intro p x
  change N (g p) (M (g p) (L x)) = T (N p (M p x))
  rw [hm, hn]

/- Paper: Theorem 35 "Compatible action on a computation" (Section 1.3). -/
theorem compatible_pair {D : Type*} (M : P → A → B) (N : P → A → D)
    (g : P ≃ P) (L : A ≃ A) (R : B ≃ B) (T : D ≃ D)
    (hm : Compatible M g L R) (hn : Compatible N g L T) :
    Compatible (fun p x => (M p x, N p x)) g L (Equiv.prodCongr R T) := by
  intro p x
  exact Prod.ext (hm p x) (hn p x)

theorem boundary_fixed (M : P → A → B) (g : P ≃ P)
    (h : Compatible M g (Equiv.refl A) (Equiv.refl B)) (x : A) :
    Preserves (fun p => M p x) g := fun p => h p x

/- Paper: Theorem 35 "Compatible action on a computation" (Section 1.3). -/
def runTyped {X : ℕ → Type*} (M : ∀ n, P → X n → X (n+1))
    (p : P) (x : X 0) : ∀ n, X n
  | 0 => x
  | n+1 => M n p (runTyped M p x n)

/- Paper: Theorem 35 "Compatible action on a computation" (Section 1.3). -/
theorem runTyped_compatible {X : ℕ → Type*}
    (M : ∀ n, P → X n → X (n+1)) (g : P ≃ P)
    (L : ∀ n, X n ≃ X n)
    (h : ∀ n p x, M n (g p) (L n x) = L (n+1) (M n p x))
    (p : P) (x : X 0) (n : ℕ) :
    runTyped M (g p) (L 0 x) n = L n (runTyped M p x n) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [runTyped, ih, h]

end Interfaces

section Storage
variable {P S : Type*}

def SlotCompatible (s : P → S) (U : S ≃ S) : Prop :=
  ∀ z, z ∈ Set.range s ↔ U z ∈ Set.range s

theorem slots_trans (s : P → S) (U V : S ≃ S)
    (hu : SlotCompatible s U) (hv : SlotCompatible s V) :
    SlotCompatible s (U.trans V) := fun z => (hu z).trans (hv (U z))

theorem slots_inverse (s : P → S) (U : S ≃ S)
    (hu : SlotCompatible s U) : SlotCompatible s U.symm := by
  intro z
  simpa using (hu (U.symm z)).symm

theorem slots_unique_lift (s : P → S) (hs : Function.Injective s)
    (U : S ≃ S) (hu : SlotCompatible s U) :
    ∃! g : P ≃ P, ∀ p, s (g p) = U (s p) := by
  classical
  have h : ∀ p : P, ∃ q : P, s q = U (s p) := fun p => (hu (s p)).1 ⟨p, rfl⟩
  let f : P → P := fun p => Classical.choose (h p)
  have hf : ∀ p, s (f p) = U (s p) := fun p => Classical.choose_spec (h p)
  have hi : Function.Injective f := by
    intro p q he
    apply hs
    apply U.injective
    rw [← hf p, ← hf q, he]
  have hj : Function.Surjective f := by
    intro q
    obtain ⟨p, hp⟩ := (hu (U.symm (s q))).2 (by simp)
    refine ⟨p, hs ?_⟩
    rw [hf, hp, Equiv.apply_symm_apply]
  let g := Equiv.ofBijective f ⟨hi, hj⟩
  refine ⟨g, hf, ?_⟩
  intro k hk
  apply Equiv.ext
  intro p
  exact hs ((hk p).trans (hf p).symm)

end Storage
end LTIntRelease.LTabs.A08
