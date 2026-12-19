/- Invariants and the geometry of representations. -/
/- Invariants and the geometry of representations. -/
/- Invariants and the geometry of representations. -/
import LTIntRelease.Chapter02.Core.Observation
import LTIntRelease.Support.LTabs.A08.Core
import LTIntRelease.Support.LTabs.A02.Coordinates

namespace LTIntRelease.LTInt.P02
noncomputable section

section Interface
variable {X U S C : Type*} {A Y : C → Type*}

def responseSetoid (R : U → ∀ c, Y c) : Setoid U where
  r u v := R u = R v
  iseqv := LTIntRelease.LTabs.A08.observation_equivalence R

theorem grounded_iff (H : X → U) (pi : X → S)
    (R : U → ∀ c, Y c) (eta : ∀ c, S → A c) (J : ∀ c, A c → Y c)
    (hJ : ∀ c, Function.Injective (J c))
    (hsep : ∀ s t, (∀ c, eta c s = eta c t) → s = t)
    (hg : ∀ x c, R (H x) c = J c (eta c (pi x))) (x y : X) :
    R (H x) = R (H y) ↔ pi x = pi y := by
  constructor
  · intro hr
    apply hsep
    intro c
    apply hJ c
    rw [← hg x c, ← hg y c, hr]
  · intro hp
    funext c
    rw [hg x c, hg y c, hp]

theorem grounded_sufficient (H : X → U) (pi : X → S)
    (R : U → ∀ c, Y c) (eta : ∀ c, S → A c) (J : ∀ c, A c → Y c)
    (hJ : ∀ c, Function.Injective (J c))
    (hsep : ∀ s t, (∀ c, eta c s = eta c t) → s = t)
    (hg : ∀ x c, R (H x) c = J c (eta c (pi x))) :
    ∃! f : Set.range H → S, ∀ x, f ⟨H x, ⟨x, rfl⟩⟩ = pi x := by
  apply LTIntRelease.LTabs.A08.factor_on_range H pi
  intro x y h
  exact (grounded_iff H pi R eta J hJ hsep hg x y).1 (congrArg R h)

theorem grounded_quotient (H : X → U) (pi : X → S)
    (R : U → ∀ c, Y c) (eta : ∀ c, S → A c) (J : ∀ c, A c → Y c)
    (hH : Function.Surjective H) (hp : Function.Surjective pi)
    (hJ : ∀ c, Function.Injective (J c))
    (hsep : ∀ s t, (∀ c, eta c s = eta c t) → s = t)
    (hg : ∀ x c, R (H x) c = J c (eta c (pi x))) :
    ∃ e : Quotient (responseSetoid R) ≃ S,
      ∀ x, e (Quotient.mk _ (H x)) = pi x := by
  classical
  let rep : U → X := fun u => Classical.choose (hH u)
  have hr (u : U) : H (rep u) = u := Classical.choose_spec (hH u)
  have equivRep (u v : U) : R u = R v ↔ pi (rep u) = pi (rep v) := by
    simpa only [hr] using grounded_iff H pi R eta J hJ hsep hg (rep u) (rep v)
  let f : Quotient (responseSetoid R) → S :=
    Quotient.lift (fun u => pi (rep u)) (fun u v huv => (equivRep u v).1 huv)
  have hf (u : U) : f (Quotient.mk _ u) = pi (rep u) := rfl
  have hx (x : X) : f (Quotient.mk _ (H x)) = pi x := by
    rw [hf]
    apply (grounded_iff H pi R eta J hJ hsep hg (rep (H x)) x).1
    rw [hr]
  have hi : Function.Injective f := by
    intro a b
    refine Quotient.inductionOn₂ a b ?_
    intro u v huv
    apply Quotient.sound
    exact (equivRep u v).2 (by simpa only [hf] using huv)
  have hs : Function.Surjective f := by
    intro s
    obtain ⟨x, rfl⟩ := hp s
    exact ⟨Quotient.mk _ (H x), hx x⟩
  exact ⟨Equiv.ofBijective f ⟨hi, hs⟩, hx⟩

theorem constant_not_grounded (H : X → U) (pi : X → S)
    (R : U → ∀ c, Y c) (eta : ∀ c, S → A c) (J : ∀ c, A c → Y c)
    (hJ : ∀ c, Function.Injective (J c))
    (hsep : ∀ s t, (∀ c, eta c s = eta c t) → s = t)
    (x y : X) (hxy : pi x ≠ pi y) (hR : R (H x) = R (H y)) :
    ¬ (∀ x c, R (H x) c = J c (eta c (pi x))) := by
  intro hg
  exact hxy ((grounded_iff H pi R eta J hJ hsep hg x y).1 hR)

end Interface

section Transport
variable {U U' C C' : Type*} {Y : C → Type*} {Y' : C' → Type*}

theorem response_transport (R : U → ∀ c, Y c) (R' : U' → ∀ c', Y' c')
    (T : U ≃ U') (P : C ≃ C') (D : ∀ c, Y c ≃ Y' (P c))
    (h : ∀ u c, R' (T u) (P c) = D c (R u c)) (u v : U) :
    R' (T u) = R' (T v) ↔ R u = R v := by
  constructor
  · intro he
    funext c
    apply (D c).injective
    rw [← h u c, ← h v c, he]
  · intro he
    funext c'
    obtain ⟨c, rfl⟩ := P.surjective c'
    rw [h u c, h v c, he]

theorem grounded_transport {X S : Type*} {A : C → Type*}
    (H : X → U) (pi : X → S)
    (R : U → ∀ c, Y c) (R' : U' → ∀ c', Y' c')
    (T : U ≃ U') (P : C ≃ C') (D : ∀ c, Y c ≃ Y' (P c))
    (eta : ∀ c, S → A c) (J : ∀ c, A c → Y c)
    (h : ∀ u c, R' (T u) (P c) = D c (R u c))
    (hg : ∀ x c, R (H x) c = J c (eta c (pi x))) :
    ∀ x c, R' (T (H x)) (P c) = D c (J c (eta c (pi x))) := by
  intro x c
  rw [h, hg]

end Transport
end
end LTIntRelease.LTInt.P02
