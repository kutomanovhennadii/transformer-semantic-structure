/- Shared formal support for the paper results. -/
import LTIntRelease.Support.LTabs.A09.Configurations
import Mathlib.GroupTheory.GroupAction.Quotient

namespace LTIntRelease.LTabs.A09
open scoped BigOperators

section Orbits
variable {G X V : Type*} [Group G] [MulAction G X]

/-- An observable descends only for an action preserving that observable. -/
def orbitObservation (v : X → V) (hv : ∀ (g : G) x, v (g • x) = v x) :
    Quotient (MulAction.orbitRel G X) → V :=
  Quotient.lift v (by
    intro x y h
    change x ∈ MulAction.orbit G y at h
    obtain ⟨g,hg⟩ := h
    rw [← hg,hv])

theorem orbitObservation_mk (v : X → V)
    (hv : ∀ (g : G) x, v (g • x) = v x) (x : X) :
    orbitObservation v hv (Quotient.mk _ x) = v x := rfl

/-- Burnside on the finite effective group acting on the admissible fiber. -/
theorem burnside_count [Fintype G] [∀ g : G, Fintype (MulAction.fixedBy X g)]
    [Fintype (Quotient (MulAction.orbitRel G X))] :
    (∑ g : G, Fintype.card (MulAction.fixedBy X g)) =
      Fintype.card (Quotient (MulAction.orbitRel G X)) * Fintype.card G :=
  MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group G X

theorem orbit_predicate (v : X → V) (hv : ∀ (g : G) x, v (g • x)=v x)
    (Q : V → Prop) (g : G) (x : X) : Q (v (g • x)) ↔ Q (v x) := by rw [hv]

def actionPerm (g : G) : Equiv.Perm X where
  toFun x := g • x
  invFun x := g⁻¹ • x
  left_inv x := by
    change g⁻¹ • (g • x)=x
    rw [← mul_smul,inv_mul_cancel,one_smul]
  right_inv x := by
    change g • (g⁻¹ • x)=x
    rw [← mul_smul,mul_inv_cancel,one_smul]

def actionHom : G →* Equiv.Perm X where
  toFun := actionPerm
  map_one' := by ext x; exact one_smul G x
  map_mul' g h := by ext x; exact mul_smul g h x

abbrev effectiveGroup := (actionHom (G:=G) (X:=X)).range

theorem effective_orbits (x y : X) :
    (∃ g : G, g • x=y) ↔
      (∃ h : effectiveGroup (G:=G) (X:=X), h.val x=y) := by
  constructor
  · rintro ⟨g,rfl⟩
    exact ⟨⟨actionHom g,⟨g,rfl⟩⟩,rfl⟩
  · rintro ⟨h,hh⟩
    obtain ⟨g,hg⟩ := h.property
    exact ⟨g,by rw [← hg] at hh; exact hh⟩

theorem effective_finite [Finite X] : Finite (effectiveGroup (G:=G) (X:=X)) :=
  inferInstance

theorem effective_invariant (v : X → V) (hv : ∀ (g : G) x,v (g • x)=v x)
    (h : effectiveGroup (G:=G) (X:=X)) (x : X) : v (h.val x)=v x := by
  obtain ⟨g,hg⟩ := h.property
  rw [← hg]
  exact hv g x

def effectiveAction : MulAction (effectiveGroup (G:=G) (X:=X)) X where
  smul g x := g.val x
  one_smul x := rfl
  mul_smul g h x := rfl

theorem effective_orbitRel (x y : X) :
    letI := effectiveAction (G:=G) (X:=X)
    MulAction.orbitRel (effectiveGroup (G:=G) (X:=X)) X x y ↔
      MulAction.orbitRel G X x y := by
  letI := effectiveAction (G:=G) (X:=X)
  change (∃ h : effectiveGroup (G:=G) (X:=X),h.val y=x) ↔
    (∃ g : G,g • y=x)
  exact (effective_orbits y x).symm

theorem effective_burnside [Finite X] :
    let H := effectiveGroup (G:=G) (X:=X)
    letI := effectiveAction (G:=G) (X:=X)
    letI : Fintype X := Fintype.ofFinite X
    letI : Fintype H := Fintype.ofFinite H
    letI : ∀ h : H,Fintype (MulAction.fixedBy X h) :=
      fun _ => Fintype.ofFinite _
    letI : Fintype (Quotient (MulAction.orbitRel H X)) := Fintype.ofFinite _
    (∑ h : H,Fintype.card (MulAction.fixedBy X h)) =
      Fintype.card (Quotient (MulAction.orbitRel H X))*Fintype.card H := by
  classical
  let H := effectiveGroup (G:=G) (X:=X)
  letI := effectiveAction (G:=G) (X:=X)
  letI : Fintype X := Fintype.ofFinite X
  letI : Fintype H := Fintype.ofFinite H
  letI : ∀ h : H,Fintype (MulAction.fixedBy X h) := fun _ => Fintype.ofFinite _
  letI : Fintype (Quotient (MulAction.orbitRel H X)) := Fintype.ofFinite _
  exact burnside_count (G:=H) (X:=X)

theorem trivial_orbit (h : ∀ (g : G) (x : X),g • x=x) (x y : X) :
    MulAction.orbitRel G X x y ↔ x=y := by
  change (∃ g : G,g • y=x) ↔ x=y
  constructor
  · rintro ⟨g,hg⟩
    rw [h] at hg
    exact hg.symm
  · intro he
    exact ⟨1,by rw [one_smul,he]⟩

theorem burnside_average [Fintype G] [∀ g : G,Fintype (MulAction.fixedBy X g)]
    [Fintype (Quotient (MulAction.orbitRel G X))] :
    (∑ g : G,(Fintype.card (MulAction.fixedBy X g):ℝ))/(Fintype.card G:ℝ) =
      (Fintype.card (Quotient (MulAction.orbitRel G X)):ℝ) := by
  have hn : 0 < Fintype.card G := Fintype.card_pos
  have hp : (Fintype.card G:ℝ)≠0 := by exact_mod_cast Nat.ne_of_gt hn
  apply (div_eq_iff hp).2
  exact_mod_cast (burnside_count (G:=G) (X:=X))

/-- Group masses may be arbitrary; only the observable is constant on fibers. -/
theorem aggregate_mass {Q : Type*} [Fintype X] [Fintype Q] [DecidableEq Q]
    (q : X → Q) (w : X → ℝ) (v : Q → ℝ) :
    (∑ x : X,w x*v (q x)) =
      ∑ a : Q,(∑ x ∈ Finset.univ.filter (fun x => q x=a),w x)*v a := by
  classical
  symm
  calc
    _ = ∑ a : Q, ∑ x ∈ Finset.univ.filter (fun x => q x=a),w x*v (q x) := by
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro x hx
      rw [(Finset.mem_filter.mp hx).2]
    _ = _ := Finset.sum_fiberwise Finset.univ q (fun x => w x*v (q x))

end Orbits

section ConfigurationAction
variable {G E : Type*} [Group G]

def configAction (π : G →* Equiv.Perm E) (D : Set (Finset E)) (k : ℕ)
    (hD : ∀ g S,configEquiv (π g) S ∈ D ↔ S ∈ D) :
    MulAction G {S : Finset E // S ∈ D ∧ S.card=k} where
  smul g S := cardFiberEquiv (π g) D D (hD g) k S
  one_smul S := by
    apply Subtype.ext
    change configEquiv (π 1) S.1=S.1
    rw [map_one]
    classical
    ext i
    simp [configEquiv,Finset.mem_map_equiv]
  mul_smul g h S := by
    apply Subtype.ext
    change configEquiv (π (g*h)) S.1=configEquiv (π g) (configEquiv (π h) S.1)
    rw [map_mul]
    classical
    ext i
    simp [configEquiv,Finset.mem_map_equiv,Equiv.Perm.mul_apply]
    exact Iff.rfl

theorem config_orbit_constant {V : Type*} (π : G →* Equiv.Perm E)
    (D : Set (Finset E)) (k : ℕ)
    (hD : ∀ g S,configEquiv (π g) S ∈ D ↔ S ∈ D)
    (v : {S : Finset E // S ∈ D ∧ S.card=k} → V)
    (hv : ∀ g S,v (cardFiberEquiv (π g) D D (hD g) k S)=v S) :
    letI := configAction π D k hD
    ∀ S T : {S : Finset E // S ∈ D ∧ S.card=k},
      MulAction.orbitRel G _ S T → v S=v T := by
  letI := configAction π D k hD
  intro S T h
  change ∃ g : G,g • T=S at h
  obtain ⟨g,rfl⟩ := h
  exact hv g T

/-- A simultaneous relabeling implies within-model invariance only at a stabilizer. -/
theorem stabilizer_observation {M P V : Type*}
    (model : M → P → Finset E → V) (π : E ≃ E) (a : M → M) (b : P → P)
    (h : ∀ m p S,model (a m) (b p) (configEquiv π S)=model m p S)
    (m : M) (p : P) (hm : a m=m) (hp : b p=p) (S : Finset E) :
    model m p (configEquiv π S)=model m p S := by
  simpa only [hm,hp] using h m p S

end ConfigurationAction
end LTIntRelease.LTabs.A09
