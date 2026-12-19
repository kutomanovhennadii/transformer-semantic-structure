/- Language and semantic patterns.
Related numbered paper statements: 73, 74, 98, 209. -/
import Mathlib

namespace LTIntRelease.LTInt.P01

universe u v w z

def relComp {A : Type u} {B : Type v} {C : Type w}
    (R : A → B → Prop) (S : B → C → Prop) : A → C → Prop :=
  fun a c => ∃ b, R a b ∧ S b c

/- Paper statement 98 (full). -/
theorem relComp_intro {A : Type u} {B : Type v} {C : Type w}
    {R : A → B → Prop} {S : B → C → Prop} {a : A} {b : B} {c : C}
    (hR : R a b) (hS : S b c) : relComp R S a c :=
  ⟨b,hR,hS⟩

/- Paper statement 98 (full). -/
theorem relComp_assoc {A : Type u} {B : Type v} {C : Type w}
    {D : Type z} (R : A → B → Prop) (S : B → C → Prop) (T : C → D → Prop) :
    relComp (relComp R S) T = relComp R (relComp S T) := by
  funext a d
  apply propext
  constructor
  · rintro ⟨c,⟨b,hr,hs⟩,ht⟩
    exact ⟨b,hr,c,hs,ht⟩
  · rintro ⟨b,hr,c,hs,ht⟩
    exact ⟨c,⟨b,hr,hs⟩,ht⟩

variable {V : Type u} (A : V → Type v)

def Assignment (S : Set V) := ∀ v : S, A v.val

def restrict {S T : Set V} (h : T ⊆ S) (x : Assignment A S) :
    Assignment A T := fun v => x ⟨v.val,h v.property⟩

def project {S T : Set V} (h : T ⊆ S) (R : Set (Assignment A S)) :
    Set (Assignment A T) := {y | ∃ x ∈ R, restrict A h x = y}

def UnionScope {I : Type w} (scope : I → Set V) : Set V :=
  {v | ∃ i, v ∈ scope i}

def Interface {I : Type w} (scope : I → Set V) (O : Set V) (i : I) : Set V :=
  {v | v ∈ scope i ∧ (v ∈ O ∨ ∃ j, j ≠ i ∧ v ∈ scope j)}

theorem interface_subset {I : Type w} (scope : I → Set V) (O : Set V) (i : I) :
    Interface scope O i ⊆ scope i := fun _ hv => hv.1

def Compatible {I : Type w} (scope : I → Set V)
    (x : ∀ i, Assignment A (scope i)) : Prop :=
  ∀ i j v (hi : v ∈ scope i) (hj : v ∈ scope j), x i ⟨v,hi⟩ = x j ⟨v,hj⟩

def MatchesOutput {I : Type w} (scope : I → Set V) {O : Set V}
    (x : ∀ i, Assignment A (scope i)) (y : Assignment A O) : Prop :=
  ∀ i v (hi : v ∈ scope i) (ho : v ∈ O), x i ⟨v,hi⟩ = y ⟨v,ho⟩

def joinOut {I : Type w} (scope : I → Set V)
    (R : ∀ i, Set (Assignment A (scope i))) (O : Set V) : Set (Assignment A O) :=
  {y | ∃ x : ∀ i, Assignment A (scope i),
    (∀ i, x i ∈ R i) ∧ Compatible A scope x ∧ MatchesOutput A scope x y}

-- Exact equivalence to a single global assignment on the union; no values
-- outside the union and no nonemptiness assumption for unrelated types.

/- Paper statement 73 (full). -/
theorem joinOut_global_iff {I : Type w} (scope : I → Set V)
    (R : ∀ i, Set (Assignment A (scope i))) {O : Set V}
    (hO : O ⊆ UnionScope scope) (y : Assignment A O) :
    y ∈ joinOut A scope R O ↔
      ∃ x : Assignment A (UnionScope scope),
        (∀ i, restrict A (show scope i ⊆ UnionScope scope from
          fun v hv => ⟨i,hv⟩) x ∈ R i) ∧ restrict A hO x = y := by
  classical
  constructor
  · rintro ⟨x,hR,hC,hY⟩
    let g : Assignment A (UnionScope scope) := fun v =>
      x (Classical.choose v.property) ⟨v.val,Classical.choose_spec v.property⟩
    refine ⟨g,?_,?_⟩
    · intro i
      have he : restrict A (show scope i ⊆ UnionScope scope from
          fun v hv => ⟨i,hv⟩) g = x i := by
        funext v
        exact hC _ i v.val _ v.property
      rw [he]
      exact hR i
    · funext v
      exact hY _ v.val _ v.property
  · rintro ⟨g,hR,hY⟩
    let x : ∀ i, Assignment A (scope i) := fun i =>
      restrict A (show scope i ⊆ UnionScope scope from fun v hv => ⟨i,hv⟩) g
    refine ⟨x,hR,?_,?_⟩
    · intro i j v hi hj
      rfl
    · intro i v hi ho
      exact congrFun hY ⟨v,ho⟩

/- Paper statements 73 (full), 74 (full), 209 (partial). -/
theorem project_join_interfaces {I : Type w} (scope : I → Set V)
    (R : ∀ i, Set (Assignment A (scope i))) (O : Set V) :
    joinOut A scope R O =
      joinOut A (Interface scope O)
        (fun i => project A (interface_subset scope O i) (R i)) O := by
  classical
  ext y
  constructor
  · rintro ⟨x,hR,hC,hY⟩
    let z : ∀ i, Assignment A (Interface scope O i) :=
      fun i => restrict A (interface_subset scope O i) (x i)
    refine ⟨z,fun i => ⟨x i,hR i,rfl⟩,?_,?_⟩
    · intro i j v hi hj
      exact hC i j v hi.1 hj.1
    · intro i v hi ho
      exact hY i v hi.1 ho
  · rintro ⟨z,hZ,hC,hY⟩
    let x : ∀ i, Assignment A (scope i) := fun i => Classical.choose (hZ i)
    have hR : ∀ i, x i ∈ R i := fun i => (Classical.choose_spec (hZ i)).1
    have hx : ∀ i, restrict A (interface_subset scope O i) (x i) = z i :=
      fun i => (Classical.choose_spec (hZ i)).2
    refine ⟨x,hR,?_,?_⟩
    · intro i j v hi hj
      by_cases he : i = j
      · subst j
        rfl
      · have hi' : v ∈ Interface scope O i := ⟨hi,Or.inr ⟨j,Ne.symm he,hj⟩⟩
        have hj' : v ∈ Interface scope O j := ⟨hj,Or.inr ⟨i,he,hi⟩⟩
        calc
          x i ⟨v,hi⟩ = z i ⟨v,hi'⟩ := congrFun (hx i) ⟨v,hi'⟩
          _ = z j ⟨v,hj'⟩ := hC i j v hi' hj'
          _ = x j ⟨v,hj⟩ := (congrFun (hx j) ⟨v,hj'⟩).symm
    · intro i v hi ho
      have hi' : v ∈ Interface scope O i := ⟨hi,Or.inl ho⟩
      exact (congrFun (hx i) ⟨v,hi'⟩).trans (hY i v hi' ho)

/- Paper statement 74 (full). -/
theorem interface_context_invariant {X Y : Type*} {P Q : Set X}
    (h : P = Q) (R : X → Y → Prop) :
    {y | ∃ x ∈ P, R x y} = {y | ∃ x ∈ Q, R x y} := by
  rw [h]

/- Paper statement 74 (full). -/
theorem interface_test_complete {X : Type*} (P Q : Set X) :
    (∀ u : X, (∃ x ∈ P, x = u) ↔ (∃ x ∈ Q, x = u)) ↔ P = Q := by
  constructor
  · intro h
    ext u
    constructor
    · intro hu
      rcases (h u).mp ⟨u,hu,rfl⟩ with ⟨x,hx,rfl⟩
      exact hx
    · intro hu
      rcases (h u).mpr ⟨u,hu,rfl⟩ with ⟨x,hx,rfl⟩
      exact hx
  · intro h
    subst Q
    intro u
    rfl

/- Paper statement 74 (full). -/
theorem repeated_encapsulation {X : Type*} (R : Nat → Set X) (n : Nat)
    (h : ∀ i < n, R i = R (i+1)) : R 0 = R n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    exact (ih (fun i hi => h i (by omega))).trans (h n (by omega))

end LTIntRelease.LTInt.P01

