/- Operational factorization and semantic capacity.
In the paper: Sections 4.3, 4.6, 4.8, 5.4.
Related paper statements: Theorem 346, Theorem 416, Theorem 444, Proposition 481. -/
import LTIntRelease.Chapter04.Core.OperationalFactor
import LTIntRelease.Chapter02.Core.Observation

namespace LTIntRelease.LTInt.P03
open LTIntRelease.LTInt.P01
universe u v w

section
variable {Q : Type u} {X : Q → Type v}
variable (S : Signature.{u,v,w} Q X)

-- Only actual compatible tuples are compared. None is undefinedness.
/- Paper: Theorem 416 "Extension of factor systems" (Section 4.6). -/
def restrictedPositiveCongruence
    (C : ∀ (q : Q) (f : S.Op q), Set (∀ i : Fin (S.arity f), X (S.arg f i)))
    (E : ∀ q, Setoid (X q)) : Prop :=
  ∀ q (f : S.Op q) x y,
    x ∈ C q f → y ∈ C q f →
    (∀ i, (E (S.arg f i)).r (x i) (y i)) →
    ∀ a b, S.run f x = some a → S.run f y = some b → (E q).r a b

/- Paper: Theorem 416 "Extension of factor systems" (Section 4.6). -/
def restrictedDefinedness
    (C : ∀ (q : Q) (f : S.Op q), Set (∀ i : Fin (S.arity f), X (S.arg f i)))
    (E : ∀ q, Setoid (X q)) : Prop :=
  ∀ q (f : S.Op q) x y,
    x ∈ C q f → y ∈ C q f →
    (∀ i, (E (S.arg f i)).r (x i) (y i)) →
    (S.run f x).isSome = (S.run f y).isSome

-- Intersection of all positive congruences containing the compulsory pairs.
-- Not an existence assumption about admissible completions.
/- Paper: Theorem 416 "Extension of factor systems" (Section 4.6). -/
def restrictedPositiveClosure
    (C : ∀ (q : Q) (f : S.Op q), Set (∀ i : Fin (S.arity f), X (S.arg f i)))
    (L : ∀ q, Setoid (X q)) (q : Q) : Setoid (X q) where
  r a b := ∀ E : ∀ q, Setoid (X q),
    (∀ q, L q ≤ E q) → restrictedPositiveCongruence S C E → (E q).r a b
  iseqv := ⟨
    fun a E _ _ => (E q).iseqv.refl a,
    fun hab E hL hE => (E q).iseqv.symm (hab E hL hE),
    fun hab hbc E hL hE => (E q).iseqv.trans (hab E hL hE) (hbc E hL hE)⟩

variable
  (C : ∀ (q : Q) (f : S.Op q), Set (∀ i : Fin (S.arity f), X (S.arg f i)))
  (L : ∀ q, Setoid (X q))

/- Paper: Theorem 416 "Extension of factor systems" (Section 4.6). -/
theorem restrictedClosure_contains :
    ∀ q, L q ≤ restrictedPositiveClosure S C L q := by
  intro q a b hab E hL hE
  exact hL q hab

/- Paper: Theorem 416 "Extension of factor systems" (Section 4.6). -/
theorem restrictedClosure_positive :
    restrictedPositiveCongruence S C (restrictedPositiveClosure S C L) := by
  intro q f x y hx hy hxy a b ha hb E hL hE
  exact hE q f x y hx hy (fun i => hxy i E hL hE) a b ha hb

/- Paper: Theorem 416 "Extension of factor systems" (Section 4.6). -/
theorem restrictedClosure_least (E : ∀ q, Setoid (X q))
    (hL : ∀ q, L q ≤ E q) (hE : restrictedPositiveCongruence S C E) :
    ∀ q, restrictedPositiveClosure S C L q ≤ E q := by
  intro q a b hab
  exact hab E hL hE

-- F is a list/predicate of forbidden pairs, including distinctions on the
-- old domain and other independently required distinctions.
-- Upper bounds U can encode the target observation kernels.
/- Paper: Theorem 416 "Extension of factor systems" (Section 4.6);
   Theorem 444 "Completeness of the operational system of invariant structures of an abstract causal transformer" (Section 4.8). -/
theorem restrictedClosure_feasible_iff (U : ∀ q, Setoid (X q))
    (F : ∀ q, X q → X q → Prop) :
    (∃ E : ∀ q, Setoid (X q),
      (∀ q, L q ≤ E q) ∧
      restrictedPositiveCongruence S C E ∧
      restrictedDefinedness S C E ∧
      (∀ q, E q ≤ U q) ∧
      (∀ q a b, F q a b → ¬ (E q).r a b)) ↔
    (restrictedDefinedness S C (restrictedPositiveClosure S C L) ∧
      (∀ q, restrictedPositiveClosure S C L q ≤ U q) ∧
      (∀ q a b, F q a b → ¬ (restrictedPositiveClosure S C L q).r a b)) := by
  constructor
  · rintro ⟨E, hL, hE, hd, hU, hF⟩
    have hmin := restrictedClosure_least S C L E hL hE
    refine ⟨?_, fun q => (hmin q).trans (hU q), ?_⟩
    · intro q f x y hx hy hxy
      exact hd q f x y hx hy (fun i => hmin _ (hxy i))
    · intro q a b hab he
      exact hF q a b hab (hmin q he)
  · rintro ⟨hd, hU, hF⟩
    exact ⟨restrictedPositiveClosure S C L, restrictedClosure_contains S C L,
      restrictedClosure_positive S C L, hd, hU, hF⟩

-- Strong congruence on the declared comparison tuples is exactly the
-- conjunction of domain agreement and positive output congruence.
/- Paper: Theorem 346 "Descent of a partial operation" (Section 4.3);
   Theorem 416 "Extension of factor systems" (Section 4.6);
   Proposition 481 "When computational contexts preserve operations" (Section 5.4). -/
theorem restrictedCongruence_iff (E : ∀ q, Setoid (X q)) :
    (restrictedDefinedness S C E ∧ restrictedPositiveCongruence S C E) ↔
    ∀ q (f : S.Op q) x y, x ∈ C q f → y ∈ C q f →
      (∀ i, (E (S.arg f i)).r (x i) (y i)) →
      LiftRel (E q).r (S.run f x) (S.run f y) := by
  constructor
  · rintro ⟨hd,hp⟩ q f x y hx hy he
    cases ha : S.run f x <;> cases hb : S.run f y
    · simp [LiftRel]
    · have h := hd q f x y hx hy he
      simp [ha,hb] at h
    · have h := hd q f x y hx hy he
      simp [ha,hb] at h
    · exact hp q f x y hx hy he _ _ ha hb
  · intro h
    constructor
    · intro q f x y hx hy he
      have hh := h q f x y hx hy he
      cases ha : S.run f x <;> cases hb : S.run f y <;>
        simp [ha,hb,LiftRel] at hh ⊢
    · intro q f x y hx hy he a b ha hb
      have hh := h q f x y hx hy he
      simpa [ha,hb,LiftRel] using hh

end

end LTIntRelease.LTInt.P03
