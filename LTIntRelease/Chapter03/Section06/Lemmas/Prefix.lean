/- Lemmas for Corollary 295 (Section 3.6, Chapter 3): the state of the prefix computation at the
positions before `i` depends only on the first `i` symbols of the text. -/
import Mathlib
import LTIntRelease.Chapter03.Section06.Lemmas
import LTIntRelease.Chapter01.Section01.Lemmas

namespace LTIntRelease.LTInt.Ch3
open LTIntRelease.LTInt.Ch1
open LTIntRelease.LTabs
noncomputable section
universe u v w

section PrefixDependence
variable {σ : ArchitectureProfile}

/-- Under prefix consistency of the steps and of the input map, the state of the prefix computation at
a position `j < i` of two admissible texts with equal first `i` symbols is the same. -/
theorem prefixComputation_prefix (B : Boundary σ)
    (hstep : PrefixConsistentSteps (E := fun ℓ _ => B.D.LiveSpace ℓ) σ.maxLength B.D.numSteps
      (fun ℓ n => B.D.stepDomain n ℓ) (fun ℓ n => B.D.step n ℓ))
    (hinput : Division.InputPrefixConsistent B.D)
    (a a' : Fin B.n → σ.Token) (ha : σ.Admissible a B.params) (ha' : σ.Admissible a' B.params)
    (i : ℕ) (hi : i ≤ B.n) (hpre : textPrefix i a = textPrefix i a')
    (j : Fin B.n) (hj : j.val < i) :
    B.prefixComputation a j = B.prefixComputation a' j := by
  have hi0 : 0 < i := lt_of_le_of_lt (Nat.zero_le _) hj
  have hcons := A01.group_consistent_finite (E := fun ℓ _ => B.D.LiveSpace ℓ) σ.maxLength
    (fun l n => B.D.step n l) (fun l n => B.D.stepDomain n l) B.ell
    (fun l hl => hstep l (lt_of_lt_of_le hl B.ell_le))
  have hmem : ∀ t : Fin B.n → σ.Token, σ.Admissible t B.params →
      (B.D.inputState t B.params, B.params) ∈
        A01.runDomain (B.D.step B.n) (B.D.stepDomain B.n) B.ell := by
    intro t ht
    have h := (complete_live_boundaries B.D t B.params ht).1
    rw [A01.admissibleComp] at h ⊢
    intro l hl
    exact h l (lt_of_lt_of_le hl B.ell_le)
  have hta : (fun k : Fin i => a (Fin.castLE hi k)) = fun k : Fin i => a' (Fin.castLE hi k) :=
    funext fun k => congrFun hpre ⟨Fin.castLE hi k, k.2⟩
  have key : ∀ t : Fin B.n → σ.Token, σ.Admissible t B.params →
      B.prefixComputation t j = (A01.runOn (fun l => B.D.step i l) B.ell
        (B.D.inputState (fun k : Fin i => t (Fin.castLE hi k)) B.params, B.params)).1
          ⟨j.val, hj⟩ := by
    intro t ht
    have h := congrFun (hcons i B.n hi0 hi B.n_le _ (hmem t ht)).2 ⟨j.val, hj⟩
    exact Eq.trans h (congrArg (fun w => (A01.runOn (fun l => B.D.step i l) B.ell
      (w, B.params)).1 ⟨j.val, hj⟩) (hinput i B.n hi0 hi B.n_le t B.params ht))
  calc B.prefixComputation a j
      = (A01.runOn (fun l => B.D.step i l) B.ell
        (B.D.inputState (fun k : Fin i => a (Fin.castLE hi k)) B.params, B.params)).1
          ⟨j.val, hj⟩ := key a ha
    _ = (A01.runOn (fun l => B.D.step i l) B.ell
        (B.D.inputState (fun k : Fin i => a' (Fin.castLE hi k)) B.params, B.params)).1
          ⟨j.val, hj⟩ := by rw [hta]
    _ = B.prefixComputation a' j := (key a' ha').symm

/-- Corollary 295, item 1 for one boundary: under prefix consistency and injectivity on the prefixes,
the distinguishability relation of the representation is the equality of the first `i` symbols. -/
theorem distinguishability_eq_prefix (B : Boundary σ)
    (hstep : PrefixConsistentSteps (E := fun ℓ _ => B.D.LiveSpace ℓ) σ.maxLength B.D.numSteps
      (fun ℓ n => B.D.stepDomain n ℓ) (fun ℓ n => B.D.step n ℓ))
    (hinput : Division.InputPrefixConsistent B.D) (Ω : B.TextFamily)
    (hinj : ∀ i ≤ B.n, ∀ ω ω' : Ω.Label,
      (B.representation Ω).prefixMap i ω = (B.representation Ω).prefixMap i ω' →
        textPrefix i ω.1 = textPrefix i ω'.1)
    (i : ℕ) (hi : i ≤ B.n) :
    (B.representation Ω).distinguishability i =
      {p | textPrefix i p.1.1 = textPrefix i p.2.1} := by
  ext ⟨ω, ω'⟩
  constructor
  · exact hinj i hi ω ω'
  · intro h
    funext j
    exact prefixComputation_prefix B hstep hinput ω.1 ω'.1 (Ω.admissible ω.1 ω.2)
      (Ω.admissible ω'.1 ω'.2) i hi h j.1 j.2

end PrefixDependence

end

end LTIntRelease.LTInt.Ch3
