/- Helper lemmas of Section 2.3 of the paper: composition of patterns and of schemes
(Definition 109, Lemma 112). The lemmas that the realizability of a composition needs
(`inst_app_eq_image`, `jointTuples_independent`, `ConstructiveScheme.compose_inst`) are in
`Section03/Definitions.lean`, next to the scheme of the result. -/
import LTIntRelease.Chapter02.Section03.Definitions

namespace LTIntRelease.LTInt.Ch2
universe u v w z

variable {Q : Type u}

/-- The set `B = f[D]` of Definition 109 is the existing `P01.jointImage` of the constructor
with the joint constraint `R` and the sets of instances `A_i`. -/
theorem compositionInstances_eq_jointImage {C : Q → Type v} (S : P01.Signature.{u, v, w} Q C)
    {q : Q} (f : S.Op q) (A : ∀ i, Set (C (S.arg f i))) (R : Set (∀ i, C (S.arg f i))) :
    compositionInstances S f A R = P01.jointImage (fun a => S.run f a) R A := by
  ext b
  constructor
  · rintro ⟨a, ⟨⟨hR, -⟩, hA⟩, hrun⟩
    exact ⟨a, hR, hA, hrun⟩
  · rintro ⟨a, hR, hA, hrun⟩
    exact ⟨a, ⟨⟨hR, b, hrun⟩, hA⟩, hrun⟩

/-- The set of instances of the composition of patterns is `B = f[D]` (Definition 109). -/
theorem composePattern_inst (S : LangSignature.{u, v, w} Q) {q : Q} (f : S.ctor.Op q)
    (P : ∀ i, Pattern S (S.ctor.arg f i)) (R : Set (∀ i, S.C (S.ctor.arg f i)))
    (hD : (jointDomain S.ctor f (fun i => (P i).inst) R).Nonempty) :
    (composePattern S f P R hD).inst = compositionInstances S.ctor f (fun i => (P i).inst) R :=
  PatternScheme.compose_inst S f (fun i => (P i).scheme) R

end LTIntRelease.LTInt.Ch2
