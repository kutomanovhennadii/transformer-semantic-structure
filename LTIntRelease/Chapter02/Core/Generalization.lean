/- Language and semantic patterns.
Related numbered paper statements: 239. -/
import LTIntRelease.Chapter02.Core.Patterns

namespace LTIntRelease.LTInt.P01

open Set

universe u v w

def descriptionMeet {A : Type u} (F : Set (Set A)) : Set A :=
  {a | ∀ S, S ∈ F → a ∈ S}

def supersetsIn {A : Type u} (F : Set (Set A)) (S : Set A) :
    Set (Set A) := {T | T ∈ F ∧ S ⊆ T}

/- Paper statement 239 (partial). -/
def generalize {A : Type u} (F : Set (Set A)) (S : Set A) : Set A :=
  descriptionMeet (supersetsIn F S)

def MeetClosed {A : Type u} (F : Set (Set A)) : Prop :=
  ∀ H : Set (Set A), H.Nonempty → H ⊆ F → descriptionMeet H ∈ F

/- Paper statement 239 (partial). -/
theorem gen_mem {A : Type u} {F : Set (Set A)}
    (hU : Set.univ ∈ F) (hC : MeetClosed F) (S : Set A) :
    generalize F S ∈ F := by
  apply hC (supersetsIn F S)
  · exact ⟨Set.univ, hU, Set.subset_univ S⟩
  · intro T hT
    exact hT.1

end LTIntRelease.LTInt.P01

