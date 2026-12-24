/- Chapter 7, Section 7.5: definitions (the sign profile with two copies of each role and its readers).

The two ports of the role `j` are `(j, false)` (the port `a_j`) and `(j, true)` (the port `b_j`); the sign is stored
as a Boolean value, `P06.signVal false = 1`, `P06.signVal true = -1`. `P06.duplicate t` is the natural row of the
tuple `t`, `P06.signProduct t` is `s(t) = ∏ t_j`, `P06.mismatches` is `D(a, b)`, and `P06.duplicateReader K` is the
reader `F(a, b) = (∏ a_j) σ(D(a, b))`. -/
import LTIntRelease.Chapter07.Section04.Lemmas
import LTIntRelease.Chapter07.Core.PhysicalWitness

namespace LTIntRelease.LTInt.Ch7
open Finset P06
noncomputable section
variable {J : Type*} [Fintype J] [DecidableEq J]

/-- The conditions of Theorem 725 on the family `𝒦`: it is hereditary and contains the empty set and all
singletons. -/
structure IsCopyFamily (K : Set (Finset J)) : Prop where
  hereditary : ∀ D ∈ K, ∀ D' ⊆ D, D' ∈ K
  empty_mem : ∅ ∈ K
  singleton_mem : ∀ j, {j} ∈ K

/-- The profile of Theorem 725: one context, all ordered pairs of natural rows, the target is the class of the
donor. -/
def signProfile (J : Type*) [Fintype J] [DecidableEq J] :
    Profile (J × Bool) (fun _ => Bool) (J → Bool) Unit ℝ where
  ctx _ := ()
  donor := duplicate
  target := signProduct
  recipients _ := Set.range duplicate

/-- The actual reader of Theorem 725. -/
def signReader (K : Set (Finset J)) : Unit → (∀ _ : J × Bool, Bool) → Option ℝ :=
  fun _ z => some (duplicateReader K z)

/-- The mandatory informational pairs: the natural rows of different classes. -/
def signPairs (J : Type*) [Fintype J] [DecidableEq J] : Set (Finset (J × Bool)) :=
  {d | ∃ a v : J → Bool, signProduct a ≠ signProduct v ∧ d = differences (duplicate a) (duplicate v)}

end
end LTIntRelease.LTInt.Ch7
