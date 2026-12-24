/- Chapter 2, Section 2.4 of the paper: "Recursive Formation of Patterns and the Term Graph".
Definitions 120, 123, 126; Theorem 122; Lemma 125. -/
import LTIntRelease.Chapter02.Section04.Lemmas

namespace LTIntRelease.LTInt.Ch2
universe u v w z

/-! ### Definition 120. Generated hierarchy -/

/- Definition 120: `P01.Level` (the sets `A_{q,k}`) and `P01.Generated` (the sets `A_{q,*}`) in
`Chapter02/Core/Patterns.lean`; the initial family `A_0` is the argument `init`. In the paper the
initial family contains the elementary configurations, including the values of the nullary
constructors. In Lean `init` is an arbitrary family and no hypothesis on it is added, because
Theorem 122 and Lemma 125 do not need one: if `init` lacks the value of a nullary constructor, then
`P01.Level` adds it at the first step anyway, but a node of a term graph (Definition 123) without
predecessors, and a node formed by a nullary constructor has none, must have a value from `A_0`,
so then no node of a term graph has this value. -/

/-! ### Theorem 122. Closure and structural induction -/

/-- Theorem 122. The family `A_*` is the smallest family that contains `A_0` and is closed under
all declared partial constructors on their domains of definition; a property that holds on `A_0`
and is preserved by every admissible constructor holds on `A_*`. -/
theorem closure_and_induction {Q : Type u} {C : Q → Type v}
    (S : P01.Signature.{u, v, w} Q C) (A0 : ∀ q, Set (C q)) :
    -- 1. `A_*` is the smallest family that contains `A_0` and is closed under the constructors
    ((∀ q, A0 q ⊆ P01.Generated S A0 q) ∧ P01.ClosedFamily S (P01.Generated S A0) ∧
      ∀ A : ∀ q, Set (C q), (∀ q, A0 q ⊆ A q) → P01.ClosedFamily S A →
        ∀ q, P01.Generated S A0 q ⊆ A q) ∧
    -- 2. structural induction
    (∀ P : ∀ q, C q → Prop, (∀ q x, x ∈ A0 q → P q x) →
      (∀ q (f : S.Op q) (a : ∀ i, C (S.arg f i)) x,
        (∀ i, P _ (a i)) → S.run f a = some x → P q x) →
      ∀ q x, x ∈ P01.Generated S A0 q → P q x) :=
  ⟨⟨P01.generated_initial S A0, P01.generated_closed S A0, P01.generated_least S A0⟩,
    P01.generated_induction S A0⟩

/-! ### Definition 123. Term graph -/

/- Definition 123: `TermGraph`, `TermGraph.edge`, `TermGraph.IsRoot`, `History` and
`History.rootValue` in `Section04/Definitions.lean`. -/

/-! ### Lemma 125. Order and rank of a graph -/

/-- Lemma 125. For a finite acyclic graph, with `u ≺ v` the existence of a nonempty directed path
from `u` to `v`, the relation `≺` is a strict partial order, there is a unique rank function
`d`, `d(v)` is the maximal length of a path ending at `v`, and `u ≺ v` implies `d(u) < d(v)`. -/
theorem order_and_rank {V : Type z} [Finite V] (edge : V → V → Prop) (hac : P01.Acyclic edge) :
    -- 1. `≺` is a strict partial order
    IsStrictOrder V (Relation.TransGen edge) ∧
    -- 2. there is a unique function `d` with the recursion
    (∃! d : V → ℕ, IsRank edge d) ∧
    ∀ d : V → ℕ, IsRank edge d →
      -- 3. `d(v)` is the maximal length of a path ending at `v`
      (∀ v, IsGreatest {n | ∃ a, P01.PathLength edge a v n} (d v)) ∧
      -- 4. `u ≺ v` implies `d(u) < d(v)`
      (∀ u v, Relation.TransGen edge u v → d u < d v) := by
  refine ⟨{ irrefl := hac, trans := fun _ _ _ => Relation.TransGen.trans }, ?_, fun d hd => ⟨fun v => ?_, fun u v huv => ?_⟩⟩
  · obtain ⟨d, hd⟩ := exists_isRank hac
    exact ⟨d, hd, fun e he => isRank_unique hac he hd⟩
  · obtain ⟨⟨a, ha⟩, hle⟩ := P01.rank_longest_path hd.rankSpec v
    exact ⟨⟨a, ha⟩, fun n ⟨a', ha'⟩ => hle a' n ha'⟩
  · exact P01.rank_strict hd.rankSpec huv

/-! ### Definition 126. Order of an occurrence and superimposed family -/

/- Definition 126: `TermGraph.order` (the number `d(v)`, with `IsRank` and `TermGraph.order_isRank`
in `Section04/Lemmas.lean`) and `SuperimposedFamily` (with the common set `Node` of the nodes of the
histories, the injective maps `node` of the histories into it, and the separate condition
`SuperimposedFamily.ConsistentIdentification`) in `Section04/Definitions.lean`. The sentence after
the definition (the union of the histories with the shared nodes identified is a finite directed
graph; for a consistent identification Lemma 125 applies to it and the rank of a shared node does
not depend on the history) is `SuperimposedFamily.finite_union` and `SuperimposedFamily.union_rank`
in `Section04/Lemmas.lean`. -/

end LTIntRelease.LTInt.Ch2
