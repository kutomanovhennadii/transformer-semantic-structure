/- Chapter 2, Section 2.8 of the paper: "Composite Regularities and Closure of Semantic Operations".
Definitions 154, 157; Lemma 155. -/
import LTIntRelease.Chapter02.Section08.Lemmas

namespace LTIntRelease.LTInt.Ch2
open P01
noncomputable section

/-! ### Definition 154. Semantic operation and correctness of inference -/

/- Definition 154: `SemanticOperation`, `TruthData` (with `TruthData.PremisesTrue`),
`CorrectOperation`, `CorrectInference` (truth of a propositional result) and `SatisfiesContract`
(denotational contract for object and relational operations) in `Section08/Definitions.lean`. -/

/-! ### Lemma 155. Composition of relations -/

/-- Lemma 155. Composition of binary relations on a set `U`, `E ; F = {(a,c) : ∃ b, E a b ∧ F b c}`
(`P01.relComp`), is associative, and `E a b` and `F b c` give `(E ; F) a c`. -/
theorem composition_of_relations {U : Type*} (E F G : U → U → Prop) :
    -- 1. associativity
    relComp (relComp E F) G = relComp E (relComp F G) ∧
    -- 2. composition of related pairs
    ∀ a b c : U, E a b → F b c → relComp E F a c :=
  ⟨relComp_assoc E F G, fun _ _ _ hE hF => relComp_intro hE hF⟩

/-! ### Definition 157. Description of a law -/

/- Definition 157: `RelationExprs` (the formal expressions in terms of relations), `LawDescription`
and `LawDescription.IsTrue` in `Section08/Definitions.lean`. -/

end

end LTIntRelease.LTInt.Ch2
