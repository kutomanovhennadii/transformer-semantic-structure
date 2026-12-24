/- Chapter 3, Section 3.1 of the paper: "The object and admissible transformations".
Definitions 238, 239, 241, 242. The section has no numbered results; the examples and remarks
(240, 243) are not formalized. -/
import LTIntRelease.Chapter03.Section01.Lemmas

namespace LTIntRelease.LTInt.Ch3
noncomputable section

/- Definition 238: `Boundary` (the boundary of the computation of an instance for one length),
`Boundary.prefixComputation` (the prefix computation up to the boundary), `Division.prefixSteps` (the
composition of the steps, as a map of the state at the boundary `0`; `Boundary.prefixComputation_eq`
in `Section01/Lemmas.lean` identifies the two), `Boundary.IsComplete` (a complete boundary;
`Boundary.isComplete` in `Section01/Lemmas.lean` shows that all boundaries of a division are
complete) in `Section01/Definitions.lean`. -/

/- Definition 239: `Diagram` (the diagram of the computation), `Diagram.ofComputation` (the diagram of
the graph computation of Chapter 1), `ArchitectureProfile.elementaryDiagram` and
`Division.coarseDiagram` (the two granularities), `stepDiagram` (the diagram of a chain of steps, of
which `Division.coarseDiagram` is an instance),
`Diagram.IsAlignment` (the alignment of two diagrams of one scheme) and
`ArchitectureProfile.IsMarkedAlignment` (the alignment of the elementary diagrams that keeps the
texts and the output) in `Section01/Definitions.lean`. The alignment of the diagrams of chains of
steps by linear maps is the consistent change of coordinates of Definition 22
(`stepDiagram_isAlignment_iff` in `Section01/Lemmas.lean`), and a marked alignment gives equal outputs
(`ArchitectureProfile.IsMarkedAlignment.output_eq` in `Section01/Lemmas.lean`). -/

/- Definition 241: `Representation` (the table of states of labeled texts), `PrefixState`,
`Representation.prefixMap` (the prefix `X_i`), `Representation.reached` (the set `S_i` of reached
states), `Representation.AlignsPrefix` (alignment of the prefixes), `Boundary.TextFamily` and
`Boundary.representation` (the representation given by the computation) in
`Section01/Definitions.lean`. -/

/- Definition 242: `TransformationClass` (a class of admissible transformations),
`TransformationClass.Equivalent`, `TransformationClass.IsInvariant` and
`TransformationClass.IsCompleteInvariant` in `Section01/Definitions.lean`. -/

end

end LTIntRelease.LTInt.Ch3
