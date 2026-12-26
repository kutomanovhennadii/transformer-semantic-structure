# How Transformers Learn the Semantic Structure of Language: Compositionality and Invariants of Internal Representations

Hennadii Kutomanov, independent researcher.

The paper establishes conditions under which a causal transformer, trained to predict the next token,
reproduces in its computations the hierarchy of semantic operations of a language. The correspondence is
described by two homomorphisms: the first relates the construction of linguistic expressions to the
formation of semantic units, and the second relates semantic units to invariants of the internal
representations of the transformer. The paper also gives conditions under which next-token training
contributes to a decrease of the homomorphism defect, and shows that the cost advantage of reusing semantic
units is not sufficient for this by itself. For full gradient descent on the expected risk it bounds the
total homomorphism defect over the course of training on a finite trial catalog with positive weights. Under
full coverage of the operations considered and preservation in the limit of semantic distinctions,
admissibility of operations, shared roles and actual transfer of values, the approximate correspondence
becomes asymptotically exact; such a homomorphism is called accommodative. This repository also contains
a Lean 4 formalization of the paper; the table at the end of this file lists, for every numbered
statement of the paper, the Lean declarations that formalize it and the extent of the coverage.

- Paper (PDF): [paper/how-transformers-learn-semantic-structure.pdf](paper/how-transformers-learn-semantic-structure.pdf)
- Archive of all versions: [doi.org/10.5281/zenodo.25426083](https://doi.org/10.5281/zenodo.25426083)
- arXiv: [2612.41131](https://arxiv.org/abs/2612.41131)
- Related open project of the author: [Instruction Capacity](https://github.com/kutomanovhennadii/instruction-capacity),
  a measurement bench for the instruction-following capacity of language models.

## How to check a statement of the paper

The paper and the Lean code follow each other.

- **From the paper to the code.** Find the number of the statement in the table
  [Paper correspondence](#paper-correspondence). Its row links to the line of the Lean theorem or definition.
- **From the code to the paper.** The files follow the paper: a folder is a chapter or an appendix, and a file
  `SectionNN.lean` is a section. The statements stand in it in the order of the paper, and the comment above
  each theorem begins with its number, for example `/-- Theorem 114. ... -/`.
- **The proof.** `PaperIndex.lean` prints, for every theorem of the table, the axioms on which its proof depends.

## Repository layout

- `paper/src/` holds the LaTeX sources of the paper and the bibliography file `.bbl`.
- `paper/src/figures/make_figures.py` is the Python program that draws the five figures of the paper.
- `paper/how-transformers-learn-semantic-structure.pdf` is the compiled paper.
- `LTIntRelease/`, `LTIntRelease.lean`, `PaperIndex.lean`, `lakefile.toml`, `lean-toolchain` and
  `lake-manifest.json` form the Lean 4 project.
- `verification/` holds the report of the axiom audit and the machine-readable form of the table.
- `LICENSE` is the license of the code, `LICENSE-TEXT.md` is the license of the text of the paper, and
  `CITATION.cff` is the citation metadata.

## Versions

- **1.1.1.** The program that draws the figures is added. The reference list of the paper cites the archive of
  this repository, and DOIs are added to 26 references. The statements, the proofs and the Lean code are unchanged.
- **1.1.0.** The exposition of the paper is rewritten and its statements are numbered anew. The Lean code now
  proves 393 of the 420 results of the paper, one file for each section; the other 27 are known mathematics and
  numerical examples.
- **1.0.0.** First release. The Lean code covered a part of the statements.

## Building the Lean code

Requirements: elan with the toolchain in `lean-toolchain` (leanprover/lean4:v4.19.0), and Mathlib at the revision pinned in
`lake-manifest.json` (c44e0c8ee63ca166450922a373c7409c5d26b00b).

```
lake exe cache get
lake build
lake env lean PaperIndex.lean
```

Result of the build of 2026-12-24 on the author's computer: `lake build` compiled all 816 modules without
errors, and `PaperIndex.lean` reports that the axioms of all 399 theorems of the table are among `propext`,
`Classical.choice` and `Quot.sound`, the standard axioms of Lean. The code contains no `sorry` and declares
no axioms of its own.

## Building the paper

The directory `paper/src` contains the sources and the `.bbl` file. Run `pdflatex` three times on
`main.tex` in that directory.

The figures are already in `paper/src/figures`. To draw them again, install matplotlib and run

```
python paper/src/figures/make_figures.py --out figures-new --font-dir PATH_TO_CM_UNICODE
```

`PATH_TO_CM_UNICODE` is the folder with the CMU Serif fonts (the package `cm-unicode` of TeX Live). With these
fonts and matplotlib 3.11.2 the program gives the published files exactly.

## License

The code is released under the MIT license (`LICENSE`). The text of the paper is released under the
Creative Commons Attribution 4.0 International License (`LICENSE-TEXT.md`).

## Citation

See `CITATION.cff`. In BibTeX:

```bibtex
@misc{kutomanov2026transformers,
  author = {Kutomanov, Hennadii},
  title  = {How Transformers Learn the Semantic Structure of Language:
            Compositionality and Invariants of Internal Representations},
  year   = {2026},
  doi    = {10.5281/zenodo.25426083},
  note   = {arXiv:2612.41131},
  url    = {https://github.com/kutomanovhennadii/transformer-semantic-structure}
}
```

---

## Lean companion

The paper has 851 numbered statements: definitions, theorems, propositions, lemmas, corollaries, remarks and
examples share one counter. 420 of them are results, that is, theorems, propositions, lemmas and
corollaries.

### What is proved

| Kind of statement | Status in the table | Number |
|---|---|---|
| Results | full | 393 |
| Results that are standard mathematics | known result | 23 |
| Numerical examples stated as results | excluded | 4 |
| Definitions | defined | 218 |
| Definitions | no separate declaration | 42 |
| Examples and remarks | not formalized | 171 |

- **full**: the Lean theorem states and proves the whole result. Where a published theorem of other authors is
  absent from Mathlib, it enters the statement as an explicit hypothesis, and the last column names it. The last
  column also names every place where the Lean statement or its proof differs from the paper.
- **known result**: the statement is standard mathematics and is not proved again.
- **no separate declaration**: the condition of the definition is written out in the theorems that use it, or no
  formalized result uses the definition.

### Layout of the code

- `LTIntRelease/ChapterNN/SectionNN.lean` and `LTIntRelease/AppendixX/SectionNN.lean` hold the statements of the
  paper with their proofs, in the order of the paper.
- `SectionNN/Definitions.lean` holds the definitions of the section, and `SectionNN/Lemmas.lean` or the folder
  `SectionNN/Lemmas/` holds the auxiliary lemmas, which are not statements of the paper.
- `Core/`, `Revised/` and `Support/` hold the lemmas on which the proofs of several sections rest.

### Paper correspondence

The names of the declarations are given without the common prefix `LTIntRelease.LTInt.` or `LTIntRelease.`.

#### Chapter 1. Mathematical Model of the Abstract Causal Transformer

| Statement of the paper | Section | Status | Lean | Note |
|---|---|---|---|---|
| <a name="statement-1"></a>Definition 1. Architecture profile and instance | 1.1 | defined | [`Ch1.ComputationGraph`](LTIntRelease/Chapter01/Section01/Definitions.lean#L15)<br>[`Ch1.OperatorType`](LTIntRelease/Chapter01/Section01/Definitions.lean#L61)<br>[`Ch1.ArchitectureProfile`](LTIntRelease/Chapter01/Section01/Definitions.lean#L73)<br>[`Ch1.ArchitectureProfile.value`](LTIntRelease/Chapter01/Section01/Definitions.lean#L160)<br>[`Ch1.ArchitectureProfile.output`](LTIntRelease/Chapter01/Section01/Definitions.lean#L174)<br>[`Ch1.ArchitectureInstance`](LTIntRelease/Chapter01/Section01/Definitions.lean#L183)<br>[`Ch1.ComputationGraph.OutSpace`](LTIntRelease/Chapter01/Section01/Definitions.lean#L32)<br>[`Ch1.ComputationGraph.InSpace`](LTIntRelease/Chapter01/Section01/Definitions.lean#L37)<br>[`Ch1.ComputationGraph.inDim`](LTIntRelease/Chapter01/Section01/Definitions.lean#L42)<br>[`Ch1.ArchitectureProfile.ParamSpace`](LTIntRelease/Chapter01/Section01/Definitions.lean#L119)<br>[`Ch1.ArchitectureProfile.Admissible`](LTIntRelease/Chapter01/Section01/Definitions.lean#L168)<br>[`Ch1.ArchitectureProfile.graphComputation`](LTIntRelease/Chapter01/Section03/Definitions.lean#L615) | — |
| <a name="statement-2"></a>Example 2 | 1.1 | not formalized | — | — |
| <a name="statement-3"></a>Definition 3. Computation steps and the complete live boundary | 1.1 | defined | [`Ch1.Division`](LTIntRelease/Chapter01/Section01/Definitions.lean#L195)<br>[`Ch1.Division.Live`](LTIntRelease/Chapter01/Section01/Definitions.lean#L212)<br>[`Ch1.Division.StateSpace`](LTIntRelease/Chapter01/Section01/Definitions.lean#L228)<br>[`Ch1.Division.IsCompleteState`](LTIntRelease/Chapter01/Section01/Definitions.lean#L235)<br>[`Ch1.Division.inputState`](LTIntRelease/Chapter01/Section01/Definitions.lean#L251)<br>[`Ch1.Division.step`](LTIntRelease/Chapter01/Section01/Definitions.lean#L256)<br>[`Ch1.Division.stepDomain`](LTIntRelease/Chapter01/Section01/Definitions.lean#L261)<br>[`Ch1.Division.readoutOf`](LTIntRelease/Chapter01/Section01/Definitions.lean#L266)<br>[`Ch1.complete_live_boundaries`](LTIntRelease/Chapter01/Section01/Lemmas.lean#L86)<br>[`Ch1.Division.IsBypass`](LTIntRelease/Chapter01/Section01/Definitions.lean#L217)<br>[`Ch1.Division.LiveSpace`](LTIntRelease/Chapter01/Section01/Definitions.lean#L224) | — |
| <a name="statement-4"></a>Example 4 | 1.1 | not formalized | — | — |
| <a name="statement-5"></a>Lemma 5. Domain of the composition | 1.1 | full | [`Ch1.domain_of_composition`](LTIntRelease/Chapter01/Section01.lean#L29) | — |
| <a name="statement-6"></a>Definition 6. Dependence and causality | 1.1 | defined | [`Ch1.IsDependence`](LTIntRelease/Chapter01/Section01/Definitions.lean#L283)<br>[`LTabs.A01.DependsOnOn`](LTIntRelease/Support/LTabs/A01/Spaces.lean#L225)<br>[`LTabs.A01.PrefixCausalOn`](LTIntRelease/Support/LTabs/A01/Spaces.lean#L230)<br>[`Ch1.projectTo`](LTIntRelease/Chapter01/Section01/Definitions.lean#L286)<br>[`Ch1.attainedValues`](LTIntRelease/Chapter01/Section01/Definitions.lean#L292)<br>[`Ch3.isBlockLowerTriangular_iff_biCausal`](LTIntRelease/Chapter03/Section02/Lemmas/Flag.lean#L91) | — |
| <a name="statement-7"></a>Example 7 | 1.1 | not formalized | — | — |
| <a name="statement-8"></a>Definition 8. Prefix consistency | 1.1 | defined | [`Ch1.PrefixConsistentSteps`](LTIntRelease/Chapter01/Section01/Definitions.lean#L306)<br>[`LTabs.A01.PrefixConsistentOn`](LTIntRelease/Support/LTabs/A01/Spaces.lean#L290)<br>[`Ch3.PrefixState.restrict`](LTIntRelease/Chapter03/Section01/Definitions.lean#L210)<br>[`Ch3.Division.InputPrefixConsistent`](LTIntRelease/Chapter03/Section06/Definitions.lean#L77)<br>[`Ch1.step_prefixConsistent`](LTIntRelease/Chapter01/Section06/Lemmas/ModernProfileSteps.lean#L321) | — |
| <a name="statement-9"></a>Definition 9. Connections of steps | 1.1 | defined | [`Ch1.compositeDependence`](LTIntRelease/Chapter01/Section01/Definitions.lean#L318)<br>[`Ch1.unionDependence`](LTIntRelease/Chapter01/Section01/Definitions.lean#L322)<br>[`Ch1.composeStep`](LTIntRelease/Chapter01/Section01/Definitions.lean#L327)<br>[`Ch1.composeDomain`](LTIntRelease/Chapter01/Section01/Definitions.lean#L333)<br>[`Ch1.stepSum`](LTIntRelease/Chapter01/Section01/Definitions.lean#L338)<br>[`Ch1.parallelUnion`](LTIntRelease/Chapter01/Section01/Definitions.lean#L343)<br>[`Ch1.dependenceEdge`](LTIntRelease/Chapter01/Section01/Definitions.lean#L350)<br>[`Ch1.PermittedPath`](LTIntRelease/Chapter01/Section01/Definitions.lean#L356)<br>[`Ch1.Influences`](LTIntRelease/Chapter01/Section01/Definitions.lean#L362) | — |
| <a name="statement-10"></a>Proposition 10. Causal composition | 1.1 | full | [`Ch1.causal_composition`](LTIntRelease/Chapter01/Section01.lean#L73) | — |
| <a name="statement-11"></a>Definition 11. Positional interface | 1.2 | defined | [`Ch1.PositionalInterface`](LTIntRelease/Chapter01/Section02/Definitions.lean#L25)<br>[`Ch1.PositionalInterface.initialState`](LTIntRelease/Chapter01/Section02/Definitions.lean#L41)<br>[`Ch1.PositionalInterface.FullCausal`](LTIntRelease/Chapter01/Section02/Definitions.lean#L46)<br>[`Ch1.PositionalInterface.scoreRow`](LTIntRelease/Chapter01/Section02/Definitions.lean#L50)<br>[`Ch1.PositionalInterface.valueRow`](LTIntRelease/Chapter01/Section02/Definitions.lean#L55)<br>[`LTabs.A03.PositionHead`](LTIntRelease/Support/LTabs/A03/Position.lean#L16) | — |
| <a name="statement-12"></a>Remark 12 | 1.2 | not formalized | — | — |
| <a name="statement-13"></a>Definition 13. Normalization and aggregation of attention | 1.2 | defined | [`LTabs.A04.Normalizer`](LTIntRelease/Support/LTabs/A04/Normalizer.lean#L15)<br>[`LTabs.A04.Normalizer.Symmetric`](LTIntRelease/Support/LTabs/A04/Normalizer.lean#L25)<br>[`Ch1.weightedSum`](LTIntRelease/Chapter01/Section02/Definitions.lean#L73)<br>[`Ch1.aggregate`](LTIntRelease/Chapter01/Section02/Definitions.lean#L78)<br>[`Ch1.IsPositiveBranch`](LTIntRelease/Chapter01/Section02/Definitions.lean#L83)<br>[`Ch1.PositiveBranch`](LTIntRelease/Chapter01/Section02/Definitions.lean#L87)<br>[`Ch1.positiveAggregate`](LTIntRelease/Chapter01/Section02/Definitions.lean#L92)<br>[`Ch1.softmaxNormalizer`](LTIntRelease/Chapter01/Section02/Definitions.lean#L96)<br>[`Ch1.PositionalInterface.aggregate`](LTIntRelease/Chapter01/Section02/Definitions.lean#L107) | — |
| <a name="statement-14"></a>Example 14 | 1.2 | not formalized | — | — |
| <a name="statement-15"></a>Lemma 15. Properties of the aggregate | 1.2 | full | [`Ch1.aggregate_properties`](LTIntRelease/Chapter01/Section02.lean#L32) | — |
| <a name="statement-16"></a>Proposition 16. Measure representation | 1.2 | full | [`Ch1.measure_representation`](LTIntRelease/Chapter01/Section02.lean#L70) | — |
| <a name="statement-17"></a>Definition 17. Composition of the components of the computation and shared parameters | 1.2 | defined | [`Ch1.mergeHeads`](LTIntRelease/Chapter01/Section02/Definitions.lean#L131)<br>[`Ch1.mergedOutput`](LTIntRelease/Chapter01/Section02/Definitions.lean#L134)<br>[`Ch1.outputProjection`](LTIntRelease/Chapter01/Section02/Definitions.lean#L139)<br>[`Ch1.localMap`](LTIntRelease/Chapter01/Section02/Definitions.lean#L147)<br>[`Ch1.IsLocalOn`](LTIntRelease/Chapter01/Section02/Definitions.lean#L152)<br>[`Ch1.residual`](LTIntRelease/Chapter01/Section02/Definitions.lean#L157)<br>[`Ch1.SharedParameters`](LTIntRelease/Chapter01/Section02/Definitions.lean#L165) | — |
| <a name="statement-18"></a>Example 18 | 1.2 | not formalized | — | — |
| <a name="statement-19"></a>Definition 19. The normalizations RMSNorm and LayerNorm | 1.2 | defined | [`Ch1.normMap`](LTIntRelease/Chapter01/Section02/Definitions.lean#L191)<br>[`Ch1.centeringMatrix`](LTIntRelease/Chapter01/Section02/Definitions.lean#L195)<br>[`Ch1.centering`](LTIntRelease/Chapter01/Section02/Definitions.lean#L199)<br>[`Ch1.rmsNorm`](LTIntRelease/Chapter01/Section02/Definitions.lean#L203)<br>[`Ch1.layerNorm`](LTIntRelease/Chapter01/Section02/Definitions.lean#L207) | — |
| <a name="statement-20"></a>Example 20. Dense block | 1.2 | not formalized | — | — |
| <a name="statement-21"></a>Proposition 21. Positional signal of the start token | 1.2 | full | [`Ch1.bos_signal`](LTIntRelease/Chapter01/Section02.lean#L154) | — |
| <a name="statement-22"></a>Definition 22. Consistent change of internal coordinates | 1.3 | defined | [`Ch1.changedStep`](LTIntRelease/Chapter01/Section03/Definitions.lean#L30)<br>[`Ch1.changedDomain`](LTIntRelease/Chapter01/Section03/Definitions.lean#L35) | — |
| <a name="statement-23"></a>Example 23 | 1.3 | not formalized | — | — |
| <a name="statement-24"></a>Definition 24. Two-sided causal change of coordinates | 1.3 | defined | [`LTabs.A02.BiCausal`](LTIntRelease/Support/LTabs/A02/Coordinates.lean#L60)<br>[`LTabs.A02.PrefixCompatible`](LTIntRelease/Support/LTabs/A02/Coordinates.lean#L98) | — |
| <a name="statement-25"></a>Definition 25. Continuous reparameterization | 1.3 | defined | [`Ch1.reparamStep`](LTIntRelease/Chapter01/Section03/Definitions.lean#L61)<br>[`Ch1.reparamDomain`](LTIntRelease/Chapter01/Section03/Definitions.lean#L66)<br>[`Ch1.DomainOver`](LTIntRelease/Chapter01/Section03/Definitions.lean#L72)<br>[`LTabs.A02.Reparam`](LTIntRelease/Support/LTabs/A02/Reparam.lean#L17) | — |
| <a name="statement-26"></a>Definition 26. Transported norm and distance | 1.3 | defined | [`Ch1.transportedNormFn`](LTIntRelease/Chapter01/Section03/Definitions.lean#L84)<br>[`Ch1.transportedDistance`](LTIntRelease/Chapter01/Section03/Definitions.lean#L88)<br>[`Ch1.reparamDistance`](LTIntRelease/Chapter01/Section03/Definitions.lean#L95) | — |
| <a name="statement-27"></a>Definition 27. Observation and symmetry | 1.3 | defined | [`Ch1.observation`](LTIntRelease/Chapter01/Section03/Definitions.lean#L107)<br>[`Ch1.IsSymmetry`](LTIntRelease/Chapter01/Section03/Definitions.lean#L113)<br>[`Ch1.ActionPreserves`](LTIntRelease/Chapter01/Section03/Definitions.lean#L118) | — |
| <a name="statement-28"></a>Example 28 | 1.3 | not formalized | — | — |
| <a name="statement-29"></a>Definition 29. Orbit, stabilizer, and fiber of the observation | 1.3 | defined | [`Ch1.orbitSet`](LTIntRelease/Chapter01/Section03/Definitions.lean#L129)<br>[`Ch1.stabilizerSet`](LTIntRelease/Chapter01/Section03/Definitions.lean#L132)<br>[`Ch1.fiberSet`](LTIntRelease/Chapter01/Section03/Definitions.lean#L135) | — |
| <a name="statement-30"></a>Example 30 | 1.3 | not formalized | — | — |
| <a name="statement-31"></a>Definition 31. Neutral and orbital directions | 1.3 | defined | [`Ch1.neutralDirections`](LTIntRelease/Chapter01/Section03/Definitions.lean#L149)<br>[`Ch1.orbitMap`](LTIntRelease/Chapter01/Section03/Definitions.lean#L156)<br>[`Ch1.orbitalDirections`](LTIntRelease/Chapter01/Section03/Definitions.lean#L164)<br>[`Ch1.IsOrbitCurve`](LTIntRelease/Chapter01/Section03/Definitions.lean#L169)<br>[`Ch1.curveDirections`](LTIntRelease/Chapter01/Section03/Definitions.lean#L175) | — |
| <a name="statement-32"></a>Example 32 | 1.3 | not formalized | — | — |
| <a name="statement-33"></a>Theorem 33. Exact and infinitesimal neutrality | 1.3 | full | [`Ch1.exact_and_infinitesimal_neutrality`](LTIntRelease/Chapter01/Section03.lean#L38) | — |
| <a name="statement-34"></a>Definition 34. Three kinds of agreement of computations | 1.3 | defined | [`Ch1.CoordinateAgreementInstances`](LTIntRelease/Chapter01/Section03/Definitions.lean#L209)<br>[`Ch1.CoordinateAgreementFamilies`](LTIntRelease/Chapter01/Section03/Definitions.lean#L228)<br>[`Ch1.CausalAgreementInstances`](LTIntRelease/Chapter01/Section03/Definitions.lean#L279)<br>[`Ch1.CausalAgreement`](LTIntRelease/Chapter01/Section03/Definitions.lean#L318)<br>[`Ch1.CoordinatesAgreeInstances`](LTIntRelease/Chapter01/Section03/Definitions.lean#L260)<br>[`Ch1.CoordinatesAgreeFamilies`](LTIntRelease/Chapter01/Section03/Definitions.lean#L243)<br>[`Ch1.CausallyAgreeInstances`](LTIntRelease/Chapter01/Section03/Definitions.lean#L298)<br>[`Ch1.CausallyAgreeFamilies`](LTIntRelease/Chapter01/Section03/Definitions.lean#L337)<br>[`Ch1.RealizableSymmetry`](LTIntRelease/Chapter01/Section03/Definitions.lean#L362)<br>[`Ch1.ArchitecturallyRealized`](LTIntRelease/Chapter01/Section03/Definitions.lean#L376)<br>[`Ch1.FunctionalEquivalence`](LTIntRelease/Chapter01/Section03/Definitions.lean#L388)<br>[`Ch1.computationOutput`](LTIntRelease/Chapter01/Section03/Definitions.lean#L194) | — |
| <a name="statement-35"></a>Theorem 35. Compatible action on a computation | 1.3 | full | [`Ch1.compatible_action_on_computation`](LTIntRelease/Chapter01/Section03.lean#L101) | — |
| <a name="statement-36"></a>Proposition 36. Residual addition | 1.3 | full | [`Ch1.residual_addition`](LTIntRelease/Chapter01/Section03.lean#L150) | — |
| <a name="statement-37"></a>Proposition 37. Exact pairs for RMS normalization | 1.3 | full | [`Ch1.rms_exact_pairs`](LTIntRelease/Chapter01/Section03.lean#L165) | — |
| <a name="statement-38"></a>Proposition 38. Exact pairs for normalization with centering | 1.3 | full | [`Ch1.ln_exact_pairs`](LTIntRelease/Chapter01/Section03.lean#L187) | — |
| <a name="statement-39"></a>Lemma 39. Symmetries of attention | 1.3 | full | [`Ch1.attention_symmetries`](LTIntRelease/Chapter01/Section03.lean#L222) | — |
| <a name="statement-40"></a>Definition 40. Trajectory | 1.3 | defined | [`Ch1.trajectory`](LTIntRelease/Chapter01/Section03/Definitions.lean#L401)<br>[`Ch1.IsAdmissibleTrajectory`](LTIntRelease/Chapter01/Section03/Definitions.lean#L407)<br>[`Ch1.IsAttained`](LTIntRelease/Chapter01/Section03/Definitions.lean#L414) | — |
| <a name="statement-41"></a>Definition 41. Causal map | 1.3 | defined | [`LTabs.A01.CausalBridgeOn`](LTIntRelease/Support/LTabs/A01/Algebra.lean#L582) | — |
| <a name="statement-42"></a>Example 42 | 1.3 | not formalized | — | — |
| <a name="statement-43"></a>Definition 43. Commutativity defect | 1.3 | defined | [`LTabs.A01.diagramDefect`](LTIntRelease/Support/LTabs/A01/Algebra.lean#L367)<br>[`Ch1.defectDomain`](LTIntRelease/Chapter01/Section03/Definitions.lean#L441) | — |
| <a name="statement-44"></a>Theorem 44. Commutativity of consistent computations | 1.3 | full | [`Ch1.commutativity_of_consistent_computations`](LTIntRelease/Chapter01/Section03.lean#L258) | — |
| <a name="statement-45"></a>Definition 45. Partial derivatives | 1.4 | defined | [`LTabs.A01.jacobianState`](LTIntRelease/Support/LTabs/A01/Differential.lean#L19)<br>[`LTabs.A01.jacobianParam`](LTIntRelease/Support/LTabs/A01/Differential.lean#L24)<br>[`LTabs.A01.derivativeBlock`](LTIntRelease/Support/LTabs/A01/Differential.lean#L30) | — |
| <a name="statement-46"></a>Theorem 46. Causality of the derivative | 1.4 | full | [`Ch1.causal_derivative`](LTIntRelease/Chapter01/Section04.lean#L34) | — |
| <a name="statement-47"></a>Theorem 47. Derivative of a multilayer computation | 1.4 | full | [`Ch1.multilayer_derivative`](LTIntRelease/Chapter01/Section04.lean#L79) | — |
| <a name="statement-48"></a>Proposition 48. Decomposition of blocks over paths | 1.4 | full | [`Ch1.path_decomposition`](LTIntRelease/Chapter01/Section04.lean#L144) | — |
| <a name="statement-49"></a>Definition 49. Mean Jacobian | 1.4 | defined | [`Ch1.meanJacobian`](LTIntRelease/Chapter01/Section04/Definitions.lean#L72) | — |
| <a name="statement-50"></a>Theorem 50. Exact transport and preservation of causality | 1.4 | full | [`Ch1.exact_transport`](LTIntRelease/Chapter01/Section04.lean#L201) | — |
| <a name="statement-51"></a>Theorem 51. Joint deviation of the state and the parameters | 1.4 | full | [`Ch1.joint_deviation`](LTIntRelease/Chapter01/Section04.lean#L259) | — |
| <a name="statement-52"></a>Remark 52 | 1.4 | not formalized | — | — |
| <a name="statement-53"></a>Definition 53. Mixed finite difference | 1.4 | defined | [`Ch1.mixedDifference`](LTIntRelease/Chapter01/Section04/Definitions.lean#L101) | — |
| <a name="statement-54"></a>Example 54 | 1.4 | not formalized | — | — |
| <a name="statement-55"></a>Theorem 55. Integral formula for the interaction | 1.4 | full | [`Ch1.interaction_integral`](LTIntRelease/Chapter01/Section04.lean#L317) | — |
| <a name="statement-56"></a>Theorem 56. Finite difference of aggregates | 1.4 | full | [`Ch1.aggregate_difference`](LTIntRelease/Chapter01/Section04.lean#L380) | — |
| <a name="statement-57"></a>Theorem 57. Total differential of attention | 1.4 | full | [`Ch1.attention_differential`](LTIntRelease/Chapter01/Section04.lean#L425) | — |
| <a name="statement-58"></a>Proposition 58. Difference and differential of the projection | 1.4 | full | [`Ch1.projection_difference`](LTIntRelease/Chapter01/Section04.lean#L471) | — |
| <a name="statement-59"></a>Theorem 59. Differential with respect to a shared parameter | 1.4 | full | [`Ch1.shared_differential`](LTIntRelease/Chapter01/Section04.lean#L538) | — |
| <a name="statement-60"></a>Definition 60. Structural intervention | 1.5 | defined | [`Ch1.Mechanism`](LTIntRelease/Chapter01/Section05/Definitions.lean#L22)<br>[`Ch1.MechType`](LTIntRelease/Chapter01/Section05/Definitions.lean#L30)<br>[`Ch1.MechIntervention`](LTIntRelease/Chapter01/Section05/Definitions.lean#L34)<br>[`Ch1.IsTotal`](LTIntRelease/Chapter01/Section05/Definitions.lean#L38)<br>[`Ch1.MechIntervention.IsParametric`](LTIntRelease/Chapter01/Section05/Definitions.lean#L47)<br>[`Ch1.MechIntervention.IsStructural`](LTIntRelease/Chapter01/Section05/Definitions.lean#L53)<br>[`Ch1.Mechanism.SameStructure`](LTIntRelease/Chapter01/Section05/Definitions.lean#L42) | — |
| <a name="statement-61"></a>Example 61 | 1.5 | not formalized | — | — |
| <a name="statement-62"></a>Proposition 62. Composition of interventions | 1.5 | full | [`Ch1.composition_of_interventions`](LTIntRelease/Chapter01/Section05.lean#L23) | — |
| <a name="statement-63"></a>Definition 63. Assignment and word of operations | 1.5 | defined | [`LTabs.A06.assignSlot`](LTIntRelease/Support/LTabs/A06/Operations.lean#L62)<br>[`Ch1.wordResult`](LTIntRelease/Chapter01/Section05/Definitions.lean#L63) | — |
| <a name="statement-64"></a>Proposition 64. Independent assignments and order | 1.5 | full | [`Ch1.independent_assignments_and_order`](LTIntRelease/Chapter01/Section05.lean#L54) | — |
| <a name="statement-65"></a>Definition 65. Contribution multipliers | 1.5 | defined | [`LTabs.A06.gateSum`](LTIntRelease/Support/LTabs/A06/Operations.lean#L101) | — |
| <a name="statement-66"></a>Proposition 66. Exact effect of switching off | 1.5 | full | [`Ch1.exact_effect_of_switching_off`](LTIntRelease/Chapter01/Section05.lean#L110) | — |
| <a name="statement-67"></a>Definition 67. Admissible configuration function | 1.5 | defined | [`Ch1.ConfigurationSystem`](LTIntRelease/Chapter01/Section05/Definitions.lean#L96)<br>[`Ch1.ConfigurationSystem.mechanism`](LTIntRelease/Chapter01/Section05/Definitions.lean#L111)<br>[`Ch1.ConfigurationSystem.configFunction`](LTIntRelease/Chapter01/Section05/Definitions.lean#L117)<br>[`Ch1.ConfigurationSystem.fullFunction`](LTIntRelease/Chapter01/Section05/Definitions.lean#L123) | — |
| <a name="statement-68"></a>Definition 68. Interaction coefficient | 1.5 | defined | [`Ch1.interactionCoefficient`](LTIntRelease/Chapter01/Section05/Definitions.lean#L133) | — |
| <a name="statement-69"></a>Theorem 69. Finite inversion and additivity | 1.5 | full | [`Ch1.finite_inversion_and_additivity`](LTIntRelease/Chapter01/Section05.lean#L158) | — |
| <a name="statement-70"></a>Definition 70. Consistent intervention | 1.5 | defined | [`LTabs.A09.transport`](LTIntRelease/Support/LTabs/A09/Operations.lean#L12) | — |
| <a name="statement-71"></a>Proposition 71. Transport of a composition | 1.5 | full | [`Ch1.transport_of_a_composition`](LTIntRelease/Chapter01/Section05.lean#L193) | — |
| <a name="statement-72"></a>Definition 72. Configuration and observation | 1.5 | defined | [`Ch1.ConfigurationObservation`](LTIntRelease/Chapter01/Section05/Definitions.lean#L150)<br>[`Ch1.ConfigurationObservation.value`](LTIntRelease/Chapter01/Section05/Definitions.lean#L166) | — |
| <a name="statement-73"></a>Definition 73. Minimal cardinality of a satisfying configuration | 1.5 | defined | [`Ch1.ConfigurationObservation.satisfying`](LTIntRelease/Chapter01/Section05/Definitions.lean#L178)<br>[`Ch1.ConfigurationObservation.minimalCardinality`](LTIntRelease/Chapter01/Section05/Definitions.lean#L184)<br>[`Ch1.ConfigurationObservation.IsMinimalByCardinality`](LTIntRelease/Chapter01/Section05/Definitions.lean#L190)<br>[`Ch1.ConfigurationObservation.IsMinimalByInclusion`](LTIntRelease/Chapter01/Section05/Definitions.lean#L196)<br>[`Ch1.ConfigurationObservation.slice`](LTIntRelease/Chapter01/Section05/Definitions.lean#L173) | — |
| <a name="statement-74"></a>Example 74 | 1.5 | not formalized | — | — |
| <a name="statement-75"></a>Theorem 75. Invariance of the configuration characteristic | 1.5 | full | [`Ch1.invariance_of_configuration_characteristic`](LTIntRelease/Chapter01/Section05.lean#L242) | — |
| <a name="statement-76"></a>Proposition 76. Transport of constants and projections | 1.5 | full | [`Ch1.transport_of_constants_and_projections`](LTIntRelease/Chapter01/Section05.lean#L299) | — |
| <a name="statement-77"></a>Proposition 77. Transport of the mean ablation | 1.5 | full | [`Ch1.transport_of_the_mean_ablation`](LTIntRelease/Chapter01/Section05.lean#L327) | — |
| <a name="statement-78"></a>Theorem 78. Transport of the joint law | 1.5 | full | [`Ch1.transport_of_the_joint_law`](LTIntRelease/Chapter01/Section05.lean#L363) | — |
| <a name="statement-79"></a>Definition 79. Decoding interface | 1.6 | defined | [`Ch1.DecodingInterface`](LTIntRelease/Chapter01/Section06/Definitions.lean#L38) | — |
| <a name="statement-80"></a>Definition 80. Maximum selection and its uniqueness | 1.6 | defined | [`LTabs.A07.Greedy`](LTIntRelease/Support/LTabs/A07/Core.lean#L12)<br>[`LTabs.A07.strictRegion`](LTIntRelease/Support/LTabs/A07/Core.lean#L18)<br>[`LTabs.A07.pointKernel`](LTIntRelease/Support/LTabs/A07/Core.lean#L29) | — |
| <a name="statement-81"></a>Definition 81. Stochastic kernel | 1.6 | defined | [`Ch1.MeasurableKernel`](LTIntRelease/Chapter01/Section06/Definitions.lean#L59) | — |
| <a name="statement-82"></a>Definition 82. Pairwise and minimum margins | 1.6 | defined | [`LTabs.A07.margin`](LTIntRelease/Support/LTabs/A07/Core.lean#L167)<br>[`LTabs.A07.competitors`](LTIntRelease/Support/LTabs/A07/Core.lean#L180)<br>[`LTabs.A07.minMargin`](LTIntRelease/Support/LTabs/A07/Core.lean#L184) | — |
| <a name="statement-83"></a>Lemma 83. Change of margins | 1.6 | full | [`Ch1.margin_change`](LTIntRelease/Chapter01/Section06.lean#L38) | — |
| <a name="statement-84"></a>Definition 84. Softmax with temperature | 1.6 | defined | [`LTabs.A07.softmaxT`](LTIntRelease/Support/LTabs/A07/Decoders.lean#L104) | — |
| <a name="statement-85"></a>Example 85 | 1.6 | not formalized | — | — |
| <a name="statement-86"></a>Corollary 86. Stability of a unique maximum | 1.6 | full | [`Ch1.unique_max_stable`](LTIntRelease/Chapter01/Section06.lean#L93) | — |
| <a name="statement-87"></a>Definition 87. Joint record of the computation | 1.6 | defined | [`Ch1.JointRecord`](LTIntRelease/Chapter01/Section06/Definitions.lean#L77)<br>[`Ch1.JointRecord.W`](LTIntRelease/Chapter01/Section06/Definitions.lean#L111)<br>[`Ch1.JointRecord.law`](LTIntRelease/Chapter01/Section06/Definitions.lean#L118)<br>[`Ch1.SigmaRecord`](LTIntRelease/Chapter01/Section06/Definitions.lean#L130)<br>[`Ch1.FamilyRecord`](LTIntRelease/Chapter01/Section06/Definitions.lean#L153)<br>[`Ch1.JointRecord.toFamily`](LTIntRelease/Chapter01/Section06/Lemmas/Records.lean#L379)<br>[`Ch1.RecordSpace`](LTIntRelease/Chapter01/Section06/Definitions.lean#L107) | — |
| <a name="statement-88"></a>Definition 88. Finite generation protocol | 1.6 | defined | [`Ch1.FiniteProtocol`](LTIntRelease/Chapter01/Section06/Definitions.lean#L206)<br>[`Ch5.MetricModel.T`](LTIntRelease/Chapter05/Section07/Definitions.lean#L91) | — |
| <a name="statement-89"></a>Theorem 89. Joint measure of a finite autoregression | 1.6 | full | [`Ch1.joint_measure`](LTIntRelease/Chapter01/Section06.lean#L182) | — |
| <a name="statement-90"></a>Theorem 90. Conditional law after a prefix is observed | 1.6 | full | [`Ch1.conditional_after_prefix`](LTIntRelease/Chapter01/Section06.lean#L260) | — |
| <a name="statement-91"></a>Definition 91. Total variation and relative entropy | 1.6 | defined | [`Ch1.tvDist`](LTIntRelease/Chapter01/Section06/Definitions.lean#L288)<br>[`Ch1.relEntropy`](LTIntRelease/Chapter01/Section06/Definitions.lean#L293) | — |
| <a name="statement-92"></a>Proposition 92. Total variation through stepwise differences | 1.6 | full | [`Ch1.tv_stepwise`](LTIntRelease/Chapter01/Section06.lean#L375) | — |
| <a name="statement-93"></a>Proposition 93. Relative entropy through stepwise differences | 1.6 | full | [`Ch1.relEntropy_stepwise`](LTIntRelease/Chapter01/Section06.lean#L433) | — |
| <a name="statement-94"></a>Definition 94. Reference program and representation | 1.6 | defined | [`Ch1.WorkingState`](LTIntRelease/Chapter01/Section06/Definitions.lean#L327)<br>[`Ch1.WorkingSequence`](LTIntRelease/Chapter01/Section06/Definitions.lean#L330)<br>[`Ch1.workingNorm`](LTIntRelease/Chapter01/Section06/Definitions.lean#L334)<br>[`Ch1.ReferenceOperation`](LTIntRelease/Chapter01/Section06/Definitions.lean#L338)<br>[`Ch1.ReferenceProgram`](LTIntRelease/Chapter01/Section06/Definitions.lean#L341)<br>[`Ch1.ReferenceProgram.run`](LTIntRelease/Chapter01/Section06/Definitions.lean#L345)<br>[`Ch1.Representation`](LTIntRelease/Chapter01/Section06/Definitions.lean#L360)<br>[`Ch1.LengthStack`](LTIntRelease/Chapter01/Section06/Definitions.lean#L373)<br>[`Ch1.LengthStack.run`](LTIntRelease/Chapter01/Section06/Definitions.lean#L397)<br>[`Ch1.LengthStack.scores`](LTIntRelease/Chapter01/Section06/Definitions.lean#L403)<br>[`Ch1.stackRepresentation`](LTIntRelease/Chapter01/Section06/Lemmas/Bridge.lean#L195)<br>[`Ch1.LengthStack.ofStack`](LTIntRelease/Chapter01/Section06/Lemmas/LengthStacks.lean#L166)<br>[`Ch1.LengthStack.ofDivision`](LTIntRelease/Chapter01/Section06/Lemmas/LengthStacks.lean#L263)<br>[`Ch1.LengthStack.ofDivision_runFrom`](LTIntRelease/Chapter01/Section06/Lemmas/LengthStacks.lean#L281)<br>[`Ch1.LengthStack.ofDivision_run`](LTIntRelease/Chapter01/Section06/Lemmas/LengthStacks.lean#L312)<br>[`Ch1.LengthStack.ofDivision_scores`](LTIntRelease/Chapter01/Section06/Lemmas/LengthStacks.lean#L333)<br>[`Ch1.modernProfile`](LTIntRelease/Chapter01/Section06/Lemmas/ModernProfile.lean#L339)<br>[`Ch1.modern_ofStack_eq_ofDivision`](LTIntRelease/Chapter01/Section06/Lemmas/ModernProfileSteps.lean#L401)<br>[`Ch1.modernLiveEquiv`](LTIntRelease/Chapter01/Section06/Lemmas/ModernProfileSteps.lean#L378)<br>[`Ch1.modern_scores_eq_output`](LTIntRelease/Chapter01/Section06/Lemmas/ModernProfileSteps.lean#L447) | — |
| <a name="statement-95"></a>Definition 95. Component conditions | 1.6 | defined | [`Ch1.IsInitialization`](LTIntRelease/Chapter01/Section06/Definitions.lean#L412)<br>[`Ch1.StartOnlyAtZero`](LTIntRelease/Chapter01/Section06/Definitions.lean#L417)<br>[`Ch1.causalAggregation`](LTIntRelease/Chapter01/Section06/Definitions.lean#L423)<br>[`Ch1.localUpdate`](LTIntRelease/Chapter01/Section06/Definitions.lean#L433)<br>[`Ch1.LengthLocalContract`](LTIntRelease/Chapter01/Section06/Definitions.lean#L517)<br>[`Ch1.LengthScoreContract`](LTIntRelease/Chapter01/Section06/Definitions.lean#L529)<br>[`Ch1.LengthNumericReadoutContract`](LTIntRelease/Chapter01/Section06/Definitions.lean#L537)<br>[`Ch1.WeakComponentConditions`](LTIntRelease/Chapter01/Section06/Definitions.lean#L558)<br>[`Ch1.StrongComponentConditions`](LTIntRelease/Chapter01/Section06/Definitions.lean#L570)<br>[`Ch1.LengthStack.ofStack_localContract`](LTIntRelease/Chapter01/Section06/Lemmas/LengthStacks.lean#L185)<br>[`Ch1.strongComponentConditions_ofStack`](LTIntRelease/Chapter01/Section06/Lemmas/LengthStacks.lean#L213)<br>[`Ch1.weakComponentConditions_ofStack`](LTIntRelease/Chapter01/Section06/Lemmas/LengthStacks.lean#L225)<br>[`LTabs.A11.step`](LTIntRelease/Support/LTabs/A11/Primitive.lean#L46)<br>[`Ch1.step_realized`](LTIntRelease/Chapter01/Section06/Lemmas/Bridge.lean#L101)<br>[`Ch1.programReference`](LTIntRelease/Chapter01/Section06/Definitions.lean#L486)<br>[`Ch1.programReference_isElementary`](LTIntRelease/Chapter01/Section06/Lemmas/Bridge.lean#L170)<br>[`Ch1.programReference_run`](LTIntRelease/Chapter01/Section06/Lemmas/Bridge.lean#L160) | — |
| <a name="statement-96"></a>Theorem 96. Finite interpolation | 1.6 | full | [`Ch1.finite_interpolation`](LTIntRelease/Chapter01/Section06.lean#L576) | — |
| <a name="statement-97"></a>Theorem 97. Realization bridge | 1.6 | full | [`Ch1.realization_bridge`](LTIntRelease/Chapter01/Section06.lean#L654) | — |

#### Chapter 2. Mathematical Theory of Language: Semantic Patterns, Their Organization, and the Probabilistic Law

| Statement of the paper | Section | Status | Lean | Note |
|---|---|---|---|---|
| <a name="statement-98"></a>Definition 98. Signature and constructors | 2.1 | defined | [`Ch2.Vocabulary`](LTIntRelease/Chapter02/Section01/Definitions.lean#L20)<br>[`Ch2.LangSignature`](LTIntRelease/Chapter02/Section01/Definitions.lean#L110)<br>[`Ch2.LangSignature.C`](LTIntRelease/Chapter02/Section01/Definitions.lean#L130)<br>[`Ch2.ctorDom`](LTIntRelease/Chapter02/Section01/Definitions.lean#L136)<br>[`P01.Signature`](LTIntRelease/Chapter02/Core/Patterns.lean#L13)<br>[`Ch2.Regularity.Carrier`](LTIntRelease/Chapter02/Section01/Definitions.lean#L98) | — |
| <a name="statement-99"></a>Definition 99. Regular configuration | 2.1 | defined | [`Ch2.RawConfig`](LTIntRelease/Chapter02/Section01/Definitions.lean#L41)<br>[`Ch2.RawConfig.externalInterface`](LTIntRelease/Chapter02/Section01/Definitions.lean#L65)<br>[`Ch2.Vocabulary.BondEnd`](LTIntRelease/Chapter02/Section01/Definitions.lean#L72)<br>[`Ch2.RawConfig.bondEnds`](LTIntRelease/Chapter02/Section01/Definitions.lean#L77)<br>[`Ch2.Regularity`](LTIntRelease/Chapter02/Section01/Definitions.lean#L85)<br>[`Ch2.Regularity.Regular`](LTIntRelease/Chapter02/Section01/Definitions.lean#L93)<br>[`Ch2.Regularity.Carrier`](LTIntRelease/Chapter02/Section01/Definitions.lean#L98) | — |
| <a name="statement-100"></a>Example 100 | 2.1 | not formalized | — | — |
| <a name="statement-101"></a>Definition 101. Pattern | 2.2 | defined | [`Ch2.SchemeExpr`](LTIntRelease/Chapter02/Section02/Definitions.lean#L21)<br>[`Ch2.Valuation`](LTIntRelease/Chapter02/Section02/Definitions.lean#L33)<br>[`Ch2.SchemeExpr.eval`](LTIntRelease/Chapter02/Section02/Definitions.lean#L38)<br>[`Ch2.ConstructiveScheme`](LTIntRelease/Chapter02/Section02/Definitions.lean#L50)<br>[`Ch2.ConstructiveScheme.inst`](LTIntRelease/Chapter02/Section02/Definitions.lean#L64)<br>[`Ch2.PatternScheme`](LTIntRelease/Chapter02/Section02/Definitions.lean#L71)<br>[`Ch2.PatternScheme.inst`](LTIntRelease/Chapter02/Section02/Definitions.lean#L78)<br>[`Ch2.PatternScheme.Realizable`](LTIntRelease/Chapter02/Section02/Definitions.lean#L83)<br>[`Ch2.Pattern`](LTIntRelease/Chapter02/Section02/Definitions.lean#L89)<br>[`Ch2.Pattern.inst`](LTIntRelease/Chapter02/Section02/Definitions.lean#L96) | — |
| <a name="statement-102"></a>Example 102 | 2.2 | not formalized | — | — |
| <a name="statement-103"></a>Definition 103. Invariance of a pattern | 2.2 | defined | [`Ch2.Pattern.InvariantUnder`](LTIntRelease/Chapter02/Section02/Definitions.lean#L104) | — |
| <a name="statement-104"></a>Example 104 | 2.2 | not formalized | — | — |
| <a name="statement-105"></a>Definition 105. Parameterized scheme | 2.2 | defined | [`Ch2.ConstructiveScheme.toScheme`](LTIntRelease/Chapter02/Section02/Definitions.lean#L116)<br>[`P01.Scheme.graph`](LTIntRelease/Chapter02/Core/Patterns.lean#L69)<br>[`P01.Scheme.instances`](LTIntRelease/Chapter02/Core/Patterns.lean#L74) | — |
| <a name="statement-106"></a>Example 106 | 2.2 | not formalized | — | — |
| <a name="statement-107"></a>Lemma 107. Joint substitution into a scheme | 2.2 | full | [`Ch2.joint_substitution`](LTIntRelease/Chapter02/Section02.lean#L31) | — |
| <a name="statement-108"></a>Remark 108. Schemes over composite objects | 2.2 | not formalized | — | — |
| <a name="statement-109"></a>Definition 109. Partial composition of patterns | 2.3 | defined | [`Ch2.jointDomain`](LTIntRelease/Chapter02/Section03/Definitions.lean#L21)<br>[`Literature.ModernCausal.DenseDecoder.D`](LTIntRelease/Support/Literature/ModernDenseDecoder.lean#L258)<br>[`Ch2.compositionInstances`](LTIntRelease/Chapter02/Section03/Definitions.lean#L27)<br>[`P01.jointImage`](LTIntRelease/Chapter02/Core/Patterns.lean#L20)<br>[`Ch2.compositionInstances_eq_jointImage`](LTIntRelease/Chapter02/Section03/Lemmas/Composition.lean#L14)<br>[`Ch2.ConstructiveScheme.compose`](LTIntRelease/Chapter02/Section03/Definitions.lean#L75)<br>[`Ch2.PatternScheme.compose`](LTIntRelease/Chapter02/Section03/Definitions.lean#L187)<br>[`Ch2.composePattern`](LTIntRelease/Chapter02/Section03/Definitions.lean#L215)<br>[`Ch6.JointPrice.B`](LTIntRelease/Chapter06/Section08/Definitions.lean#L85)<br>[`Ch2.composePattern_inst`](LTIntRelease/Chapter02/Section03/Lemmas/Composition.lean#L25)<br>[`Ch2.ConstructiveScheme.composeTy`](LTIntRelease/Chapter02/Section03/Definitions.lean#L54)<br>[`Ch2.ConstructiveScheme.composeVal`](LTIntRelease/Chapter02/Section03/Definitions.lean#L58)<br>[`Ch2.ConstructiveScheme.composeVar`](LTIntRelease/Chapter02/Section03/Definitions.lean#L63)<br>[`Ch2.ConstructiveScheme.composeArg`](LTIntRelease/Chapter02/Section03/Definitions.lean#L68)<br>[`Ch2.PatternScheme.constructive?`](LTIntRelease/Chapter02/Section03/Definitions.lean#L169) | — |
| <a name="statement-110"></a>Example 110 | 2.3 | not formalized | — | — |
| <a name="statement-111"></a>Definition 111. Specialization and abstraction | 2.3 | defined | [`Ch2.ConstructiveScheme.specialize`](LTIntRelease/Chapter02/Section03/Definitions.lean#L231)<br>[`Ch2.IsAbstraction`](LTIntRelease/Chapter02/Section03/Definitions.lean#L237) | — |
| <a name="statement-112"></a>Lemma 112. Joint composition of schemes | 2.3 | full | [`Ch2.joint_composition`](LTIntRelease/Chapter02/Section03.lean#L30) | — |
| <a name="statement-113"></a>Definition 113. Relational block, joint relation, and interface | 2.3 | defined | [`Ch2.RelBlock`](LTIntRelease/Chapter02/Section03/Definitions.lean#L287)<br>[`Ch2.jointRelation`](LTIntRelease/Chapter02/Section03/Definitions.lean#L253)<br>[`Ch6.JointState.J`](LTIntRelease/Chapter06/Section08/Definitions.lean#L43)<br>[`P01.Interface`](LTIntRelease/Chapter02/Core/Relations.lean#L45)<br>[`Ch2.interfaceVariables`](LTIntRelease/Chapter02/Section03/Definitions.lean#L259)<br>[`Ch2.interfaceRelation`](LTIntRelease/Chapter02/Section03/Definitions.lean#L264)<br>[`Ch2.ExternalContext`](LTIntRelease/Chapter02/Section03/Definitions.lean#L298)<br>[`Ch2.ExternalContext.observe`](LTIntRelease/Chapter02/Section03/Definitions.lean#L330)<br>[`Ch2.testContext`](LTIntRelease/Chapter02/Section03/Definitions.lean#L336)<br>[`Ch2.Indistinguishable`](LTIntRelease/Chapter02/Section03/Definitions.lean#L345) | — |
| <a name="statement-114"></a>Theorem 114. Exact projection of a relational block | 2.3 | full | [`Ch2.exact_projection`](LTIntRelease/Chapter02/Section03.lean#L57) | — |
| <a name="statement-115"></a>Theorem 115. Sufficiency of the interface and repeated encapsulation | 2.3 | full | [`Ch2.interface_sufficiency`](LTIntRelease/Chapter02/Section03.lean#L82) | — |
| <a name="statement-116"></a>Example 116 | 2.3 | not formalized | — | — |
| <a name="statement-117"></a>Theorem 117. Variable elimination over a commutative semiring | 2.3 | full | [`Ch2.variable_elimination`](LTIntRelease/Chapter02/Section03.lean#L104) | — |
| <a name="statement-118"></a>Corollary 118. Sufficiency and necessity of the block marginal | 2.3 | full | [`Ch2.block_marginal`](LTIntRelease/Chapter02/Section03.lean#L124) | — |
| <a name="statement-119"></a>Remark 119. A shared variable on the interface | 2.3 | not formalized | — | — |
| <a name="statement-120"></a>Definition 120. Generated hierarchy | 2.4 | defined | [`P01.Level`](LTIntRelease/Chapter02/Core/Patterns.lean#L166)<br>[`P01.Generated`](LTIntRelease/Chapter02/Core/Patterns.lean#L191) | — |
| <a name="statement-121"></a>Example 121 | 2.4 | not formalized | — | — |
| <a name="statement-122"></a>Theorem 122. Closure and structural induction | 2.4 | full | [`Ch2.closure_and_induction`](LTIntRelease/Chapter02/Section04.lean#L24) | — |
| <a name="statement-123"></a>Definition 123. Term graph | 2.4 | defined | [`Ch2.TermGraph`](LTIntRelease/Chapter02/Section04/Definitions.lean#L31)<br>[`Ch2.TermGraph.edge`](LTIntRelease/Chapter02/Section04/Definitions.lean#L51)<br>[`Ch2.TermGraph.IsRoot`](LTIntRelease/Chapter02/Section04/Definitions.lean#L56)<br>[`Ch2.History`](LTIntRelease/Chapter02/Section04/Definitions.lean#L62)<br>[`Ch2.History.rootValue`](LTIntRelease/Chapter02/Section04/Definitions.lean#L72)<br>[`Ch2.formationEdge`](LTIntRelease/Chapter02/Section04/Definitions.lean#L21) | — |
| <a name="statement-124"></a>Example 124 | 2.4 | not formalized | — | — |
| <a name="statement-125"></a>Lemma 125. Order and rank of a graph | 2.4 | full | [`Ch2.order_and_rank`](LTIntRelease/Chapter02/Section04.lean#L48) | — |
| <a name="statement-126"></a>Definition 126. Order of an occurrence and superimposed family of occurrences | 2.4 | defined | [`Ch2.TermGraph.order`](LTIntRelease/Chapter02/Section04/Definitions.lean#L91)<br>[`Ch2.IsRank`](LTIntRelease/Chapter02/Section04/Definitions.lean#L82)<br>[`Ch2.TermGraph.order_isRank`](LTIntRelease/Chapter02/Section04/Lemmas.lean#L84)<br>[`Ch2.SuperimposedFamily`](LTIntRelease/Chapter02/Section04/Definitions.lean#L107)<br>[`Ch2.RuleLabel.node`](LTIntRelease/Chapter02/Section16/Definitions.lean#L374)<br>[`Ch2.SuperimposedFamily.ConsistentIdentification`](LTIntRelease/Chapter02/Section04/Definitions.lean#L133)<br>[`Ch2.SuperimposedFamily.finite_union`](LTIntRelease/Chapter02/Section04/Lemmas.lean#L125)<br>[`Ch2.SuperimposedFamily.union_rank`](LTIntRelease/Chapter02/Section04/Lemmas.lean#L233) | — |
| <a name="statement-127"></a>Example 127 | 2.4 | not formalized | — | — |
| <a name="statement-128"></a>Definition 128. Expression, content, and denotation | 2.5 | defined | [`Ch2.ExpressionSystem`](LTIntRelease/Chapter02/Section05/Definitions.lean#L23)<br>[`Ch8.CatalogExecution.y`](LTIntRelease/Chapter08/Section06/Definitions.lean#L98)<br>[`Ch2.ExpressionSystem.Compositional`](LTIntRelease/Chapter02/Section05/Definitions.lean#L55)<br>[`Ch2.ExpressionSystem.Parses`](LTIntRelease/Chapter02/Section05/Definitions.lean#L64)<br>[`Ch2.ExpressionSystem.Sem`](LTIntRelease/Chapter02/Section05/Definitions.lean#L69) | — |
| <a name="statement-129"></a>Example 129 | 2.5 | not formalized | — | — |
| <a name="statement-130"></a>Definition 130. Expressibility | 2.5 | defined | [`Ch2.ExpressionSystem.L`](LTIntRelease/Chapter02/Section05/Definitions.lean#L76)<br>[`Ch2.ExpressionSystem.WeaklyExpressible`](LTIntRelease/Chapter02/Section05/Definitions.lean#L81)<br>[`Ch2.ExpressionSystem.UnambiguouslyExpressible`](LTIntRelease/Chapter02/Section05/Definitions.lean#L86) | — |
| <a name="statement-131"></a>Example 131 | 2.5 | not formalized | — | — |
| <a name="statement-132"></a>Definition 132. Unconditionally asserted propositions | 2.5 | defined | [`Ch2.AssertionData`](LTIntRelease/Chapter02/Section05/Definitions.lean#L99)<br>[`Ch2.AssertionData.complete`](LTIntRelease/Chapter02/Section05/Definitions.lean#L121)<br>[`Ch2.AssertionData.unconditional`](LTIntRelease/Chapter02/Section05/Definitions.lean#L128) | — |
| <a name="statement-133"></a>Example 133 | 2.5 | not formalized | — | — |
| <a name="statement-134"></a>Definition 134. Contextual equivalence | 2.6 | defined | [`Ch2.ClosedExpr`](LTIntRelease/Chapter02/Section06/Definitions.lean#L30)<br>[`Ch2.HoleExpr`](LTIntRelease/Chapter02/Section06/Definitions.lean#L50)<br>[`Ch2.HoleExpr.eval`](LTIntRelease/Chapter02/Section06/Definitions.lean#L68)<br>[`Ch2.strictArgs`](LTIntRelease/Chapter02/Section06/Definitions.lean#L24)<br>[`Ch2.ContextualEquiv`](LTIntRelease/Chapter02/Section06/Definitions.lean#L79)<br>[`Ch2.contextualEquiv_iff`](LTIntRelease/Chapter02/Section06/Lemmas.lean#L173)<br>[`P01.ContextEquiv`](LTIntRelease/Chapter02/Core/Observation.lean#L59)<br>[`P01.IsContext`](LTIntRelease/Chapter02/Core/Observation.lean#L41)<br>[`P01.contextEquiv_setoid`](LTIntRelease/Chapter02/Core/Observation.lean#L82)<br>[`Ch2.ClosedExpr.eval`](LTIntRelease/Chapter02/Section06/Definitions.lean#L39) | — |
| <a name="statement-135"></a>Example 135 | 2.6 | not formalized | — | — |
| <a name="statement-136"></a>Definition 136. Strong congruence | 2.6 | defined | [`P01.StrongCongruence`](LTIntRelease/Chapter02/Core/Observation.lean#L175)<br>[`Ch2.ContainedInKernel`](LTIntRelease/Chapter02/Section06/Definitions.lean#L92) | — |
| <a name="statement-137"></a>Theorem 137. Greatest strong observational congruence | 2.6 | full | [`Ch2.greatest_strong_observational_congruence`](LTIntRelease/Chapter02/Section06.lean#L31) | — |
| <a name="statement-138"></a>Theorem 138. Universal property of a sufficient abstraction | 2.6 | full | [`Ch2.universal_property_sufficient_abstraction`](LTIntRelease/Chapter02/Section06.lean#L61) | — |
| <a name="statement-139"></a>Theorem 139. Refinement of observations | 2.6 | full | [`Ch2.refinement_of_observations`](LTIntRelease/Chapter02/Section06.lean#L89) | — |
| <a name="statement-140"></a>Definition 140. Elementary context, depth, and k-equivalence | 2.7 | defined | [`P01R.IsContextN`](LTIntRelease/Chapter02/Revised/Graded.lean#L26)<br>[`P01R.GradedRec`](LTIntRelease/Chapter02/Revised/Graded.lean#L88) | — |
| <a name="statement-141"></a>Example 141 | 2.7 | not formalized | — | — |
| <a name="statement-142"></a>Remark 142. Contexts as compositions of elementary ones | 2.7 | not formalized | — | — |
| <a name="statement-143"></a>Proposition 143. Characterization by depth | 2.7 | full | [`Ch2.characterization_by_depth`](LTIntRelease/Chapter02/Section07.lean#L23) | — |
| <a name="statement-144"></a>Proposition 144. Transfer of k-equivalence | 2.7 | full | [`Ch2.transfer_of_k_equivalence`](LTIntRelease/Chapter02/Section07.lean#L39) | — |
| <a name="statement-145"></a>Theorem 145. Stabilization and exact bound on depth | 2.7 | full | [`Ch2.stabilization_exact_depth_bound`](LTIntRelease/Chapter02/Section07.lean#L59) | — |
| <a name="statement-146"></a>Definition 146. System of contexts and its equivalence | 2.7 | defined | [`Ch2.ExprContextSystem`](LTIntRelease/Chapter02/Section07/Definitions.lean#L37)<br>[`Ch2.ExprContextSystem.Equiv`](LTIntRelease/Chapter02/Section07/Definitions.lean#L44)<br>[`P01R.ContextSystem`](LTIntRelease/Chapter02/Revised/Graded.lean#L425)<br>[`P01R.KEquiv`](LTIntRelease/Chapter02/Revised/Graded.lean#L433)<br>[`Ch2.SufficientSystem`](LTIntRelease/Chapter02/Section07/Definitions.lean#L31) | — |
| <a name="statement-147"></a>Theorem 147. Finite criterion of sufficiency of a system of contexts | 2.7 | full | [`Ch2.finite_criterion_of_sufficiency`](LTIntRelease/Chapter02/Section07.lean#L124) | — |
| <a name="statement-148"></a>Proposition 148. Finite separating subsystem | 2.7 | full | [`Ch2.finite_separating_subsystem`](LTIntRelease/Chapter02/Section07.lean#L162) | — |
| <a name="statement-149"></a>Definition 149. Quotient structure of language and its covered part | 2.7 | defined | [`Ch2.quotientSignature`](LTIntRelease/Chapter02/Section07/Definitions.lean#L80)<br>[`Ch2.coveredPart`](LTIntRelease/Chapter02/Section07/Definitions.lean#L94)<br>[`Ch2.classObs`](LTIntRelease/Chapter02/Section06/Definitions.lean#L113)<br>[`Ch2.classOp`](LTIntRelease/Chapter02/Section06/Definitions.lean#L106)<br>[`P01R.signature`](LTIntRelease/Chapter02/Revised/Graded.lean#L612) | — |
| <a name="statement-150"></a>Example 150 | 2.7 | not formalized | — | — |
| <a name="statement-151"></a>Definition 151. Semantic unit | 2.7 | defined | [`Ch2.SemanticUnit`](LTIntRelease/Chapter02/Section07/Definitions.lean#L105)<br>[`Ch2.ExpressionSystem.valueOf`](LTIntRelease/Chapter02/Section07/Definitions.lean#L115)<br>[`Ch2.ExpressionSystem.expressedUnit`](LTIntRelease/Chapter02/Section07/Definitions.lean#L119)<br>[`Ch2.ExpressionSystem.Expresses`](LTIntRelease/Chapter02/Section07/Definitions.lean#L123) | — |
| <a name="statement-152"></a>Example 152 | 2.7 | not formalized | — | — |
| <a name="statement-153"></a>Lemma 153. Passage from a parse to the value of a unit | 2.7 | full | [`Ch2.passage_parse_to_unit_value`](LTIntRelease/Chapter02/Section07.lean#L199) | — |
| <a name="statement-154"></a>Definition 154. Semantic operation and correctness of inference | 2.8 | defined | [`Ch2.SemanticOperation`](LTIntRelease/Chapter02/Section08/Definitions.lean#L15)<br>[`Ch2.TruthData`](LTIntRelease/Chapter02/Section08/Definitions.lean#L22)<br>[`Ch2.TruthData.PremisesTrue`](LTIntRelease/Chapter02/Section08/Definitions.lean#L30)<br>[`Ch2.CorrectOperation`](LTIntRelease/Chapter02/Section08/Definitions.lean#L40)<br>[`Ch2.CorrectInference`](LTIntRelease/Chapter02/Section08/Definitions.lean#L51)<br>[`Ch2.SatisfiesContract`](LTIntRelease/Chapter02/Section08/Definitions.lean#L62) | — |
| <a name="statement-155"></a>Lemma 155. Composition of relations | 2.8 | full | [`Ch2.composition_of_relations`](LTIntRelease/Chapter02/Section08.lean#L19) | — |
| <a name="statement-156"></a>Example 156 | 2.8 | not formalized | — | — |
| <a name="statement-157"></a>Definition 157. Description of a law | 2.8 | defined | [`Ch2.RelationExprs`](LTIntRelease/Chapter02/Section08/Definitions.lean#L78)<br>[`Ch2.LawDescription`](LTIntRelease/Chapter02/Section08/Definitions.lean#L96)<br>[`Ch2.LawDescription.IsTrue`](LTIntRelease/Chapter02/Section08/Definitions.lean#L108) | — |
| <a name="statement-158"></a>Example 158 | 2.8 | not formalized | — | — |
| <a name="statement-159"></a>Definition 159. Finite probabilistic language | 2.9 | defined | [`Ch2.IsText`](LTIntRelease/Chapter02/Section09/Definitions.lean#L19)<br>[`Ch2.Text`](LTIntRelease/Chapter02/Section09/Definitions.lean#L24)<br>[`Ch2.FiniteLanguage`](LTIntRelease/Chapter02/Section09/Definitions.lean#L36) | — |
| <a name="statement-160"></a>Example 160 | 2.9 | not formalized | — | — |
| <a name="statement-161"></a>Definition 161. Cylinder, continuation law, and text context | 2.9 | defined | [`Ch2.FiniteLanguage.cyl`](LTIntRelease/Chapter02/Section09/Definitions.lean#L80)<br>[`Ch2.FiniteLanguage.P`](LTIntRelease/Chapter02/Section09/Definitions.lean#L84)<br>[`Ch2.FiniteLanguage.cont`](LTIntRelease/Chapter02/Section09/Definitions.lean#L88)<br>[`Ch2.FiniteLanguage.IsTextContext`](LTIntRelease/Chapter02/Section09/Definitions.lean#L92)<br>[`Ch2.FiniteLanguage.ctxLaw`](LTIntRelease/Chapter02/Section09/Definitions.lean#L95)<br>[`Ch2.FiniteLanguage.IsAdmissibleFamily`](LTIntRelease/Chapter02/Section09/Definitions.lean#L99) | — |
| <a name="statement-162"></a>Example 162 | 2.9 | not formalized | — | — |
| <a name="statement-163"></a>Definition 163. Hierarchy of continuation observations | 2.9 | defined | [`Ch2.ObsHierarchy`](LTIntRelease/Chapter02/Section09/Definitions.lean#L110)<br>[`Ch2.FiniteLanguage.levelLaw`](LTIntRelease/Chapter02/Section09/Definitions.lean#L130)<br>[`Ch5.IsObservationHierarchy`](LTIntRelease/Chapter05/Section03/Definitions.lean#L111) | — |
| <a name="statement-164"></a>Example 164 | 2.9 | not formalized | — | — |
| <a name="statement-165"></a>Definition 165. Joint distribution | 2.9 | defined | [`Ch2.FiniteLanguage.jointMass`](LTIntRelease/Chapter02/Section09/Definitions.lean#L139)<br>[`Ch2.FiniteLanguage.jointDist`](LTIntRelease/Chapter02/Section09/Definitions.lean#L145) | — |
| <a name="statement-166"></a>Example 166 | 2.9 | not formalized | — | — |
| <a name="statement-167"></a>Proposition 167. Refinement law and generating process | 2.9 | full | [`Ch2.refinement_law`](LTIntRelease/Chapter02/Section09.lean#L37) | — |
| <a name="statement-168"></a>Definition 168. Factor system and block mass | 2.10 | defined | [`Ch2.FactorSystem`](LTIntRelease/Chapter02/Section10/Definitions.lean#L22)<br>[`Ch2.FactorSystem.Ψ`](LTIntRelease/Chapter02/Section10/Definitions.lean#L46)<br>[`Ch2.FactorSystem.blockVars`](LTIntRelease/Chapter02/Section10/Definitions.lean#L49)<br>[`Ch2.FactorSystem.blockFactor`](LTIntRelease/Chapter02/Section10/Definitions.lean#L52)<br>[`Ch2.FactorSystem.IsInterface`](LTIntRelease/Chapter02/Section10/Definitions.lean#L57)<br>[`Ch2.FactorSystem.blockMass`](LTIntRelease/Chapter02/Section10/Definitions.lean#L64)<br>[`Ch2.FactorSystem.continuationLaw`](LTIntRelease/Chapter02/Section10/Definitions.lean#L70) | — |
| <a name="statement-169"></a>Example 169 | 2.10 | not formalized | — | — |
| <a name="statement-170"></a>Theorem 170. Factorization of the law through the block mass | 2.10 | full | [`Ch2.factorization_through_block_mass`](LTIntRelease/Chapter02/Section10.lean#L26) | — |
| <a name="statement-171"></a>Proposition 171. Composition of blocks | 2.10 | full | [`Ch2.composition_of_blocks`](LTIntRelease/Chapter02/Section10.lean#L59) | — |
| <a name="statement-172"></a>Definition 172. Kernel of a fragment and its operator | 2.10 | defined | [`Ch2.FragmentKernel`](LTIntRelease/Chapter02/Section10/Definitions.lean#L87)<br>[`Ch2.FragmentKernel.operator`](LTIntRelease/Chapter02/Section10/Definitions.lean#L98)<br>[`Ch2.ProjRel`](LTIntRelease/Chapter02/Section10/Definitions.lean#L115)<br>[`Ch2.NonzeroMass`](LTIntRelease/Chapter02/Section10/Definitions.lean#L118)<br>[`Ch2.projSetoid`](LTIntRelease/Chapter02/Section10/Definitions.lean#L121)<br>[`Ch2.ProjectiveObject`](LTIntRelease/Chapter02/Section10/Definitions.lean#L135) | — |
| <a name="statement-173"></a>Example 173 | 2.10 | not formalized | — | — |
| <a name="statement-174"></a>Proposition 174. Fragment operators | 2.10 | full | [`Ch2.fragment_operators`](LTIntRelease/Chapter02/Section10.lean#L109) | — |
| <a name="statement-175"></a>Definition 175. Deterministic kernel | 2.10 | defined | [`Ch2.detKernel`](LTIntRelease/Chapter02/Section10/Definitions.lean#L146)<br>[`Ch2.massAction`](LTIntRelease/Chapter02/Section10/Definitions.lean#L150)<br>[`Ch2.strictExt`](LTIntRelease/Chapter02/Section10/Definitions.lean#L155) | — |
| <a name="statement-176"></a>Example 176 | 2.10 | not formalized | — | — |
| <a name="statement-177"></a>Proposition 177. Linear form of constructors | 2.10 | full | [`Ch2.linear_form_of_constructors`](LTIntRelease/Chapter02/Section10.lean#L148) | — |
| <a name="statement-178"></a>Definition 178. Mass algebra | 2.10 | defined | [`Ch2.MassOp`](LTIntRelease/Chapter02/Section10/Definitions.lean#L175)<br>[`Ch2.massSignature`](LTIntRelease/Chapter02/Section10/Definitions.lean#L215)<br>[`Ch2.ClosedVal`](LTIntRelease/Chapter02/Section10/Definitions.lean#L223)<br>[`Ch2.IsMassContext`](LTIntRelease/Chapter02/Section10/Definitions.lean#L236)<br>[`Ch2.MassEquiv`](LTIntRelease/Chapter02/Section10/Definitions.lean#L251)<br>[`P01R.Mass`](LTIntRelease/Chapter02/Revised/Masses.lean#L401)<br>[`P01R.massObs`](LTIntRelease/Chapter02/Revised/Masses.lean#L406)<br>[`P01R.Homogeneous`](LTIntRelease/Chapter02/Revised/Masses.lean#L472)<br>[`Ch2.massEquiv_univ_iff`](LTIntRelease/Chapter02/Section10/Lemmas.lean#L258) | — |
| <a name="statement-179"></a>Theorem 179. Congruence of the mass algebra | 2.10 | full | [`Ch2.mass_algebra_congruence`](LTIntRelease/Chapter02/Section10.lean#L250) | — |
| <a name="statement-180"></a>Corollary 180. Invariance of the composition of masses on the quotient | 2.10 | full | [`Ch2.mass_composition_invariant_on_quotient`](LTIntRelease/Chapter02/Section10.lean#L284) | — |
| <a name="statement-181"></a>Theorem 181. Identification of the fragment operator | 2.11 | full | [`Ch2.fragment_operator_identification`](LTIntRelease/Chapter02/Section11.lean#L20) | — |
| <a name="statement-182"></a>Definition 182. Predictive factor | 2.11 | defined | [`Ch2.FiniteLanguage.PredictiveSetting`](LTIntRelease/Chapter02/Section11/Definitions.lean#L24)<br>[`Ch2.FiniteLanguage.PredictiveSetting.S`](LTIntRelease/Chapter02/Section11/Definitions.lean#L39) | — |
| <a name="statement-183"></a>Example 183 | 2.11 | not formalized | — | — |
| <a name="statement-184"></a>Proposition 184. Universal property of the predictive factor | 2.11 | full | [`Ch2.predictive_factor_universal`](LTIntRelease/Chapter02/Section11.lean#L76) | — |
| <a name="statement-185"></a>Proposition 185. Order of the three equivalences | 2.11 | full | [`Ch2.three_equivalences`](LTIntRelease/Chapter02/Section11.lean#L130) | — |
| <a name="statement-186"></a>Proposition 186. Linear identifiability of the joint distribution | 2.11 | full | [`Ch2.linear_identifiability_of_joint`](LTIntRelease/Chapter02/Section11.lean#L173) | — |
| <a name="statement-187"></a>Definition 187. Posterior distribution | 2.12 | defined | [`Ch2.FiniteLanguage.resMass`](LTIntRelease/Chapter02/Section12/Definitions.lean#L27)<br>[`Ch2.FiniteLanguage.possTypes`](LTIntRelease/Chapter02/Section12/Definitions.lean#L31)<br>[`Ch2.FiniteLanguage.admFill`](LTIntRelease/Chapter02/Section12/Definitions.lean#L37)<br>[`Ch2.FiniteLanguage.postType`](LTIntRelease/Chapter02/Section12/Definitions.lean#L42)<br>[`Ch2.FiniteLanguage.ExactlyRecognized`](LTIntRelease/Chapter02/Section12/Definitions.lean#L34)<br>[`Ch2.FiniteLanguage.RecognizedWithReliability`](LTIntRelease/Chapter02/Section12/Definitions.lean#L46)<br>[`Ch2.FiniteLanguage.typeLaw`](LTIntRelease/Chapter02/Section12/Definitions.lean#L51) | — |
| <a name="statement-188"></a>Example 188 | 2.12 | not formalized | — | — |
| <a name="statement-189"></a>Remark 189. Recognition and filling | 2.12 | not formalized | — | — |
| <a name="statement-190"></a>Theorem 190. Posterior distribution | 2.12 | full | [`Ch2.posterior_distribution`](LTIntRelease/Chapter02/Section12.lean#L27) | — |
| <a name="statement-191"></a>Theorem 191. Stability of early recognition | 2.12 | full | [`Ch2.early_recognition_stable`](LTIntRelease/Chapter02/Section12.lean#L115) | — |
| <a name="statement-192"></a>Proposition 192. Geometry of type tests | 2.12 | full | [`Ch2.geometry_of_type_tests`](LTIntRelease/Chapter02/Section12.lean#L135) | — |
| <a name="statement-193"></a>Lemma 193. Late contrast | 2.12 | full | [`Ch2.late_contrast_lemma`](LTIntRelease/Chapter02/Section12.lean#L207) | — |
| <a name="statement-194"></a>Definition 194. Probability of a prefix | 2.13 | defined | [`Ch2.FiniteLanguage.P`](LTIntRelease/Chapter02/Section09/Definitions.lean#L84) | — |
| <a name="statement-195"></a>Lemma 195. Additivity of probabilities | 2.13 | full | [`Ch2.prefix_probability_additivity`](LTIntRelease/Chapter02/Section13.lean#L20) | — |
| <a name="statement-196"></a>Definition 196. Semantic hierarchy and embedding multiplicity | 2.13 | defined | [`Ch2.SemanticHierarchy`](LTIntRelease/Chapter02/Section13/Definitions.lean#L63)<br>[`Ch2.SemanticHierarchy.accUnit`](LTIntRelease/Chapter02/Section13/Definitions.lean#L87)<br>[`Ch2.SemanticHierarchy.mass`](LTIntRelease/Chapter02/Section13/Definitions.lean#L91)<br>[`Ch2.SemanticHierarchy.multiplicity`](LTIntRelease/Chapter02/Section13/Definitions.lean#L96)<br>[`Ch2.FiniteLanguage.restrict`](LTIntRelease/Chapter02/Section13/Definitions.lean#L31)<br>[`Ch2.SemanticHierarchy.typeAt`](LTIntRelease/Chapter02/Section13/Definitions.lean#L84)<br>[`Ch2.SemanticHierarchy.typeEvent`](LTIntRelease/Chapter02/Section13/Definitions.lean#L100) | — |
| <a name="statement-197"></a>Example 197 | 2.13 | not formalized | — | — |
| <a name="statement-198"></a>Lemma 198. Addition over embedding | 2.13 | full | [`Ch2.addition_over_embedding`](LTIntRelease/Chapter02/Section13.lean#L47) | — |
| <a name="statement-199"></a>Definition 199. Variants of a level of the hierarchy | 2.13 | defined | [`Ch2.SemanticHierarchy.variants`](LTIntRelease/Chapter02/Section13/Definitions.lean#L107)<br>[`Ch2.SemanticHierarchy.variantSupport`](LTIntRelease/Chapter02/Section13/Definitions.lean#L111)<br>[`Ch2.SemanticHierarchy.ExactlyRecognized`](LTIntRelease/Chapter02/Section13/Definitions.lean#L116)<br>[`Ch2.SemanticHierarchy.RecognizedWithReliability`](LTIntRelease/Chapter02/Section13/Definitions.lean#L122)<br>[`Ch2.SemanticHierarchy.condOnUnit`](LTIntRelease/Chapter02/Section13/Definitions.lean#L128) | — |
| <a name="statement-200"></a>Lemma 200. Narrowing of variants | 2.13 | full | [`Ch2.narrowing_of_variants`](LTIntRelease/Chapter02/Section13.lean#L73) | — |
| <a name="statement-201"></a>Lemma 201. The next symbol as a mixture over units | 2.13 | full | [`Ch2.next_symbol_mixture`](LTIntRelease/Chapter02/Section13.lean#L106) | — |
| <a name="statement-202"></a>Definition 202. Interpretation of a complete string | 2.13 | defined | [`Ch2.AugmentedTerminal`](LTIntRelease/Chapter02/Section13/Definitions.lean#L138)<br>[`Ch2.IsCompleteContinuation`](LTIntRelease/Chapter02/Section13/Definitions.lean#L142)<br>[`Ch2.completeContinuations`](LTIntRelease/Chapter02/Section13/Definitions.lean#L164)<br>[`Ch2.mem_completeContinuations`](LTIntRelease/Chapter02/Section13/Definitions.lean#L171)<br>[`Ch2.CompletionLaw`](LTIntRelease/Chapter02/Section13/Definitions.lean#L188)<br>[`Ch2.SemanticHierarchy.interp`](LTIntRelease/Chapter02/Section13/Definitions.lean#L155)<br>[`Ch2.SemanticHierarchy.variantsOfLaw`](LTIntRelease/Chapter02/Section13/Definitions.lean#L205)<br>[`Ch2.SemanticHierarchy.interpretation_properties`](LTIntRelease/Chapter02/Section13/Lemmas.lean#L468)<br>[`Ch2.SemanticHierarchy.variants_of_language_law`](LTIntRelease/Chapter02/Section13/Lemmas.lean#L552)<br>[`Ch6.SemanticSpace.Q`](LTIntRelease/Chapter06/Section04/Definitions.lean#L51)<br>[`Ch2.FiniteLanguage.completionLaw`](LTIntRelease/Chapter02/Section13/Lemmas.lean#L156)<br>[`Ch2.FiniteLanguage.sum_cont_completeContinuations`](LTIntRelease/Chapter02/Section13/Lemmas.lean#L132)<br>[`Ch2.SemanticHierarchy.variantsOfLaw_completionLaw`](LTIntRelease/Chapter02/Section13/Lemmas.lean#L599) | — |
| <a name="statement-203"></a>Lemma 203. Stability of observation classes | 2.14 | full | [`Ch2.observation_class_stability`](LTIntRelease/Chapter02/Section14.lean#L19) | — |
| <a name="statement-204"></a>Definition 204. Factor of the first constructor and the space of joint contrasts | 2.15 | defined | [`Ch2.FactorSetting`](LTIntRelease/Chapter02/Section15/Definitions.lean#L33)<br>[`Ch2.centeredSpace`](LTIntRelease/Chapter02/Section15/Definitions.lean#L87)<br>[`Ch2.firstRolesSpace`](LTIntRelease/Chapter02/Section15/Definitions.lean#L94)<br>[`Ch2.secondRolesSpace`](LTIntRelease/Chapter02/Section15/Definitions.lean#L105)<br>[`Ch2.jointContrastSpace`](LTIntRelease/Chapter02/Section15/Definitions.lean#L129)<br>[`Ch2.IsContrastSpace`](LTIntRelease/Chapter02/Section15/Definitions.lean#L134)<br>[`Ch2.OrthogonalToIndividualRoles`](LTIntRelease/Chapter02/Section15/Definitions.lean#L138)<br>[`Ch2.constructorFactor`](LTIntRelease/Chapter02/Section15/Definitions.lean#L183)<br>[`Ch2.FactorSetting.IsConstructorFactor`](LTIntRelease/Chapter02/Section15/Definitions.lean#L189)<br>[`P01R.IsHES`](LTIntRelease/Chapter02/Revised/Contrasts.lean#L573)<br>[`P01R.IsDegree`](LTIntRelease/Chapter02/Revised/Contrasts.lean#L635) | — |
| <a name="statement-205"></a>Example 205 | 2.15 | not formalized | — | — |
| <a name="statement-206"></a>Proposition 206. Joint contrasts | 2.15 | full | [`Ch2.joint_contrasts`](LTIntRelease/Chapter02/Section15.lean#L39) | — |
| <a name="statement-207"></a>Definition 207. Correlation immunity | 2.15 | defined | [`Ch2.factorCenteredSpace`](LTIntRelease/Chapter02/Section15/Definitions.lean#L154)<br>[`Ch2.FactorSetting.CorrelationImmune`](LTIntRelease/Chapter02/Section15/Definitions.lean#L170) | — |
| <a name="statement-208"></a>Example 208 | 2.15 | not formalized | — | — |
| <a name="statement-209"></a>Definition 209. Conditional relevance of a pattern | 2.15 | defined | [`Ch2.PrefixContextLaw`](LTIntRelease/Chapter02/Section15/Definitions.lean#L205)<br>[`Ch2.PrefixContextLaw.relevance`](LTIntRelease/Chapter02/Section15/Definitions.lean#L237)<br>[`P01R.cmi`](LTIntRelease/Chapter02/Revised/Demand.lean#L36)<br>[`Ch2.FiniteLanguage.prefixContextLaw`](LTIntRelease/Chapter02/Section15/Definitions.lean#L326) | — |
| <a name="statement-210"></a>Proposition 210. Properties of conditional relevance | 2.15 | known result | — | Standard mathematics, not proved again. |
| <a name="statement-211"></a>Definition 211. Functionally complete language | 2.15 | defined | [`Ch2.TextRealization`](LTIntRelease/Chapter02/Section15/Definitions.lean#L388)<br>[`Ch2.resultClass`](LTIntRelease/Chapter02/Section15/Definitions.lean#L430)<br>[`Ch2.TextRealization.manClass`](LTIntRelease/Chapter02/Section15/Definitions.lean#L435)<br>[`Ch2.TextRealization.FunctionallyComplete`](LTIntRelease/Chapter02/Section15/Definitions.lean#L451)<br>[`Ch2.TextRealization.DemandedBy`](LTIntRelease/Chapter02/Section15/Definitions.lean#L466)<br>[`Ch2.SignSpec.graph`](LTIntRelease/Chapter02/Section15/Lemmas.lean#L423)<br>[`Ch2.FiniteLanguage.IsFragment`](LTIntRelease/Chapter02/Section15/Definitions.lean#L370)<br>[`Ch2.FullSignatureBound.realization`](LTIntRelease/Chapter02/Section17/Lemmas/Realization.lean#L59)<br>[`Ch2.realization_functionallyComplete`](LTIntRelease/Chapter02/Section17/Lemmas/Realization.lean#L119)<br>[`Ch2.realization_demanded`](LTIntRelease/Chapter02/Section17/Lemmas/Realization.lean#L160) | — |
| <a name="statement-212"></a>Proposition 212. Finite separating system of text contexts | 2.15 | full | [`Ch2.separating_system_of_contexts`](LTIntRelease/Chapter02/Section15.lean#L156) | — |
| <a name="statement-213"></a>Definition 213. Carriers of the speech class | 2.16 | defined | [`Ch2.SpeechClass`](LTIntRelease/Chapter02/Section16/Definitions.lean#L26)<br>[`Ch2.SpeechClass.T`](LTIntRelease/Chapter02/Section16/Definitions.lean#L58)<br>[`Ch2.SpeechClass.R`](LTIntRelease/Chapter02/Section16/Definitions.lean#L62)<br>[`Ch2.SpeechClass.P`](LTIntRelease/Chapter02/Section16/Definitions.lean#L65)<br>[`Ch2.SpeechClass.C`](LTIntRelease/Chapter02/Section16/Definitions.lean#L68)<br>[`Ch2.SpeechClass.L`](LTIntRelease/Chapter02/Section16/Definitions.lean#L72)<br>[`Ch2.SpeechClass.S`](LTIntRelease/Chapter02/Section16/Definitions.lean#L75) | — |
| <a name="statement-214"></a>Definition 214. World, denotation, and truth | 2.16 | defined | [`Ch2.SpeechClass.den`](LTIntRelease/Chapter02/Section16/Definitions.lean#L123)<br>[`Ch2.Cat`](LTIntRelease/Chapter02/Section16/Definitions.lean#L88)<br>[`Ch2.Den`](LTIntRelease/Chapter02/Section16/Definitions.lean#L108)<br>[`P01.World`](LTIntRelease/Chapter02/Core/Language.lean#L75)<br>[`P01.denObj`](LTIntRelease/Chapter02/Core/Language.lean#L91)<br>[`P01.denRel`](LTIntRelease/Chapter02/Core/Language.lean#L119)<br>[`P01.TrueAtom`](LTIntRelease/Chapter02/Core/Language.lean#L126)<br>[`P01.TrueConj`](LTIntRelease/Chapter02/Core/Language.lean#L129)<br>[`P01.TrueLaw`](LTIntRelease/Chapter02/Core/Language.lean#L134) | — |
| <a name="statement-215"></a>Example 215 | 2.16 | not formalized | — | — |
| <a name="statement-216"></a>Definition 216. Grammar of the speech class | 2.16 | defined | [`Ch2.SpeechGrammar`](LTIntRelease/Chapter02/Section16/Definitions.lean#L144)<br>[`Ch2.RuleTree`](LTIntRelease/Chapter02/Section16/Definitions.lean#L157)<br>[`Ch2.RuleLabel`](LTIntRelease/Chapter02/Section16/Definitions.lean#L282)<br>[`Ch2.SpeechGrammar.rule`](LTIntRelease/Chapter02/Section16/Definitions.lean#L224)<br>[`Ch2.SpeechGrammar.IsParse`](LTIntRelease/Chapter02/Section16/Definitions.lean#L451)<br>[`Ch2.SpeechGrammar.Admissible`](LTIntRelease/Chapter02/Section16/Definitions.lean#L463)<br>[`Ch2.SpeechGrammar.rootAttr`](LTIntRelease/Chapter02/Section16/Definitions.lean#L466)<br>[`Ch2.SpeechGrammar.attr`](LTIntRelease/Chapter02/Section16/Definitions.lean#L233)<br>[`Ch2.SpeechGrammar.expressionSystem`](LTIntRelease/Chapter02/Section16/Definitions.lean#L518)<br>[`Ch2.SpeechGrammar.Sem`](LTIntRelease/Chapter02/Section16/Definitions.lean#L536)<br>[`Ch2.SpeechGrammar.verb`](LTIntRelease/Chapter02/Section16/Definitions.lean#L571)<br>[`Ch2.LTIntRelease.LTInt.P01.Tok.word`](LTIntRelease/Chapter02/Section16/Definitions.lean#L183)<br>[`Ch2.derives_iff_tree`](LTIntRelease/Chapter02/Section16/Lemmas/Grammar.lean#L518)<br>[`Ch6.JointState.a`](LTIntRelease/Chapter06/Section08/Definitions.lean#L58)<br>[`Ch2.rule_rhs_ne_nil`](LTIntRelease/Chapter02/Section16/Lemmas/Grammar.lean#L13)<br>[`Ch2.unary_rules_acyclic`](LTIntRelease/Chapter02/Section16/Lemmas/Grammar.lean#L22)<br>[`Ch2.yield_word_injective`](LTIntRelease/Chapter02/Section16/Lemmas/Alphabet.lean#L129)<br>[`Ch2.tokGood`](LTIntRelease/Chapter02/Section16/Lemmas/Alphabet.lean#L16)<br>[`Ch2.RuleTree.yield`](LTIntRelease/Chapter02/Section16/Definitions.lean#L191)<br>[`Ch2.SpeechGrammar.nt`](LTIntRelease/Chapter02/Section16/Definitions.lean#L396)<br>[`Ch2.RuleLabel.rhs`](LTIntRelease/Chapter02/Section16/Definitions.lean#L412)<br>[`Ch2.SpeechGrammar.localRule`](LTIntRelease/Chapter02/Section16/Definitions.lean#L476)<br>[`Ch2.rule_of_run`](LTIntRelease/Chapter02/Section16/Lemmas/Correctness.lean#L332)<br>[`Ch2.isParse_iff`](LTIntRelease/Chapter02/Section16/Lemmas/Correctness.lean#L442)<br>[`Ch2.derivesSeq_of_children`](LTIntRelease/Chapter02/Section16/Lemmas/Grammar.lean#L120)<br>[`Ch2.derives_of_isParse`](LTIntRelease/Chapter02/Section16/Lemmas/Grammar.lean#L179) | — |
| <a name="statement-217"></a>Theorem 217. Semantic correctness of the grammar | 2.16 | full | [`Ch2.semantic_correctness`](LTIntRelease/Chapter02/Section16.lean#L31) | — |
| <a name="statement-218"></a>Theorem 218. Finiteness of the semantic class | 2.16 | full | [`Ch2.finiteness`](LTIntRelease/Chapter02/Section16.lean#L65) | — |
| <a name="statement-219"></a>Theorem 219. Canonical expressibility | 2.16 | full | [`Ch2.canonical_expressibility`](LTIntRelease/Chapter02/Section16.lean#L101) | — |
| <a name="statement-220"></a>Definition 220. Semantic operations of the speech class | 2.16 | defined | [`Ch2.SpeechClass.propTriple`](LTIntRelease/Chapter02/Section16/Definitions.lean#L602)<br>[`Ch2.SpeechClass.propInverse`](LTIntRelease/Chapter02/Section16/Definitions.lean#L606)<br>[`Ch2.SpeechClass.IsNamedProp`](LTIntRelease/Chapter02/Section16/Definitions.lean#L609)<br>[`Ch2.SpeechClass.propOperation`](LTIntRelease/Chapter02/Section16/Definitions.lean#L613)<br>[`Ch2.SpeechClass.singletonOperation`](LTIntRelease/Chapter02/Section16/Definitions.lean#L619)<br>[`Ch2.SpeechClass.joinOperation`](LTIntRelease/Chapter02/Section16/Definitions.lean#L624)<br>[`Ch2.SpeechClass.lawOperation`](LTIntRelease/Chapter02/Section16/Definitions.lean#L630)<br>[`Ch2.SpeechClass.appendOperation`](LTIntRelease/Chapter02/Section16/Definitions.lean#L635)<br>[`Ch2.SpeechClass.relCompOperation`](LTIntRelease/Chapter02/Section16/Definitions.lean#L640)<br>[`Ch2.SpeechClass.pathOperation`](LTIntRelease/Chapter02/Section16/Definitions.lean#L645)<br>[`Ch2.SpeechClass.useLawOperation`](LTIntRelease/Chapter02/Section16/Definitions.lean#L650)<br>[`Ch2.SpeechClass.pathChain`](LTIntRelease/Chapter02/Section16/Definitions.lean#L674) | — |
| <a name="statement-221"></a>Theorem 221. Closure and correctness of the semantic operations | 2.16 | full | [`Ch2.operations_correct`](LTIntRelease/Chapter02/Section16.lean#L127) | — |
| <a name="statement-222"></a>Example 222. Nested descriptions | 2.16 | not formalized | — | — |
| <a name="statement-223"></a>Example 223. One content in two forms and an ambiguous lexeme | 2.16 | not formalized | — | — |
| <a name="statement-224"></a>Example 224. Conjunctions | 2.16 | not formalized | — | — |
| <a name="statement-225"></a>Example 225. Path joining and use of a law | 2.16 | not formalized | — | — |
| <a name="statement-226"></a>Example 226. Common role of two schemes | 2.16 | not formalized | — | — |
| <a name="statement-227"></a>Definition 227. Four-cycle world and two constructors | 2.17 | no separate declaration | — | Written out in the statements that use it, or used by no formalized result. |
| <a name="statement-228"></a>Proposition 228. Joint contrasts in the four-cycle world | 2.17 | excluded | — | Numerical example. |
| <a name="statement-229"></a>Definition 229. Two-contrast law | 2.17 | no separate declaration | — | Written out in the statements that use it, or used by no formalized result. |
| <a name="statement-230"></a>Proposition 230. Properties of the two-contrast law | 2.17 | excluded | — | Numerical example. |
| <a name="statement-231"></a>Definition 231. Two-contrast law with an alias | 2.17 | no separate declaration | — | Written out in the statements that use it, or used by no formalized result. |
| <a name="statement-232"></a>Proposition 232. Properties of the law with an alias | 2.17 | excluded | — | Numerical example. |
| <a name="statement-233"></a>Definition 233. Cyclic family | 2.17 | no separate declaration | — | Written out in the statements that use it, or used by no formalized result. |
| <a name="statement-234"></a>Proposition 234. Cyclic family | 2.17 | excluded | — | Numerical example. |
| <a name="statement-235"></a>Definition 235. Language of the full signature | 2.17 | defined | [`Ch2.FullSignatureBound`](LTIntRelease/Chapter02/Section17/Definitions.lean#L32)<br>[`Ch6.Element.M`](LTIntRelease/Chapter06/Section02/Definitions.lean#L97)<br>[`Ch2.FullSignatureBound.language`](LTIntRelease/Chapter02/Section17/Definitions.lean#L100)<br>[`P01R.TD`](LTIntRelease/Chapter02/Revised/WitnessSig.lean#L28)<br>[`P01R.TD.val`](LTIntRelease/Chapter02/Revised/WitnessSig.lean#L40)<br>[`P01R.termFin`](LTIntRelease/Chapter02/Revised/WitnessSig.lean#L164)<br>[`Ch2.FullSignatureBound.realization`](LTIntRelease/Chapter02/Section17/Lemmas/Realization.lean#L59)<br>[`Ch6.JointState.a`](LTIntRelease/Chapter06/Section08/Definitions.lean#L58)<br>[`Ch2.termGraphOf`](LTIntRelease/Chapter02/Section17/Lemmas/TermGraph.lean#L257) | — |
| <a name="statement-236"></a>Proposition 236. Language of the full signature | 2.17 | full | [`Ch2.language_of_full_signature`](LTIntRelease/Chapter02/Section17.lean#L35) | — |
| <a name="statement-237"></a>Example 237 | 2.17 | not formalized | — | — |

#### Chapter 3. Invariant Structure of Intermediate Representations of a Causal Transformer

| Statement of the paper | Section | Status | Lean | Note |
|---|---|---|---|---|
| <a name="statement-238"></a>Definition 238. Complete boundary of the computation | 3.1 | defined | [`Ch3.Boundary`](LTIntRelease/Chapter03/Section01/Definitions.lean#L22)<br>[`Ch3.Boundary.prefixComputation`](LTIntRelease/Chapter03/Section01/Definitions.lean#L57)<br>[`Ch3.Division.prefixSteps`](LTIntRelease/Chapter03/Section01/Definitions.lean#L304)<br>[`Ch3.Boundary.prefixComputation_eq`](LTIntRelease/Chapter03/Section01/Lemmas.lean#L25)<br>[`Ch3.Boundary.IsComplete`](LTIntRelease/Chapter03/Section01/Definitions.lean#L64)<br>[`Ch3.Boundary.isComplete`](LTIntRelease/Chapter03/Section01/Lemmas.lean#L18)<br>[`Ch3.Boundary.params`](LTIntRelease/Chapter03/Section01/Definitions.lean#L41)<br>[`Ch3.Boundary.PositionSpace`](LTIntRelease/Chapter03/Section01/Definitions.lean#L46)<br>[`Ch3.Boundary.StateSpace`](LTIntRelease/Chapter03/Section01/Definitions.lean#L50) | — |
| <a name="statement-239"></a>Definition 239. Diagram of the computation and its alignment | 3.1 | defined | [`Ch3.Diagram`](LTIntRelease/Chapter03/Section01/Definitions.lean#L82)<br>[`Ch3.Diagram.ofComputation`](LTIntRelease/Chapter03/Section01/Definitions.lean#L96)<br>[`Ch3.ArchitectureProfile.elementaryDiagram`](LTIntRelease/Chapter03/Section01/Definitions.lean#L137)<br>[`Ch3.Division.coarseDiagram`](LTIntRelease/Chapter03/Section01/Definitions.lean#L168)<br>[`Ch3.stepDiagram`](LTIntRelease/Chapter03/Section01/Definitions.lean#L187)<br>[`Ch3.Diagram.IsAlignment`](LTIntRelease/Chapter03/Section01/Definitions.lean#L115)<br>[`Ch3.ArchitectureProfile.IsMarkedAlignment`](LTIntRelease/Chapter03/Section01/Definitions.lean#L315)<br>[`Ch3.stepDiagram_isAlignment_iff`](LTIntRelease/Chapter03/Section01/Lemmas.lean#L73)<br>[`Ch3.ArchitectureProfile.IsMarkedAlignment.output_eq`](LTIntRelease/Chapter03/Section01/Lemmas.lean#L144)<br>[`Ch3.stepGraph`](LTIntRelease/Chapter03/Section01/Definitions.lean#L143) | — |
| <a name="statement-240"></a>Example 240 | 3.1 | not formalized | — | — |
| <a name="statement-241"></a>Definition 241. Representation of labeled texts | 3.1 | defined | [`Ch3.Representation`](LTIntRelease/Chapter03/Section01/Definitions.lean#L217)<br>[`Ch3.PrefixState`](LTIntRelease/Chapter03/Section01/Definitions.lean#L205)<br>[`Ch3.Representation.prefixMap`](LTIntRelease/Chapter03/Section01/Definitions.lean#L226)<br>[`Ch3.Representation.reached`](LTIntRelease/Chapter03/Section01/Definitions.lean#L229)<br>[`Ch3.Representation.AlignsPrefix`](LTIntRelease/Chapter03/Section01/Definitions.lean#L237)<br>[`Ch3.Boundary.TextFamily`](LTIntRelease/Chapter03/Section01/Definitions.lean#L246)<br>[`Ch3.Boundary.representation`](LTIntRelease/Chapter03/Section01/Definitions.lean#L260)<br>[`Ch3.Representation.table`](LTIntRelease/Chapter03/Section03/Definitions.lean#L73)<br>[`Ch3.Representation.fullState`](LTIntRelease/Chapter03/Section01/Definitions.lean#L233)<br>[`Ch3.Boundary.TextFamily.Label`](LTIntRelease/Chapter03/Section01/Definitions.lean#L253) | — |
| <a name="statement-242"></a>Definition 242. Invariant and complete invariant | 3.1 | defined | [`Ch3.TransformationClass`](LTIntRelease/Chapter03/Section01/Definitions.lean#L271)<br>[`Ch3.TransformationClass.Equivalent`](LTIntRelease/Chapter03/Section01/Definitions.lean#L284)<br>[`Ch3.TransformationClass.IsInvariant`](LTIntRelease/Chapter03/Section01/Definitions.lean#L288)<br>[`Ch3.TransformationClass.IsCompleteInvariant`](LTIntRelease/Chapter03/Section01/Definitions.lean#L292) | — |
| <a name="statement-243"></a>Example 243 | 3.1 | not formalized | — | — |
| <a name="statement-244"></a>Definition 244. Function spaces and the distinguishability relation | 3.2 | defined | [`Ch3.Representation.linearReadings`](LTIntRelease/Chapter03/Section02/Definitions.lean#L31)<br>[`Ch3.Representation.affineReadings`](LTIntRelease/Chapter03/Section02/Definitions.lean#L35)<br>[`Ch3.Representation.distinguishability`](LTIntRelease/Chapter03/Section02/Definitions.lean#L40)<br>[`Ch3.Representation.distinctionAlgebra`](LTIntRelease/Chapter03/Section02/Definitions.lean#L45)<br>[`Ch3.Representation.coordinateFunction`](LTIntRelease/Chapter03/Section02/Definitions.lean#L26)<br>[`Ch3.Representation.readings_zero`](LTIntRelease/Chapter03/Section02/Lemmas/Readings.lean#L23)<br>[`Ch3.Representation.readings_mono`](LTIntRelease/Chapter03/Section02/Lemmas/Readings.lean#L51) | — |
| <a name="statement-245"></a>Example 245 | 3.2 | not formalized | — | — |
| <a name="statement-246"></a>Theorem 246. Completeness of the linear and affine flags | 3.2 | full | [`Ch3.flags_complete`](LTIntRelease/Chapter03/Section02.lean#L23)<br>[`Ch3.boundary_linear_flags_iff`](LTIntRelease/Chapter03/Section02.lean#L59) | Items with different assumptions are separate Lean theorems; the comment above each names its item. |
| <a name="statement-247"></a>Definition 247. Suffix kernels and the causal flag | 3.2 | defined | [`Ch3.prefixRestriction`](LTIntRelease/Chapter03/Section02/Definitions.lean#L68)<br>[`Ch3.suffixKernel`](LTIntRelease/Chapter03/Section02/Definitions.lean#L73)<br>[`Ch3.causalFlag`](LTIntRelease/Chapter03/Section02/Definitions.lean#L79)<br>[`Ch3.causalFlag_zero`](LTIntRelease/Chapter03/Section02/Lemmas/Flag.lean#L22)<br>[`Ch3.causalFlag_last`](LTIntRelease/Chapter03/Section02/Lemmas/Flag.lean#L34)<br>[`Ch3.causalFlag_mono`](LTIntRelease/Chapter03/Section02/Lemmas/Flag.lean#L41)<br>[`Ch3.isBlockLowerTriangular_iff_map_causalFlag`](LTIntRelease/Chapter03/Section02/Lemmas/Flag.lean#L58) | — |
| <a name="statement-248"></a>Remark 248. Transfer of the positional partition | 3.2 | not formalized | — | — |
| <a name="statement-249"></a>Remark 249. Variable length | 3.2 | not formalized | — | — |
| <a name="statement-250"></a>Lemma 250. Algebra of distinctions | 3.2 | full | [`Ch3.algebra_of_distinctions`](LTIntRelease/Chapter03/Section02.lean#L90) | — |
| <a name="statement-251"></a>Lemma 251. Completeness of the invariant of reached bijections | 3.2 | full | [`Ch3.reached_bijections_complete`](LTIntRelease/Chapter03/Section02.lean#L161) | — |
| <a name="statement-252"></a>Remark 252. Extension to the full space | 3.2 | not formalized | — | — |
| <a name="statement-253"></a>Definition 253. Marking of the reading | 3.3 | defined | [`Ch3.Representation.Reader`](LTIntRelease/Chapter03/Section03/Definitions.lean#L24)<br>[`Ch3.Representation.Reader.observable`](LTIntRelease/Chapter03/Section03/Definitions.lean#L32)<br>[`Ch3.Representation.Reader.IsCarried`](LTIntRelease/Chapter03/Section03/Definitions.lean#L40) | — |
| <a name="statement-254"></a>Lemma 254. Alignment of the reading | 3.3 | full | [`Ch3.alignment_of_reading`](LTIntRelease/Chapter03/Section03.lean#L18) | — |
| <a name="statement-255"></a>Lemma 255. Extension of an isomorphism that preserves the reading | 3.3 | full | [`Ch3.extend_reading_equiv`](LTIntRelease/Chapter03/Section03.lean#L38) | — |
| <a name="statement-256"></a>Theorem 256. Complete marked flag invariant | 3.3 | full | [`Ch3.complete_marked_flag_invariant`](LTIntRelease/Chapter03/Section03.lean#L49) | — |
| <a name="statement-257"></a>Definition 257. Relative affine structure of adjacent boundaries | 3.4 | defined | [`Ch3.Representation.relativeSum`](LTIntRelease/Chapter03/Section04/Definitions.lean#L31)<br>[`Ch3.Representation.RelativeSpace`](LTIntRelease/Chapter03/Section04/Definitions.lean#L37)<br>[`Ch3.Representation.relativeTransition`](LTIntRelease/Chapter03/Section04/Definitions.lean#L42)<br>[`Ch3.Boundary.pred`](LTIntRelease/Chapter03/Section04/Definitions.lean#L57)<br>[`Ch3.Boundary.TextFamily.pred`](LTIntRelease/Chapter03/Section04/Definitions.lean#L62)<br>[`Ch3.Boundary.relativeSum`](LTIntRelease/Chapter03/Section04/Definitions.lean#L68)<br>[`Ch3.Boundary.RelativeSpace`](LTIntRelease/Chapter03/Section04/Definitions.lean#L73) | — |
| <a name="statement-258"></a>Proposition 258. Relative system of prefix quotients | 3.4 | full | [`Ch3.relative_prefix_quotients`](LTIntRelease/Chapter03/Section04.lean#L28) | — |
| <a name="statement-259"></a>Remark 259. Birth and disappearance of classes | 3.4 | not formalized | — | — |
| <a name="statement-260"></a>Remark 260. Completeness of a pair of flags and the number of births | 3.4 | not formalized | — | — |
| <a name="statement-261"></a>Proposition 261. Complete invariants of general channel actions | 3.4 | known result | — | Standard mathematics, not proved again. |
| <a name="statement-262"></a>Definition 262. Scalar causal mixing | 3.4 | defined | [`Ch3.upperTriangularInvertible`](LTIntRelease/Chapter03/Section04/Definitions.lean#L102)<br>[`Ch3.vectorFlag`](LTIntRelease/Chapter03/Section04/Definitions.lean#L108)<br>[`Ch3.scalarMixing`](LTIntRelease/Chapter03/Section04/Definitions.lean#L115) | — |
| <a name="statement-263"></a>Lemma 263. Completeness of the vector-valued flag | 3.4 | full | [`Ch3.vector_flag_complete`](LTIntRelease/Chapter03/Section04.lean#L62) | — |
| <a name="statement-264"></a>Proposition 264. Transfer of a causal flag by an orthogonal map | 3.4 | full | [`Ch3.orthogonal_flag_transfer`](LTIntRelease/Chapter03/Section04.lean#L74) | — |
| <a name="statement-265"></a>Definition 265. Joint channel-positional action | 3.4 | defined | [`Ch3.jointAction`](LTIntRelease/Chapter03/Section04/Definitions.lean#L130)<br>[`Ch3.jointActionWithSupports`](LTIntRelease/Chapter03/Section04/Definitions.lean#L138) | — |
| <a name="statement-266"></a>Theorem 266. Joint channel-positional classification | 3.4 | full | [`Ch3.joint_classification`](LTIntRelease/Chapter03/Section04.lean#L107) | The similarity criterion (Jing, 2015) and the bounds on word length are explicit hypotheses. |
| <a name="statement-267"></a>Proposition 267. Affine rigidity of independent addition | 3.4 | full | [`Ch3.affine_rigidity`](LTIntRelease/Chapter03/Section04.lean#L156) | — |
| <a name="statement-268"></a>Definition 268. Contract | 3.4 | no separate declaration | — | Written out in the statements that use it, or used by no formalized result. |
| <a name="statement-269"></a>Theorem 269. The group of causal shifts and its complete invariant | 3.4 | full | [`Ch3.causal_shift_group`](LTIntRelease/Chapter03/Section04.lean#L182) | — |
| <a name="statement-270"></a>Corollary 270. The affine hull is not universal | 3.4 | full | [`Ch3.affine_hull_not_universal`](LTIntRelease/Chapter03/Section04.lean#L211) | — |
| <a name="statement-271"></a>Example 271 | 3.4 | not formalized | — | — |
| <a name="statement-272"></a>Definition 272. Probe | 3.4 | defined | [`Ch3.Probes`](LTIntRelease/Chapter03/Section04/Definitions.lean#L309)<br>[`Ch3.Representation.Reader.probeRow`](LTIntRelease/Chapter03/Section04/Definitions.lean#L312) | — |
| <a name="statement-273"></a>Theorem 273. Necessity of preserving the reading interface | 3.4 | full | [`Ch3.reading_interface_necessity`](LTIntRelease/Chapter03/Section04.lean#L280) | — |
| <a name="statement-274"></a>Proposition 274. Saturation under a causal linear action | 3.4 | full | [`Ch3.causal_saturation`](LTIntRelease/Chapter03/Section04.lean#L305) | — |
| <a name="statement-275"></a>Proposition 275. Shifts with nested denominators | 3.4 | full | [`Ch3.nested_denominators`](LTIntRelease/Chapter03/Section04.lean#L318) | — |
| <a name="statement-276"></a>Lemma 276. Obstruction to a continuous complete classification | 3.5 | full | [`Ch3.continuous_invariant_not_complete`](LTIntRelease/Chapter03/Section05.lean#L17) | — |
| <a name="statement-277"></a>Example 277 | 3.5 | not formalized | — | — |
| <a name="statement-278"></a>Theorem 278. Complete topological invariant of a prefix computation | 3.5 | full | [`Ch3.prefix_topological_invariant`](LTIntRelease/Chapter03/Section05.lean#L40) | — |
| <a name="statement-279"></a>Proposition 279. Residual step with a bounded increment | 3.5 | full | [`Ch3.residual_bounded_increment`](LTIntRelease/Chapter03/Section05.lean#L64) | Brouwer's fixed-point theorem is an explicit hypothesis. |
| <a name="statement-280"></a>Remark 280. Prefix consistency and chains of blocks | 3.5 | not formalized | — | — |
| <a name="statement-281"></a>Proposition 281. Invertibility of a residual step | 3.5 | full | [`Ch3.residual_invertible`](LTIntRelease/Chapter03/Section05.lean#L107) | Brouwer's fixed-point theorem is an explicit hypothesis. |
| <a name="statement-282"></a>Lemma 282. Complete two-sided invariant for a nonsurjective formation | 3.5 | full | [`Ch3.two_sided_prefix_tree`](LTIntRelease/Chapter03/Section05.lean#L137) | — |
| <a name="statement-283"></a>Theorem 283. Functional criterion of regularity | 3.5 | full | [`Ch3.functional_regularity_criterion`](LTIntRelease/Chapter03/Section05.lean#L151) | — |
| <a name="statement-284"></a>Proposition 284. Rigidity of polynomial readings | 3.5 | full | [`Ch3.polynomial_readings_rigid`](LTIntRelease/Chapter03/Section05.lean#L173) | — |
| <a name="statement-285"></a>Remark 285. Dual description of the full diagram | 3.5 | not formalized | — | — |
| <a name="statement-286"></a>Example 286 | 3.5 | not formalized | — | — |
| <a name="statement-287"></a>Definition 287. Ideal of equality of states | 3.5 | defined | [`Ch3.fiberIdeal`](LTIntRelease/Chapter03/Section05/Definitions.lean#L118)<br>[`Ch3.smoothPairs`](LTIntRelease/Chapter03/Section05/Definitions.lean#L105) | — |
| <a name="statement-288"></a>Theorem 288. Double filtration of smooth invariants | 3.5 | full | [`Ch3.double_filtration`](LTIntRelease/Chapter03/Section05.lean#L193) | — |
| <a name="statement-289"></a>Proposition 289. Joint continuous lift | 3.5 | full | [`Ch3.joint_continuous_lift`](LTIntRelease/Chapter03/Section05.lean#L233) | — |
| <a name="statement-290"></a>Remark 290. Finiteness of the tangent constraints | 3.5 | not formalized | — | — |
| <a name="statement-291"></a>Theorem 291. Condition of actual integration | 3.5 | full | [`Ch3.actual_integration`](LTIntRelease/Chapter03/Section05.lean#L266) | — |
| <a name="statement-292"></a>Definition 292. Quotient spaces | 3.6 | defined | [`Ch3.Representation.ObservationFactors`](LTIntRelease/Chapter03/Section06/Definitions.lean#L34)<br>[`Ch3.observationAlgebra`](LTIntRelease/Chapter03/Section06/Definitions.lean#L27)<br>[`Ch3.Representation.fullRemainder`](LTIntRelease/Chapter03/Section06/Definitions.lean#L39)<br>[`Ch3.Representation.affineRemainder`](LTIntRelease/Chapter03/Section06/Definitions.lean#L45) | — |
| <a name="statement-293"></a>Theorem 293. Completeness and nontriviality of the quotient spaces | 3.6 | full | [`Ch3.quotient_spaces_complete`](LTIntRelease/Chapter03/Section06.lean#L21) | — |
| <a name="statement-294"></a>Proposition 294. Contrast operator | 3.6 | full | [`Ch3.contrast_operator`](LTIntRelease/Chapter03/Section06.lean#L64) | — |
| <a name="statement-295"></a>Corollary 295. Limit of a broad bijective comparison | 3.6 | full | [`Ch3.broad_comparison_limit`](LTIntRelease/Chapter03/Section06.lean#L100) | — |
| <a name="statement-296"></a>Theorem 296. Irreversible local collision and equality of the external function | 3.6 | full | [`Ch3.irreversible_collision`](LTIntRelease/Chapter03/Section06.lean#L219) | — |
| <a name="statement-297"></a>Corollary 297. Linear-exponential gap | 3.6 | full | [`Ch3.linear_exponential_gap`](LTIntRelease/Chapter03/Section06.lean#L264) | — |
| <a name="statement-298"></a>Definition 298. Elementary residual diagram | 3.7 | defined | [`Ch3.ResidualScheme`](LTIntRelease/Chapter03/Section07/Definitions.lean#L67)<br>[`Ch3.ResidualDiagram`](LTIntRelease/Chapter03/Section07/Definitions.lean#L111) | — |
| <a name="statement-299"></a>Definition 299. Linear recoding of an elementary residual diagram | 3.7 | defined | [`Ch3.Recoding`](LTIntRelease/Chapter03/Section07/Definitions.lean#L145)<br>[`Ch3.Recoding.Aligns`](LTIntRelease/Chapter03/Section07/Definitions.lean#L182)<br>[`Ch3.ResidualDiagram.Aligned`](LTIntRelease/Chapter03/Section07/Definitions.lean#L208) | — |
| <a name="statement-300"></a>Definition 300. Stabilizer of the normalization and its contracts | 3.7 | defined | [`Ch3.normStabilizer`](LTIntRelease/Chapter03/Section07/Definitions.lean#L21)<br>[`Ch3.NormContractN1`](LTIntRelease/Chapter03/Section07/Definitions.lean#L39)<br>[`Ch3.NormContractN2`](LTIntRelease/Chapter03/Section07/Definitions.lean#L43) | — |
| <a name="statement-301"></a>Remark 301 | 3.7 | not formalized | — | — |
| <a name="statement-302"></a>Theorem 302. Classifiability of the intermediate structure | 3.7 | full | [`Ch3.classifiability`](LTIntRelease/Chapter03/Section07.lean#L43) | — |
| <a name="statement-303"></a>Proposition 303. Stabilizer of RMS normalization | 3.7 | full | [`Ch3.rms_stabilizer`](LTIntRelease/Chapter03/Section07.lean#L102) | — |
| <a name="statement-304"></a>Remark 304 | 3.7 | not formalized | — | — |
| <a name="statement-305"></a>Remark 305. Vertices of modern decoders | 3.7 | not formalized | — | — |

#### Chapter 4. Laws of Operation of the Invariant Structures of an Abstract Causal Transformer

| Statement of the paper | Section | Status | Lean | Note |
|---|---|---|---|---|
| <a name="statement-306"></a>Definition 306. Domain of probes, observation, and response | 4.1 | no separate declaration | — | Written out in the statements that use it, or used by no formalized result. |
| <a name="statement-307"></a>Definition 307. Observation factor | 4.1 | defined | [`Ch4.eqRel`](LTIntRelease/Chapter04/Section01/Definitions.lean#L23)<br>[`Ch4.factorAlgebra`](LTIntRelease/Chapter04/Section01/Definitions.lean#L27)<br>[`Ch4.AccessibleThrough`](LTIntRelease/Chapter04/Section01/Definitions.lean#L31) | — |
| <a name="statement-308"></a>Example 308 | 4.1 | not formalized | — | — |
| <a name="statement-309"></a>Definition 309. Operations on equivalence relations | 4.1 | no separate declaration | — | Written out in the statements that use it, or used by no formalized result. |
| <a name="statement-310"></a>Definition 310. Complete classifier | 4.1 | no separate declaration | — | Written out in the statements that use it, or used by no formalized result. |
| <a name="statement-311"></a>Definition 311. Common factor | 4.1 | defined | [`Ch4.IsCommonFactor`](LTIntRelease/Chapter04/Section01/Definitions.lean#L47)<br>[`Ch4.commonSetoid`](LTIntRelease/Chapter04/Section01/Definitions.lean#L52)<br>[`Ch4.CommonFactor`](LTIntRelease/Chapter04/Section01/Definitions.lean#L56)<br>[`Ch4.commonMap`](LTIntRelease/Chapter04/Section01/Definitions.lean#L60)<br>[`Ch4.CoincideUpToBijection`](LTIntRelease/Chapter04/Section01/Definitions.lean#L65) | — |
| <a name="statement-312"></a>Theorem 312. Common factor | 4.1 | full | [`Ch4.common_factor`](LTIntRelease/Chapter04/Section01.lean#L41) | — |
| <a name="statement-313"></a>Corollary 313 | 4.1 | full | [`Ch4.accessibility_criteria`](LTIntRelease/Chapter04/Section01.lean#L86) | — |
| <a name="statement-314"></a>Definition 314. Bipartite graph of probes and selection in a class of candidates | 4.1 | defined | [`Ch4.probeGraph`](LTIntRelease/Chapter04/Section01/Definitions.lean#L72)<br>[`Ch4.IsBasisMatrix`](LTIntRelease/Chapter04/Section01/Definitions.lean#L78)<br>[`Ch4.IsRootChoice`](LTIntRelease/Chapter04/Section01/Definitions.lean#L83)<br>[`Ch4.contrastMatrix`](LTIntRelease/Chapter04/Section01/Definitions.lean#L88)<br>[`Ch4.selectedClass`](LTIntRelease/Chapter04/Section01/Definitions.lean#L92)<br>[`Ch4.pullbackMap`](LTIntRelease/Chapter04/Section01/Definitions.lean#L97) | — |
| <a name="statement-315"></a>Theorem 315. Finite form of the common factor and selection of a given class | 4.1 | full | [`Ch4.finite_common_factor`](LTIntRelease/Chapter04/Section01.lean#L130) | — |
| <a name="statement-316"></a>Example 316 | 4.1 | not formalized | — | — |
| <a name="statement-317"></a>Proposition 317. Canonicity under compatibility with the graph | 4.1 | full | [`Ch4.canonicity`](LTIntRelease/Chapter04/Section01.lean#L173) | — |
| <a name="statement-318"></a>Definition 318. Contract and reading contract | 4.2 | defined | [`Ch4.jointObs`](LTIntRelease/Chapter04/Section02/Definitions.lean#L22) | — |
| <a name="statement-319"></a>Example 319 | 4.2 | not formalized | — | — |
| <a name="statement-320"></a>Definition 320. Joint type of states | 4.2 | no separate declaration | — | Written out in the statements that use it, or used by no formalized result. |
| <a name="statement-321"></a>Definition 321. Standard action and diagnostic substitution | 4.2 | no separate declaration | — | Written out in the statements that use it, or used by no formalized result. |
| <a name="statement-322"></a>Definition 322. Signature and joint observation | 4.2 | defined | [`Ch4.jointObs`](LTIntRelease/Chapter04/Section02/Definitions.lean#L22) | — |
| <a name="statement-323"></a>Theorem 323. Joint reading | 4.2 | full | [`Ch4.joint_reading`](LTIntRelease/Chapter04/Section02.lean#L30) | — |
| <a name="statement-324"></a>Example 324 | 4.2 | not formalized | — | — |
| <a name="statement-325"></a>Definition 325. Accessibility, sufficiency, and invariance of a carrier | 4.2 | defined | [`Ch4.SufficientFor`](LTIntRelease/Chapter04/Section02/Definitions.lean#L30)<br>[`Ch4.IsCarrier`](LTIntRelease/Chapter04/Section02/Definitions.lean#L35)<br>[`Ch4.IsInvariantCarrier`](LTIntRelease/Chapter04/Section02/Definitions.lean#L40) | — |
| <a name="statement-326"></a>Theorem 326. Complete interval of sufficient carriers | 4.2 | full | [`Ch4.sufficient_carriers`](LTIntRelease/Chapter04/Section02.lean#L108) | — |
| <a name="statement-327"></a>Example 327 | 4.2 | not formalized | — | — |
| <a name="statement-328"></a>Lemma 328. Subalgebras of functions on a finite domain | 4.2 | known result | — | Standard mathematics, not proved again. |
| <a name="statement-329"></a>Definition 329. Separable pairs and coalitions | 4.2 | defined | [`Ch4.targetPairs`](LTIntRelease/Chapter04/Section02/Definitions.lean#L51)<br>[`Ch4.separatedPairs`](LTIntRelease/Chapter04/Section02/Definitions.lean#L54)<br>[`Ch4.SufficientCoalition`](LTIntRelease/Chapter04/Section02/Definitions.lean#L58)<br>[`Ch4.MinimalCoalition`](LTIntRelease/Chapter04/Section02/Definitions.lean#L64) | — |
| <a name="statement-330"></a>Lemma 330. Sufficient and minimal coalitions | 4.2 | full | [`Ch4.coalitions`](LTIntRelease/Chapter04/Section02.lean#L195) | — |
| <a name="statement-331"></a>Definition 331. Relative space | 4.2 | no separate declaration | — | Written out in the statements that use it, or used by no formalized result. |
| <a name="statement-332"></a>Example 332 | 4.2 | not formalized | — | — |
| <a name="statement-333"></a>Lemma 333. Representatives in the requirement class | 4.2 | known result | — | Standard mathematics, not proved again. |
| <a name="statement-334"></a>Definition 334. Forbidden coefficients | 4.2 | no separate declaration | — | Written out in the statements that use it, or used by no formalized result. |
| <a name="statement-335"></a>Lemma 335. Distinguishing all pairs by a single linear combination | 4.2 | known result | — | Standard mathematics, not proved again. |
| <a name="statement-336"></a>Definition 336. Induced action and orbit factor | 4.2 | defined | [`Ch4.InducesAction`](LTIntRelease/Chapter04/Section02/Definitions.lean#L71)<br>[`Ch4.HasInducedAction`](LTIntRelease/Chapter04/Section02/Definitions.lean#L77) | — |
| <a name="statement-337"></a>Theorem 337. Orbit factor of an actual reading | 4.2 | full | [`Ch4.orbit_factor`](LTIntRelease/Chapter04/Section02.lean#L266) | — |
| <a name="statement-338"></a>Lemma 338. Accessibility of linear and quadratic functions | 4.2 | known result | — | Standard mathematics, not proved again. |
| <a name="statement-339"></a>Remark 339 | 4.2 | not formalized | — | — |
| <a name="statement-340"></a>Definition 340. Eight operator contracts | 4.2 | no separate declaration | — | Written out in the statements that use it, or used by no formalized result. |
| <a name="statement-341"></a>Example 341 | 4.2 | not formalized | — | — |
| <a name="statement-342"></a>Proposition 342. Operator criteria of equality | 4.2 | known result | — | Standard mathematics, not proved again. |
| <a name="statement-343"></a>Theorem 343. Classification of accessible invariant structures | 4.2 | full | [`Ch4.classification`](LTIntRelease/Chapter04/Section02.lean#L341) | — |
| <a name="statement-344"></a>Remark 344. Limit of the operator classification | 4.2 | not formalized | — | — |
| <a name="statement-345"></a>Definition 345. Saturation and descent of a partial operation | 4.3 | defined | [`Ch4.Saturated`](LTIntRelease/Chapter04/Section03/Definitions.lean#L18)<br>[`Ch4.IsInduced`](LTIntRelease/Chapter04/Section03/Definitions.lean#L26) | — |
| <a name="statement-346"></a>Theorem 346. Descent of a partial operation | 4.3 | full | [`Ch4.partial_operation_descent`](LTIntRelease/Chapter04/Section03.lean#L24) | — |
| <a name="statement-347"></a>Theorem 347. Composition and loss of distinctions | 4.3 | full | [`Ch4.graph_composition_loss`](LTIntRelease/Chapter04/Section03.lean#L42) | — |
| <a name="statement-348"></a>Definition 348. Contextual factor of a domain of arguments | 4.3 | defined | [`Ch4.overrideOn`](LTIntRelease/Chapter04/Section03/Definitions.lean#L72)<br>[`Ch4.contextualFactor`](LTIntRelease/Chapter04/Section03/Definitions.lean#L80) | — |
| <a name="statement-349"></a>Theorem 349. Coherence of contextual factors | 4.3 | full | [`Ch4.contextual_factor_coherence`](LTIntRelease/Chapter04/Section03.lean#L137) | — |
| <a name="statement-350"></a>Example 350 | 4.3 | not formalized | — | — |
| <a name="statement-351"></a>Definition 351. Contextual factor of joint actions | 4.3 | defined | [`P01.ContextEquiv`](LTIntRelease/Chapter02/Core/Observation.lean#L59)<br>[`P01.IsContext`](LTIntRelease/Chapter02/Core/Observation.lean#L41)<br>[`P01.contextEquiv_setoid`](LTIntRelease/Chapter02/Core/Observation.lean#L82)<br>[`Ch4.inducedOp`](LTIntRelease/Chapter04/Section03/Definitions.lean#L94) | — |
| <a name="statement-352"></a>Proposition 352. Strong contextual descent | 4.3 | full | [`Ch4.strong_contextual_descent`](LTIntRelease/Chapter04/Section03.lean#L182) | — |
| <a name="statement-353"></a>Definition 353. Relation of actual executions | 4.3 | defined | [`Ch5.PredictionSetting.R`](LTIntRelease/Chapter05/Section01/Definitions.lean#L56)<br>[`Ch4.Path.rel`](LTIntRelease/Chapter04/Section03/Definitions.lean#L113) | — |
| <a name="statement-354"></a>Lemma 354. Composition of relations | 4.3 | known result | — | Standard mathematics, not proved again. |
| <a name="statement-355"></a>Theorem 355. Descent of a relation and lifting of an actual composition | 4.3 | full | [`Ch4.relation_descent`](LTIntRelease/Chapter04/Section03.lean#L236) | — |
| <a name="statement-356"></a>Definition 356. Refinement step and stable system of equivalences | 4.3 | defined | [`Ch4.refineStep`](LTIntRelease/Chapter04/Section03/Definitions.lean#L178)<br>[`Ch4.refinementSeq`](LTIntRelease/Chapter04/Section03/Definitions.lean#L182)<br>[`Ch5.MetricModel.T`](LTIntRelease/Chapter05/Section07/Definitions.lean#L91) | — |
| <a name="statement-357"></a>Proposition 357. Finite stable refinement | 4.3 | full | [`Ch4.finite_stable_refinement`](LTIntRelease/Chapter04/Section03.lean#L271) | — |
| <a name="statement-358"></a>Lemma 358. Transport of measures | 4.3 | known result | — | Standard mathematics, not proved again. |
| <a name="statement-359"></a>Theorem 359. Descent of a finite stochastic kernel | 4.3 | full | [`Ch4.kernel_descent`](LTIntRelease/Chapter04/Section03.lean#L294) | — |
| <a name="statement-360"></a>Definition 360. Homogeneous diagram and equivariant table | 4.3 | no separate declaration | — | Written out in the statements that use it, or used by no formalized result. |
| <a name="statement-361"></a>Theorem 361. Stabilizer law of a homogeneous diagram | 4.3 | known result | — | Standard mathematics, not proved again. |
| <a name="statement-362"></a>Example 362 | 4.3 | not formalized | — | — |
| <a name="statement-363"></a>Definition 363. Relative module and evaluation | 4.3 | defined | [`Ch4.evalTransition`](LTIntRelease/Chapter04/Section03/Definitions.lean#L196)<br>[`P03.relativeFlag_transition`](LTIntRelease/Chapter04/Core/RelativeCompletion.lean#L22) | — |
| <a name="statement-364"></a>Proposition 364. Relative module and sufficiency of evaluation | 4.3 | full | [`Ch4.relative_module_evaluation`](LTIntRelease/Chapter04/Section03.lean#L359) | — |
| <a name="statement-365"></a>Definition 365. Characters, projectors, and support of a table | 4.3 | defined | [`Ch4.SignGroup`](LTIntRelease/Chapter04/Section03/Definitions.lean#L214)<br>[`Ch4.character`](LTIntRelease/Chapter04/Section03/Definitions.lean#L217)<br>[`Ch4.projector`](LTIntRelease/Chapter04/Section03/Definitions.lean#L223)<br>[`Ch4.coefficient`](LTIntRelease/Chapter04/Section03/Definitions.lean#L228)<br>[`Ch4.charSupport`](LTIntRelease/Chapter04/Section03/Definitions.lean#L232)<br>[`Ch4.tableOrder`](LTIntRelease/Chapter04/Section03/Definitions.lean#L236) | — |
| <a name="statement-366"></a>Theorem 366. Character laws of an equivariant diagram | 4.3 | full | [`Ch4.character_laws`](LTIntRelease/Chapter04/Section03.lean#L403) | — |
| <a name="statement-367"></a>Definition 367. Formation module | 4.4 | defined | [`Ch4.coordinateHull`](LTIntRelease/Chapter04/Section04/Definitions.lean#L21)<br>[`Ch4.ancestralHull`](LTIntRelease/Chapter04/Section04/Definitions.lean#L27)<br>[`Ch4.formationModule`](LTIntRelease/Chapter04/Section04/Definitions.lean#L33) | — |
| <a name="statement-368"></a>Theorem 368. Formation criterion and transport of the denominator | 4.4 | full | [`Ch4.formation_criterion`](LTIntRelease/Chapter04/Section04.lean#L36) | — |
| <a name="statement-369"></a>Example 369 | 4.4 | not formalized | — | — |
| <a name="statement-370"></a>Definition 370. Accumulated hull and localization | 4.4 | no separate declaration | — | Written out in the statements that use it, or used by no formalized result. |
| <a name="statement-371"></a>Definition 371. Filtration by order of interaction | 4.4 | defined | [`Ch4.coordSpace`](LTIntRelease/Chapter04/Section04/Definitions.lean#L47)<br>[`Ch4.orderSpace`](LTIntRelease/Chapter04/Section04/Definitions.lean#L61)<br>[`Ch4.relativeOrder`](LTIntRelease/Chapter04/Section04/Definitions.lean#L65)<br>[`Ch4.gradedOrder`](LTIntRelease/Chapter04/Section04/Definitions.lean#L70) | — |
| <a name="statement-372"></a>Example 372 | 4.4 | not formalized | — | — |
| <a name="statement-373"></a>Theorem 373. Exact relative order | 4.4 | full | [`Ch4.exact_relative_order`](LTIntRelease/Chapter04/Section04.lean#L112) | — |
| <a name="statement-374"></a>Example 374 | 4.4 | not formalized | — | — |
| <a name="statement-375"></a>Definition 375. Pure and mixed coordinate supports | 4.4 | defined | [`Ch4.supportImage`](LTIntRelease/Chapter04/Section04/Definitions.lean#L105)<br>[`Ch4.pureSupport`](LTIntRelease/Chapter04/Section04/Definitions.lean#L110)<br>[`Ch4.IndepAccessible`](LTIntRelease/Chapter04/Section04/Definitions.lean#L116)<br>[`Ch4.decompProj`](LTIntRelease/Chapter04/Section04/Definitions.lean#L121) | — |
| <a name="statement-376"></a>Theorem 376. Overlap and independent accessibility of coordinate supports | 4.4 | full | [`Ch4.coordinate_support_overlap`](LTIntRelease/Chapter04/Section04.lean#L176) | — |
| <a name="statement-377"></a>Example 377 | 4.4 | not formalized | — | — |
| <a name="statement-378"></a>Definition 378. Degree of composition and order multiplier | 4.4 | defined | [`Ch4.PolyGraph`](LTIntRelease/Chapter04/Section04/Definitions.lean#L137)<br>[`Ch4.PolyGraph.compositionDegree`](LTIntRelease/Chapter04/Section04/Definitions.lean#L165)<br>[`Ch4.PolyGraph.compPoly`](LTIntRelease/Chapter04/Section04/Definitions.lean#L173)<br>[`Ch4.PolyGraph.actual`](LTIntRelease/Chapter04/Section04/Definitions.lean#L184)<br>[`Ch4.PolyGraph.approx`](LTIntRelease/Chapter04/Section04/Definitions.lean#L190)<br>[`Ch4.CGraph`](LTIntRelease/Chapter04/Section04/Definitions.lean#L205)<br>[`Ch4.CGraph.Contract`](LTIntRelease/Chapter04/Section04/Definitions.lean#L228)<br>[`Ch4.CGraph.orderBound`](LTIntRelease/Chapter04/Section04/Definitions.lean#L248)<br>[`Ch4.CGraph.PathProd`](LTIntRelease/Chapter04/Section04/Definitions.lean#L256)<br>[`Ch4.truncTable`](LTIntRelease/Chapter04/Section04/Definitions.lean#L265) | — |
| <a name="statement-379"></a>Theorem 379. Operator laws of order and localization | 4.4 | full | [`Ch4.operator_order_laws`](LTIntRelease/Chapter04/Section04.lean#L228) | — |
| <a name="statement-380"></a>Definition 380. Functional ensemble | 4.4 | no separate declaration | — | Written out in the statements that use it, or used by no formalized result. |
| <a name="statement-381"></a>Example 381 | 4.4 | not formalized | — | — |
| <a name="statement-382"></a>Definition 382. Joint finite differences | 4.4 | no separate declaration | — | Written out in the statements that use it, or used by no formalized result. |
| <a name="statement-383"></a>Proposition 383. Joint finite differences | 4.4 | known result | — | Standard mathematics, not proved again. |
| <a name="statement-384"></a>Definition 384. Contextual participation of a group of elements | 4.4 | no separate declaration | — | Written out in the statements that use it, or used by no formalized result. |
| <a name="statement-385"></a>Lemma 385. Decomposition of the deviation from the target | 4.4 | known result | — | Standard mathematics, not proved again. |
| <a name="statement-386"></a>Definition 386. Conditional difference | 4.4 | no separate declaration | — | Written out in the statements that use it, or used by no formalized result. |
| <a name="statement-387"></a>Proposition 387. Participation under different backgrounds | 4.4 | known result | — | Standard mathematics, not proved again. |
| <a name="statement-388"></a>Definition 388. Marked response | 4.4 | no separate declaration | — | Written out in the statements that use it, or used by no formalized result. |
| <a name="statement-389"></a>Definition 389. Lines, profiles, and dictionary of pairs of lines | 4.4 | defined | [`Ch4.QuadDecomp`](LTIntRelease/Chapter04/Section04/Definitions.lean#L278)<br>[`Ch4.QuadDecomp.form`](LTIntRelease/Chapter04/Section04/Definitions.lean#L294)<br>[`Ch4.QuadDecomp.pair`](LTIntRelease/Chapter04/Section04/Definitions.lean#L299) | — |
| <a name="statement-390"></a>Theorem 390. Identification of linear factors from quadratic responses | 4.4 | full | [`Ch4.quadratic_identification`](LTIntRelease/Chapter04/Section04.lean#L327) | — |
| <a name="statement-391"></a>Definition 391. Bipartite graph of pairs and alternating sum | 4.4 | no separate declaration | — | Written out in the statements that use it, or used by no formalized result. |
| <a name="statement-392"></a>Proposition 392. Graph criterion of additive separability | 4.4 | known result | — | Standard mathematics, not proved again. |
| <a name="statement-393"></a>Definition 393. Observation gap and separability of response laws | 4.5 | defined | [`Ch4.klDiv`](LTIntRelease/Chapter04/Section05/Definitions.lean#L29)<br>[`Ch4.mixLaw`](LTIntRelease/Chapter04/Section05/Definitions.lean#L33)<br>[`Ch4.probGap`](LTIntRelease/Chapter04/Section05/Definitions.lean#L38) | — |
| <a name="statement-394"></a>Theorem 394. Preservation of distinguishability with a gap | 4.5 | full | [`Ch4.gap_preservation`](LTIntRelease/Chapter04/Section05.lean#L37) | — |
| <a name="statement-395"></a>Example 395 | 4.5 | not formalized | — | — |
| <a name="statement-396"></a>Definition 396. Metric representation of a relative class | 4.5 | defined | [`Ch4.remainderTable`](LTIntRelease/Chapter04/Section05/Definitions.lean#L78)<br>[`Ch4.relativeSpace`](LTIntRelease/Chapter04/Section05/Definitions.lean#L81)<br>[`Ch4.relativeProj`](LTIntRelease/Chapter04/Section05/Definitions.lean#L84) | — |
| <a name="statement-397"></a>Lemma 397. Transport of the metric representation | 4.5 | full | [`Ch4.metric_representation_transport`](LTIntRelease/Chapter04/Section05.lean#L77) | — |
| <a name="statement-398"></a>Definition 398. Two-sided bound of the evaluation | 4.5 | defined | [`Ch4.TwoSidedBound`](LTIntRelease/Chapter04/Section05/Definitions.lean#L96)<br>[`Ch4.distRatio`](LTIntRelease/Chapter04/Section05/Definitions.lean#L100)<br>[`Ch4.evalDist`](LTIntRelease/Chapter04/Section05/Definitions.lean#L104)<br>[`Ch4.evalRatio`](LTIntRelease/Chapter04/Section05/Definitions.lean#L107) | — |
| <a name="statement-399"></a>Theorem 399. Stability of the relative space | 4.5 | full | [`Ch4.evaluation_stability`](LTIntRelease/Chapter04/Section05.lean#L104) | — |
| <a name="statement-400"></a>Definition 400. Form of functional sensitivity | 4.5 | defined | [`Ch4.responseMat`](LTIntRelease/Chapter04/Section05/Definitions.lean#L130)<br>[`Ch4.sensitivityForm`](LTIntRelease/Chapter04/Section05/Definitions.lean#L136)<br>[`Ch4.finiteSensitivity`](LTIntRelease/Chapter04/Section05/Definitions.lean#L148)<br>[`Ch4.stateDirection`](LTIntRelease/Chapter04/Section05/Definitions.lean#L144)<br>[`Ch4.formSq`](LTIntRelease/Chapter04/Section05/Definitions.lean#L140)<br>[`Ch4.jacobian`](LTIntRelease/Chapter04/Section05/Definitions.lean#L125)<br>[`Ch4.mcl`](LTIntRelease/Chapter04/Section05/Definitions.lean#L120)<br>[`Literature.ModernCausal.S61.KL.F`](LTIntRelease/Support/Literature/ModernS61KL.lean#L17) | — |
| <a name="statement-401"></a>Theorem 401. Functional sensitivity and transport of forms | 4.5 | full | [`Ch4.functional_sensitivity`](LTIntRelease/Chapter04/Section05.lean#L144) | — |
| <a name="statement-402"></a>Definition 402. Level-wise score functions | 4.5 | defined | [`Ch4.PositiveLaw`](LTIntRelease/Chapter04/Section05/Definitions.lean#L161)<br>[`Ch4.NestedObservations`](LTIntRelease/Chapter04/Section05/Definitions.lean#L170)<br>[`Ch4.scoreFn`](LTIntRelease/Chapter04/Section05/Definitions.lean#L177)<br>[`Ch4.condExp`](LTIntRelease/Chapter04/Section05/Definitions.lean#L183)<br>[`Ch4.obsLaw`](LTIntRelease/Chapter04/Section05/Definitions.lean#L189)<br>[`Ch4.fisherForm`](LTIntRelease/Chapter04/Section05/Definitions.lean#L193)<br>[`Ch4.levelScore`](LTIntRelease/Chapter04/Section05/Definitions.lean#L197)<br>[`Ch4.levelFisher`](LTIntRelease/Chapter04/Section05/Definitions.lean#L202)<br>[`Ch4.obsKernel`](LTIntRelease/Chapter04/Section05/Definitions.lean#L208)<br>[`Ch4.inducedQuotMap`](LTIntRelease/Chapter04/Section05/Definitions.lean#L214) | — |
| <a name="statement-403"></a>Lemma 403. Decomposition of the Fisher form and its transport | 4.5 | full | [`Ch4.fisher_decomposition`](LTIntRelease/Chapter04/Section05.lean#L258) | — |
| <a name="statement-404"></a>Definition 404. Within-fiber variability | 4.5 | defined | [`Ch4.condMean`](LTIntRelease/Chapter04/Section05/Definitions.lean#L234)<br>[`Ch4.fiberVariability`](LTIntRelease/Chapter04/Section05/Definitions.lean#L239)<br>[`Ch4.FiberBounds`](LTIntRelease/Chapter04/Section05/Definitions.lean#L245) | — |
| <a name="statement-405"></a>Theorem 405. Transport of within-fiber variability | 4.5 | full | [`Ch4.fiber_variability_transport`](LTIntRelease/Chapter04/Section05.lean#L413) | — |
| <a name="statement-406"></a>Example 406 | 4.5 | not formalized | — | — |
| <a name="statement-407"></a>Definition 407. Observational distance and local transfer defect | 4.5 | defined | [`Ch4.quotDist`](LTIntRelease/Chapter04/Section05/Definitions.lean#L260)<br>[`Ch4.transport`](LTIntRelease/Chapter04/Section05/Definitions.lean#L268)<br>[`Ch4.transferDefect`](LTIntRelease/Chapter04/Section05/Definitions.lean#L274) | — |
| <a name="statement-408"></a>Theorem 408. Observational transport and diagram defect | 4.5 | full | [`Ch4.observational_transport`](LTIntRelease/Chapter04/Section05.lean#L473) | — |
| <a name="statement-409"></a>Definition 409. Quadratic sensitivity of an ensemble | 4.5 | no separate declaration | — | Written out in the statements that use it, or used by no formalized result. |
| <a name="statement-410"></a>Lemma 410. Sensitivity of a sum of subspaces | 4.5 | known result | — | Standard mathematics, not proved again. |
| <a name="statement-411"></a>Definition 411. Admissible curve and input reading | 4.5 | defined | [`Ch4.AdmissibleSection`](LTIntRelease/Chapter04/Section05/Definitions.lean#L306)<br>[`Ch4.sectionBound`](LTIntRelease/Chapter04/Section05/Definitions.lean#L292) | — |
| <a name="statement-412"></a>Theorem 412. Estimate of the complete response along an admissible change | 4.5 | full | [`Ch4.response_estimate`](LTIntRelease/Chapter04/Section05.lean#L575) | — |
| <a name="statement-413"></a>Corollary 413 | 4.5 | full | [`Ch4.response_corollary`](LTIntRelease/Chapter04/Section05.lean#L601) | — |
| <a name="statement-414"></a>Definition 414. Extension of a factor | 4.6 | defined | [`Ch4.IsExtension`](LTIntRelease/Chapter04/Section06/Definitions.lean#L25)<br>[`Ch4.IsTargetExtension`](LTIntRelease/Chapter04/Section06/Definitions.lean#L30)<br>[`Ch4.oldRelation`](LTIntRelease/Chapter04/Section06/Definitions.lean#L36)<br>[`Ch4.extensionRelations`](LTIntRelease/Chapter04/Section06/Definitions.lean#L55)<br>[`Ch4.IsMostDistinguishing`](LTIntRelease/Chapter04/Section06/Definitions.lean#L61)<br>[`Ch4.IsCoarsest`](LTIntRelease/Chapter04/Section06/Definitions.lean#L66) | — |
| <a name="statement-415"></a>Example 415 | 4.6 | not formalized | — | — |
| <a name="statement-416"></a>Theorem 416. Extension of factor systems | 4.6 | full | [`Ch4.extension_of_factor_systems`](LTIntRelease/Chapter04/Section06.lean#L39) | — |
| <a name="statement-417"></a>Definition 417. Natural domain and natural remainder | 4.6 | defined | [`Ch4.vanishingIdeal`](LTIntRelease/Chapter04/Section06/Definitions.lean#L109)<br>[`Ch4.vanishing`](LTIntRelease/Chapter04/Section06/Definitions.lean#L117)<br>[`Ch4.naturalRemainder`](LTIntRelease/Chapter04/Section06/Definitions.lean#L135)<br>[`Ch4.naturalTransition`](LTIntRelease/Chapter04/Section06/Definitions.lean#L140)<br>[`Ch4.DeterminedByNatural`](LTIntRelease/Chapter04/Section06/Definitions.lean#L147) | — |
| <a name="statement-418"></a>Theorem 418. Natural remainder and definability of the response | 4.6 | full | [`Ch4.natural_remainder`](LTIntRelease/Chapter04/Section06.lean#L148) | — |
| <a name="statement-419"></a>Example 419 | 4.6 | not formalized | — | — |
| <a name="statement-420"></a>Definition 420. Removal and mixed contrasts | 4.6 | defined | [`Ch4.RemovalData`](LTIntRelease/Chapter04/Section06/Definitions.lean#L184)<br>[`Ch4.RemovalFamily`](LTIntRelease/Chapter04/Section06/Definitions.lean#L196)<br>[`Ch4.RemovalFamily.matrix`](LTIntRelease/Chapter04/Section06/Definitions.lean#L210)<br>[`Ch4.tableMul`](LTIntRelease/Chapter04/Section06/Definitions.lean#L215)<br>[`Ch4.rankOneProjector`](LTIntRelease/Chapter04/Section06/Definitions.lean#L219)<br>[`Ch4.rankOneRemoval`](LTIntRelease/Chapter04/Section06/Definitions.lean#L224)<br>[`Ch4.SupportDictionary`](LTIntRelease/Chapter04/Section06/Definitions.lean#L233)<br>[`Ch4.dictionaryRows`](LTIntRelease/Chapter04/Section06/Definitions.lean#L247)<br>[`Ch4.OrthToRows`](LTIntRelease/Chapter04/Section06/Definitions.lean#L251)<br>[`Ch4.anchor`](LTIntRelease/Chapter04/Section06/Definitions.lean#L260)<br>[`Ch4.mixedContrast`](LTIntRelease/Chapter04/Section06/Definitions.lean#L265) | — |
| <a name="statement-421"></a>Theorem 421. Consistent removal and mixed contrasts | 4.6 | full | [`Ch4.consistent_removal`](LTIntRelease/Chapter04/Section06.lean#L212) | — |
| <a name="statement-422"></a>Definition 422. Relative transport norm | 4.6 | defined | [`Ch4.transportNorm`](LTIntRelease/Chapter04/Section06/Definitions.lean#L298)<br>[`Ch4.totalVariation`](LTIntRelease/Chapter04/Section06/Definitions.lean#L302)<br>[`Ch4.Collapsed`](LTIntRelease/Chapter04/Section06/Definitions.lean#L309)<br>[`Ch4.collapse`](LTIntRelease/Chapter04/Section06/Definitions.lean#L313)<br>[`Ch4.collapsedDist`](LTIntRelease/Chapter04/Section06/Definitions.lean#L318)<br>[`Ch4.relativeNorm`](LTIntRelease/Chapter04/Section06/Definitions.lean#L325)<br>[`Ch4.posPart`](LTIntRelease/Chapter04/Section06/Definitions.lean#L275)<br>[`Ch4.negPart`](LTIntRelease/Chapter04/Section06/Definitions.lean#L279)<br>[`Ch4.IsPlan`](LTIntRelease/Chapter04/Section06/Definitions.lean#L284)<br>[`Ch4.planCost`](LTIntRelease/Chapter04/Section06/Definitions.lean#L289)<br>[`Ch4.transportCost`](LTIntRelease/Chapter04/Section06/Definitions.lean#L294) | — |
| <a name="statement-423"></a>Example 423 | 4.6 | not formalized | — | — |
| <a name="statement-424"></a>Theorem 424. Relative transport norm of the response | 4.6 | full | [`Ch4.relative_transport_norm`](LTIntRelease/Chapter04/Section06.lean#L282) | Relative duality for persistence (Bubenik, Elchesen) is an explicit hypothesis. |
| <a name="statement-425"></a>Definition 425. Late and early mixed responses | 4.6 | defined | [`Ch4.ProjectorPair`](LTIntRelease/Chapter04/Section06/Definitions.lean#L343)<br>[`Ch4.d2`](LTIntRelease/Chapter04/Section06/Definitions.lean#L360)<br>[`Ch4.lateMixed`](LTIntRelease/Chapter04/Section06/Definitions.lean#L365)<br>[`Ch4.earlyTable`](LTIntRelease/Chapter04/Section06/Definitions.lean#L369)<br>[`Ch4.transportedDirection`](LTIntRelease/Chapter04/Section06/Definitions.lean#L373)<br>[`Ch4.earlyMixed`](LTIntRelease/Chapter04/Section06/Definitions.lean#L378) | — |
| <a name="statement-426"></a>Theorem 426. Finite and tangent mixed response | 4.6 | full | [`Ch4.finite_tangent_mixed_response`](LTIntRelease/Chapter04/Section06.lean#L331) | — |
| <a name="statement-427"></a>Definition 427. Observation of the output at a given boundary | 4.7 | no separate declaration | — | Written out in the statements that use it, or used by no formalized result. |
| <a name="statement-428"></a>Example 428 | 4.7 | not formalized | — | — |
| <a name="statement-429"></a>Definition 429. Recoverable function | 4.7 | defined | [`P03.Suffix.Reads`](LTIntRelease/Chapter04/Core/Suffix.lean#L29) | — |
| <a name="statement-430"></a>Definition 430. Overlap graph of responses | 4.7 | defined | [`Ch4.overlapGraph`](LTIntRelease/Chapter04/Section07/Definitions.lean#L19)<br>[`P03.Suffix.posterior`](LTIntRelease/Chapter04/Core/Suffix.lean#L89) | — |
| <a name="statement-431"></a>Theorem 431. Extraction on the entire domain | 4.7 | full | [`Ch4.extraction`](LTIntRelease/Chapter04/Section07.lean#L32) | — |
| <a name="statement-432"></a>Lemma 432. Relation to the common factor | 4.7 | full | [`Ch4.common_factor_relation`](LTIntRelease/Chapter04/Section07.lean#L64) | — |
| <a name="statement-433"></a>Lemma 433. Finite record of responses | 4.7 | full | [`Ch4.finite_record`](LTIntRelease/Chapter04/Section07.lean#L94) | — |
| <a name="statement-434"></a>Corollary 434. Number of independent features | 4.7 | full | [`Ch4.independent_features`](LTIntRelease/Chapter04/Section07.lean#L129) | — |
| <a name="statement-435"></a>Example 435 | 4.7 | not formalized | — | — |
| <a name="statement-436"></a>Definition 436. Admissible code | 4.7 | defined | [`Ch5.JointReader.S`](LTIntRelease/Chapter05/Section05/Definitions.lean#L285)<br>[`P03.Suffix.code_iff`](LTIntRelease/Chapter04/Core/Suffix.lean#L158) | — |
| <a name="statement-437"></a>Proposition 437. Maximum number of messages | 4.7 | full | [`Ch4.max_messages`](LTIntRelease/Chapter04/Section07.lean#L187) | — |
| <a name="statement-438"></a>Corollary 438. Choice of realizations of a single label | 4.7 | full | [`Ch4.table_messages`](LTIntRelease/Chapter04/Section07.lean#L220) | — |
| <a name="statement-439"></a>Example 439 | 4.7 | not formalized | — | — |
| <a name="statement-440"></a>Proposition 440. Refinement of the observation and the error threshold | 4.7 | full | [`Ch4.refinement_threshold`](LTIntRelease/Chapter04/Section07.lean#L256) | — |
| <a name="statement-441"></a>Remark 441. Comparison of complete live boundaries | 4.7 | not formalized | — | — |
| <a name="statement-442"></a>Proposition 442. Two messages with one component | 4.7 | full | [`Ch4.two_messages_one_component`](LTIntRelease/Chapter04/Section07.lean#L304) | — |
| <a name="statement-443"></a>Definition 443. Operational data and operational system | 4.8 | defined | [`Ch4.OperationalData`](LTIntRelease/Chapter04/Section08/Definitions.lean#L17)<br>[`Ch4.OperationalSystem`](LTIntRelease/Chapter04/Section08/Definitions.lean#L47)<br>[`Ch4.IsTypedIso`](LTIntRelease/Chapter04/Section08/Definitions.lean#L72) | — |
| <a name="statement-444"></a>Theorem 444. Completeness of the operational system of invariant structures of an abstract causal transformer | 4.8 | full | [`Ch4.operational_completeness`](LTIntRelease/Chapter04/Section08.lean#L27) | — |
| <a name="statement-445"></a>Lemma 445. Restriction of the algebra of a factor | 4.8 | full | [`Ch4.restriction_of_algebra`](LTIntRelease/Chapter04/Section08.lean#L239) | — |

#### Chapter 5. The trained transformer

| Statement of the paper | Section | Status | Lean | Note |
|---|---|---|---|---|
| <a name="statement-446"></a>Definition 446. Prediction of the next symbol | 5.1 | defined | [`Ch5.PredictionSetting`](LTIntRelease/Chapter05/Section01/Definitions.lean#L18) | — |
| <a name="statement-447"></a>Definition 447. Expected risk and excess risk | 5.1 | defined | [`Ch5.PredictionSetting.textLoss`](LTIntRelease/Chapter05/Section01/Definitions.lean#L52)<br>[`Ch5.PredictionSetting.R`](LTIntRelease/Chapter05/Section01/Definitions.lean#L56)<br>[`Ch5.PredictionSetting.p`](LTIntRelease/Chapter05/Section01/Definitions.lean#L59)<br>[`Ch5.PredictionSetting.RB`](LTIntRelease/Chapter05/Section01/Definitions.lean#L62)<br>[`Ch5.PredictionSetting.excess`](LTIntRelease/Chapter05/Section01/Definitions.lean#L65)<br>[`Ch5.PredictionSetting.excessOver`](LTIntRelease/Chapter05/Section01/Definitions.lean#L68) | — |
| <a name="statement-448"></a>Example 448 | 5.1 | not formalized | — | — |
| <a name="statement-449"></a>Lemma 449. Decomposition of the risk over prefixes | 5.1 | full | [`Ch5.risk_over_prefixes`](LTIntRelease/Chapter05/Section01.lean#L39) | — |
| <a name="statement-450"></a>Definition 450. Training | 5.1 | defined | [`Ch5.PredictionSetting.Training`](LTIntRelease/Chapter05/Section01/Definitions.lean#L75) | — |
| <a name="statement-451"></a>Lemma 451. Gradient as a sum over repetitions | 5.1 | full | [`Ch5.gradient_over_repetitions`](LTIntRelease/Chapter05/Section01.lean#L58) | — |
| <a name="statement-452"></a>Lemma 452. Decrease of the risk under gradient descent | 5.1 | full | [`Ch5.risk_decrease`](LTIntRelease/Chapter05/Section01.lean#L130) | — |
| <a name="statement-453"></a>Definition 453. Trained transformer | 5.1 | defined | [`Ch5.PredictionSetting.IsTrained`](LTIntRelease/Chapter05/Section01/Definitions.lean#L92) | — |
| <a name="statement-454"></a>Definition 454. Model distribution and its variants | 5.2 | defined | [`Ch5.SemanticHierarchy`](LTIntRelease/Chapter05/Section02/Definitions.lean#L14)<br>[`Ch5.SemanticHierarchy.Unit`](LTIntRelease/Chapter05/Section02/Definitions.lean#L27)<br>[`Ch5.SemanticHierarchy.unit`](LTIntRelease/Chapter05/Section02/Definitions.lean#L30)<br>[`Ch5.PredictionSetting.Terminal`](LTIntRelease/Chapter05/Section02/Definitions.lean#L40)<br>[`Ch5.PredictionSetting.languageLaw`](LTIntRelease/Chapter05/Section02/Definitions.lean#L58)<br>[`Ch5.PredictionSetting.modelLaw`](LTIntRelease/Chapter05/Section02/Definitions.lean#L61)<br>[`Ch5.PredictionSetting.interpretationAt`](LTIntRelease/Chapter05/Section02/Definitions.lean#L66)<br>[`Ch5.PredictionSetting.languageVariant`](LTIntRelease/Chapter05/Section02/Definitions.lean#L72)<br>[`Ch5.PredictionSetting.modelVariant`](LTIntRelease/Chapter05/Section02/Definitions.lean#L76)<br>[`Ch5.PredictionSetting.nextGivenVariant`](LTIntRelease/Chapter05/Section02/Definitions.lean#L84) | — |
| <a name="statement-455"></a>Lemma 455. Refinement of the model distribution | 5.2 | full | [`Ch5.refinement_of_model_distribution`](LTIntRelease/Chapter05/Section02.lean#L33) | — |
| <a name="statement-456"></a>Theorem 456. Recognition hierarchy | 5.2 | full | [`Ch5.recognition_hierarchy`](LTIntRelease/Chapter05/Section02.lean#L85) | — |
| <a name="statement-457"></a>Definition 457. Complete state and the prediction from it | 5.3 | defined | [`Literature.ModernCausal.S61.KL.Z`](LTIntRelease/Support/Literature/ModernS61KL.lean#L14)<br>[`Ch5.LastBoundary.q`](LTIntRelease/Chapter05/Section06/Operators.lean#L334) | — |
| <a name="statement-458"></a>Example 458 | 5.3 | not formalized | — | — |
| <a name="statement-459"></a>Definition 459. Ports of the boundary and the reader of the boundary | 5.3 | no separate declaration | — | Written out in the statements that use it, or used by no formalized result. |
| <a name="statement-460"></a>Definition 460. True continuation law and relative entropy | 5.3 | defined | [`Ch5.relEntropy`](LTIntRelease/Chapter05/Section03/Definitions.lean#L71) | — |
| <a name="statement-461"></a>Definition 461. Excess loss and its components | 5.3 | defined | [`Ch5.excessLoss`](LTIntRelease/Chapter05/Section03/Definitions.lean#L85)<br>[`Ch5.readingLoss`](LTIntRelease/Chapter05/Section03/Definitions.lean#L90)<br>[`Ch5.levelExcess`](LTIntRelease/Chapter05/Section03/Definitions.lean#L123)<br>[`Ch5.levelInformationLoss`](LTIntRelease/Chapter05/Section03/Definitions.lean#L131)<br>[`Ch5.levelReadingError`](LTIntRelease/Chapter05/Section03/Definitions.lean#L136) | — |
| <a name="statement-462"></a>Theorem 462. Two components of the error | 5.3 | full | [`Ch5.two_components`](LTIntRelease/Chapter05/Section03.lean#L28) | — |
| <a name="statement-463"></a>Definition 463. Separation of classes and recovery error | 5.3 | defined | [`Ch5.predictiveFactor`](LTIntRelease/Chapter05/Section03/Definitions.lean#L152)<br>[`Ch5.separationSq`](LTIntRelease/Chapter05/Section03/Definitions.lean#L161)<br>[`Ch5.recoveryError`](LTIntRelease/Chapter05/Section03/Definitions.lean#L166) | — |
| <a name="statement-464"></a>Proposition 464. Sufficient boundary | 5.3 | full | [`Ch5.sufficient_boundary`](LTIntRelease/Chapter05/Section03.lean#L80) | Fano's inequality is an explicit hypothesis. |
| <a name="statement-465"></a>Corollary 465. Transfer of the loss | 5.3 | full | [`Ch5.transfer_of_loss`](LTIntRelease/Chapter05/Section03.lean#L152) | — |
| <a name="statement-466"></a>Definition 466. Catalog of realizations and functional variability | 5.3 | no separate declaration | — | Written out in the statements that use it, or used by no formalized result. |
| <a name="statement-467"></a>Example 467 | 5.3 | not formalized | — | — |
| <a name="statement-468"></a>Proposition 468. Functional variability of realizations | 5.3 | known result | — | Standard mathematics, not proved again. |
| <a name="statement-469"></a>Definition 469. Natural risk and spread of responses | 5.3 | defined | [`Ch5.naturalExcessRisk`](LTIntRelease/Chapter05/Section03/Definitions.lean#L201)<br>[`Ch5.naturalVariability`](LTIntRelease/Chapter05/Section03/Definitions.lean#L205)<br>[`Ch5.naturalSqError`](LTIntRelease/Chapter05/Section03/Definitions.lean#L209) | — |
| <a name="statement-470"></a>Theorem 470. Expected risk and consistency of functional responses | 5.3 | full | [`Ch5.natural_risk_consistency`](LTIntRelease/Chapter05/Section03.lean#L205) | — |
| <a name="statement-471"></a>Definition 471. Score function | 5.3 | defined | [`Ch5.score`](LTIntRelease/Chapter05/Section03/Definitions.lean#L229)<br>[`Ch5.levelScore`](LTIntRelease/Chapter05/Section03/Definitions.lean#L233)<br>[`Ch5.levelProj`](LTIntRelease/Chapter05/Section03/Definitions.lean#L237)<br>[`Ch5.levelIncrement`](LTIntRelease/Chapter05/Section03/Definitions.lean#L241)<br>[`Ch5.fisherForm`](LTIntRelease/Chapter05/Section03/Definitions.lean#L245)<br>[`Ch5.levelFisherForm`](LTIntRelease/Chapter05/Section03/Definitions.lean#L249)<br>[`Ch5.levelKernel`](LTIntRelease/Chapter05/Section03/Definitions.lean#L253)<br>[`Ch5.levelFisherKernel`](LTIntRelease/Chapter05/Section03/Definitions.lean#L258) | — |
| <a name="statement-472"></a>Proposition 472. Decomposition of the Fisher information | 5.3 | full | [`Ch5.fisher_decomposition`](LTIntRelease/Chapter05/Section03.lean#L311) | — |
| <a name="statement-473"></a>Corollary 473. Transfer along an actual transition | 5.3 | full | [`Ch5.transfer_along_transition`](LTIntRelease/Chapter05/Section03.lean#L440) | — |
| <a name="statement-474"></a>Definition 474. Merging cost | 5.4 | no separate declaration | — | Written out in the statements that use it, or used by no formalized result. |
| <a name="statement-475"></a>Example 475 | 5.4 | not formalized | — | — |
| <a name="statement-476"></a>Theorem 476. Obstruction to merging | 5.4 | full | [`Ch5.merging_obstruction`](LTIntRelease/Chapter05/Section04.lean#L24) | — |
| <a name="statement-477"></a>Corollary 477. Number of recoverable classes | 5.4 | full | [`Ch5.recoverable_classes`](LTIntRelease/Chapter05/Section04.lean#L129) | — |
| <a name="statement-478"></a>Definition 478. Distinguishing ports | 5.4 | defined | [`Ch5.PortDomain`](LTIntRelease/Chapter05/Section04/Definitions.lean#L30)<br>[`Ch5.PortDomain.pj`](LTIntRelease/Chapter05/Section04/Definitions.lean#L66)<br>[`Ch5.PortDomain.qj`](LTIntRelease/Chapter05/Section04/Definitions.lean#L69)<br>[`Ch5.PortDomain.distinguishing`](LTIntRelease/Chapter05/Section04/Definitions.lean#L72)<br>[`Ch5.PortDomain.delta`](LTIntRelease/Chapter05/Section04/Definitions.lean#L75)<br>[`Ch5.PortDomain.excess`](LTIntRelease/Chapter05/Section04/Definitions.lean#L79) | — |
| <a name="statement-479"></a>Example 479 | 5.4 | not formalized | — | — |
| <a name="statement-480"></a>Theorem 480. Distinguishing sets of ports | 5.4 | full | [`Ch5.port_sets`](LTIntRelease/Chapter05/Section04.lean#L163) | — |
| <a name="statement-481"></a>Proposition 481. When computational contexts preserve operations | 5.4 | full | [`Ch5.computational_contexts`](LTIntRelease/Chapter05/Section04.lean#L238) | — |
| <a name="statement-482"></a>Definition 482. Interaction projector | 5.5 | defined | [`Ch5.projU`](LTIntRelease/Chapter05/Section05/Definitions.lean#L158)<br>[`Ch5.centerC`](LTIntRelease/Chapter05/Section05/Definitions.lean#L163)<br>[`Ch5.Qop`](LTIntRelease/Chapter05/Section05/Definitions.lean#L183)<br>[`Ch5.projTab`](LTIntRelease/Chapter05/Section05/Definitions.lean#L177)<br>[`Ch5.JointReader`](LTIntRelease/Chapter05/Section05/Definitions.lean#L198)<br>[`Ch5.JointReader.H`](LTIntRelease/Chapter05/Section05/Definitions.lean#L226) | — |
| <a name="statement-483"></a>Example 483 | 5.5 | not formalized | — | — |
| <a name="statement-484"></a>Definition 484. Observation table of the reader | 5.5 | defined | [`Ch5.JointReader`](LTIntRelease/Chapter05/Section05/Definitions.lean#L198)<br>[`Ch5.JointReader.Gc`](LTIntRelease/Chapter05/Section05/Definitions.lean#L231)<br>[`Ch5.JointReader.Y`](LTIntRelease/Chapter05/Section05/Definitions.lean#L241)<br>[`Ch5.JointReader.Fs`](LTIntRelease/Chapter05/Section05/Definitions.lean#L244) | — |
| <a name="statement-485"></a>Definition 485. Directional effect | 5.5 | defined | [`Ch5.JointReader.Zminus`](LTIntRelease/Chapter05/Section05/Definitions.lean#L249)<br>[`Ch5.JointReader.Yminus`](LTIntRelease/Chapter05/Section05/Definitions.lean#L252)<br>[`Ch5.JointReader.Cu`](LTIntRelease/Chapter05/Section05/Definitions.lean#L258)<br>[`Ch5.JointReader.a`](LTIntRelease/Chapter05/Section05/Definitions.lean#L264)<br>[`Ch5.JointReader.astar`](LTIntRelease/Chapter05/Section05/Definitions.lean#L267)<br>[`Ch5.JointReader.e`](LTIntRelease/Chapter05/Section05/Definitions.lean#L270)<br>[`Ch5.JointReader.jU`](LTIntRelease/Chapter05/Section05/Definitions.lean#L273)<br>[`Ch5.JointReader.barB`](LTIntRelease/Chapter05/Section05/Definitions.lean#L255) | — |
| <a name="statement-486"></a>Definition 486. Message domain and derivative bounds | 5.5 | defined | [`Ch5.JointReader.zi0`](LTIntRelease/Chapter05/Section05/Definitions.lean#L279)<br>[`Ch5.JointReader.z0`](LTIntRelease/Chapter05/Section05/Definitions.lean#L282)<br>[`Ch5.JointReader.S`](LTIntRelease/Chapter05/Section05/Definitions.lean#L285)<br>[`Ch5.JointReader.Rport`](LTIntRelease/Chapter05/Section05/Definitions.lean#L288)<br>[`Ch5.JointReader.Rvec`](LTIntRelease/Chapter05/Section05/Definitions.lean#L292)<br>[`Ch5.MessageDomains`](LTIntRelease/Chapter05/Section05/Definitions.lean#L303) | — |
| <a name="statement-487"></a>Definition 487. Remainder estimates | 5.5 | defined | [`Ch5.JointReader.Tik`](LTIntRelease/Chapter05/Section05/Definitions.lean#L333)<br>[`Ch5.JointReader.BU`](LTIntRelease/Chapter05/Section05/Definitions.lean#L337)<br>[`Ch5.JointReader.B0`](LTIntRelease/Chapter05/Section05/Definitions.lean#L341) | — |
| <a name="statement-488"></a>Theorem 488. Forced use of a difference | 5.5 | full | [`Ch5.forced_use`](LTIntRelease/Chapter05/Section05.lean#L49) | — |
| <a name="statement-489"></a>Theorem 489. Directional estimate | 5.5 | full | [`Ch5.directional_estimate`](LTIntRelease/Chapter05/Section05.lean#L75) | — |
| <a name="statement-490"></a>Lemma 490. From prediction error to content error | 5.5 | full | [`Ch5.content_error`](LTIntRelease/Chapter05/Section05.lean#L112) | — |
| <a name="statement-491"></a>Corollary 491. Two successive operations | 5.5 | full | [`Ch5.two_operations`](LTIntRelease/Chapter05/Section05.lean#L349) | — |
| <a name="statement-492"></a>Definition 492. Operators of tables | 5.5 | defined | [`Ch5.zeroMean`](LTIntRelease/Chapter05/Section05/Definitions.lean#L353)<br>[`Ch5.tabOp`](LTIntRelease/Chapter05/Section05/Definitions.lean#L403)<br>[`Ch5.hsNorm`](LTIntRelease/Chapter05/Section05/Definitions.lean#L410)<br>[`Ch5.linOpNorm`](LTIntRelease/Chapter05/Section05/Definitions.lean#L415)<br>[`Ch5.JointReader.Jop`](LTIntRelease/Chapter05/Section05/Definitions.lean#L428) | — |
| <a name="statement-493"></a>Lemma 493. Parseval identities | 5.5 | known result | — | Standard mathematics, not proved again. |
| <a name="statement-494"></a>Definition 494. Removal operators | 5.5 | defined | [`Ch5.symEffect`](LTIntRelease/Chapter05/Section05/Definitions.lean#L444)<br>[`Ch5.lamMax`](LTIntRelease/Chapter05/Section05/Definitions.lean#L450)<br>[`Ch5.lamMin`](LTIntRelease/Chapter05/Section05/Definitions.lean#L454)<br>[`Ch5.JointReader.opA`](LTIntRelease/Chapter05/Section05/Definitions.lean#L464)<br>[`Ch5.JointReader.opAminus`](LTIntRelease/Chapter05/Section05/Definitions.lean#L467)<br>[`Ch5.JointReader.opD`](LTIntRelease/Chapter05/Section05/Definitions.lean#L470)<br>[`Ch5.JointReader.opAstar`](LTIntRelease/Chapter05/Section05/Definitions.lean#L473)<br>[`Ch5.JointReader.opM`](LTIntRelease/Chapter05/Section05/Definitions.lean#L476)<br>[`Ch5.JointReader.opMstar`](LTIntRelease/Chapter05/Section05/Definitions.lean#L479)<br>[`Ch5.JointReader.sstar`](LTIntRelease/Chapter05/Section05/Definitions.lean#L482) | — |
| <a name="statement-495"></a>Theorem 495. Sign after a joint removal | 5.5 | full | [`Ch5.sign_after_removal`](LTIntRelease/Chapter05/Section05.lean#L382) | — |
| <a name="statement-496"></a>Remark 496. Two limiting examples | 5.5 | not formalized | — | — |
| <a name="statement-497"></a>Definition 497. Joint group and the remaining arguments of the reader | 5.5 | defined | [`Ch5.NaturalCatalog`](LTIntRelease/Chapter05/Section05/Definitions.lean#L533)<br>[`Ch5.NaturalCatalog.q`](LTIntRelease/Chapter05/Section05/Definitions.lean#L564)<br>[`Ch5.NaturalCatalog.law`](LTIntRelease/Chapter05/Section05/Definitions.lean#L567)<br>[`Ch5.NaturalCatalog.K`](LTIntRelease/Chapter05/Section05/Definitions.lean#L587)<br>[`Ch5.NaturalCatalog.KA`](LTIntRelease/Chapter05/Section05/Definitions.lean#L590)<br>[`Ch5.NaturalCatalog.L`](LTIntRelease/Chapter05/Section05/Definitions.lean#L593) | — |
| <a name="statement-498"></a>Theorem 498. Price of insensitivity to a joint group | 5.5 | full | [`Ch5.insensitivity_price`](LTIntRelease/Chapter05/Section05.lean#L427) | — |
| <a name="statement-499"></a>Theorem 499. Natural joint contrast | 5.5 | full | [`Ch5.natural_joint_contrast`](LTIntRelease/Chapter05/Section05.lean#L445) | — |
| <a name="statement-500"></a>Definition 500. Substitution of a group and mixed input | 5.5 | no separate declaration | — | Written out in the statements that use it, or used by no formalized result. |
| <a name="statement-501"></a>Proposition 501. Directionality of the natural logit contrast | 5.5 | full | [`Ch5.logit_contrast`](LTIntRelease/Chapter05/Section05.lean#L479) | — |
| <a name="statement-502"></a>Definition 502. Linear part of the reading | 5.6 | defined | [`Ch5.JointReader.remTab`](LTIntRelease/Chapter05/Section06/Operators.lean#L163)<br>[`Ch5.JointReader.opDl`](LTIntRelease/Chapter05/Section06/Operators.lean#L185)<br>[`Ch5.JointReader.opMl`](LTIntRelease/Chapter05/Section06/Operators.lean#L189) | — |
| <a name="statement-503"></a>Theorem 503. Transmission of strong directions | 5.6 | full | [`Ch5.strong_directions`](LTIntRelease/Chapter05/Section06.lean#L37) | The Eckart–Young theorem is an explicit hypothesis. |
| <a name="statement-504"></a>Remark 504. Verification of the causal contribution | 5.6 | not formalized | — | — |
| <a name="statement-505"></a>Remark 505. Relation between layers | 5.6 | not formalized | — | — |
| <a name="statement-506"></a>Remark 506. What changed during training | 5.6 | not formalized | — | — |
| <a name="statement-507"></a>Definition 507. Kantorovich--Rubinstein norm | 5.6 | defined | [`Ch5.krNorm`](LTIntRelease/Chapter05/Section06/Operators.lean#L147) | — |
| <a name="statement-508"></a>Example 508 | 5.6 | not formalized | — | — |
| <a name="statement-509"></a>Theorem 509. Transfer over natural states | 5.6 | full | [`Ch5.transfer_natural_states`](LTIntRelease/Chapter05/Section06.lean#L177) | — |
| <a name="statement-510"></a>Remark 510. Transfer through subsequent steps and over the course of training | 5.6 | not formalized | — | — |
| <a name="statement-511"></a>Definition 511. Operators of the last boundary | 5.6 | defined | [`Ch5.LastTarget.U0`](LTIntRelease/Chapter05/Section06/Operators.lean#L248)<br>[`Ch5.LastTarget.m`](LTIntRelease/Chapter05/Section06/Operators.lean#L304)<br>[`Ch5.LastTarget.Fstab`](LTIntRelease/Chapter05/Section06/Operators.lean#L307)<br>[`Ch5.LastTarget.Tstar`](LTIntRelease/Chapter05/Section06/Operators.lean#L311)<br>[`Ch5.LastBoundary`](LTIntRelease/Chapter05/Section06/Operators.lean#L317)<br>[`Ch5.LastBoundary.Ytab`](LTIntRelease/Chapter05/Section06/Operators.lean#L337)<br>[`Ch5.LastBoundary.eErr`](LTIntRelease/Chapter05/Section06/Operators.lean#L341)<br>[`Ch5.LastBoundary.WE`](LTIntRelease/Chapter05/Section06/Operators.lean#L344)<br>[`Ch5.LastBoundary.wNorm`](LTIntRelease/Chapter05/Section06/Operators.lean#L347)<br>[`Ch5.LastBoundary.Tact`](LTIntRelease/Chapter05/Section06/Operators.lean#L350)<br>[`Ch5.LastBoundary.Jop`](LTIntRelease/Chapter05/Section06/Operators.lean#L353) | — |
| <a name="statement-512"></a>Proposition 512. Affine reading | 5.6 | full | [`Ch5.affine_reading`](LTIntRelease/Chapter05/Section06.lean#L266) | The Eckart–Young theorem is an explicit hypothesis. |
| <a name="statement-513"></a>Theorem 513. Curvature with a free output | 5.6 | full | [`Ch5.curvature_free_output`](LTIntRelease/Chapter05/Section06.lean#L332) | — |
| <a name="statement-514"></a>Corollary 514. Volume of the ensemble | 5.6 | full | [`Ch5.ensemble_volume`](LTIntRelease/Chapter05/Section06.lean#L355) | — |
| <a name="statement-515"></a>Proposition 515. Natural cancellation of the remaining arguments | 5.6 | full | [`Ch5.natural_cancellation`](LTIntRelease/Chapter05/Section06.lean#L400) | — |
| <a name="statement-516"></a>Lemma 516. Cancellation of the contribution of separate roles | 5.6 | full | [`Ch5.roles_cancellation`](LTIntRelease/Chapter05/Section06.lean#L433) | — |
| <a name="statement-517"></a>Definition 517. Normalization and reading of the output | 5.7 | defined | [`Ch5.ReadBlock`](LTIntRelease/Chapter05/Section07/Definitions.lean#L15)<br>[`Ch5.readMatrix`](LTIntRelease/Chapter05/Section07/Definitions.lean#L19)<br>[`Ch5.MetricModel`](LTIntRelease/Chapter05/Section07/Definitions.lean#L51)<br>[`Ch5.MetricModel.z`](LTIntRelease/Chapter05/Section07/Definitions.lean#L82)<br>[`Ch5.MetricModel.W`](LTIntRelease/Chapter05/Section07/Definitions.lean#L88) | — |
| <a name="statement-518"></a>Definition 518. Metrics of the representation and of the reading | 5.7 | defined | [`Ch5.metricA`](LTIntRelease/Chapter05/Section07/Definitions.lean#L25)<br>[`Ch5.metricB`](LTIntRelease/Chapter05/Section07/Definitions.lean#L30)<br>[`Ch5.symCoords`](LTIntRelease/Chapter05/Section07/Definitions.lean#L36)<br>[`Ch5.MetricModel.T`](LTIntRelease/Chapter05/Section07/Definitions.lean#L91)<br>[`Ch5.MetricModel.J`](LTIntRelease/Chapter05/Section07/Definitions.lean#L94)<br>[`Ch5.MetricModel.GA`](LTIntRelease/Chapter05/Section07/Definitions.lean#L100)<br>[`Ch5.MetricModel.GB`](LTIntRelease/Chapter05/Section07/Definitions.lean#L103) | — |
| <a name="statement-519"></a>Theorem 519. Number of constraints | 5.7 | full | [`Ch5.constraint_count`](LTIntRelease/Chapter05/Section07.lean#L28) | — |
| <a name="statement-520"></a>Example 520 | 5.7 | not formalized | — | — |
| <a name="statement-521"></a>Theorem 521. Information about the metric | 5.7 | full | [`Ch5.information_about_metric`](LTIntRelease/Chapter05/Section07.lean#L124) | The chain rule for relative entropy is an explicit hypothesis. |
| <a name="statement-522"></a>Remark 522 | 5.7 | not formalized | — | — |
| <a name="statement-523"></a>Theorem 523. Local acquisition of information | 5.7 | full | [`Ch5.local_acquisition`](LTIntRelease/Chapter05/Section07.lean#L254) | The chain rule for relative entropy is an explicit hypothesis. The Łojasiewicz gradient inequality is an explicit hypothesis. The assumption C₀ < ∞ is not needed. |
| <a name="statement-524"></a>Theorem 524. Natural contrast coverage | 5.7 | full | [`Ch5.natural_contrast_coverage`](LTIntRelease/Chapter05/Section07.lean#L346) | — |
| <a name="statement-525"></a>Theorem 525. Identifiability of the mixed contrast | 5.7 | full | [`Ch5.mixed_contrast_identifiability`](LTIntRelease/Chapter05/Section07.lean#L406) | — |
| <a name="statement-526"></a>Proposition 526. Affine criterion of the joint donor contrast | 5.7 | full | [`Ch5.joint_donor_contrast`](LTIntRelease/Chapter05/Section07.lean#L476) | — |
| <a name="statement-527"></a>Proposition 527. Joint compensation under affine reading | 5.7 | full | [`Ch5.joint_compensation`](LTIntRelease/Chapter05/Section07.lean#L562) | — |
| <a name="statement-528"></a>Proposition 528. Functional equivalence of donor remainders | 5.7 | full | [`Ch5.donor_remainders`](LTIntRelease/Chapter05/Section07.lean#L595) | — |
| <a name="statement-529"></a>Definition 529. Accuracy at a level | 5.8 | defined | [`Ch5.AccurateAt`](LTIntRelease/Chapter05/Section08/Lemmas/Tangent.lean#L30)<br>[`Ch5.IsObservationHierarchy`](LTIntRelease/Chapter05/Section03/Definitions.lean#L111) | — |
| <a name="statement-530"></a>Theorem 530. Tangent directions of the prediction | 5.8 | full | [`Ch5.tangent_directions`](LTIntRelease/Chapter05/Section08.lean#L21) | — |
| <a name="statement-531"></a>Example 531 | 5.8 | not formalized | — | — |
| <a name="statement-532"></a>Definition 532. Two prefixes and the removal contrast | 5.8 | defined | [`Ch5.TwoPrefixes`](LTIntRelease/Chapter05/Section08/Lemmas/Network.lean#L19)<br>[`Ch5.CausalNet`](LTIntRelease/Chapter05/Section08/Lemmas/Network.lean#L57)<br>[`Ch5.CausalNet.stateRem`](LTIntRelease/Chapter05/Section08/Lemmas/Network.lean#L78)<br>[`Ch5.CausalNet.alpha`](LTIntRelease/Chapter05/Section08/Lemmas/Network.lean#L99)<br>[`Ch5.CausalNet.beta`](LTIntRelease/Chapter05/Section08/Lemmas/Network.lean#L103)<br>[`Ch5.IsCausalProgram`](LTIntRelease/Chapter05/Section08/Lemmas/Network.lean#L117)<br>[`Ch5.transformer`](LTIntRelease/Chapter05/Section08/Lemmas/Network.lean#L134) | — |
| <a name="statement-533"></a>Proposition 533. Two computations on a finite language | 5.8 | full | [`Ch5.two_computations`](LTIntRelease/Chapter05/Section08.lean#L50) | — |
| <a name="statement-534"></a>Theorem 534. Exact coincidence of predictions | 5.8 | full | [`Ch5.exact_coincidence`](LTIntRelease/Chapter05/Section08.lean#L81) | — |
| <a name="statement-535"></a>Corollary 535. External criterion | 5.8 | full | [`Ch5.external_criterion`](LTIntRelease/Chapter05/Section08.lean#L107) | — |
| <a name="statement-536"></a>Corollary 536. Coincidence of states | 5.8 | full | [`Ch5.coincidence_of_states`](LTIntRelease/Chapter05/Section08.lean#L128) | — |
| <a name="statement-537"></a>Remark 537 | 5.8 | not formalized | — | — |
| <a name="statement-538"></a>Theorem 538. Local set of optima | 5.8 | full | [`Ch5.local_set_of_optima`](LTIntRelease/Chapter05/Section08.lean#L155) | — |
| <a name="statement-539"></a>Theorem 539. Two basins of attraction | 5.8 | full | [`Ch5.two_basins`](LTIntRelease/Chapter05/Section08.lean#L200) | — |
| <a name="statement-540"></a>Definition 540. Cyclic task | 5.8 | defined | [`Ch5.Cyclic.target`](LTIntRelease/Chapter05/Section08/Lemmas/Cyclic.lean#L44)<br>[`Ch5.Cyclic.gammaCoef`](LTIntRelease/Chapter05/Section08/Lemmas/Cyclic.lean#L49)<br>[`Ch5.Cyclic.classSpace`](LTIntRelease/Chapter05/Section08/Lemmas/Cyclic.lean#L31)<br>[`Ch5.Cyclic.softmax_target`](LTIntRelease/Chapter05/Section08/Lemmas/Cyclic.lean#L80) | — |
| <a name="statement-541"></a>Theorem 541. Cost of removal and sign | 5.8 | full | [`Ch5.removal_cost_and_sign`](LTIntRelease/Chapter05/Section08.lean#L263) | — |
| <a name="statement-542"></a>Definition 542. Finite language of two steps | 5.9 | defined | [`Ch5.TwoStep.text`](LTIntRelease/Chapter05/Section09/Definitions.lean#L52)<br>[`Ch5.TwoStep.weight`](LTIntRelease/Chapter05/Section09/Definitions.lean#L61)<br>[`Ch5.TwoStep.IsLanguage`](LTIntRelease/Chapter05/Section09/Definitions.lean#L71) | — |
| <a name="statement-543"></a>Lemma 543. Two predictive contrasts | 5.9 | full | [`Ch5.two_predictive_contrasts`](LTIntRelease/Chapter05/Section09.lean#L18) | — |
| <a name="statement-544"></a>Definition 544. Half-difference of responses and coefficient of the result | 5.9 | defined | [`Ch5.halfDiff`](LTIntRelease/Chapter05/Section09/Definitions.lean#L120)<br>[`Ch5.coeffOf`](LTIntRelease/Chapter05/Section09/Definitions.lean#L123)<br>[`Ch5.removed`](LTIntRelease/Chapter05/Section09/Definitions.lean#L126)<br>[`Ch5.contrastOf`](LTIntRelease/Chapter05/Section09/Definitions.lean#L129)<br>[`Ch5.TwoStep.α₂_eq`](LTIntRelease/Chapter05/Section09/Lemmas/Threshold.lean#L108)<br>[`Ch5.TwoStep.ReadsThrough`](LTIntRelease/Chapter05/Section09/Lemmas/Threshold.lean#L105) | — |
| <a name="statement-545"></a>Theorem 545. Variation within classes | 5.9 | full | [`Ch5.variation_within_classes`](LTIntRelease/Chapter05/Section09.lean#L43) | — |
| <a name="statement-546"></a>Remark 546 | 5.9 | not formalized | — | — |
| <a name="statement-547"></a>Theorem 547. Summation over ports | 5.9 | full | [`Ch5.summation_over_ports`](LTIntRelease/Chapter05/Section09.lean#L98) | — |
| <a name="statement-548"></a>Theorem 548. Use under bounded sensitivity | 5.9 | full | [`Ch5.use_under_bounded_sensitivity`](LTIntRelease/Chapter05/Section09.lean#L109) | — |
| <a name="statement-549"></a>Remark 549. Numerical example and a check by the expansion | 5.9 | not formalized | — | — |
| <a name="statement-550"></a>Theorem 550. Finite-time attainment of accuracy and sensitivity | 5.9 | full | [`Ch5.finite_time_attainment`](LTIntRelease/Chapter05/Section09.lean#L153)<br>[`Ch5.finite_time_attainment_profile`](LTIntRelease/Chapter05/Section09.lean#L270) | Items with different assumptions are separate Lean theorems; the comment above each names its item. |
| <a name="statement-551"></a>Remark 551 | 5.9 | not formalized | — | — |
| <a name="statement-552"></a>Theorem 552. Equal scales of the paths | 5.9 | full | [`Ch5.equal_scales_of_the_paths`](LTIntRelease/Chapter05/Section09.lean#L333) | Proved by one gradient step from a zero output matrix; the proof is shorter than that of the paper. |
| <a name="statement-553"></a>Definition 553. Rectangular table of prefixes | 5.9 | defined | [`Ch5.RectTable`](LTIntRelease/Chapter05/Section09/Lemmas/Reading.lean#L685)<br>[`Ch5.RectPrefixes`](LTIntRelease/Chapter05/Section09/Lemmas/Profile.lean#L32) | — |
| <a name="statement-554"></a>Theorem 554. Share of direct reading | 5.9 | full | [`Ch5.share_of_direct_reading`](LTIntRelease/Chapter05/Section09.lean#L421) | — |
| <a name="statement-555"></a>Theorem 555. Finite acquisition of the code | 5.9 | full | [`Ch5.finite_acquisition_of_the_code`](LTIntRelease/Chapter05/Section09.lean#L461) | Proved by one gradient step from a zero output matrix; the proof is shorter than that of the paper. |
| <a name="statement-556"></a>Corollary 556. Any finite number of classes | 5.9 | full | [`Ch5.any_number_of_classes`](LTIntRelease/Chapter05/Section09.lean#L656) | — |

#### Chapter 6. Formation and Repeated Use of Semantic Units

| Statement of the paper | Section | Status | Lean | Note |
|---|---|---|---|---|
| <a name="statement-557"></a>Definition 557. Risk and the final state | 6.1 | no separate declaration | — | Written out in the statements that use it, or used by no formalized result. |
| <a name="statement-558"></a>Remark 558. Risk per text | 6.1 | not formalized | — | — |
| <a name="statement-559"></a>Definition 559. Sensitivity of the complete live boundary | 6.1 | defined | [`Ch6.Boundary`](LTIntRelease/Chapter06/Section01/Definitions.lean#L36)<br>[`Ch6.Boundary.sensitivity`](LTIntRelease/Chapter06/Section01/Definitions.lean#L57) | — |
| <a name="statement-560"></a>Definition 560. Undertraining | 6.1 | defined | [`Ch6.Boundary.undertraining`](LTIntRelease/Chapter06/Section01/Definitions.lean#L61) | — |
| <a name="statement-561"></a>Lemma 561. Summation over continuations | 6.1 | full | [`Ch6.summation_over_continuations`](LTIntRelease/Chapter06/Section01.lean#L19) | — |
| <a name="statement-562"></a>Lemma 562. Contribution of repetitions | 6.1 | full | [`Ch6.contribution_of_repetitions`](LTIntRelease/Chapter06/Section01.lean#L31) | — |
| <a name="statement-563"></a>Corollary 563. Linear logits | 6.1 | full | [`Ch6.linear_logits`](LTIntRelease/Chapter06/Section01.lean#L66) | — |
| <a name="statement-564"></a>Definition 564. Cost of acquisition | 6.1 | no separate declaration | — | Written out in the statements that use it, or used by no formalized result. |
| <a name="statement-565"></a>Proposition 565. Joint resource of functional actions | 6.1 | known result | — | Standard mathematics, not proved again. |
| <a name="statement-566"></a>Remark 566. Consistent and independent requirements | 6.1 | not formalized | — | — |
| <a name="statement-567"></a>Proposition 567. Enlargement of the available resource | 6.1 | full | [`Ch6.enlargement_of_the_resource`](LTIntRelease/Chapter06/Section01.lean#L98) | — |
| <a name="statement-568"></a>Definition 568. Natural quantities and natural training | 6.1 | no separate declaration | — | Written out in the statements that use it, or used by no formalized result. |
| <a name="statement-569"></a>Proposition 569. Competition in natural training | 6.1 | full | [`Ch6.competition_in_natural_training`](LTIntRelease/Chapter06/Section01.lean#L147) | — |
| <a name="statement-570"></a>Definition 570. Element on the boundary | 6.2 | defined | [`Ch6.Element`](LTIntRelease/Chapter06/Section02/Definitions.lean#L36) | — |
| <a name="statement-571"></a>Example 571 | 6.2 | not formalized | — | — |
| <a name="statement-572"></a>Definition 572. Switched-off element and redundant group | 6.2 | no separate declaration | — | Written out in the statements that use it, or used by no formalized result. |
| <a name="statement-573"></a>Lemma 573. Gradient with respect to an element | 6.2 | full | [`Ch6.gradient_with_respect_to_an_element`](LTIntRelease/Chapter06/Section02.lean#L20) | — |
| <a name="statement-574"></a>Definition 574. Visibility of undertraining | 6.2 | defined | [`Ch6.Element.M`](LTIntRelease/Chapter06/Section02/Definitions.lean#L97)<br>[`Ch6.Element.Sees`](LTIntRelease/Chapter06/Section02/Definitions.lean#L101) | — |
| <a name="statement-575"></a>Lemma 575. First variation of a switched-off element | 6.2 | full | [`Ch6.first_variation_of_a_switched_off_element`](LTIntRelease/Chapter06/Section02.lean#L55) | — |
| <a name="statement-576"></a>Corollary 576. Switching on in one step | 6.2 | full | [`Ch6.switching_on_in_one_step`](LTIntRelease/Chapter06/Section02.lean#L76) | — |
| <a name="statement-577"></a>Definition 577. Trainability | 6.2 | defined | [`Ch6.Element.Trainable`](LTIntRelease/Chapter06/Section02/Definitions.lean#L118) | — |
| <a name="statement-578"></a>Example 578 | 6.2 | not formalized | — | — |
| <a name="statement-579"></a>Lemma 579. Visibility criterion | 6.2 | full | [`Ch6.visibility_criterion`](LTIntRelease/Chapter06/Section02.lean#L122) | — |
| <a name="statement-580"></a>Definition 580. Deficit at the risk level | 6.2 | defined | [`Ch6.Element.Deficit`](LTIntRelease/Chapter06/Section02/Definitions.lean#L122) | — |
| <a name="statement-581"></a>Corollary 581. Redundant group | 6.2 | full | [`Ch6.switched_off_trainable_element_improves`](LTIntRelease/Chapter06/Section02.lean#L199)<br>[`Ch6.redundant_group_is_not_trainable`](LTIntRelease/Chapter06/Section02.lean#L211)<br>[`Ch6.visible_undertraining_gap`](LTIntRelease/Chapter06/Section02.lean#L244) | Items with different assumptions are separate Lean theorems; the comment above each names its item. |
| <a name="statement-582"></a>Corollary 582. Local minimum | 6.2 | full | [`Ch6.no_switched_off_trainable_element_at_a_local_minimum`](LTIntRelease/Chapter06/Section02.lean#L266) | — |
| <a name="statement-583"></a>Definition 583. The lower unit and its uses | 6.3 | no separate declaration | — | Written out in the statements that use it, or used by no formalized result. |
| <a name="statement-584"></a>Example 584 | 6.3 | not formalized | — | — |
| <a name="statement-585"></a>Definition 585. Labeled sample | 6.3 | defined | [`Ch6.LabeledSample`](LTIntRelease/Chapter06/Section03/Definitions.lean#L16) | — |
| <a name="statement-586"></a>Example 586 | 6.3 | not formalized | — | — |
| <a name="statement-587"></a>Definition 587. Reader and the formed value | 6.3 | defined | [`Ch6.Element.Reads`](LTIntRelease/Chapter06/Section03/Definitions.lean#L69) | — |
| <a name="statement-588"></a>Definition 588. Gradient contributions of a labeled sample | 6.3 | defined | [`Ch6.Element.contribMatrix`](LTIntRelease/Chapter06/Section03/Definitions.lean#L75)<br>[`Ch6.Element.contribSetting`](LTIntRelease/Chapter06/Section03/Definitions.lean#L79) | — |
| <a name="statement-589"></a>Theorem 589. Gradient contributions and their balance | 6.3 | full | [`Ch6.gradient_contributions_and_their_balance`](LTIntRelease/Chapter06/Section03.lean#L29) | — |
| <a name="statement-590"></a>Corollary 590. Mean prediction by value | 6.3 | full | [`Ch6.mean_prediction_by_value`](LTIntRelease/Chapter06/Section03.lean#L197) | — |
| <a name="statement-591"></a>Remark 591. Nested patterns | 6.3 | not formalized | — | — |
| <a name="statement-592"></a>Remark 592. Why balance is not sufficient | 6.3 | not formalized | — | — |
| <a name="statement-593"></a>Definition 593. Two-factor interface | 6.3 | defined | [`Ch6.FreeCoordinate`](LTIntRelease/Chapter06/Section03/Definitions.lean#L103) | — |
| <a name="statement-594"></a>Proposition 594. Width of a two-factor interface | 6.3 | full | [`Ch6.width_of_a_two_factor_interface`](LTIntRelease/Chapter06/Section03.lean#L239) | Item 3: the risk is a function of the full operator M = OV. |
| <a name="statement-595"></a>Proposition 595. Acquisition saving for a ready-made representation | 6.3 | full | [`Ch6.acquisition_saving_for_a_ready_made_representation`](LTIntRelease/Chapter06/Section03.lean#L287) | — |
| <a name="statement-596"></a>Remark 596. Comparison under a nonzero bypass path | 6.3 | not formalized | — | — |
| <a name="statement-597"></a>Proposition 597. Quantitative strengthening of the theorem on gradient contributions | 6.3 | full | [`Ch6.quantitative_gradient_contributions`](LTIntRelease/Chapter06/Section03.lean#L341) | — |
| <a name="statement-598"></a>Theorem 598. Accessible acquisition of a natural labeled sample | 6.3 | full | [`Ch6.accessible_acquisition_of_a_natural_labeled_sample`](LTIntRelease/Chapter06/Section03.lean#L401) | — |
| <a name="statement-599"></a>Proposition 599. Acquisition under a lower bound on the adjoint Jacobian | 6.3 | full | [`Ch6.acquisition_under_a_lower_bound_on_the_adjoint_jacobian`](LTIntRelease/Chapter06/Section03.lean#L456) | — |
| <a name="statement-600"></a>Proposition 600. Elimination of accessible functional variability | 6.3 | full | [`Ch6.elimination_of_accessible_functional_variability`](LTIntRelease/Chapter06/Section03.lean#L511) | — |
| <a name="statement-601"></a>Theorem 601. Forced remainder under preservation of readings | 6.3 | full | [`Ch6.forced_remainder_under_preservation_of_readings`](LTIntRelease/Chapter06/Section03.lean#L574) | — |
| <a name="statement-602"></a>Definition 602. Two differences | 6.4 | defined | [`Ch6.Contrasts`](LTIntRelease/Chapter06/Section04/Definitions.lean#L75)<br>[`Ch6.Difference`](LTIntRelease/Chapter06/Section04/Definitions.lean#L87)<br>[`Ch6.Contrasts.mass`](LTIntRelease/Chapter06/Section04/Definitions.lean#L96)<br>[`Ch6.Contrasts.mean`](LTIntRelease/Chapter06/Section04/Definitions.lean#L102)<br>[`Ch6.Contrasts.classMean`](LTIntRelease/Chapter06/Section04/Definitions.lean#L106)<br>[`Ch6.Contrasts.PU`](LTIntRelease/Chapter06/Section04/Definitions.lean#L110)<br>[`Ch6.Contrasts.PC`](LTIntRelease/Chapter06/Section04/Definitions.lean#L113)<br>[`Ch6.Contrasts.Q`](LTIntRelease/Chapter06/Section04/Definitions.lean#L116)<br>[`Ch6.Contrasts.project`](LTIntRelease/Chapter06/Section04/Definitions.lean#L119)<br>[`Ch6.Contrasts.tnorm`](LTIntRelease/Chapter06/Section04/Definitions.lean#L127)<br>[`Ch6.Contrasts.cnorm`](LTIntRelease/Chapter06/Section04/Definitions.lean#L130)<br>[`Ch6.Contrasts.target`](LTIntRelease/Chapter06/Section04/Definitions.lean#L133) | — |
| <a name="statement-603"></a>Example 603 | 6.4 | not formalized | — | — |
| <a name="statement-604"></a>Definition 604. Events and ports | 6.4 | defined | [`Ch6.EventGraph`](LTIntRelease/Chapter06/Section04/Definitions.lean#L142)<br>[`Ch6.EventGraph.eval`](LTIntRelease/Chapter06/Section04/Definitions.lean#L153)<br>[`Ch6.EventGraph.Path`](LTIntRelease/Chapter06/Section04/Definitions.lean#L159)<br>[`Ch6.EventGraph.table`](LTIntRelease/Chapter06/Section04/Definitions.lean#L163)<br>[`Ch6.EventGraph.AffineEvent`](LTIntRelease/Chapter06/Section04/Definitions.lean#L166) | — |
| <a name="statement-605"></a>Proposition 605. First formation | 6.4 | full | [`Ch6.first_formation`](LTIntRelease/Chapter06/Section04.lean#L23) | — |
| <a name="statement-606"></a>Example 606 | 6.4 | not formalized | — | — |
| <a name="statement-607"></a>Definition 607. Early boundary and record of the value | 6.4 | defined | [`Ch6.EarlyBoundary`](LTIntRelease/Chapter06/Section04/Definitions.lean#L196) | — |
| <a name="statement-608"></a>Definition 608. Substitution and deletion of the record | 6.4 | defined | [`Ch6.Contrasts.record`](LTIntRelease/Chapter06/Section04/Definitions.lean#L179)<br>[`Ch6.Contrasts.residual`](LTIntRelease/Chapter06/Section04/Definitions.lean#L184)<br>[`Ch6.Contrasts.substituted`](LTIntRelease/Chapter06/Section04/Definitions.lean#L187)<br>[`Ch6.EarlyBoundary`](LTIntRelease/Chapter06/Section04/Definitions.lean#L196)<br>[`Ch6.EarlyBoundary.input`](LTIntRelease/Chapter06/Section04/Definitions.lean#L215)<br>[`Ch6.EarlyBoundary.continuation`](LTIntRelease/Chapter06/Section04/Definitions.lean#L218)<br>[`Ch6.EarlyBoundary.groupContinuation`](LTIntRelease/Chapter06/Section04/Definitions.lean#L221) | — |
| <a name="statement-609"></a>Example 609 | 6.4 | not formalized | — | — |
| <a name="statement-610"></a>Definition 610. Accessibility of a semantic subspace | 6.4 | defined | [`Ch6.accessibility`](LTIntRelease/Chapter06/Section04/Definitions.lean#L229) | — |
| <a name="statement-611"></a>Remark 611. Properties of accessibility | 6.4 | not formalized | — | — |
| <a name="statement-612"></a>Proposition 612. Emergence of a new direction | 6.4 | full | [`Ch6.new_direction`](LTIntRelease/Chapter06/Section04.lean#L91) | — |
| <a name="statement-613"></a>Proposition 613. Rotation of the row space | 6.4 | full | [`Ch6.row_space_rotation`](LTIntRelease/Chapter06/Section04.lean#L168) | — |
| <a name="statement-614"></a>Definition 614. Upstream signal | 6.4 | no separate declaration | — | Written out in the statements that use it, or used by no formalized result. |
| <a name="statement-615"></a>Proposition 615. Second-order upstream signal | 6.4 | full | [`Ch6.upstream_signal`](LTIntRelease/Chapter06/Section04.lean#L217) | — |
| <a name="statement-616"></a>Definition 616. Tables of responses to the substitution | 6.5 | defined | [`Ch6.Contrasts.response`](LTIntRelease/Chapter06/Section05/Definitions.lean#L17)<br>[`Ch6.Contrasts.natural`](LTIntRelease/Chapter06/Section05/Definitions.lean#L21)<br>[`Ch6.Contrasts.recipientMean`](LTIntRelease/Chapter06/Section05/Definitions.lean#L27)<br>[`Ch6.Contrasts.valueResponse`](LTIntRelease/Chapter06/Section05/Definitions.lean#L30)<br>[`Ch6.Contrasts.valueTable`](LTIntRelease/Chapter06/Section05/Definitions.lean#L33) | — |
| <a name="statement-617"></a>Definition 617. Repeated recognition | 6.5 | defined | [`Ch6.Contrasts.rho`](LTIntRelease/Chapter06/Section05/Definitions.lean#L44)<br>[`Ch6.Contrasts.rhoBar`](LTIntRelease/Chapter06/Section05/Definitions.lean#L47)<br>[`Ch6.Contrasts.rhoHat`](LTIntRelease/Chapter06/Section05/Definitions.lean#L50)<br>[`Ch6.Contrasts.rhoMax`](LTIntRelease/Chapter06/Section05/Definitions.lean#L53)<br>[`Ch6.Contrasts.size`](LTIntRelease/Chapter06/Section05/Definitions.lean#L56)<br>[`Ch6.Contrasts.valueSize`](LTIntRelease/Chapter06/Section05/Definitions.lean#L59)<br>[`Ch6.Contrasts.FormedFromValue`](LTIntRelease/Chapter06/Section05/Definitions.lean#L62) | — |
| <a name="statement-618"></a>Definition 618. Participation of the record | 6.5 | defined | [`Ch6.Contrasts.direction`](LTIntRelease/Chapter06/Section05/Definitions.lean#L67)<br>[`Ch6.Contrasts.participation`](LTIntRelease/Chapter06/Section05/Definitions.lean#L70)<br>[`Ch6.Contrasts.valueParticipation`](LTIntRelease/Chapter06/Section05/Definitions.lean#L73) | — |
| <a name="statement-619"></a>Lemma 619. Sign of participation | 6.5 | full | [`Ch6.sign_of_participation`](LTIntRelease/Chapter06/Section05.lean#L19) | — |
| <a name="statement-620"></a>Lemma 620. Bypass | 6.5 | full | [`Ch6.bypass`](LTIntRelease/Chapter06/Section05.lean#L46) | — |
| <a name="statement-621"></a>Theorem 621. Decomposition and test by substitution | 6.5 | full | [`Ch6.decomposition_and_test`](LTIntRelease/Chapter06/Section05.lean#L92) | — |
| <a name="statement-622"></a>Definition 622. Act of reading | 6.6 | defined | [`Ch6.EarlyBoundary.portResponse`](LTIntRelease/Chapter06/Section06/Definitions.lean#L24)<br>[`Ch6.EarlyBoundary.groupResponse`](LTIntRelease/Chapter06/Section06/Definitions.lean#L27)<br>[`Ch6.EarlyBoundary.Reads`](LTIntRelease/Chapter06/Section06/Definitions.lean#L33)<br>[`Ch6.EarlyBoundary.FirstConnection`](LTIntRelease/Chapter06/Section06/Definitions.lean#L50) | — |
| <a name="statement-623"></a>Theorem 623. Reading in a natural act | 6.6 | full | [`Ch6.reading_in_natural_act`](LTIntRelease/Chapter06/Section06.lean#L20) | — |
| <a name="statement-624"></a>Proposition 624. Test by two boundaries | 6.6 | full | [`Ch6.test_by_two_boundaries`](LTIntRelease/Chapter06/Section06.lean#L37) | Some assumptions of the paper are not needed. |
| <a name="statement-625"></a>Theorem 625. Use on the complete live boundary | 6.6 | full | [`Ch6.use_on_live_boundary`](LTIntRelease/Chapter06/Section06.lean#L115) | — |
| <a name="statement-626"></a>Corollary 626. First connection of the record with the context | 6.6 | full | [`Ch6.first_connection`](LTIntRelease/Chapter06/Section06.lean#L208) | — |
| <a name="statement-627"></a>Corollary 627. Formation from the value | 6.6 | full | [`Ch6.formation_from_value`](LTIntRelease/Chapter06/Section06.lean#L219) | — |
| <a name="statement-628"></a>Remark 628. Reading the sign | 6.6 | not formalized | — | — |
| <a name="statement-629"></a>Definition 629. Shared affine interface and the language table | 6.6 | defined | [`Ch6.AffineInterface`](LTIntRelease/Chapter06/Section06/Definitions.lean#L65)<br>[`Ch6.AffineInterface.logits`](LTIntRelease/Chapter06/Section06/Definitions.lean#L80)<br>[`Ch6.AffineInterface.excessRisk`](LTIntRelease/Chapter06/Section06/Definitions.lean#L83)<br>[`Ch6.AffineInterface.H`](LTIntRelease/Chapter06/Section06/Definitions.lean#L86)<br>[`Ch6.AffineInterface.reader`](LTIntRelease/Chapter06/Section06/Definitions.lean#L89)<br>[`Ch6.AffineInterface.centeredLogits`](LTIntRelease/Chapter06/Section06/Definitions.lean#L93)<br>[`Ch6.AffineInterface.targetLogits`](LTIntRelease/Chapter06/Section06/Definitions.lean#L97)<br>[`Ch6.AffineInterface.center`](LTIntRelease/Chapter06/Section06/Definitions.lean#L100)<br>[`Ch6.AffineInterface.T`](LTIntRelease/Chapter06/Section06/Definitions.lean#L104)<br>[`Ch6.AffineInterface.Tstar`](LTIntRelease/Chapter06/Section06/Definitions.lean#L107) | — |
| <a name="statement-630"></a>Proposition 630. Saturation of the width | 6.6 | full | [`Ch6.saturation_of_the_width`](LTIntRelease/Chapter06/Section06.lean#L268) | The Eckart–Young theorem is an explicit hypothesis. |
| <a name="statement-631"></a>Proposition 631. Tangent acquisition at width equal to the rank | 6.6 | full | [`Ch6.tangent_acquisition`](LTIntRelease/Chapter06/Section06.lean#L343) | — |
| <a name="statement-632"></a>Proposition 632. Saturation under an accessible signal | 6.6 | full | [`Ch6.saturation_under_accessible_signal`](LTIntRelease/Chapter06/Section06.lean#L416) | — |
| <a name="statement-633"></a>Proposition 633. Invariance under a nonzero deficit | 6.6 | full | [`Ch6.invariance_under_nonzero_deficit`](LTIntRelease/Chapter06/Section06.lean#L477) | Item 4: the risk is assumed bounded below. |
| <a name="statement-634"></a>Proposition 634. Unbalanced weights | 6.6 | full | [`Ch6.unbalanced_weights`](LTIntRelease/Chapter06/Section06.lean#L557) | — |
| <a name="statement-635"></a>Proposition 635. Nonlinear reader | 6.6 | full | [`Ch6.nonlinear_reader`](LTIntRelease/Chapter06/Section06.lean#L639) | — |
| <a name="statement-636"></a>Definition 636. Difference of the laws of the residual | 6.7 | defined | [`Ch6.Contrasts.residualOutside`](LTIntRelease/Chapter06/Section07/Definitions.lean#L76)<br>[`Ch6.Contrasts.classWeight`](LTIntRelease/Chapter06/Section07/Definitions.lean#L81)<br>[`Ch6.Contrasts.classLaw`](LTIntRelease/Chapter06/Section07/Definitions.lean#L84)<br>[`Ch6.Contrasts.lawDifference`](LTIntRelease/Chapter06/Section07/Definitions.lean#L87)<br>[`Ch6.Contrasts.IndependentOfClass`](LTIntRelease/Chapter06/Section07/Definitions.lean#L91)<br>[`Ch6.Contrasts.deletedRecognition`](LTIntRelease/Chapter06/Section07/Definitions.lean#L95)<br>[`Ch6.Contrasts.signedLaw`](LTIntRelease/Chapter06/Section07/Definitions.lean#L99) | — |
| <a name="statement-637"></a>Definition 637. Nonaffinity of the continuation | 6.7 | defined | [`Ch6.LipOn`](LTIntRelease/Chapter06/Section07/Definitions.lean#L53)<br>[`Ch6.Contrasts.affineBudgets`](LTIntRelease/Chapter06/Section07/Definitions.lean#L65)<br>[`Ch6.Contrasts.nonaffinity`](LTIntRelease/Chapter06/Section07/Definitions.lean#L71) | — |
| <a name="statement-638"></a>Example 638 | 6.7 | not formalized | — | — |
| <a name="statement-639"></a>Theorem 639. Repeated recognition after deletion | 6.7 | full | [`Ch6.recognition_after_deletion`](LTIntRelease/Chapter06/Section07.lean#L26) | — |
| <a name="statement-640"></a>Lemma 640. Nonaffinity under a bounded second derivative | 6.7 | full | [`Ch6.nonaffinity_le_curvature`](LTIntRelease/Chapter06/Section07.lean#L48) | — |
| <a name="statement-641"></a>Proposition 641. Uniform estimate for all values | 6.7 | full | [`Ch6.uniform_estimate`](LTIntRelease/Chapter06/Section07.lean#L62) | — |
| <a name="statement-642"></a>Proposition 642. Which moments are preserved | 6.7 | full | [`Ch6.preserved_moments`](LTIntRelease/Chapter06/Section07.lean#L108) | — |
| <a name="statement-643"></a>Theorem 643. When no continuation distinguishes the classes | 6.7 | full | [`Ch6.no_continuation_distinguishes`](LTIntRelease/Chapter06/Section07.lean#L154) | — |
| <a name="statement-644"></a>Proposition 644. Estimate by directions | 6.7 | full | [`Ch6.estimate_by_directions`](LTIntRelease/Chapter06/Section07.lean#L191) | — |
| <a name="statement-645"></a>Corollary 645. Shift of the reference point | 6.7 | full | [`Ch6.shifted_reference_point`](LTIntRelease/Chapter06/Section07.lean#L218) | — |
| <a name="statement-646"></a>Definition 646. Substitution error for an individual recipient | 6.7 | defined | [`Ch6.Contrasts.mixedState`](LTIntRelease/Chapter06/Section07/Definitions.lean#L104)<br>[`Ch6.Contrasts.recordRegion`](LTIntRelease/Chapter06/Section07/Definitions.lean#L107)<br>[`Ch6.Contrasts.pairNorm`](LTIntRelease/Chapter06/Section07/Definitions.lean#L111)<br>[`Ch6.Contrasts.individualError`](LTIntRelease/Chapter06/Section07/Definitions.lean#L115) | — |
| <a name="statement-647"></a>Lemma 647. Common affine approximation | 6.7 | full | [`Ch6.common_affine_approximation`](LTIntRelease/Chapter06/Section07.lean#L226) | — |
| <a name="statement-648"></a>Lemma 648. Tangent approximation | 6.7 | full | [`Ch6.tangent_approximation`](LTIntRelease/Chapter06/Section07.lean#L255) | — |
| <a name="statement-649"></a>Theorem 649. Substitution for an individual recipient | 6.7 | full | [`Ch6.individual_substitution`](LTIntRelease/Chapter06/Section07.lean#L289) | — |
| <a name="statement-650"></a>Definition 650. Price on a complete live boundary | 6.8 | defined | [`Ch6.PortPrice`](LTIntRelease/Chapter06/Section08/Definitions.lean#L230) | — |
| <a name="statement-651"></a>Example 651 | 6.8 | not formalized | — | — |
| <a name="statement-652"></a>Theorem 652. Price of the residual path | 6.8 | full | [`Ch6.price_of_residual_path`](LTIntRelease/Chapter06/Section08.lean#L28) | — |
| <a name="statement-653"></a>Corollary 653. Two independent roles | 6.8 | full | [`Ch6.two_independent_roles`](LTIntRelease/Chapter06/Section08.lean#L62) | — |
| <a name="statement-654"></a>Proposition 654. Simultaneous payment for two ways of reading | 6.8 | full | [`Ch6.payment_for_two_ways_of_reading`](LTIntRelease/Chapter06/Section08.lean#L108) | — |
| <a name="statement-655"></a>Lemma 655. Comparison with a natural donor | 6.8 | full | [`Ch6.natural_donor_comparison`](LTIntRelease/Chapter06/Section08.lean#L199) | — |
| <a name="statement-656"></a>Definition 656. Cost minimum | 6.8 | defined | [`Ch6.CostProblem.AttainsMinimum`](LTIntRelease/Chapter06/Section08/Definitions.lean#L338) | — |
| <a name="statement-657"></a>Lemma 657. Comparison of complete ways of computing | 6.8 | full | [`Ch6.comparison_of_complete_computations`](LTIntRelease/Chapter06/Section08.lean#L247) | — |
| <a name="statement-658"></a>Proposition 658. Linear accessibility of the record | 6.8 | full | [`Ch6.linear_accessibility`](LTIntRelease/Chapter06/Section08.lean#L273) | — |
| <a name="statement-659"></a>Remark 659. Nonlinear reader, separate record and copying | 6.8 | not formalized | — | — |
| <a name="statement-660"></a>Proposition 660. Free coordinates of an actual channel | 6.8 | full | [`Ch6.free_coordinates`](LTIntRelease/Chapter06/Section08.lean#L308) | — |
| <a name="statement-661"></a>Theorem 661. Sufficient reserve for positive participation | 6.8 | full | [`Ch6.sufficient_reserve`](LTIntRelease/Chapter06/Section08.lean#L353) | — |
| <a name="statement-662"></a>Corollary 662. Exact substitution at the cost minimum | 6.8 | full | [`Ch6.exact_substitution_at_minimum`](LTIntRelease/Chapter06/Section08.lean#L423) | — |
| <a name="statement-663"></a>Definition 663. Price of the joint response | 6.8 | defined | [`Ch6.JointPrice`](LTIntRelease/Chapter06/Section08/Definitions.lean#L64) | — |
| <a name="statement-664"></a>Theorem 664. Joint economic gap | 6.8 | full | [`Ch6.joint_economic_gap`](LTIntRelease/Chapter06/Section08.lean#L469) | — |
| <a name="statement-665"></a>Proposition 665. Comparison budget without neutral deletion | 6.8 | full | [`Ch6.budget_without_neutral_deletion`](LTIntRelease/Chapter06/Section08.lean#L506) | — |
| <a name="statement-666"></a>Proposition 666. Spectral budget of dependent donors | 6.8 | full | [`Ch6.spectral_budget`](LTIntRelease/Chapter06/Section08.lean#L594) | — |
| <a name="statement-667"></a>Proposition 667. Assembly from several donors | 6.8 | full | [`Ch6.assembly_from_donors`](LTIntRelease/Chapter06/Section08.lean#L635) | — |
| <a name="statement-668"></a>Theorem 668. Two signs for one law | 6.9 | full | [`Ch6.two_signs_for_one_law`](LTIntRelease/Chapter06/Section09.lean#L25) | — |
| <a name="statement-669"></a>Proposition 669. Detection of dependence | 6.9 | full | [`Ch6.detection_of_dependence`](LTIntRelease/Chapter06/Section09.lean#L226) | — |
| <a name="statement-670"></a>Lemma 670. Minimal group of ports and decomposition into interactions | 6.9 | known result | — | Standard mathematics, not proved again. |
| <a name="statement-671"></a>Proposition 671. Exact update of an affine reader | 6.9 | full | [`Ch6.exact_update_of_an_affine_reader`](LTIntRelease/Chapter06/Section09.lean#L287) | — |
| <a name="statement-672"></a>Proposition 672. Accumulated term on a late interval | 6.9 | full | [`Ch6.accumulated_term_on_a_late_interval`](LTIntRelease/Chapter06/Section09.lean#L340) | — |

#### Chapter 7. The Invariant Nature of Semantic Units

| Statement of the paper | Section | Status | Lean | Note |
|---|---|---|---|---|
| <a name="statement-673"></a>Definition 673. External signature | 7.1 | no separate declaration | — | Written out in the statements that use it, or used by no formalized result. |
| <a name="statement-674"></a>Example 674 | 7.1 | not formalized | — | — |
| <a name="statement-675"></a>Definition 675. Complete live interface | 7.1 | no separate declaration | — | Written out in the statements that use it, or used by no formalized result. |
| <a name="statement-676"></a>Example 676 | 7.1 | not formalized | — | — |
| <a name="statement-677"></a>Definition 677. Use and row of a constructor | 7.1 | no separate declaration | — | Written out in the statements that use it, or used by no formalized result. |
| <a name="statement-678"></a>Remark 678. Notation for the equality relation of values and the algebra of a map | 7.1 | not formalized | — | — |
| <a name="statement-679"></a>Proposition 679. Information criterion on the complete boundary | 7.1 | full | [`Ch7.information_criterion`](LTIntRelease/Chapter07/Section01.lean#L18) | — |
| <a name="statement-680"></a>Proposition 680. Refinement by the continuation law | 7.1 | full | [`Ch7.refinement_by_the_continuation_law`](LTIntRelease/Chapter07/Section01.lean#L53) | — |
| <a name="statement-681"></a>Corollary 681. Joint masses and contrasts | 7.1 | full | [`Ch7.joint_masses_and_contrasts`](LTIntRelease/Chapter07/Section01.lean#L79) | — |
| <a name="statement-682"></a>Lemma 682. Change of the upper observation | 7.1 | full | [`Ch7.change_of_the_upper_observation`](LTIntRelease/Chapter07/Section01.lean#L89) | — |
| <a name="statement-683"></a>Example 683 | 7.1 | not formalized | — | — |
| <a name="statement-684"></a>Corollary 684. Stable reconstruction of a joint measure | 7.1 | full | [`Ch7.stable_reconstruction`](LTIntRelease/Chapter07/Section01.lean#L102) | Some assumptions of the paper are not needed. |
| <a name="statement-685"></a>Lemma 685. Replay on the complete marked boundary | 7.2 | full | [`Ch7.replay_on_the_complete_marked_boundary`](LTIntRelease/Chapter07/Section02.lean#L24) | — |
| <a name="statement-686"></a>Definition 686. Projection of a record | 7.2 | no separate declaration | — | Written out in the statements that use it, or used by no formalized result. |
| <a name="statement-687"></a>Example 687 | 7.2 | not formalized | — | — |
| <a name="statement-688"></a>Definition 688. Measurable participation | 7.2 | no separate declaration | — | Written out in the statements that use it, or used by no formalized result. |
| <a name="statement-689"></a>Remark 689. Domain of witnesses of learning | 7.2 | not formalized | — | — |
| <a name="statement-690"></a>Proposition 690. Transfer of a donor record | 7.2 | full | [`Ch7.transfer_of_a_donor_record`](LTIntRelease/Chapter07/Section02.lean#L57) | — |
| <a name="statement-691"></a>Example 691 | 7.2 | not formalized | — | — |
| <a name="statement-692"></a>Proposition 692. Correspondence of classes and actual responses | 7.2 | full | [`Ch7.correspondence_of_classes_and_responses`](LTIntRelease/Chapter07/Section02.lean#L154) | — |
| <a name="statement-693"></a>Definition 693. Invariance and sufficiency | 7.2 | no separate declaration | — | Written out in the statements that use it, or used by no formalized result. |
| <a name="statement-694"></a>Lemma 694. Invariant part of a finite table | 7.2 | full | [`Ch7.invariant_part_of_a_finite_table`](LTIntRelease/Chapter07/Section02.lean#L254) | — |
| <a name="statement-695"></a>Proposition 695. Sufficiency and informational roles | 7.2 | full | [`Ch7.sufficiency_and_informational_roles`](LTIntRelease/Chapter07/Section02.lean#L309) | Some assumptions of the paper are not needed. |
| <a name="statement-696"></a>Example 696 | 7.2 | not formalized | — | — |
| <a name="statement-697"></a>Corollary 697. Uniqueness of a traced record | 7.2 | full | [`Ch7.uniqueness_of_a_traced_record`](LTIntRelease/Chapter07/Section02.lean#L372) | — |
| <a name="statement-698"></a>Definition 698. Trial of a record | 7.2 | no separate declaration | — | Written out in the statements that use it, or used by no formalized result. |
| <a name="statement-699"></a>Remark 699 | 7.2 | not formalized | — | — |
| <a name="statement-700"></a>Proposition 700. Directed joint causal contrast | 7.2 | full | [`Ch7.directed_joint_causal_contrast`](LTIntRelease/Chapter07/Section02.lean#L384) | — |
| <a name="statement-701"></a>Proposition 701. Comparison of the mixed and the natural law | 7.2 | full | [`Ch7.comparison_of_mixed_and_natural_law`](LTIntRelease/Chapter07/Section02.lean#L459) | — |
| <a name="statement-702"></a>Definition 702. Mixing and a proper group | 7.3 | defined | [`P06.mix`](LTIntRelease/Chapter07/Core/Localization.lean#L14)<br>[`P06.Proper`](LTIntRelease/Chapter07/Core/Localization.lean#L101)<br>[`P06.Row`](LTIntRelease/Chapter07/Core/Localization.lean#L82)<br>[`P06.Covers`](LTIntRelease/Chapter07/Core/Localization.lean#L91)<br>[`P06.Works`](LTIntRelease/Chapter07/Core/Localization.lean#L96)<br>[`P06.Witness`](LTIntRelease/Chapter07/Core/Localization.lean#L105) | — |
| <a name="statement-703"></a>Example 703 | 7.3 | not formalized | — | — |
| <a name="statement-704"></a>Definition 704. Profile of a trial | 7.3 | defined | [`P06.mix`](LTIntRelease/Chapter07/Core/Localization.lean#L14)<br>[`P06.Proper`](LTIntRelease/Chapter07/Core/Localization.lean#L101)<br>[`P06.Row`](LTIntRelease/Chapter07/Core/Localization.lean#L82)<br>[`P06.Covers`](LTIntRelease/Chapter07/Core/Localization.lean#L91)<br>[`P06.Works`](LTIntRelease/Chapter07/Core/Localization.lean#L96)<br>[`P06.Witness`](LTIntRelease/Chapter07/Core/Localization.lean#L105) | — |
| <a name="statement-705"></a>Definition 705. Preconditions of a profile | 7.3 | no separate declaration | — | Written out in the statements that use it, or used by no formalized result. |
| <a name="statement-706"></a>Theorem 706. Exact selection under arbitrary compatibilities | 7.3 | full | [`Ch7.exact_selection`](LTIntRelease/Chapter07/Section03.lean#L21) | — |
| <a name="statement-707"></a>Remark 707. Joint support of donors | 7.3 | not formalized | — | — |
| <a name="statement-708"></a>Theorem 708. Consistent overlapping mixing | 7.3 | full | [`Ch7.consistent_overlapping_mixing`](LTIntRelease/Chapter07/Section03.lean#L60) | — |
| <a name="statement-709"></a>Proposition 709. Probabilistic natural closure | 7.3 | full | [`Ch7.probabilistic_natural_closure`](LTIntRelease/Chapter07/Section03.lean#L103) | — |
| <a name="statement-710"></a>Remark 710. Protocol for assembling common data | 7.3 | not formalized | — | — |
| <a name="statement-711"></a>Proposition 711. Finite certificate of a mandatory profile | 7.3 | full | [`Ch7.finite_certificate`](LTIntRelease/Chapter07/Section03.lean#L197) | — |
| <a name="statement-712"></a>Definition 712. Working group | 7.4 | defined | [`Ch7.WorkingSetup`](LTIntRelease/Chapter07/Section04/Definitions.lean#L19) | — |
| <a name="statement-713"></a>Definition 713. Layers of recipients and a closed mask | 7.4 | defined | [`Ch7.layers`](LTIntRelease/Chapter07/Section04/Definitions.lean#L27) | — |
| <a name="statement-714"></a>Lemma 714. The finest common partition | 7.4 | full | [`Ch7.finest_common_partition`](LTIntRelease/Chapter07/Section04.lean#L18) | — |
| <a name="statement-715"></a>Example 715 | 7.4 | not formalized | — | — |
| <a name="statement-716"></a>Definition 716. Local solutions and cost | 7.4 | defined | [`Ch7.localCost`](LTIntRelease/Chapter07/Section04/Definitions.lean#L30)<br>[`Ch7.leastWork`](LTIntRelease/Chapter07/Section04/Definitions.lean#L34) | — |
| <a name="statement-717"></a>Lemma 717. Restoration of entire closed parts | 7.4 | full | [`Ch7.restoration_of_closed_parts`](LTIntRelease/Chapter07/Section04.lean#L68) | — |
| <a name="statement-718"></a>Theorem 718. Existence criterion for a proper group | 7.4 | full | [`Ch7.existence_of_proper_group`](LTIntRelease/Chapter07/Section04.lean#L76) | — |
| <a name="statement-719"></a>Corollary 719. Bounds on the minimal size | 7.4 | full | [`Ch7.bounds_on_minimal_size`](LTIntRelease/Chapter07/Section04.lean#L100) | — |
| <a name="statement-720"></a>Proposition 720. Restricted catalog and the rectangular case | 7.4 | full | [`Ch7.restricted_catalog`](LTIntRelease/Chapter07/Section04.lean#L136)<br>[`Ch7.rectangular_case`](LTIntRelease/Chapter07/Section04.lean#L158) | Items with different assumptions are separate Lean theorems; the comment above each names its item. |
| <a name="statement-721"></a>Definition 721. Vertices of reductions | 7.4 | no separate declaration | — | Written out in the statements that use it, or used by no formalized result. |
| <a name="statement-722"></a>Theorem 722. Exact solution through forbidden sets | 7.4 | full | [`Ch7.exact_solution_through_forbidden_sets`](LTIntRelease/Chapter07/Section04.lean#L193) | — |
| <a name="statement-723"></a>Proposition 723. Witness at a complete intermediate boundary | 7.4 | full | [`Ch7.witness_at_intermediate_boundary`](LTIntRelease/Chapter07/Section04.lean#L286) | — |
| <a name="statement-724"></a>Proposition 724. Limit of inference from natural data | 7.4 | full | [`Ch7.limit_of_inference`](LTIntRelease/Chapter07/Section04.lean#L316) | — |
| <a name="statement-725"></a>Theorem 725. Sharpness of the bounds of the local cost | 7.5 | full | [`Ch7.sharpness_of_local_cost_bounds`](LTIntRelease/Chapter07/Section05.lean#L16) | — |
| <a name="statement-726"></a>Example 726 | 7.5 | not formalized | — | — |
| <a name="statement-727"></a>Theorem 727. Realization of prescribed compatibilities by a causal block | 7.5 | full | [`Ch7.realization_by_a_causal_block`](LTIntRelease/Chapter07/Section05.lean#L80) | — |
| <a name="statement-728"></a>Remark 728. Physical calibration as a stronger special contract | 7.5 | not formalized | — | — |
| <a name="statement-729"></a>Definition 729. Natural list | 7.6 | defined | [`Ch7.Census`](LTIntRelease/Chapter07/Section06/Definitions.lean#L12) | — |
| <a name="statement-730"></a>Example 730 | 7.6 | not formalized | — | — |
| <a name="statement-731"></a>Definition 731. Confirmed pairs and cost | 7.6 | defined | [`Ch7.TrialFamily`](LTIntRelease/Chapter07/Section06/Definitions.lean#L32) | — |
| <a name="statement-732"></a>Proposition 732. Accounting formula and completeness criterion | 7.6 | full | [`Ch7.accounting_and_completeness`](LTIntRelease/Chapter07/Section06.lean#L22) | — |
| <a name="statement-733"></a>Lemma 733. Monotonicity under refinement of profiles | 7.6 | full | [`Ch7.monotonicity_under_refinement`](LTIntRelease/Chapter07/Section06.lean#L67) | — |
| <a name="statement-734"></a>Remark 734. Strict dependence on the trial design | 7.6 | not formalized | — | — |
| <a name="statement-735"></a>Remark 735. Informational and functional failure | 7.6 | not formalized | — | — |
| <a name="statement-736"></a>Proposition 736. Incomplete information | 7.6 | full | [`Ch7.incomplete_information`](LTIntRelease/Chapter07/Section06.lean#L93) | — |
| <a name="statement-737"></a>Proposition 737. Stability and transfer of the experiment | 7.6 | full | [`Ch7.stability_of_recognition`](LTIntRelease/Chapter07/Section06.lean#L112)<br>[`Ch7.transfer_of_the_experiment`](LTIntRelease/Chapter07/Section06.lean#L129) | Items with different assumptions are separate Lean theorems; the comment above each names its item. |
| <a name="statement-738"></a>Corollary 738. Bound on the number of attainable states | 7.6 | full | [`Ch7.bound_on_attainable_states`](LTIntRelease/Chapter07/Section06.lean#L165) | — |

#### Chapter 8. Homomorphism of Linguistic and Internal Semantic Structures

| Statement of the paper | Section | Status | Lean | Note |
|---|---|---|---|---|
| <a name="statement-739"></a>Definition 739. Semantic classes and quotient operations | 8.1 | defined | [`Ch8.LanguageAlgebra`](LTIntRelease/Chapter08/Section01/Definitions.lean#L15) | — |
| <a name="statement-740"></a>Example 740 | 8.1 | not formalized | — | — |
| <a name="statement-741"></a>Proposition 741. The first map | 8.1 | full | [`Ch8.first_map`](LTIntRelease/Chapter08/Section01.lean#L19) | — |
| <a name="statement-742"></a>Definition 742. Joint states of roles | 8.1 | defined | [`Ch8.strictApply`](LTIntRelease/Chapter08/Section01/Definitions.lean#L67)<br>[`Ch8.JointHistory`](LTIntRelease/Chapter08/Section01/Definitions.lean#L74)<br>[`Ch8.JointHistory.State`](LTIntRelease/Chapter08/Section01/Definitions.lean#L97)<br>[`Ch8.JointHistory.value`](LTIntRelease/Chapter08/Section01/Definitions.lean#L100)<br>[`Ch8.JointHistory.step`](LTIntRelease/Chapter08/Section01/Definitions.lean#L105)<br>[`Ch8.JointHistory.compose`](LTIntRelease/Chapter08/Section01/Definitions.lean#L111) | — |
| <a name="statement-743"></a>Proposition 743. Composition of joint semantic operations | 8.1 | full | [`Ch8.joint_composition`](LTIntRelease/Chapter08/Section01.lean#L71) | — |
| <a name="statement-744"></a>Example 744 | 8.1 | not formalized | — | — |
| <a name="statement-745"></a>Remark 745. Traces, uses, and substitutions | 8.2 | not formalized | — | — |
| <a name="statement-746"></a>Definition 746. Excess risk on a diagnostic domain | 8.2 | defined | [`Ch8.DiagnosticDomain.excessRisk`](LTIntRelease/Chapter08/Section02/Definitions.lean#L39) | — |
| <a name="statement-747"></a>Theorem 747. Correspondence of observable responses | 8.2 | full | [`Ch8.observable_correspondence`](LTIntRelease/Chapter08/Section02.lean#L19) | — |
| <a name="statement-748"></a>Corollary 748. Distinguishability at nonzero risk | 8.2 | full | [`Ch8.distinguishability_at_nonzero_risk`](LTIntRelease/Chapter08/Section02.lean#L98) | — |
| <a name="statement-749"></a>Definition 749. Representations of a semantic unit at sites | 8.3 | defined | [`Ch8.SiteRepresentation`](LTIntRelease/Chapter08/Section03/Definitions.lean#L18)<br>[`Ch8.SiteSystem`](LTIntRelease/Chapter08/Section03/Definitions.lean#L35)<br>[`Ch8.SiteSystem.Covered`](LTIntRelease/Chapter08/Section03/Definitions.lean#L43)<br>[`Ch8.SiteSystem.Image`](LTIntRelease/Chapter08/Section03/Definitions.lean#L46)<br>[`Ch8.SiteSystem.image`](LTIntRelease/Chapter08/Section03/Definitions.lean#L49)<br>[`Ch8.SiteSystem.Identified`](LTIntRelease/Chapter08/Section03/Definitions.lean#L53)<br>[`Ch8.SiteSystem.Internal`](LTIntRelease/Chapter08/Section03/Definitions.lean#L58)<br>[`Ch8.SiteSystem.internalOf`](LTIntRelease/Chapter08/Section03/Definitions.lean#L61)<br>[`Ch8.SiteSystem.secondMap`](LTIntRelease/Chapter08/Section03/Definitions.lean#L65) | — |
| <a name="statement-750"></a>Lemma 750. Correctness of the second map | 8.3 | full | [`Ch8.second_map_correct`](LTIntRelease/Chapter08/Section03.lean#L19) | — |
| <a name="statement-751"></a>Example 751 | 8.3 | not formalized | — | — |
| <a name="statement-752"></a>Theorem 752. Internal homomorphism on sites | 8.3 | full | [`Ch8.internal_homomorphism`](LTIntRelease/Chapter08/Section03.lean#L41) | — |
| <a name="statement-753"></a>Corollary 753. Composition of the two maps | 8.3 | full | [`Ch8.composition_of_two_maps`](LTIntRelease/Chapter08/Section03.lean#L85) | — |
| <a name="statement-754"></a>Lemma 754. Controlled response and output representation | 8.3 | full | [`Ch8.controlled_response`](LTIntRelease/Chapter08/Section03.lean#L106) | — |
| <a name="statement-755"></a>Example 755 | 8.3 | not formalized | — | — |
| <a name="statement-756"></a>Lemma 756. Economic condition for the output trial | 8.3 | full | [`Ch8.economic_output_trial`](LTIntRelease/Chapter08/Section03.lean#L119) | — |
| <a name="statement-757"></a>Theorem 757. Exact correspondence of functional actions | 8.3 | full | [`Ch8.exact_correspondence_of_actions`](LTIntRelease/Chapter08/Section03.lean#L151) | — |
| <a name="statement-758"></a>Theorem 758. Existence and learning of the operations of the full signature | 8.4 | full | [`Ch8.full_signature_witness`](LTIntRelease/Chapter08/Section04.lean#L18) | — |
| <a name="statement-759"></a>Lemma 759. Accumulation of the error of the joint mass | 8.4 | full | [`Ch8.mass_error_accumulation`](LTIntRelease/Chapter08/Section04.lean#L60) | — |
| <a name="statement-760"></a>Theorem 760. Autoregressive correspondence | 8.5 | full | [`Ch8.autoregressive_correspondence`](LTIntRelease/Chapter08/Section05.lean#L15) | — |
| <a name="statement-761"></a>Lemma 761. Availability of natural continuations | 8.5 | full | [`Ch8.availability_of_continuations`](LTIntRelease/Chapter08/Section05.lean#L161) | — |
| <a name="statement-762"></a>Lemma 762. Calibrated transitions | 8.5 | full | [`Ch8.calibrated_transitions`](LTIntRelease/Chapter08/Section05.lean#L198) | — |
| <a name="statement-763"></a>Definition 763. Trial catalog | 8.6 | defined | [`Ch8.TrialCatalog`](LTIntRelease/Chapter08/Section06/Definitions.lean#L15) | — |
| <a name="statement-764"></a>Definition 764. Discrepancy vector | 8.6 | defined | [`Ch8.TrialResult.discrepancy`](LTIntRelease/Chapter08/Section06/Definitions.lean#L65) | — |
| <a name="statement-765"></a>Definition 765. Homomorphism defect | 8.6 | defined | [`Ch8.CatalogExecution.defect`](LTIntRelease/Chapter08/Section06/Definitions.lean#L120) | — |
| <a name="statement-766"></a>Example 766 | 8.6 | not formalized | — | — |
| <a name="statement-767"></a>Lemma 767. Estimates by histories and trials | 8.6 | full | [`Ch8.estimates_by_histories`](LTIntRelease/Chapter08/Section06.lean#L30) | — |
| <a name="statement-768"></a>Definition 768. Functional defect | 8.6 | defined | [`Ch8.FunctionalReading.defect`](LTIntRelease/Chapter08/Section06/Definitions.lean#L167) | — |
| <a name="statement-769"></a>Example 769 | 8.6 | not formalized | — | — |
| <a name="statement-770"></a>Lemma 770. Signature error through the natural risk | 8.6 | full | [`Ch8.signature_error_by_risk`](LTIntRelease/Chapter08/Section06.lean#L71) | — |
| <a name="statement-771"></a>Definition 771. Saving at execution | 8.7 | defined | [`Ch8.ExecutionWays.saving`](LTIntRelease/Chapter08/Section07/Definitions.lean#L63) | — |
| <a name="statement-772"></a>Lemma 772. Comparison of two contributions along a common direction | 8.7 | full | [`Ch8.contrast_of_contributions`](LTIntRelease/Chapter08/Section07.lean#L23) | — |
| <a name="statement-773"></a>Definition 773. Natural and residual parts of the vector of trials | 8.8 | defined | [`Ch8.NaturalReading.naturalPart`](LTIntRelease/Chapter08/Section08/Definitions.lean#L92)<br>[`Ch8.NaturalReading.residualPart`](LTIntRelease/Chapter08/Section08/Definitions.lean#L95) | — |
| <a name="statement-774"></a>Lemma 774. Natural part of the defect | 8.8 | full | [`Ch8.natural_part_of_defect`](LTIntRelease/Chapter08/Section08.lean#L27) | — |
| <a name="statement-775"></a>Proposition 775. Estimate of the defect along the trajectory | 8.8 | full | [`Ch8.defect_along_trajectory`](LTIntRelease/Chapter08/Section08.lean#L42) | — |
| <a name="statement-776"></a>Lemma 776. Sensitivity under several uses | 8.8 | full | [`Ch8.sensitivity_under_several_uses`](LTIntRelease/Chapter08/Section08.lean#L121) | — |
| <a name="statement-777"></a>Theorem 777. Gradient training under a comparison of the cost of acquisition | 8.9 | full | [`Ch8.training_under_acquisition_cost`](LTIntRelease/Chapter08/Section09.lean#L16) | — |
| <a name="statement-778"></a>Lemma 778. Progress condition through the gradient | 8.9 | full | [`Ch8.progress_iff_gradient`](LTIntRelease/Chapter08/Section09.lean#L97) | — |
| <a name="statement-779"></a>Remark 779. Verification of the quantitative conditions | 8.9 | not formalized | — | — |
| <a name="statement-780"></a>Corollary 780. Probabilistic estimate of the decrease of the defect | 8.10 | full | [`Ch8.probabilistic_decrease`](LTIntRelease/Chapter08/Section10.lean#L19) | — |
| <a name="statement-781"></a>Remark 781. Verification on a ball of starts | 8.10 | not formalized | — | — |
| <a name="statement-782"></a>Proposition 782. Direct contract for a mosaic | 8.10 | full | [`Ch8.direct_mosaic_contract`](LTIntRelease/Chapter08/Section10.lean#L146) | — |
| <a name="statement-783"></a>Theorem 783. General quantitative bound of the functional error | 8.10 | full | [`Ch8.functional_error_bound`](LTIntRelease/Chapter08/Section10.lean#L183) | — |
| <a name="statement-784"></a>Proposition 784. Summary bound by groups of the catalog | 8.10 | full | [`Ch8.summary_bound_by_groups`](LTIntRelease/Chapter08/Section10.lean#L213) | — |
| <a name="statement-785"></a>Lemma 785. Chain estimate of the total variation | 8.10 | full | [`Ch8.chain_total_variation`](LTIntRelease/Chapter08/Section10.lean#L332) | — |
| <a name="statement-786"></a>Remark 786. Accounting for unverified links | 8.10 | not formalized | — | — |
| <a name="statement-787"></a>Theorem 787. Exact discrete functional factor at a nonzero error | 8.10 | full | [`Ch8.exact_discrete_factor`](LTIntRelease/Chapter08/Section10.lean#L347) | — |
| <a name="statement-788"></a>Theorem 788. Differential condition for the decrease of the defect | 8.11 | full | [`Ch8.differential_condition`](LTIntRelease/Chapter08/Section11.lean#L26) | — |
| <a name="statement-789"></a>Corollary 789. Limiting defect under directed decrease | 8.11 | full | [`Ch8.limiting_defect`](LTIntRelease/Chapter08/Section11.lean#L98) | — |
| <a name="statement-790"></a>Proposition 790. Directed contract | 8.11 | full | [`Ch8.directed_contract`](LTIntRelease/Chapter08/Section11.lean#L119) | — |
| <a name="statement-791"></a>Example 791 | 8.11 | not formalized | — | — |
| <a name="statement-792"></a>Lemma 792. Rank restriction | 8.11 | full | [`Ch8.rank_restriction`](LTIntRelease/Chapter08/Section11.lean#L178) | — |
| <a name="statement-793"></a>Proposition 793. The saving at execution does not determine the trajectory | 8.12 | full | [`Ch8.saving_does_not_determine_trajectory`](LTIntRelease/Chapter08/Section12.lean#L25) | The witness differs from that of the paper: the value is uv, the transformer has six blocks (Section 5.8), the response is the centred logits and the texts have a fixed length. |
| <a name="statement-794"></a>Definition 794. Accommodation homomorphism | 8.13 | defined | [`Ch8.TracedExecution.IsAccommodationHomomorphism`](LTIntRelease/Chapter08/Section13/Definitions.lean#L165) | — |
| <a name="statement-795"></a>Example 795 | 8.13 | not formalized | — | — |
| <a name="statement-796"></a>Remark 796. Limiting configuration | 8.13 | not formalized | — | — |
| <a name="statement-797"></a>Remark 797. A sequence of trained models | 8.13 | not formalized | — | — |
| <a name="statement-798"></a>Proposition 798. Functional defect along the training trajectory | 8.13 | full | [`Ch8.functional_defect_along_training`](LTIntRelease/Chapter08/Section13.lean#L23) | — |
| <a name="statement-799"></a>Definition 799. Data of the theorem on accommodation | 8.14 | defined | [`Ch8.RouteChange`](LTIntRelease/Chapter08/Section14/Definitions.lean#L28) | — |
| <a name="statement-800"></a>Definition 800. Conditions of accommodation | 8.14 | defined | [`Ch8.AccommodationConditions`](LTIntRelease/Chapter08/Section14/Definitions.lean#L110) | — |
| <a name="statement-801"></a>Theorem 801. Accommodative homomorphism | 8.14 | full | [`Ch8.accommodative_homomorphism`](LTIntRelease/Chapter08/Section14.lean#L34) | — |
| <a name="statement-802"></a>Lemma 802. Stably positive saving | 8.14 | full | [`Ch8.stably_positive_saving`](LTIntRelease/Chapter08/Section14.lean#L165) | — |
| <a name="statement-803"></a>Lemma 803. Sufficient criteria of consistency | 8.14 | full | [`Ch8.sufficient_criteria`](LTIntRelease/Chapter08/Section14.lean#L236) | — |
| <a name="statement-804"></a>Lemma 804. Target concentrated on the stop symbol | 8.14 | full | [`Ch8.target_on_stop_symbol`](LTIntRelease/Chapter08/Section14.lean#L304) | — |

#### Appendix A. Proofs of the Constructive Results of the Abstract Model

| Statement of the paper | Section | Status | Lean | Note |
|---|---|---|---|---|
| <a name="statement-805"></a>Lemma 805. Uniform composition | A.1 | full | [`AppA.uniform_composition`](LTIntRelease/AppendixA/Section01.lean#L14) | — |
| <a name="statement-806"></a>Lemma 806. Finite position-token selectors | A.1 | full | [`AppA.finite_position_token_selectors`](LTIntRelease/AppendixA/Section01.lean#L62) | — |
| <a name="statement-807"></a>Lemma 807. Separation of a finite domain | A.1 | full | [`AppA.separation_of_a_finite_domain`](LTIntRelease/AppendixA/Section01.lean#L106) | — |
| <a name="statement-808"></a>Lemma 808. Scalar separation of a finite set | A.1 | full | [`AppA.scalar_separation_of_a_finite_set`](LTIntRelease/AppendixA/Section01.lean#L144) | — |

#### Appendix B. Grammar of the Verbal Class and Long Proofs of the Language Section

| Statement of the paper | Section | Status | Lean | Note |
|---|---|---|---|---|
| <a name="statement-809"></a>Lemma 809. Unique readability of postfix notation | B.5 | known result | — | Standard mathematics, not proved again. |

#### Appendix C. Additional Proofs and Realization Conditions of the Invariants

| Statement of the paper | Section | Status | Lean | Note |
|---|---|---|---|---|
| <a name="statement-810"></a>Proposition 810. Coefficient image of causal mixing | C.2 | full | [`AppC.coefficient_image_of_causal_mixing`](LTIntRelease/AppendixC/Section02.lean#L39) | T ⊗ Hom is written as the span of the tables M ⊗ φ. |
| <a name="statement-811"></a>Lemma 811. Sufficient condition for completeness of the causal coefficient space | C.2 | full | [`AppC.completeness_of_the_causal_coefficient_space`](LTIntRelease/AppendixC/Section02.lean#L100) | — |
| <a name="statement-812"></a>Lemma 812. Reduction of vertices | C.8 | full | [`AppC.reduction_of_vertices`](LTIntRelease/AppendixC/Section08.lean#L12) | — |

#### Appendix F. Proofs for the chapter on the trained transformer

| Statement of the paper | Section | Status | Lean | Note |
|---|---|---|---|---|
| <a name="statement-813"></a>Lemma 813. Minimum-norm solution | F.3 | known result | — | Standard mathematics, not proved again. |
| <a name="statement-814"></a>Lemma 814. Different visit frequencies | F.3 | full | [`AppF.different_visit_frequencies`](LTIntRelease/AppendixF/Section03.lean#L26) | — |

#### Appendix G. Proofs and Limits of Applicability of the Formation Criteria

| Statement of the paper | Section | Status | Lean | Note |
|---|---|---|---|---|
| <a name="statement-815"></a>Lemma 815. Writing on a finite set | G.1 | full | [`AppG.writing_on_a_finite_set`](LTIntRelease/AppendixG/Section01.lean#L15) | — |
| <a name="statement-816"></a>Lemma 816. Rank on natural prefixes | G.1 | full | [`AppG.rank_on_natural_prefixes`](LTIntRelease/AppendixG/Section01.lean#L33) | — |
| <a name="statement-817"></a>Proposition 817. What a nontrivial minor gives | G.1 | full | [`AppG.nontrivial_minor`](LTIntRelease/AppendixG/Section01.lean#L70) | — |
| <a name="statement-818"></a>Remark 818. Finite time | G.1 | not formalized | — | — |
| <a name="statement-819"></a>Lemma 819. Finite chain of operators | G.2 | full | [`AppG.finite_chain_of_operators`](LTIntRelease/AppendixG/Section02.lean#L21) | — |
| <a name="statement-820"></a>Proposition 820. Residual observation | G.3 | full | [`AppG.residual_observation`](LTIntRelease/AppendixG/Section03.lean#L17) | — |
| <a name="statement-821"></a>Proposition 821. Distinction by contexts | G.3 | known result | — | Standard mathematics, not proved again. |
| <a name="statement-822"></a>Proposition 822. Composition of normalized messages | G.3 | known result | — | Standard mathematics, not proved again. |
| <a name="statement-823"></a>Corollary 823. Ambiguity of normalization | G.3 | full | [`AppG.ambiguity_of_normalization`](LTIntRelease/AppendixG/Section03.lean#L44) | — |
| <a name="statement-824"></a>Lemma 824. Continuation and type | G.3 | full | [`AppG.continuation_and_type`](LTIntRelease/AppendixG/Section03.lean#L59) | — |
| <a name="statement-825"></a>Lemma 825. Simultaneous protection up to the horizon | G.3 | full | [`AppG.simultaneous_protection`](LTIntRelease/AppendixG/Section03.lean#L76) | — |
| <a name="statement-826"></a>Proposition 826. Recognition by tests | G.3 | full | [`AppG.recognition_by_tests`](LTIntRelease/AppendixG/Section03.lean#L94) | — |
| <a name="statement-827"></a>Corollary 827. Preservation of recognition | G.3 | full | [`AppG.preservation_of_recognition`](LTIntRelease/AppendixG/Section03.lean#L114) | Some assumptions of the paper are not needed. |
| <a name="statement-828"></a>Proposition 828. At which step the responses diverge | G.3 | full | [`AppG.step_of_divergence`](LTIntRelease/AppendixG/Section03.lean#L145) | — |
| <a name="statement-829"></a>Corollary 829. First access to old memory | G.3 | full | [`AppG.first_access_to_old_memory`](LTIntRelease/AppendixG/Section03.lean#L175) | — |
| <a name="statement-830"></a>Proposition 830. Group intervention | G.4 | full | [`AppG.group_intervention`](LTIntRelease/AppendixG/Section04.lean#L19) | — |
| <a name="statement-831"></a>Proposition 831. What reading accuracy forces | G.4 | full | [`AppG.reading_accuracy_forces_rank`](LTIntRelease/AppendixG/Section04.lean#L51) | — |
| <a name="statement-832"></a>Remark 832. Passing from the error of the law to the logits | G.4 | not formalized | — | — |
| <a name="statement-833"></a>Proposition 833. Information about the role | G.4 | full | [`AppG.information_about_the_role`](LTIntRelease/AppendixG/Section04.lean#L79) | — |
| <a name="statement-834"></a>Proposition 834. Exact lower bound for known distances | G.4 | full | [`AppG.exact_lower_bound_for_known_distances`](LTIntRelease/AppendixG/Section04.lean#L110) | — |
| <a name="statement-835"></a>Proposition 835. Recovery of the joint distribution | G.4 | full | [`AppG.recovery_of_the_joint_distribution`](LTIntRelease/AppendixG/Section04.lean#L140) | — |
| <a name="statement-836"></a>Remark 836. Exact prediction with different remainders | G.4 | not formalized | — | — |
| <a name="statement-837"></a>Proposition 837. Cost of substitution in logarithmic risk | G.4 | full | [`AppG.cost_of_substitution`](LTIntRelease/AppendixG/Section04.lean#L177) | — |
| <a name="statement-838"></a>Definition 838. Language of the Table | G.5 | defined | [`AppG.entropyBits`](LTIntRelease/AppendixG/Section05/Lemmas.lean#L23)<br>[`AppG.OneRole`](LTIntRelease/AppendixG/Section05/Lemmas.lean#L26)<br>[`AppG.PortCode`](LTIntRelease/AppendixG/Section05/Lemmas.lean#L34)<br>[`AppG.twoBlockNLL`](LTIntRelease/AppendixG/Section05/Lemmas.lean#L120) | — |
| <a name="statement-839"></a>Lemma 839. What must be transmitted across the memory boundary | G.5 | full | [`AppG.transmitted_across_the_boundary`](LTIntRelease/AppendixG/Section05.lean#L18) | — |
| <a name="statement-840"></a>Theorem 840. Price of separate responses | G.5 | full | [`AppG.price_of_separate_responses`](LTIntRelease/AppendixG/Section05.lean#L59) | — |
| <a name="statement-841"></a>Corollary 841. Joint distinction | G.5 | full | [`AppG.joint_distinction`](LTIntRelease/AppendixG/Section05.lean#L112) | — |
| <a name="statement-842"></a>Proposition 842. How many queries must be distinguished | G.5 | full | [`AppG.queries_to_distinguish`](LTIntRelease/AppendixG/Section05.lean#L146) | — |
| <a name="statement-843"></a>Proposition 843. Merging of addresses | G.5 | full | [`AppG.merging_of_addresses`](LTIntRelease/AppendixG/Section05.lean#L191) | — |
| <a name="statement-844"></a>Proposition 844. Two attention blocks | G.5 | full | [`AppG.two_attention_blocks`](LTIntRelease/AppendixG/Section05.lean#L222) | — |
| <a name="statement-845"></a>Proposition 845. Training in a finite class of trees | G.5 | full | [`AppG.training_in_a_finite_class_of_trees`](LTIntRelease/AppendixG/Section05.lean#L266) | — |

#### Appendix H. Actual Attention and Semantic Invariants

| Statement of the paper | Section | Status | Lean | Note |
|---|---|---|---|---|
| <a name="statement-846"></a>Lemma 846. Algebraic selection formulas | H.1 | full | [`AppH.algebraic_selection_formulas`](LTIntRelease/AppendixH/Section01.lean#L16) | — |
| <a name="statement-847"></a>Definition 847. Measure representation of an already computed cache | H.2 | defined | [`AppH.cacheMeasure`](LTIntRelease/AppendixH/Section02/Definitions.lean#L16)<br>[`AppH.valueMeasure`](LTIntRelease/AppendixH/Section02/Definitions.lean#L19)<br>[`AppH.cacheD`](LTIntRelease/AppendixH/Section02/Definitions.lean#L22)<br>[`AppH.cacheN`](LTIntRelease/AppendixH/Section02/Definitions.lean#L25)<br>[`AppH.cacheAnswer`](LTIntRelease/AppendixH/Section02/Definitions.lean#L28) | — |
| <a name="statement-848"></a>Proposition 848. Identification of the measures from the numerator and the denominator | H.2 | full | [`AppH.identification_of_the_measures`](LTIntRelease/AppendixH/Section02.lean#L18) | Tensors are written as multilinear forms. |
| <a name="statement-849"></a>Proposition 849. Differences of normalized reads through moments | H.3 | full | [`AppH.differences_of_normalized_reads`](LTIntRelease/AppendixH/Section03.lean#L14) | Tensors are written as multilinear forms. |
| <a name="statement-850"></a>Proposition 850. Transfer of the estimate to the contrast | H.3 | full | [`AppH.transfer_of_the_estimate_to_the_contrast`](LTIntRelease/AppendixH/Section03.lean#L85) | The local bounds and Lipschitz constants are hypotheses. |
| <a name="statement-851"></a>Proposition 851. Preservation of separate roles after removal of the projection | H.4 | full | [`AppH.preservation_of_separate_roles`](LTIntRelease/AppendixH/Section04.lean#L17) | — |
