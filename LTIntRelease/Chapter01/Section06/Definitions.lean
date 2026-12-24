/- Definitions of Section 1.6 of the paper: "Output Interfaces and Probabilistic Laws".
Definitions 79, 80, 81, 82, 84, 87, 88, 91, 94, 95. The statements are in `Section06.lean`.
The file also holds the notions that the paper uses without a number inside Theorems 96 and 97:
`UniformlyStrictlyRealized` (uniform strict realization of the labels of a finite table),
`bosText` and `LengthStack.wordScores` (the scores of a word with the start symbol) and
`ArchitectureProfile.PositionallyHomogeneous` (positional homogeneity of an architecture profile of
Definition 1), and the auxiliary
objects of the protocol (records, relative entropy, posterior). The reference program of the
interpolation theorem is written through the operations C1 and C2 of Definition 95:
`primitiveOperation` and `programReference` translate a library program (`A11.Program`) into a
reference program of Definition 94, and `Section06/Lemmas/Bridge.lean` proves that the translation
computes the same sequences as the library step `A11.step`. The instances of the class of the
component conditions are the stacks `LengthStack` (Definition 94), whose blocks depend on the length
of the text. Two passages into them are defined in `Section06/Lemmas/LengthStacks.lean`, because
their definitions need the lemmas of `Section06/Lemmas/Bridge.lean`: `LengthStack.ofStack` from the
stacks of the library and `LengthStack.ofDivision` from an instance of Definition 1 with a division
of its profile (Definition 3). -/
import Mathlib
import LTIntRelease.Chapter01.Section01.Definitions
import LTIntRelease.Support.LTabs.A01.Spaces
import LTIntRelease.Support.LTabs.A07.Core
import LTIntRelease.Support.LTabs.A07.Decoders
import LTIntRelease.Support.LTabs.A11.Contracts
import LTIntRelease.Support.LTabs.A11.Numeric
import LTIntRelease.Support.Literature.ModernDenseDecoder

namespace LTIntRelease.LTInt.Ch1
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section

/-! ### Definition 79. Decoding interface -/

/-- Definition 79. The decoding interface: the output readout `R : H → Z` and the rule of
discrete selection `d : Z → A` over a finite nonempty token alphabet `A`. The composite
deterministic decoder is `DecodingInterface.D = d ∘ R`. No continuity of `R` is part of the
interface; it is assumed where it is used. -/
structure DecodingInterface (H Z A : Type*) [Fintype A] [Nonempty A] where
  /-- the output readout `R`. -/
  R : H → Z
  /-- the rule of discrete selection `d`. -/
  d : Z → A

/-- The composite deterministic decoder `D = d ∘ R`. -/
def DecodingInterface.D {H Z A : Type*} [Fintype A] [Nonempty A]
    (I : DecodingInterface H Z A) : H → A := I.d ∘ I.R

/-! ### Definition 80. Maximum selection and its uniqueness -/

/- Definition 80: `A07.Greedy` (maximum selection), `A07.strictRegion` (unique argmax) and
`A07.pointKernel` (hardmax) in `Support/LTabs/A07/Core.lean`. A tie-breaking rule is the choice of
the decoder `D` among the maximizers. -/

/-! ### Definition 81. Stochastic kernel -/

/-- Definition 81. A measurable stochastic kernel: a stochastic kernel `A07.Kernel K`
(`K h a ≥ 0`, `∑ a, K h a = 1`, in `Support/LTabs/A07/Core.lean`) such that every coordinate
`K (·) a` is measurable for the declared sigma-algebra on `H`. -/
def MeasurableKernel {H A : Type*} [MeasurableSpace H] [Fintype A] (K : H → A → ℝ) : Prop :=
  LTabs.A07.Kernel K ∧ ∀ a, Measurable (fun h => K h a)

/-! ### Definitions 82 and 84. Margins and softmax -/

/- Definition 82: `A07.margin`, `A07.competitors`, `A07.minMargin` in
`Support/LTabs/A07/Core.lean`. -/

/- Definition 84: `A07.softmaxT` in `Support/LTabs/A07/Decoders.lean`. -/

/-! ### Definition 87. Joint record of the computation -/

/-- Definition 87. The joint record of a computation on a probability space `(Ω, 𝓕, P)`.
`𝒵` carries the common data `Z` (the parameters, the initial prefix, the interventions, other
declared data), `X l` is the typed internal state at the boundary `l`, `E l` the additional data
`η_l` of the step `l`, `𝒪` the declared observations `O`, and `L` the number of steps. The
transition `F l` is defined on its measurable admissible domain `domain l`. Neither the common
nor the additional data are assumed to be independent. -/
structure JointRecord (Ω 𝒵 𝒪 : Type*) (X E : ℕ → Type*) (L : ℕ)
    [MeasurableSpace Ω] [MeasurableSpace 𝒵] [MeasurableSpace 𝒪]
    [∀ l, MeasurableSpace (X l)] [∀ l, MeasurableSpace (E l)] where
  /-- the probability measure `P`. -/
  P : Measure Ω
  prob : IsProbabilityMeasure P
  /-- the common measurable data `Z`. -/
  Z : Ω → 𝒵
  /-- the additional data `η_l` of the step `l`. -/
  η : (l : ℕ) → Ω → E l
  /-- the typed internal state `H_l` at the boundary `l`. -/
  H : (l : ℕ) → Ω → X l
  /-- the declared measurable observations `O`. -/
  O : Ω → 𝒪
  /-- the transition `F_l` through a step. -/
  F : (l : ℕ) → X l × 𝒵 × E l → X (l + 1)
  /-- the admissible domain of the transition `F_l`. -/
  domain : (l : ℕ) → Set (X l × 𝒵 × E l)
  measurable_Z : Measurable Z
  measurable_η : ∀ l, Measurable (η l)
  measurable_H : ∀ l, Measurable (H l)
  measurable_O : Measurable O
  measurable_domain : ∀ l, MeasurableSet (domain l)
  measurable_F : ∀ l, Measurable ((domain l).restrict (F l))
  /-- the computation is admissible almost surely and `H_{l+1} = F_l (H_l, Z, η_l)`. -/
  computation : ∀ᵐ ω ∂P, ∀ l < L,
    (H l ω, Z ω, η l ω) ∈ domain l ∧ H (l + 1) ω = F l (H l ω, Z ω, η l ω)

/-- Definition 87. The typed space `𝒵 × ∏_l E_l × ∏_l X_l × 𝒪` of the joint record of a
computation with `L` steps. -/
abbrev RecordSpace (𝒵 𝒪 : Type*) (X E : ℕ → Type*) (L : ℕ) : Type _ :=
  𝒵 × ((l : Fin L) → E l) × ((l : Fin (L + 1)) → X l) × 𝒪

/-- The joint record `W = (Z, (η_l), (H_l), O)`. -/
def JointRecord.W {Ω 𝒵 𝒪 : Type*} {X E : ℕ → Type*} {L : ℕ}
    [MeasurableSpace Ω] [MeasurableSpace 𝒵] [MeasurableSpace 𝒪]
    [∀ l, MeasurableSpace (X l)] [∀ l, MeasurableSpace (E l)]
    (R : JointRecord Ω 𝒵 𝒪 X E L) (ω : Ω) : RecordSpace 𝒵 𝒪 X E L :=
  (R.Z ω, fun l => R.η l ω, fun l => R.H l ω, R.O ω)

/-- The law `ν = W_* P` of the joint record. -/
def JointRecord.law {Ω 𝒵 𝒪 : Type*} {X E : ℕ → Type*} {L : ℕ}
    [MeasurableSpace Ω] [MeasurableSpace 𝒵] [MeasurableSpace 𝒪]
    [∀ l, MeasurableSpace (X l)] [∀ l, MeasurableSpace (E l)]
    (R : JointRecord Ω 𝒵 𝒪 X E L) : Measure (RecordSpace 𝒵 𝒪 X E L) :=
  R.P.map R.W

/-- Definition 87, variable lengths or a finite family of profiles: a measurable record of a
probability space `(Ω, 𝓕, P)` with values in the disjoint union (the sigma type) `Sigma W` of the
typed spaces `W i`, where the index `i` of a slice is chosen by the reader: for example the pair
(profile, length of the text), or the length alone. The space `Sigma W` carries the measurable
structure slice by slice (the Mathlib instance on `Sigma`), and the record is measurable for it. This
structure carries no computation: a record of a computation is a `FamilyRecord`. -/
structure SigmaRecord (Ω : Type*) {ι : Type*} (W : ι → Type*) [MeasurableSpace Ω]
    [∀ i, MeasurableSpace (W i)] where
  /-- the probability measure `P`. -/
  P : Measure Ω
  prob : IsProbabilityMeasure P
  /-- the record `ω ↦ (i, W_i(ω))`. -/
  record : Ω → Sigma W
  measurable_record : Measurable record

/-- The law `ν = W_* P` of a record with values in the disjoint union. -/
def SigmaRecord.law {Ω ι : Type*} {W : ι → Type*} [MeasurableSpace Ω]
    [∀ i, MeasurableSpace (W i)] (R : SigmaRecord Ω W) : Measure (Sigma W) :=
  R.P.map R.record

/-- Definition 87, variable lengths or a finite family of profiles, with the computation: a record
`SigmaRecord` of the typed record spaces `RecordSpace (𝒵 i) (𝒪 i) (X i) (E i) (L i)` of the slices
`i : ι` (the index is the pair (profile, length of the text), or whatever the reader chooses), together
with the transitions `F i l` through the steps of every slice, their measurable admissible domains and
the almost sure computation in the slice of the record: for almost every `ω` and every step `l` of
the slice `i = (record ω).1` the states of the record `H_l`, `H_{l+1}` and the data `Z`, `η_l` satisfy
`(H_l, Z, η_l) ∈ domain i l` and `H_{l+1} = F i l (H_l, Z, η_l)`. The record of a computation of one
slice is connected with this structure by `JointRecord.toFamily`
(`Section06/Lemmas/Records.lean`). -/
structure FamilyRecord (Ω : Type*) {ι : Type*} (𝒵 𝒪 : ι → Type*) (X E : ι → ℕ → Type*)
    (L : ι → ℕ) [MeasurableSpace Ω] [∀ i, MeasurableSpace (𝒵 i)] [∀ i, MeasurableSpace (𝒪 i)]
    [∀ i l, MeasurableSpace (X i l)] [∀ i l, MeasurableSpace (E i l)]
    extends SigmaRecord Ω (fun i => RecordSpace (𝒵 i) (𝒪 i) (X i) (E i) (L i)) where
  /-- the transition `F_l` through a step of the slice `i`. -/
  F : (i : ι) → (l : ℕ) → X i l × 𝒵 i × E i l → X i (l + 1)
  /-- the admissible domain of the transition `F_l` of the slice `i`. -/
  domain : (i : ι) → (l : ℕ) → Set (X i l × 𝒵 i × E i l)
  measurable_domain : ∀ i l, MeasurableSet (domain i l)
  measurable_F : ∀ i l, Measurable ((domain i l).restrict (F i l))
  /-- the computation is admissible almost surely and `H_{l+1} = F_l (H_l, Z, η_l)` in the slice of
  the record. -/
  computation : ∀ᵐ ω ∂P, ∀ l : Fin (L (record ω).1),
    ((record ω).2.2.2.1 l.castSucc, (record ω).2.1, (record ω).2.2.1 l) ∈
        domain (record ω).1 l ∧
      (record ω).2.2.2.1 l.succ =
        F (record ω).1 l ((record ω).2.2.2.1 l.castSucc, (record ω).2.1, (record ω).2.2.1 l)

/-! ### Definition 88. Finite generation protocol -/

/-- The padding symbol `⊥` is `none`: the alphabet of records is `A = 𝒜_tok ∪ {⊥} = Option B`.
Its sigma-algebra is the discrete one. -/
instance optionMeasurableSpace (B : Type*) : MeasurableSpace (Option B) := ⊤

instance optionMeasurableSingletonClass (B : Type*) : MeasurableSingletonClass (Option B) :=
  ⟨fun _ => MeasurableSpace.measurableSet_top⟩

/-- The history `h` has stopped: it contains an end-of-sequence token, or `c` steps are exhausted. -/
def Stopped {B : Type*} (eos : B → Prop) (c : ℕ) (h : List (Option B)) : Prop :=
  (∃ b, some b ∈ h ∧ eos b) ∨ c ≤ h.length

/-- The history before step `i` of a record `y`: the first `i` symbols. -/
def recordHistory {A : Type*} {n : ℕ} (y : Fin n → A) (i : ℕ) : List A :=
  (List.ofFn y).take i

/-- The mass `∏_{t} k(y_{<t}, y_t)` of a record `y` of length `n` for a kernel `k`. For a history
`h` the mass of `h` is `recordMass k h.get`. -/
def recordMass {A : Type*} {n : ℕ} (k : List A → A → ℝ) (y : Fin n → A) : ℝ :=
  ∏ i : Fin n, k (recordHistory y i) (y i)

/-- Definition 88. The finite generation protocol. `B` is the finite token alphabet `𝒜_tok`,
`Z` the space of common data with `μ = Law(Z)`, `T` the horizon, `c z ≤ T` the measurable
bound on the number of steps, `n₀ z` the initial length and `C` the length of the context
window. `k z h a` is the conditional probability of the next symbol `a ∈ Option B` (`none` is
the padding symbol `⊥`) for the common data `z` and the history `h`. The padding rules
`padding_zero_before_stop`, `padding_one_after_stop` are the declared conditions 1 and 3 of the
definition and `inadmissible_zero` is the declared condition 2. A protocol of `T` steps has no
transitions from the histories of length `T` or more, so the three rules are required only for the
histories `h` with `h.length < T`. By condition 4 a normalized measurable extension is allowed on
impossible histories, so the three rules are required only on the histories `h` of positive
conditional mass for `z`, that is `0 < recordMass (k z) h.get`. On all the other histories only
normalization and measurability of `k` are required. `eos` selects the end-of-sequence tokens (none
if the alphabet does not provide it). -/
structure FiniteProtocol (Z B : Type*) [MeasurableSpace Z] [Fintype B] where
  /-- the law `μ` of the common data. -/
  μ : Measure Z
  prob : IsProbabilityMeasure μ
  /-- the finite horizon `T`. -/
  T : ℕ
  /-- the measurable integer bound `c(z)` on the number of steps. -/
  c : Z → ℕ
  /-- the initial length `n₀(z)`. -/
  n₀ : Z → ℕ
  /-- the length `C` of the context window. -/
  C : ℕ
  /-- the end-of-sequence tokens. -/
  eos : B → Prop
  /-- the declared admissibility of a transition. -/
  admissible : Z → List (Option B) → Option B → Prop
  /-- the conditional probability `k(z, h, a)` of the next symbol. -/
  k : Z → List (Option B) → Option B → ℝ
  measurable_c : Measurable c
  c_le : ∀ z, c z ≤ T
  context : ∀ z, n₀ z + c z ≤ C
  nonneg : ∀ z h a, 0 ≤ k z h a
  sum_one : ∀ z h, ∑ a, k z h a = 1
  measurable_k : ∀ h a, Measurable (fun z => k z h a)
  /-- condition 1: before stopping, the mass of padding is zero (on histories of length `< T` and
  of positive mass). -/
  padding_zero_before_stop : ∀ z (h : List (Option B)), h.length < T →
    0 < recordMass (k z) h.get → ¬ Stopped eos (c z) h → k z h none = 0
  /-- condition 2: transitions violating the declared admissibility have zero mass (on histories
  of length `< T` and of positive mass). -/
  inadmissible_zero : ∀ z (h : List (Option B)) a, h.length < T →
    0 < recordMass (k z) h.get → ¬ admissible z h a → k z h a = 0
  /-- condition 3: after the first EOS or after `c z` steps the symbol `⊥` has mass one (on
  histories of length `< T` and of positive mass). -/
  padding_one_after_stop : ∀ z (h : List (Option B)), h.length < T →
    0 < recordMass (k z) h.get → Stopped eos (c z) h → k z h none = 1

/-- The first `m ≤ n` symbols of a record of length `n`. -/
def restrictRecord {A : Type*} {m n : ℕ} (h : m ≤ n) (y : Fin n → A) : Fin m → A :=
  fun i => y (Fin.castLE h i)

/-- The measure `J_n(B) = ∫ ∑_{y ∈ A^n} 1_B(z, y) ∏_{t ≤ n} k(z, y_{<t}, y_t) dμ(z)` of the pairs
(common data, record of length `n`), written as the sum over the records `y` of the images of
the measures with density `z ↦ ∏_t k(z, y_{<t}, y_t)`. -/
def recordJoint {Z A : Type*} [MeasurableSpace Z] [Fintype A] [MeasurableSpace A]
    (μ : Measure Z) (k : Z → List A → A → ℝ) (n : ℕ) : Measure (Z × (Fin n → A)) :=
  ∑ y : Fin n → A,
    (μ.withDensity (fun z => ENNReal.ofReal (recordMass (k z) y))).map (fun z => (z, y))

namespace FiniteProtocol
variable {Z B : Type*} [MeasurableSpace Z] [Fintype B] (P : FiniteProtocol Z B)

/-- `q_z(y) = ∏_{t=1}^T k(z, y_{<t}, y_t)` for a record `y ∈ A^T`. -/
def q (z : Z) (y : Fin P.T → Option B) : ℝ := recordMass (P.k z) y

/-- `κ(z, E) = ∑_{y ∈ E} q_z(y)` for a set `E ⊆ A^T` of records. -/
def kappa (z : Z) (E : Set (Fin P.T → Option B)) : ℝ := ∑ y, E.indicator (P.q z) y

/-- The joint measure `J` of the common data and the record. -/
def J : Measure (Z × (Fin P.T → Option B)) := recordJoint P.μ P.k P.T

/-- A record `y` is admissible for `z` if at every step the padding symbol occurs exactly after
the stop and the transition is admissible. -/
def AdmissibleRecord (z : Z) (y : Fin P.T → Option B) : Prop :=
  ∀ i : Fin P.T, (y i = none ↔ Stopped P.eos (P.c z) (recordHistory y i)) ∧
    P.admissible z (recordHistory y i) (y i)

end FiniteProtocol

/-- The length of a record: the number of symbols that are not the padding symbol. -/
def recordLength {B : Type*} {n : ℕ} (y : Fin n → Option B) : ℕ :=
  (Finset.univ.filter (fun i => (y i).isSome)).card

open Classical in
/-- The manner of termination of a record: `true` if an end-of-sequence token occurs in it,
`false` if the generation stopped by exhausting the steps. -/
def endedByEos {B : Type*} {n : ℕ} (eos : B → Prop) (y : Fin n → Option B) : Bool :=
  decide (∃ i b, y i = some b ∧ eos b)

/-! ### Definition 91. Total variation and relative entropy -/

/-- Definition 91. The total variation `TV(p, q) = (1/2) ∑_a |p_a - q_a|`. -/
def tvDist {A : Type*} [Fintype A] (p q : A → ℝ) : ℝ := (1 / 2) * ∑ a, |p a - q a|

open Classical in
/-- Definition 91. The relative entropy `KL(p ‖ q) = ∑_{a : p_a > 0} p_a ln (p_a / q_a)`, equal to
`+∞` if `q_a = 0` while `p_a > 0`. -/
def relEntropy {A : Type*} [Fintype A] (p q : A → ℝ) : EReal :=
  if ∃ a, 0 < p a ∧ q a = 0 then ⊤
  else ((∑ a ∈ Finset.univ.filter (fun a => 0 < p a), p a * Real.log (p a / q a) : ℝ) : EReal)

/-! ### Theorem 90. Posterior objects (used by the statement of Theorem 90) -/

namespace Posterior
variable {Z A : Type*} [MeasurableSpace Z] [Fintype A]

/-- `b_h(z) = ∏_{t=1}^s k(z, h_{<t}, h_t)` for a history `h` of length `s`. -/
def weight (k : Z → List A → A → ℝ) (h : List A) (z : Z) : ℝ := recordMass (k z) h.get

/-- `b(h) = ∫ b_h(z) dμ(z)`, the marginal mass of the history `h`. -/
def mass (μ : Measure Z) (k : Z → List A → A → ℝ) (h : List A) : ℝ :=
  ∫ z, weight k h z ∂μ

/-- `μ_h(U) = ∫_U b_h dμ / b(h)`, the conditional law of `Z` after the history `h`. -/
def law (μ : Measure Z) (k : Z → List A → A → ℝ) (h : List A) : Measure Z :=
  (ENNReal.ofReal (mass μ k h))⁻¹ • μ.withDensity (fun z => ENNReal.ofReal (weight k h z))

/-- `k̄(h, a) = ∫ k(z, h, a) dμ_h(z)`, the next marginal transition. -/
def transition (μ : Measure Z) (k : Z → List A → A → ℝ) (h : List A) (a : A) : ℝ :=
  ∫ z, k z h a ∂(law μ k h)

/-- The marginal transition with the normalized extension `f` on the histories of zero mass. -/
def extendedTransition (μ : Measure Z) (k : Z → List A → A → ℝ) (f : List A → A → ℝ)
    (h : List A) (a : A) : ℝ :=
  if mass μ k h = 0 then f h a else transition μ k h a

end Posterior

/-! ### Definition 94. Reference program and representation -/

/-- Definition 94. A working state is a vector `u_i ∈ ℝ^D`. -/
abbrev WorkingState (D : ℕ) := Fin D → ℝ

/-- A finite sequence `u = (u_i)` of `n` working states. -/
abbrev WorkingSequence (n D : ℕ) := Fin n → WorkingState D

/-- Definition 94. The norm `‖u‖_max = max_i ‖u_i‖_∞` of a finite sequence of working states; it
is the supremum norm of `Fin n → Fin D → ℝ`. -/
def workingNorm {n D : ℕ} (u : WorkingSequence n D) : ℝ := ‖u‖

/-- Definition 94. A reference operation is a map of sequences of working states (of every
length `n`) given by an explicit formula; it need not be smooth. -/
def ReferenceOperation (D : ℕ) : Type := (n : ℕ) → WorkingSequence n D → WorkingSequence n D

/-- Definition 94. A reference program is a finite sequence of reference operations. -/
structure ReferenceProgram (D : ℕ) where
  ops : List (ReferenceOperation D)

/-- The result of running a reference program on a sequence of working states. -/
def ReferenceProgram.run {D : ℕ} (P : ReferenceProgram D) {n : ℕ} (u : WorkingSequence n D) :
    WorkingSequence n D :=
  P.ops.foldl (fun v op => op n v) u

/-- Definition 94. A representation of working states in the states `Y` of an instance: a map
`encode` with a left inverse `decode` (the inverse readout). An instance is an
`ArchitectureInstance` of Definition 1 (`Section01/Definitions.lean`); its states at a boundary `ℓ`
of a division `D` are the elements of `D.StateSpace ℓ n`, that is the sequences of `n` states
`D.LiveSpace ℓ` of single positions, and `Y` is the type of such states of one position. The
physical computation is the computation of the instance on these states: for an instance of
Definition 1 with a division of the profile the stack `LengthStack.ofDivision`
(`Section06/Lemmas/LengthStacks.lean`) is built from a representation and its blocks are the steps
of the division, and `LengthStack.ofDivision_runFrom` shows that its run is the run of the steps. For
the stacks of the library (`A11.Stack`) the states are `Work physicalWidth` and the representation is
`stackRepresentation` (`Section06/Lemmas/Bridge.lean`). -/
structure Representation (D : ℕ) (Y : Type*) where
  encode : WorkingState D → Y
  decode : Y → WorkingState D
  left_inverse : ∀ u, decode (encode u) = u

/-- Definition 94. An instance of the class of the component conditions: a stack over the finite
program `P`, given by the working width `physicalWidth` of its states, the representation (`encode`
with its left inverse `decode`) of the working states of the reference in its states, the embedding of
the tokens, the blocks of its layers and the readout of one state. A block acts on the sequences of
`n` states of a text of length `n`, and it may depend on the length `n`; the instance need not be
prefix consistent (Definition 8). The physical computation of a text is `LengthStack.run`, its output
scores are `LengthStack.scores`. The stacks of the library (`A11.Stack`, blocks on streams with the
prefix property) are such instances: `LengthStack.ofStack` (`Section06/Lemmas/LengthStacks.lean`). -/
structure LengthStack {d : ℕ} (P : LTabs.A11.Program d) (A O : Type*) where
  /-- the width of the physical states. -/
  physicalWidth : ℕ
  /-- the representation of the working states of the reference in the physical states. -/
  encode : WorkingState d → WorkingState physicalWidth
  /-- the inverse readout. -/
  decode : WorkingState physicalWidth → WorkingState d
  leftInverse : Function.LeftInverse decode encode
  /-- the physical state of a token. -/
  embed : A → WorkingState physicalWidth
  /-- the block of the layer `l` on the sequences of `n` physical states. -/
  block : (n : ℕ) → Fin P.depth → WorkingSequence n physicalWidth → WorkingSequence n physicalWidth
  /-- the readout of the scores from one physical state. -/
  readout : WorkingState physicalWidth → O → ℝ

/-- The states after `l` blocks of the stack `M` on a text of length `n` whose physical states at
the start are `u`; the blocks of the layers `l ≥ P.depth` do not exist and the state is kept. -/
def LengthStack.runFrom {d : ℕ} {P : LTabs.A11.Program d} {A O : Type*} (M : LengthStack P A O)
    (n : ℕ) (u : WorkingSequence n M.physicalWidth) : ℕ → WorkingSequence n M.physicalWidth
  | 0 => u
  | l + 1 => if h : l < P.depth then M.block n ⟨l, h⟩ (M.runFrom n u l) else M.runFrom n u l

/-- The physical computation of the stack `M` on a text `a` of length `n`: the states after `l`
blocks, starting from the embeddings of the tokens of the text. -/
def LengthStack.run {d : ℕ} {P : LTabs.A11.Program d} {A O : Type*} (M : LengthStack P A O)
    (n : ℕ) (a : Fin n → A) (l : ℕ) : WorkingSequence n M.physicalWidth :=
  M.runFrom n (fun i => M.embed (a i)) l

/-- The output scores of the position `i` of a text `a` of length `n`: the readout of the state of
the position `i` after all the blocks. -/
def LengthStack.scores {d : ℕ} {P : LTabs.A11.Program d} {A O : Type*} (M : LengthStack P A O)
    (n : ℕ) (a : Fin n → A) (i : Fin n) : O → ℝ :=
  M.readout (M.run n a P.depth i)

/-! ### Definition 95. Component conditions -/

/-- Definition 95, (C0). The working state of a token `a` consists of the indicators of the
input token (the coordinate `idx a` of the token) and zeros; different tokens, including BOS,
have different coordinates. -/
def IsInitialization {T : Type*} [DecidableEq T] {D : ℕ} (idx : T → Fin D)
    (emb : T → WorkingState D) : Prop :=
  Function.Injective idx ∧ ∀ a c, emb a c = if c = idx a then 1 else 0

/-- Definition 95, (C0). The start symbol stands only at position `0`. -/
def StartOnlyAtZero {T : Type*} (bos : T) (s : ℕ → T) : Prop :=
  s 0 = bos ∧ ∀ i, 0 < i → s i ≠ bos

/-- Definition 95, (C1). Causal aggregation: to the selected coordinates `sel` the quantity
`(1/(i+1)) ∑_{j ≤ i} V(u_j)` is added, where `V` is an affine map (positions are numbered from
zero); the other coordinates are preserved. -/
def causalAggregation {D : ℕ} (sel : Finset (Fin D))
    (V : WorkingState D →ᵃ[ℝ] WorkingState D) : ReferenceOperation D :=
  fun n u i c =>
    if c ∈ sel then
      u i c + (1 / ((i : ℕ) + 1 : ℝ)) * ∑ j ∈ Finset.univ.filter (fun j : Fin n => j ≤ i), V (u j) c
    else u i c

/-- Definition 95, (C2). Local update: to the selected coordinates `sel` the quantity
`∑_{j=1}^r c_j (h_j(u_i))_+` is added, where `h_j` are affine forms and `c_j` are vector
coefficients; the other coordinates are preserved. -/
def localUpdate {D r : ℕ} (sel : Finset (Fin D)) (h : Fin r → (WorkingState D →ᵃ[ℝ] ℝ))
    (cvec : Fin r → WorkingState D) : ReferenceOperation D :=
  fun _ u i c =>
    if c ∈ sel then u i c + ∑ j : Fin r, cvec j c * max (h j (u i)) 0 else u i c

/-- The affine map `x ↦ (b_c + ∑_j W_{c j} x_j)_c` given by a mean operation `F` of the library
(`A11.MeanSpec` in `Support/LTabs/A11/Primitive.lean`): the map `V` of the operation C1. -/
def meanAffine {D : ℕ} (F : LTabs.A11.MeanSpec D) : WorkingState D →ᵃ[ℝ] WorkingState D where
  toFun x c := F.bias c + ∑ j, F.W c j * x j
  linear :=
    { toFun := fun x c => ∑ j, F.W c j * x j
      map_add' := by
        intro x y
        funext c
        simp [mul_add, Finset.sum_add_distrib]
      map_smul' := by
        intro a x
        funext c
        simp [Finset.mul_sum, mul_left_comm] }
  map_vadd' := by
    intro x v
    funext c
    simp [mul_add, Finset.sum_add_distrib]
    ring

/-- The affine form `x ↦ b_h + ∑_j W_{h j} x_j` of the hidden unit `h` of a hinge operation `F` of the
library (`A11.HingeSpec`): the form `h_j` of the operation C2. -/
def hingeAffine {D : ℕ} (F : LTabs.A11.HingeSpec D) (h : Fin F.width) :
    WorkingState D →ᵃ[ℝ] ℝ where
  toFun x := F.bias h + ∑ j, F.W h j * x j
  linear :=
    { toFun := fun x => ∑ j, F.W h j * x j
      map_add' := by
        intro x y
        simp [mul_add, Finset.sum_add_distrib]
      map_smul' := by
        intro a x
        simp [Finset.mul_sum, mul_left_comm] }
  map_vadd' := by
    intro x v
    simp [mul_add, Finset.sum_add_distrib]
    ring

/-- The operation of Definition 95 that a library primitive (`A11.Primitive`) performs: a mean
operation is the causal aggregation C1 on all coordinates, a hinge operation is the local update C2
on all coordinates. `Section06/Lemmas/Bridge.lean` proves that it computes `A11.step`, and that every
operation C1 and C2 is realized by a primitive. -/
def primitiveOperation {D : ℕ} : LTabs.A11.Primitive D → ReferenceOperation D
  | .mean F => causalAggregation Finset.univ (meanAffine F)
  | .hinges F => localUpdate Finset.univ (hingeAffine F) (fun h c => F.out c h)

/-- The reference program (Definition 94) of the operations C1 and C2 that a library program
`A11.Program` performs. -/
def programReference {D : ℕ} (P : LTabs.A11.Program D) : ReferenceProgram D :=
  ⟨List.ofFn fun l => primitiveOperation (P.op l)⟩

/-- A reference operation is an operation C1 (a causal aggregation). -/
def ReferenceOperation.IsAggregation {D : ℕ} (op : ReferenceOperation D) : Prop :=
  ∃ (sel : Finset (Fin D)) (V : WorkingState D →ᵃ[ℝ] WorkingState D), op = causalAggregation sel V

/-- A reference operation is an operation C2 (a local update). -/
def ReferenceOperation.IsLocalUpdate {D : ℕ} (op : ReferenceOperation D) : Prop :=
  ∃ (r : ℕ) (sel : Finset (Fin D)) (h : Fin r → (WorkingState D →ᵃ[ℝ] ℝ))
    (cvec : Fin r → WorkingState D), op = localUpdate sel h cvec

/-- A reference program of the operations C1 and C2 (Definition 95): each of its operations is a
causal aggregation or a local update. -/
def ReferenceProgram.IsElementary {D : ℕ} (P : ReferenceProgram D) : Prop :=
  ∀ op ∈ P.ops, op.IsAggregation ∨ op.IsLocalUpdate

/-- The working states of a nonempty word `p` with the start symbol: the sequence of length `|p| + 1`
whose state at position `0` is the state `emb none` of the start symbol (BOS, `none`) and whose
state at position `j + 1` is the state `emb (some p_j)` of the `j`-th letter of `p`. -/
def bosWordSequence {A : Type*} {D : ℕ} (emb : Option A → WorkingState D) (p : List A) :
    WorkingSequence (p.length + 1) D :=
  Fin.cases (emb none) (fun j => emb (some (p.get j)))

/-- Definition 95, (C3). The length-wise local contract of the instance `M` with the initialization
`emb`, the cube `R` of working states, the accuracy `δ` and the context length `cap`: the
initialization is exact (`M.embed a = M.encode (emb a)`), and for every length `n ≤ cap`, every
operation `l` of the program and every sequence `u` of `n` working states with `‖u‖_max ≤ R` there is
a sequence `v` such that the block carries the representation of `u` to the representation of `v`
and `v` differs from the reference operation `primitiveOperation (P.op l) n u` (the operation C1 or
C2 that the library primitive performs) by at most `δ` in the working norm. -/
def LengthLocalContract {d : ℕ} {P : LTabs.A11.Program d} {A O : Type*} (cap : ℕ)
    (M : LengthStack P A O) (emb : A → WorkingState d) (R δ : ℝ) : Prop :=
  (∀ a, M.embed a = M.encode (emb a)) ∧
  ∀ n ≤ cap, ∀ (l : Fin P.depth) (u : WorkingSequence n d), workingNorm u ≤ R →
    ∃ v : WorkingSequence n d,
      M.block n l (fun i => M.encode (u i)) = (fun i => M.encode (v i)) ∧
      workingNorm (fun i => v i - primitiveOperation (P.op l) n u i) ≤ δ

/-- Definition 95, the weak (C4), for the readout of the instance `M`: for every working state `u` of
the cube `|u_j| ≤ R` there are `c` and `a ≥ lam` such that the readout of the representation of `u`
satisfies `|z_y - (a u_{r y} + c)| ≤ e` for every output symbol `y`. It is the form of
`A11.ScoreContract` for `LengthStack`. -/
def LengthScoreContract {d : ℕ} {P : LTabs.A11.Program d} {A O : Type*} (M : LengthStack P A O)
    (r : O → Fin d) (R lam e : ℝ) : Prop :=
  ∀ u : WorkingState d, (∀ j, |u j| ≤ R) →
    ∃ c a : ℝ, lam ≤ a ∧ ∀ b, |M.readout (M.encode u) b - (a * u (r b) + c)| ≤ e

/-- Definition 95, the strong (C4), for the readout of the instance `M`: for every working state `u`
of the cube `|u_j| ≤ R` the readout of the representation of `u` satisfies `|z_y - u_{r y}| ≤ e` for
every output symbol `y`. It is the form of `A11.NumericReadoutContract` for `LengthStack`. -/
def LengthNumericReadoutContract {d : ℕ} {P : LTabs.A11.Program d} {A O : Type*}
    (M : LengthStack P A O) (r : O → Fin d) (R e : ℝ) : Prop :=
  ∀ u : WorkingState d, (∀ j, |u j| ≤ R) → ∀ b, |M.readout (M.encode u) b - u (r b)| ≤ e

/-- Definition 95, (C3) and the weak (C4). For a class `belongs` of instances (the stacks
`LengthStack` over a finite program): for each finite program of operations C1 and C2 (an
`A11.Program`: the bridge lemmas `step_realized` and
`programReference_isElementary` of `Section06/Lemmas/Bridge.lean` show that its primitives perform
exactly the operations C1 and C2 on finite sequences, and that every such operation is performed by
a primitive), each initialization (C0, `IsInitialization`: the working state of a token consists of
its indicator `idx` and zeros), each injective choice `r` of the output coordinates `u_y`, each
bounded cube `R` of working states and each `δ > 0` there is an instance of the class with exact
initialization and accuracy `δ` of every operation on all positions and all lengths `n ≤ cap`
(`LengthLocalContract`: the blocks carry the representation of every sequence of the cube into itself
and differ from the reference operations after the inverse readout by at most `δ`, including the
preserved coordinates), and with a readout `z_y = λ(u) u_y + c(u) + r_y(u)`, `λ ≥ λ_* > 0`,
`|r_y| ≤ e_read < λ_*/4` on the cube (`LengthScoreContract`). The context length `cap` of the instances
is a parameter of the conditions, fixed in advance together with the list of operations, the cube and
`δ`: the estimate of an instance is required at the lengths `n ≤ cap`, and `λ_*` and `e_read` may
depend on the instance. A statement about the conditions for all context lengths quantifies `cap`
outside. -/
def WeakComponentConditions (A O : Type*) [DecidableEq A] (cap : ℕ)
    (belongs : ∀ {d : ℕ} {P : LTabs.A11.Program d}, LengthStack P A O → Prop) : Prop :=
  ∀ (d : ℕ) (P : LTabs.A11.Program d) (idx : A → Fin d) (emb : A → WorkingState d)
    (r : O → Fin d) (R δ : ℝ),
    IsInitialization idx emb → Function.Injective r → 0 ≤ R → 0 < δ →
    ∃ (M : LengthStack P A O) (lam e : ℝ), belongs M ∧ 0 < lam ∧ 0 ≤ e ∧ e < lam / 4 ∧
      LengthLocalContract cap M emb R δ ∧ LengthScoreContract M r R lam e

/-- Definition 95, (C3) and the strong (C4): the same conditions on the class, with the readout
`|z_y - u_y| ≤ η` on the cube for any `η > 0`, jointly with the local accuracy `δ`, at the context
length `cap` that is a parameter of the conditions (`LengthNumericReadoutContract`, with `e` in the
place of `η`). -/
def StrongComponentConditions (A O : Type*) [DecidableEq A] (cap : ℕ)
    (belongs : ∀ {d : ℕ} {P : LTabs.A11.Program d}, LengthStack P A O → Prop) : Prop :=
  ∀ (d : ℕ) (P : LTabs.A11.Program d) (idx : A → Fin d) (emb : A → WorkingState d)
    (r : O → Fin d) (R δ e : ℝ),
    IsInitialization idx emb → Function.Injective r → 0 ≤ R → 0 < δ → 0 < e →
    ∃ M : LengthStack P A O, belongs M ∧ LengthLocalContract cap M emb R δ ∧
      LengthNumericReadoutContract M r R e

/-! ### Notions defined inside the statements of Theorems 96 and 97 -/

/-- Defined in the statement of Theorem 96. The text of a word `p` with the start symbol: the text of
length `|p| + 1` whose token at position `0` is the start symbol (`none`) and whose token at position
`j + 1` is the `j`-th letter of `p` (`some p_j`). -/
def bosText {A : Type*} (p : List A) : Fin (p.length + 1) → Option A :=
  Fin.cases none (fun j => some (p.get j))

/-- Defined in the statement of Theorem 96. The output scores of a word `p` for an instance `M`: the
scores of the last position of the text of length `|p| + 1` that consists of the start symbol
followed by `p`. -/
def LengthStack.wordScores {d : ℕ} {P : LTabs.A11.Program d} {A O : Type*}
    (M : LengthStack P (Option A) O) (p : List A) : O → ℝ :=
  M.scores (p.length + 1) (bosText p) (Fin.last p.length)

/-- Defined in the statement of Theorem 96. A law `f : D → O` is uniformly strictly realizable by
the output scores `score p b` if there is `γ > 0` such that on each word `p ∈ D` the score of the
symbol `f p` exceeds the score of any other output symbol by at least `γ`. -/
def UniformlyStrictlyRealized {A O : Type*} (D : Finset (List A)) (f : List A → O)
    (score : List A → O → ℝ) : Prop :=
  ∃ γ : ℝ, 0 < γ ∧ ∀ p ∈ D, ∀ b, b ≠ f p → γ ≤ score p (f p) - score p b

/-- Defined in the statement of Theorem 97. An architecture profile of Definition 1 is positionally
homogeneous: the local interfaces do not depend on the position number, except for the declared
causal mask and the relative positional action. In Definition 1 the operators and the parameters do
not see the position number by their form, so the position number can enter the computation only
through the positional rules, the masks and the readout. The profile is positionally homogeneous if
(1) the positional datum of every vertex depends on the pair `(i, j)` only through `j - i` (the
relative positional action; there are no absolute positional features, and the datum does not depend
on the length), (2) every mask is causal (a position reads only the positions `j ≤ i`) and depends
only on `j - i`, and (3) the output readout acts at every position in the same way: the output at
length `n` is a sequence of outputs of one position, and the output of position `i` is one fixed
function of the values of the readout vertices at this position. -/
def ArchitectureProfile.PositionallyHomogeneous (σ : ArchitectureProfile) : Prop :=
  (∀ v, ∃ ρ : ℤ → σ.Pos v, ∀ (n : ℕ) (i j : Fin n),
      σ.posRule v n i j = ρ ((j.val : ℤ) - (i.val : ℤ))) ∧
  (∀ v, (∀ (n : ℕ) (i j : Fin n), σ.mask v n i j → j ≤ i) ∧
      ∃ M : ℤ → Prop, ∀ (n : ℕ) (i j : Fin n), σ.mask v n i j ↔ M ((j.val : ℤ) - (i.val : ℤ))) ∧
  ∃ (Out₁ : Type) (e : ∀ n, σ.Output n ≃ (Fin n → Out₁))
    (R : ((u : σ.readout) → σ.graph.OutSpace u.1) → (σ.readoutUse → ℝ) → σ.Ext → Out₁),
    ∀ (n : ℕ) (y : Fin n → (u : σ.readout) → σ.graph.OutSpace u.1) (p : σ.readoutUse → ℝ)
      (x : σ.Ext), e n (σ.readoutMap n y p x) = fun i => R (y i) p x

end
end LTIntRelease.LTInt.Ch1
