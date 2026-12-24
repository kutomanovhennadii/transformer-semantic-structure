/- Definitions of Section 8.6 of the paper. The statements are in `Section06.lean`. -/
import LTIntRelease.Chapter08.Section02
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.ProdL2

namespace LTIntRelease.LTInt.Ch8
open Finset P04
noncomputable section
universe u v w x

/-! ### Definition 763. Trial catalog -/

/-- Definition 763. The trial catalog: a finite set of histories with positive weights of sum
one and, for each history, a finite family of trials with positive weights of sum one. -/
structure TrialCatalog where
  History : Type u
  [historyFintype : Fintype History]
  Trial : History → Type u
  [trialFintype : ∀ h, Fintype (Trial h)]
  /-- `μ_h`, the weight of a history. -/
  μ : History → ℝ
  /-- `λ_{hj}`, the weight of a trial inside its history. -/
  lam : ∀ h, Trial h → ℝ
  μ_pos : ∀ h, 0 < μ h
  μ_sum : ∑ h, μ h = 1
  lam_pos : ∀ h j, 0 < lam h j
  lam_sum : ∀ h, ∑ j, lam h j = 1

attribute [instance] TrialCatalog.historyFintype TrialCatalog.trialFintype

/-- A trial with its history. -/
abbrev TrialCatalog.Index (C : TrialCatalog.{u}) : Type u := Σ h, C.Trial h

/-- `ω_{hj} = μ_h λ_{hj}`, the full weight of a trial. -/
def TrialCatalog.weight (C : TrialCatalog.{u}) (i : C.Index) : ℝ := C.μ i.1 * C.lam i.1 i.2

/-! ### Definition 764. Discrepancy vector -/

/-- The actual result of a trial. `W` is the finite set of outcomes of a probabilistic trial and
`E` is the space of the ports of the recipient. -/
inductive TrialResult (W : Type u) [Fintype W] (E : Type v) where
  /-- a probabilistic law: the actual law `q` against the target law `p`. -/
  | law (q p : W → ℝ) (hq : IsLaw q) (hp : IsLaw p)
  /-- formation or transfer: the difference of the actual and of the reference representation. -/
  | representation (d : E)
  /-- a failure: a necessary carrier is omitted, there is no admissible transfer, or the
  definiteness is incorrect. -/
  | failure
  /-- a correctly reproduced value "undefined". -/
  | correctUndefined

/-- The space of discrepancy vectors of one trial: differences of laws, differences of
representations and the failure flag. -/
abbrev DiscrepancySpace (W : Type u) [Fintype W] (E : Type v) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] : Type (max u v) :=
  WithLp 2 (WithLp 2 (EuclideanSpace ℝ W × E) × ℝ)

/-- The normalized difference of two laws, divided by the square root of two. -/
def lawVector {W : Type u} [Fintype W] {E : Type v} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (q p : W → ℝ) : DiscrepancySpace W E :=
  (WithLp.equiv 2 _).symm ((WithLp.equiv 2 _).symm
    ((WithLp.equiv 2 _).symm (fun a => (q a - p a) / Real.sqrt 2), 0), 0)

/-- Definition 764. The discrepancy vector of a trial. -/
def TrialResult.discrepancy {W : Type u} [Fintype W] {E : Type v} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] : TrialResult W E → DiscrepancySpace W E
  | .law q p _ _ => lawVector q p
  | .representation d => (WithLp.equiv 2 _).symm ((WithLp.equiv 2 _).symm
      (0, (Real.sqrt (1 + ‖d‖ ^ 2))⁻¹ • d), 0)
  | .failure => (WithLp.equiv 2 _).symm (0, 1)
  | .correctUndefined => 0

/-- The execution of a catalog by a model with parameters `θ`. `result` gives the actual result
of each trial, `linkAbsent θ h` says that a mandatory link of the whole history `h` is
absent. -/
structure CatalogExecution (C : TrialCatalog.{u}) (Θ : Type v) where
  Outcome : C.Index → Type u
  [outcomeFintype : ∀ i, Fintype (Outcome i)]
  Port : C.Index → Type u
  [portNormed : ∀ i, NormedAddCommGroup (Port i)]
  [portInner : ∀ i, InnerProductSpace ℝ (Port i)]
  result : Θ → ∀ i, TrialResult (Outcome i) (Port i)
  linkAbsent : Θ → Set C.History

attribute [instance] CatalogExecution.outcomeFintype CatalogExecution.portNormed
  CatalogExecution.portInner

namespace CatalogExecution
variable {C : TrialCatalog.{u}} {Θ : Type v} (X : CatalogExecution C Θ)

open Classical in
/-- The accounted result: when a mandatory link of the whole history is absent, unit flags are
assigned to all its trials. -/
def accounted (θ : Θ) (i : C.Index) : TrialResult (X.Outcome i) (X.Port i) :=
  if i.1 ∈ X.linkAbsent θ then .failure else X.result θ i

/-- `y_{hj}(θ)`, the discrepancy vector of a trial. -/
def y (θ : Θ) (i : C.Index) : DiscrepancySpace (X.Outcome i) (X.Port i) :=
  (X.accounted θ i).discrepancy

/-! ### Definition 765. Homomorphism defect -/

/-- The space of all discrepancies of the catalog. -/
abbrev Space : Type u := PiLp 2 (fun i : C.Index => DiscrepancySpace (X.Outcome i) (X.Port i))

/-- `Y(θ)`: the vector of all discrepancies with the multipliers `√(μ_h λ_{hj})`. -/
def Y (θ : Θ) : X.Space :=
  (WithLp.equiv 2 _).symm (fun i => Real.sqrt (C.weight i) • X.y θ i)

/-- `e(h)`: the mean square of the discrepancy of a history. -/
def e (θ : Θ) (h : C.History) : ℝ := ∑ j, C.lam h j * ‖X.y θ ⟨h, j⟩‖ ^ 2

/-- `c(h) = 1 - e(h)`. -/
def c (θ : Θ) (h : C.History) : ℝ := 1 - X.e θ h

/-- `𝒞 = Σ_h μ_h c(h)`. -/
def complement (θ : Θ) : ℝ := ∑ h, C.μ h * X.c θ h

/-- Definition 765. The homomorphism defect `D = 1 - 𝒞`. -/
def defect (θ : Θ) : ℝ := 1 - X.complement θ

end CatalogExecution

/-! ### Definition 768. Functional defect -/

/-- The functional status of a row of the catalog. -/
inductive FunctionalStatus (W : Type u) [Fintype W] where
  /-- a comparable probabilistic observation: the actual law `q`, the target law `p`. -/
  | compared (q p : W → ℝ) (hq : IsLaw q) (hp : IsLaw p)
  /-- a mandatory formation, use or transfer is absent, the failure is erroneous, or the
  definiteness is incorrect. -/
  | failed
  /-- a provided and correctly executed undefined action. -/
  | correctUndefined
  /-- the row has not been verified; it is not declared successful. -/
  | unverified

/-- The value `e` is the loss of a row with the given status. On an unverified row the actual
loss is unknown: it is some number of `[0,1]`. -/
def FunctionalStatus.IsLoss {W : Type u} [Fintype W] : FunctionalStatus W → ℝ → Prop
  | .compared q p _ _, e => e = (∑ a, (q a - p a) ^ 2) / 2
  | .failed, e => e = 1
  | .correctUndefined, e => e = 0
  | .unverified, e => 0 ≤ e ∧ e ≤ 1

/-- The conservative upper bound of the loss: it equals one on an unverified row. -/
def FunctionalStatus.upperLoss {W : Type u} [Fintype W] : FunctionalStatus W → ℝ
  | .compared q p _ _ => (∑ a, (q a - p a) ^ 2) / 2
  | .failed => 1
  | .correctUndefined => 0
  | .unverified => 1

/-- The functional statuses of the rows of a catalog and their losses. When a mandatory link of
the whole history is absent, all its rows have the status `failed`. -/
structure FunctionalReading (C : TrialCatalog.{u}) where
  Outcome : C.Index → Type u
  [outcomeFintype : ∀ i, Fintype (Outcome i)]
  status : ∀ i, FunctionalStatus (Outcome i)
  linkAbsent : Set C.History
  absent_failed : ∀ i : C.Index, i.1 ∈ linkAbsent → status i = .failed
  loss : C.Index → ℝ
  isLoss : ∀ i, (status i).IsLoss (loss i)

attribute [instance] FunctionalReading.outcomeFintype

/-- Definition 768. The functional defect `D_F = Σ ω_{hj} e^F_{hj}`. -/
def FunctionalReading.defect {C : TrialCatalog.{u}} (F : FunctionalReading C) : ℝ :=
  ∑ i, C.weight i * F.loss i

/-- The estimate of the functional defect in which unverified rows count as one. -/
def FunctionalReading.upperDefect {C : TrialCatalog.{u}} (F : FunctionalReading C) : ℝ :=
  ∑ i, C.weight i * (F.status i).upperLoss

/-! ### Lemma 770. Signature error through the natural risk -/

/-- The natural support of a history: at most `m` covered probabilistic observations with the
external laws `P`, the natural responses `Q` of the model and the weights `ω ≥ w_min`. -/
structure NaturalSupport where
  Obs : Type u
  [obsFintype : Fintype Obs]
  Outcome : Obs → Type v
  [outcomeFintype : ∀ d, Fintype (Outcome d)]
  P : ∀ d, Outcome d → ℝ
  Q : ∀ d, Outcome d → ℝ
  ω : Obs → ℝ
  law_P : ∀ d, IsLaw (P d)
  law_Q : ∀ d, IsLaw (Q d)
  dominated : ∀ d, Dominated (P d) (Q d)

attribute [instance] NaturalSupport.obsFintype NaturalSupport.outcomeFintype

namespace NaturalSupport

/-- `L_{Z(h)}`: the natural excess risk on the support. -/
def risk (Z : NaturalSupport.{u, v}) : ℝ := ∑ d, Z.ω d * finiteKL (Z.P d) (Z.Q d)

/-- The signature error of a family of responses `R` on the observations of the support: the sum
of the `ℓ₁` distances to the external laws. -/
def signatureError (Z : NaturalSupport.{u, v}) (R : ∀ d, Z.Outcome d → ℝ) : ℝ :=
  ∑ d, ∑ a, |R d a - Z.P d a|

end NaturalSupport
end
end LTIntRelease.LTInt.Ch8
