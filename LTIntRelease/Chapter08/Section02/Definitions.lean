/- Definitions of Section 8.2 of the paper. The statements are in `Section02.lean`. -/
import LTIntRelease.Chapter08.Section01
import LTIntRelease.Chapter05.Core.LadderInformation

namespace LTIntRelease.LTInt.Ch8
open Finset P01 P01R P04
noncomputable section
universe u v w x y z

/-! ### Definition 746. Excess risk on a diagnostic domain -/

/-- A finite probability law. -/
structure IsLaw {W : Type u} [Fintype W] (p : W → ℝ) : Prop where
  nonneg : ∀ a, 0 ≤ p a
  total : ∑ a, p a = 1

/-- `p` vanishes wherever `q` does; for finite laws this is the finiteness of `KL(p‖q)`. It
holds when all probabilities of `q` are positive. -/
def Dominated {W : Type u} (p q : W → ℝ) : Prop := ∀ a, q a = 0 → p a = 0

/-- A finite diagnostic domain: for each natural diagnostic use `d` the external conditional
law `P_d`, the law of the predictor `Q_d` and the weight `μ(d) > 0`. -/
structure DiagnosticDomain where
  Use : Type u
  [useFintype : Fintype Use]
  Outcome : Use → Type v
  [outcomeFintype : ∀ d, Fintype (Outcome d)]
  P : ∀ d, Outcome d → ℝ
  Q : ∀ d, Outcome d → ℝ
  weight : Use → ℝ
  law_P : ∀ d, IsLaw (P d)
  law_Q : ∀ d, IsLaw (Q d)
  dominated : ∀ d, Dominated (P d) (Q d)
  weight_pos : ∀ d, 0 < weight d

attribute [instance] DiagnosticDomain.useFintype DiagnosticDomain.outcomeFintype

/-- Definition 746. The excess risk `Δ = Σ_d μ(d) KL(P_d‖Q_d)`. -/
def DiagnosticDomain.excessRisk (D : DiagnosticDomain.{u, v}) : ℝ :=
  ∑ d, D.weight d * finiteKL (D.P d) (D.Q d)

/-! ### Natural traces and their responses -/

/-- The natural traces of a model on a language, with the declared probes. A trace of type `q`
is the run of the model on one parse of type `q`; `external q s c` is the external law `P_s^c`
of the class `s` in the context of the probe `c`, and `response q r c` is the law that the model
produces for the same probe on the trace `r`. -/
structure NaturalTraces {Q : Type u} (A : LanguageAlgebra.{u, v, w, x, y} Q) where
  Trace : Q → Type z
  parse : ∀ q, Trace q → A.Parse q
  Probe : Q → Type z
  [probeFintype : ∀ q, Fintype (Probe q)]
  Outcome : ∀ q, Probe q → Type z
  [outcomeFintype : ∀ q c, Fintype (Outcome q c)]
  external : ∀ q, A.SemClass q → ∀ c, Outcome q c → ℝ
  response : ∀ q, Trace q → ∀ c, Outcome q c → ℝ
  law_external : ∀ q s c, IsLaw (external q s c)
  law_response : ∀ q r c, IsLaw (response q r c)

attribute [instance] NaturalTraces.probeFintype NaturalTraces.outcomeFintype

namespace NaturalTraces
variable {Q : Type u} {A : LanguageAlgebra.{u, v, w, x, y} Q} (N : NaturalTraces.{u, v, w, x, y, z} A)

/-- The semantic class of the parse on which the trace runs. -/
def traceClass (q : Q) (r : N.Trace q) : A.SemClass q := A.firstMap q (N.parse q r)

/-- The classes covered by natural traces. -/
def Covered (q : Q) : Set (A.SemClass q) := Set.range (N.traceClass q)

/-- The classes of actual natural responses: traces with equal responses are identified. -/
def ResponseClass (q : Q) : Type z := Set.range (N.response q)

/-- The response class of a trace. -/
def responseOf (q : Q) (r : N.Trace q) : N.ResponseClass q := ⟨N.response q r, r, rfl⟩

/-- The system of observations distinguishes the covered classes. -/
def Sufficient : Prop :=
  ∀ q, ∀ s ∈ N.Covered q, ∀ s' ∈ N.Covered q, N.external q s = N.external q s' → s = s'

/-- Each response used is checked on the diagnostic domain `D`: its divergence from the external
law either is the term of a use of `D` or is bounded by such a term through a common
observation, and the weight of that use is at least `c`. -/
def CheckedBy (D : DiagnosticDomain.{z, z}) (c : ℝ) : Prop :=
  ∀ q (r : N.Trace q) (k : N.Probe q),
    Dominated (N.external q (N.traceClass q r) k) (N.response q r k) ∧
    ∃ d, c ≤ D.weight d ∧
      finiteKL (N.external q (N.traceClass q r) k) (N.response q r k) ≤
        finiteKL (D.P d) (D.Q d)

/-- The actual executions of the constructors: `Run f r o` says that the inputs with the traces
`r` were combined by `f`, and the outcome is the trace `o`, or the observable value "undefined"
when `o = none`. Joint arguments and preserved roles belong to the tuple of traces. -/
structure Executions where
  Run : ∀ {q : Q} (f : A.sem.Op q), (∀ i, N.Trace (A.sem.arg f i)) → Option (N.Trace q) → Prop
  /-- the output trace processes the composed expression. -/
  composed : ∀ {q : Q} (f : A.sem.Op q) r t, Run f r (some t) →
    A.syn f (fun i => N.parse _ (r i)) = some (N.parse q t)

variable {N}

/-- The projection of the relation of executions onto a labeling of traces by classes. -/
def Executions.Projection (E : N.Executions) {K : Q → Type z}
    (label : ∀ q, N.Trace q → K q) {q : Q} (f : A.sem.Op q)
    (a : ∀ i, K (A.sem.arg f i)) (b : Option (K q)) : Prop :=
  ∃ r o, E.Run f r o ∧ (∀ i, label _ (r i) = a i) ∧ o.map (label q) = b

/-- All defined rows of covered classes, with their results, occur among the executions. -/
def Executions.CoversDefinedRows (E : N.Executions) : Prop :=
  ∀ {q : Q} (f : A.sem.Op q) (s : ∀ i, N.Covered (A.sem.arg f i)) (s' : A.SemClass q),
    A.quotientOp f (fun i => (s i).1) = some s' →
      ∃ r t, E.Run f r (some t) ∧ (∀ i, N.traceClass _ (r i) = (s i).1) ∧ N.traceClass q t = s'

/-- The correct observable value "undefined": it is observed only on rows on which the semantic
operation is undefined. -/
def Executions.CorrectUndefined (E : N.Executions) : Prop :=
  ∀ {q : Q} (f : A.sem.Op q) r, E.Run f r none →
    A.quotientOp f (fun i => N.traceClass _ (r i)) = none

/-- All type-admissible rows of covered classes occur among the executions. -/
def Executions.CoversAllRows (E : N.Executions) : Prop :=
  ∀ {q : Q} (f : A.sem.Op q) (s : ∀ i, N.Covered (A.sem.arg f i)),
    ∃ r o, E.Run f r o ∧ ∀ i, N.traceClass _ (r i) = (s i).1

end NaturalTraces

/-! ### Corollary 748. Distinguishability at nonzero risk -/

/-- The distance between two signatures: the maximum of the total variation over the declared
probes. -/
def signatureDistance {K : Type u} {W : K → Type v} [∀ k, Fintype (W k)]
    (p q : ∀ k, W k → ℝ) : ℝ := ⨆ k, totalVariation (p k) (q k)

end
end LTIntRelease.LTInt.Ch8
