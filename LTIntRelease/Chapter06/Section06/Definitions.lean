/- Chapter 6, Section 6.6 of the paper: "How to Find the Act in Which the Value Is Read". Definitions 622 and
629, the conclusions that are used twice and the interface of Propositions 633-635. The statements are in `Section06.lean`. -/
import LTIntRelease.Chapter05.Section06.Operators
import LTIntRelease.Chapter05.Section06.Definitions
import LTIntRelease.Chapter06.Section03.Definitions
import LTIntRelease.Chapter06.Section05.Definitions

namespace LTIntRelease.LTInt.Ch6
open Finset
noncomputable section
universe u v

/-! ### Definition 622. Act of reading

An act of reading is an event of the computation, that is, a port `e ∉ G.initial` of the graph `G`; the act is
natural, since the values of the ports are computed on natural data. -/

namespace EarlyBoundary
variable {X C S₀ : Type u} [Fintype X] [Fintype C] [Fintype S₀] {D : Contrasts X C S₀}
  {n : ℕ} {V : Fin n → Type v} [∀ k, NormedAddCommGroup (V k)] [∀ k, InnerProductSpace ℝ (V k)]
  {G : EventGraph n V} (B : EarlyBoundary D G)

/-- `W_k`: the table of responses of the port `k` to the substitution of the record. -/
abbrev portResponse (k : Fin n) : Option S₀ → X → C → V k := D.response (B.continuation k) B.state

/-- `W_O`: the table of responses of a group of ports. -/
abbrev groupResponse (O : Finset (Fin n)) : Option S₀ → X → C → PiLp 2 (fun k : O => V k) :=
  D.response (B.groupContinuation O) B.state

/-- The conclusions of Theorem 623 for the act `e`: it is nonaffine in its inputs on the natural region; it is
a descendant of `A`; at least one of its inputs, for a fixed recipient and context, changes with the
substituted record; the estimates of the participation. -/
structure Reads (e : Fin n) : Prop where
  nonaffine : ¬ G.AffineEvent (fun k (p : X × C) => B.continuation k p.2 (B.state p.1)) e
  descendant : G.Path B.A e
  follows : ∃ j ∈ G.parents e, ∃ (x : X) (c : C) (t t' : S₀),
    B.portResponse j (some t) x c ≠ B.portResponse j (some t') x c
  participation : D.size (B.portResponse e) - D.rho (B.portResponse e) none ≤
    D.participation (B.portResponse e)
  participation_pos : 0 < D.size (B.portResponse e) - D.rho (B.portResponse e) none
  value : D.tnorm (D.Q (D.natural (B.portResponse e)) - D.Q (D.valueTable (B.portResponse e))) ≤
    D.rhoHat (B.portResponse e)
  valueParticipation : D.size (B.portResponse e) - D.rhoHat (B.portResponse e) ≤
    D.valueParticipation (B.portResponse e)
  valueParticipation_pos : 0 < D.size (B.portResponse e) - D.rhoHat (B.portResponse e)

/-- The conclusions of Corollary 626 for the group `O`: `e` is the first event with a nonzero projection of the
response to the record, it lies not later than the group, it is a descendant of `A`, and it is nonaffine on
the region of the mixed states of Definition 608. -/
structure FirstConnection (O : Finset (Fin n)) (e : Fin n) : Prop where
  event : e ∉ G.initial
  before : ∃ o ∈ O, e ≤ o
  nonzero : D.Q (D.valueTable (B.portResponse e)) ≠ 0
  first : ∀ j < e, D.Q (D.valueTable (B.portResponse j)) = 0
  descendant : G.Path B.A e
  nonaffine : ¬ G.AffineEvent
    (fun k (p : S₀ × X × C) => B.portResponse k (some p.1) p.2.1 p.2.2) e

end EarlyBoundary

/-! ### Definition 629. A shared affine interface and the language table -/

/-- The data of Definition 629: the logits `ℓ_xc = b_c + O_c a_x` for all pairs of a finite catalog, the
positive weights `w` of the pairs and the positive target laws `p`. The number `m` is the physical width. -/
structure AffineInterface (X C Word : Type u) [Fintype X] [Fintype C] [Fintype Word] (m : ℕ) where
  b : C → Word → ℝ
  O : C → Matrix Word (Fin m) ℝ
  a : X → Fin m → ℝ
  w : X → C → ℝ
  w_pos : ∀ x c, 0 < w x c
  p : X → C → Word → ℝ
  p_pos : ∀ x c k, 0 < p x c k
  p_sum : ∀ x c, ∑ k, p x c k = 1

namespace AffineInterface
variable {X C Word : Type u} [Fintype X] [Fintype C] [Fintype Word] {m : ℕ}
  (I : AffineInterface X C Word m)

/-- `ℓ_xc = b_c + O_c a_x`. -/
def logits (x : X) (c : C) (k : Word) : ℝ := I.b c k + (I.O c).mulVec (I.a x) k

/-- `L_Z`: the excess of the natural NLL on the catalog. -/
def excessRisk : ℝ := ∑ x, ∑ c, I.w x c * P04.finiteKL (I.p x c) (Ch5.softmax (I.logits x c))

/-- `H = [a_x]_x Q`: the centered table of representations. -/
def H : Matrix (Fin m) X ℝ := Matrix.of fun i x => I.a x i - (∑ y, I.a y i) / Fintype.card X

/-- `O`: the vertical stacking of the reading matrices, centered over the vocabulary. -/
def reader : Matrix (C × Word) (Fin m) ℝ :=
  Matrix.of fun q i => I.O q.1 q.2 i - (∑ k, I.O q.1 k i) / Fintype.card Word

/-- `F`: the table of the logits centered over the vocabulary. -/
def centeredLogits : Matrix (C × Word) X ℝ :=
  Matrix.of fun q x => I.logits x q.1 q.2 - (∑ k, I.logits x q.1 k) / Fintype.card Word

/-- `F_*`: the table of the target centered logits. -/
def targetLogits : Matrix (C × Word) X ℝ := Matrix.of fun q x => Ch5.centeredLog (I.p x q.1) q.2

/-- `M Q`: the centering of a table over the prefixes. -/
def center (M : Matrix (C × Word) X ℝ) : Matrix (C × Word) X ℝ :=
  Matrix.of fun q x => M q x - (∑ y, M q y) / Fintype.card X

/-- `T = F Q`. -/
def T : Matrix (C × Word) X ℝ := center I.centeredLogits

/-- `T_* = F_* Q`: the independent language table. -/
def Tstar : Matrix (C × Word) X ℝ := center I.targetLogits

end AffineInterface

/-! ### The interface of Propositions 633-635 -/

/-- The data of Propositions 633-635: the class `s x` of a prefix, the weights `ω x` of the prefixes, the
weights `ν s c` of the contexts of a class (`v_{s,c}` in the paper), the weights `w x c` of the actual uses, the
common target laws `p s c` of a class, the actual representations `a θ x`, the actual reader `reader θ c` with
values in the logits, and the remaining part `rest` of the risk. -/
structure ClassInterface (Θ E X C S Word : Type*) [Fintype Word] where
  s : X → S
  ω : X → ℝ
  ω_pos : ∀ x, 0 < ω x
  ν : S → C → ℝ
  ν_pos : ∀ s c, 0 < ν s c
  w : X → C → ℝ
  w_pos : ∀ x c, 0 < w x c
  p : S → C → Word → ℝ
  p_nonneg : ∀ s c k, 0 ≤ p s c k
  p_sum : ∀ s c, ∑ k, p s c k = 1
  a : Θ → X → E
  reader : Θ → C → E → EuclideanSpace ℝ Word
  rest : Θ → ℝ

namespace ClassInterface
variable {Θ E X C S Word : Type*} [Fintype Word]

/-- The logits of the use `(x, c)`. -/
def logits (I : ClassInterface Θ E X C S Word) (θ : Θ) (x : X) (c : C) : EuclideanSpace ℝ Word :=
  I.reader θ c (I.a θ x)

/-- `q_c - p_{s,c}`: the error of the prediction at the representation `y`. -/
def gap (I : ClassInterface Θ E X C S Word) (θ : Θ) (x : X) (c : C) (y : E) : EuclideanSpace ℝ Word :=
  (WithLp.equiv 2 (Word → ℝ)).symm fun k => Ch5.softmax (I.reader θ c y) k - I.p (I.s x) c k

variable [Fintype X]

/-- The risk: the natural NLL of the uses and the remaining part. -/
def risk [Fintype C] (I : ClassInterface Θ E X C S Word) (θ : Θ) : ℝ :=
  (∑ x, ∑ c, I.w x c * -∑ k, I.p (I.s x) c k * Real.log (Ch5.softmax (I.logits θ x c) k)) + I.rest θ

variable [DecidableEq S] [NormedAddCommGroup E] [NormedSpace ℝ E] (I : ClassInterface Θ E X C S Word)

/-- The weight of a class. -/
def classWeight (c : S) : ℝ := ∑ x ∈ univ.filter (fun x => I.s x = c), I.ω x

/-- `ā_s`: the weighted average of the representations of a class. -/
def mean (θ : Θ) (c : S) : E :=
  (I.classWeight c)⁻¹ • ∑ x ∈ univ.filter (fun x => I.s x = c), I.ω x • I.a θ x

/-- `v_x = a_x - ā_{s(x)}`. -/
def dev (θ : Θ) (x : X) : E := I.a θ x - I.mean θ (I.s x)

/-- The segment from the average of the class to the representation. -/
def segment (θ : Θ) (x : X) (t : ℝ) : E := I.mean θ (I.s x) + t • I.dev θ x

/-- `V = ∑_{x,c} W_xc ‖O_c v_x‖²`: the variability visible to the affine reader `O`. -/
def variability [Fintype C] (θ : Θ) (W : X → C → ℝ) (O : C → E →L[ℝ] EuclideanSpace ℝ Word) : ℝ :=
  ∑ x, ∑ c, W x c * ‖O c (I.dev θ x)‖ ^ 2

variable [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]

/-- The change `u` of the parameters realizes the correction `δa_x = -v_x` and preserves the remaining
functions: the readers and the remaining part of the risk do not change along it. -/
structure Realizes (θ u : Θ) : Prop where
  state : ∀ x, DifferentiableAt ℝ (fun θ => I.a θ x) θ ∧ fderiv ℝ (fun θ => I.a θ x) θ u = -I.dev θ x
  readers : ∀ x c, DifferentiableAt ℝ (fun q : Θ × E => I.reader q.1 c q.2) (θ, I.a θ x) ∧
    fderiv ℝ (fun q : Θ × E => I.reader q.1 c q.2) (θ, I.a θ x) (u, 0) = 0
  remaining : DifferentiableAt ℝ I.rest θ ∧ fderiv ℝ I.rest θ u = 0

/-- The conditions of Proposition 633 at one configuration: the shared reader is affine with the matrices
`O c`, centered over the vocabulary; `μ` is a lower curvature of the softmax on the segments from the averages
of the classes; `u` realizes the correction. -/
structure AccessibleAffine (θ u : Θ) (O : C → E →L[ℝ] EuclideanSpace ℝ Word) (μ : ℝ) : Prop where
  affine : ∃ b : C → EuclideanSpace ℝ Word, ∀ c y, I.reader θ c y = b c + O c y
  centered : ∀ c y, ∑ k, (O c y) k = 0
  curvature : ∀ x c, Ch5.HessianBound μ (fun k => I.reader θ c (I.mean θ (I.s x)) k)
    fun k => I.reader θ c (I.a θ x) k
  realizes : I.Realizes θ u

end ClassInterface

/-- A table as an operator from the functions of the prefix. -/
def matOp {J X : Type*} [Fintype J] [Fintype X] (M : Matrix J X ℝ) :
    EuclideanSpace ℝ X →L[ℝ] EuclideanSpace ℝ J := LinearMap.toContinuousLinearMap (Ch5.matLin (asVector M))

end
end LTIntRelease.LTInt.Ch6
