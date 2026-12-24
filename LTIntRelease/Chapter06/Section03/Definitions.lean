/- Chapter 6, Section 6.3 of the paper: "Gradient Contribution and the Value of the Lower Unit".
Definitions 585, 587, 588, 593 and the tables of Theorem 598, Propositions 599, 600 and Theorem 601.
The statements are in `Section03.lean`. -/
import LTIntRelease.Chapter06.Section02.Lemmas
import LTIntRelease.Chapter05.Section06.Definitions

namespace LTIntRelease.LTInt.Ch6
open scoped InnerProductSpace
open Finset
noncomputable section

/-! ### Definition 585. Labeled sample -/

/-- Definition 585. A labeled sample: a nonempty set `Z` of prefixes and a map `σ` onto a finite set of
values. For Definition 583 the set is `X` and the map is the value `S` of the lower unit. -/
structure LabeledSample (Ξ S : Type*) where
  Z : Finset Ξ
  nonempty : Z.Nonempty
  σ : Ξ → S
  onto : ∀ s, ∃ ξ ∈ Z, σ ξ = s

namespace LabeledSample
variable {Ξ Word S : Type*} [Fintype Ξ] [Fintype Word] [Fintype S] [DecidableEq S]
  (z : LabeledSample Ξ S) (c : Corpus Ξ Word) {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The prefixes of the sample with the value `s`. -/
def cls (s : S) : Finset Ξ := z.Z.filter fun ξ => z.σ ξ = s

/-- `P_Z(s)`: the mass of the class. -/
def classMass (s : S) : ℝ := ∑ ξ ∈ z.cls s, c.P ξ

/-- `P(Z)`: the mass of the sample. -/
def mass : ℝ := ∑ s, z.classMass c s

/-- `π_Z(s) = P_Z(s) / P(Z)`: the class share. -/
def share (s : S) : ℝ := z.classMass c s / z.mass c

/-- `𝔼_Z[f | σ = s]`: the class average. -/
def classAvg (f : Ξ → E) (s : S) : E := (z.classMass c s)⁻¹ • ∑ ξ ∈ z.cls s, c.P ξ • f ξ

/-- `𝔼_Z f`: the sample average. -/
def avg (f : Ξ → E) : E := (z.mass c)⁻¹ • ∑ ξ ∈ z.Z, c.P ξ • f ξ

/-- `G_σ(s)`: the total sensitivity of the class. -/
def classSensitivity (δ : Ξ → E) (s : S) : E := ∑ ξ ∈ z.cls s, δ ξ

end LabeledSample

/-- `d(ξ) = δ(ξ) / P(ξ)`: the sensitivity per repetition. -/
def perRepetition {Ξ Word E : Type*} [Fintype Ξ] [Fintype Word] (c : Corpus Ξ Word) [AddCommGroup E]
    [Module ℝ E] (δ : Ξ → E) (ξ : Ξ) : E := (c.P ξ)⁻¹ • δ ξ

/-! ### Definitions 587 and 588 -/

namespace Element
variable {Ξ Word : Type*} [Fintype Ξ] [Fintype Word] {c : Corpus Ξ Word} {V W : Type*}
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] {U I J : Type*} [Fintype I] [Fintype J] {H : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] (e : Element c V W U I J H)

/-- The feature `a_e(ξ)` at the current parameters. -/
def feature (ϑ : V) (ω : W) (ξ : Ξ) : EuclideanSpace ℝ J := e.a ω (e.u ϑ ξ)

/-- The derivative `ȧ_e(ξ)` of the feature with respect to the setting. -/
def featureDeriv (ϑ : V) (ω : W) (ξ : Ξ) : W →L[ℝ] EuclideanSpace ℝ J :=
  fderiv ℝ (fun ω => e.a ω (e.u ϑ ξ)) ω

/-- Definition 587. The element reads the unit: on the sample its feature is a function `α` of the
value. -/
def Reads {S : Type*} (z : LabeledSample Ξ S) (ϑ : V) (ω : W) (α : S → EuclideanSpace ℝ J) : Prop :=
  ∀ ξ ∈ z.Z, e.feature ϑ ω ξ = α (z.σ ξ)

variable [CompleteSpace H] [DecidableEq Ξ]

/-- Definition 588: `F_Z^A(e) = ∑_{ξ ∈ Z} δ(ξ) a_e(ξ)ᵀ`. -/
def contribMatrix (Z : Finset Ξ) (ϑ : V) (A : EuclideanSpace ℝ (I × J)) (ω : W) :
    EuclideanSpace ℝ (I × J) := ∑ ξ ∈ Z, outer (e.δ ϑ A ω ξ) (e.feature ϑ ω ξ)

/-- Definition 588: `F_Z^ω(e) = ∑_{ξ ∈ Z} ȧ_e(ξ)ᵀ Aᵀ δ(ξ)`. -/
def contribSetting [CompleteSpace W] (Z : Finset Ξ) (ϑ : V) (A : EuclideanSpace ℝ (I × J)) (ω : W) :
    W := ∑ ξ ∈ Z, ContinuousLinearMap.adjoint (e.featureDeriv ϑ ω ξ) (actT A (e.δ ϑ A ω ξ))

end Element

/-- Correlation immunity with respect to a group of roles `κ` (Definition 207): the conditional mean of
every function of the value given the group equals its mean. -/
def CorrelationImmune {Ξ Word S K : Type*} [Fintype Ξ] [Fintype Word] [Fintype S] [DecidableEq S]
    [DecidableEq K] (z : LabeledSample Ξ S) (c : Corpus Ξ Word) (κ : Ξ → K) : Prop :=
  ∀ (φ : S → ℝ) (k : K), ∑ ξ ∈ z.Z.filter (fun ξ => κ ξ = k), c.P ξ * φ (z.σ ξ) =
    (∑ ξ ∈ z.Z.filter (fun ξ => κ ξ = k), c.P ξ) * ∑ s, z.share c s * φ s

/-! ### Definition 593. Two-factor interface -/

/-- The table of a matrix as a vector, with the Frobenius scalar product. -/
def asVector {I J : Type*} [Fintype I] [Fintype J] (T : Matrix I J ℝ) : EuclideanSpace ℝ (I × J) :=
  (WithLp.equiv 2 (I × J → ℝ)).symm fun p => T p.1 p.2

/-- The matrix of a vector of entries. -/
def asMatrix {I J : Type*} [Fintype I] [Fintype J] (A : EuclideanSpace ℝ (I × J)) : Matrix I J ℝ :=
  Matrix.of fun i j => A (i, j)

/-- Definition 593: the coordinate `j` of the interface with the reading factor `O` and the generating
factor `V` is free. -/
def FreeCoordinate {I J M : Type*} (O : Matrix I M ℝ) (V : Matrix M J ℝ) (j : M) : Prop :=
  (∀ i, O i j = 0) ∧ ∀ l, V j l = 0

/-! ### The natural rows and their logits (Theorem 598, Propositions 599 and 600, Theorem 601) -/

/-- The natural rows with their weights and target laws. -/
structure NaturalRows (ι Word : Type*) [Fintype Word] where
  w : ι → ℝ
  w_pos : ∀ x, 0 < w x
  p : ι → Word → ℝ
  p_nonneg : ∀ x v, 0 ≤ p x v
  p_sum : ∀ x, ∑ v, p x v = 1

namespace NaturalRows
variable {ι Word : Type*} [Fintype ι] [DecidableEq ι] [Fintype Word] (N : NaturalRows ι Word)

/-- The natural NLL of the rows `Z` at the logits `l`. -/
def nll (Z : Finset ι) (l : ι → Word → ℝ) : ℝ :=
  ∑ x ∈ Z, N.w x * -∑ v, N.p x v * Real.log (Ch5.softmax (l x) v)

/-- `ℒ_Z`: the excess of the natural NLL on the rows `Z`. -/
def excess (Z : Finset ι) (l : ι → Word → ℝ) : ℝ :=
  ∑ x ∈ Z, N.w x * P04.finiteKL (N.p x) (Ch5.softmax (l x))

/-- The table `(√w_x ℓ_x)` of the weighted logits. -/
def weighted (l : ι → Word → ℝ) : EuclideanSpace ℝ (ι × Word) :=
  (WithLp.equiv 2 (ι × Word → ℝ)).symm fun q => Real.sqrt (N.w q.1) * l q.1 q.2

/-- The table `(√w_x f_x)` on the rows `Z`, zero outside them. -/
def mask (Z : Finset ι) (f : ι → Word → ℝ) : EuclideanSpace ℝ (ι × Word) :=
  (WithLp.equiv 2 (ι × Word → ℝ)).symm fun q =>
    if q.1 ∈ Z then Real.sqrt (N.w q.1) * f q.1 q.2 else 0

/-- The weighted probabilistic residual `(√w_x (q_x - p_x))` of the rows `Z`; the full residual `z` is
the residual of all rows. -/
def residual (Z : Finset ι) (l : ι → Word → ℝ) : EuclideanSpace ℝ (ι × Word) :=
  N.mask Z fun x v => Ch5.softmax (l x) v - N.p x v

/-- `d`: the correction to the centered target logits on the rows `Z`, zero outside them. -/
def correction (Z : Finset ι) (l : ι → Word → ℝ) : EuclideanSpace ℝ (ι × Word) :=
  N.mask Z fun x v => Ch5.centeredLog (N.p x) v - l x v

variable {S : Type*} [DecidableEq S]

/-- The weighted average of a table over the rows of `Z` with the class `c`. -/
def rowMean {F : Type*} (Z : Finset ι) (s : ι → S) (l : ι → F → ℝ) (c : S) (v : F) : ℝ :=
  (∑ x ∈ Z.filter (fun x => s x = c), N.w x * l x v) / ∑ x ∈ Z.filter (fun x => s x = c), N.w x

/-- The table `(√w_x v_x)` of the deviations `v_x = ℓ_x - ℓ̄_{s(x)}` on `Z`, zero outside `Z`. -/
def deviation (Z : Finset ι) (s : ι → S) (l : ι → Word → ℝ) : EuclideanSpace ℝ (ι × Word) :=
  N.mask Z fun x v => l x v - N.rowMean Z s l (s x) v

/-- `V_ℓ = ∑ w_x ‖ℓ_x - ℓ̄_{s(x)}‖²` over the rows `Z`. For the logits it is the functional variability of
the logits, and for the predictions it is the natural functional variability `V_N`. -/
def variability (Z : Finset ι) (s : ι → S) (l : ι → Word → ℝ) : ℝ :=
  ∑ x ∈ Z, N.w x * ∑ v, (l x v - N.rowMean Z s l (s x) v) ^ 2

/-- The natural risk of all rows as a function of the parameters. -/
def risk {Θ : Type*} (l : Θ → ι → Word → ℝ) (θ : Θ) : ℝ := N.nll univ (l θ)

/-- The affine reader `ℓ_x = W a_x + b`. -/
def readerLogits {J : Type*} [Fintype J] (a : ι → J → ℝ) (b : Word → ℝ)
    (W : EuclideanSpace ℝ (Word × J)) (x : ι) (v : Word) : ℝ := ∑ j, W (v, j) * a x j + b v

/-- `X = (√w_x (a_x - ā_{s(x)}))_x`: the table of the within-class differences of the inputs. -/
def differences {J : Type*} (Z : Finset ι) (s : ι → S) (a : ι → J → ℝ) : Matrix J ι ℝ :=
  Matrix.of fun j x => if x ∈ Z then Real.sqrt (N.w x) * (a x j - N.rowMean Z s a (s x) j) else 0

end NaturalRows

end
end LTIntRelease.LTInt.Ch6
