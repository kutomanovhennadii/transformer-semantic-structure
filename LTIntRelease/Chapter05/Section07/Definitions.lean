/- Definitions of Section 5.7 of the paper and the named hypotheses of Theorems 521 and 523. -/
import LTIntRelease.Chapter05.Section05.Definitions
import LTIntRelease.Chapter05.Section06.Operators
import LTIntRelease.Chapter06.Core.OptimalSubstitution

namespace LTIntRelease.LTInt.Ch5
open Finset P04 Support
noncomputable section
universe u

/-! ### Definitions 517 and 518. The reading matrix and the two metrics -/

/-- Definition 517. The block `b` of the parameters of the reading: the scales `γ` of the
normalization and the free output matrix `U` (rows indexed by the vocabulary `V`). -/
abbrev ReadBlock (d : ℕ) (V : Type*) := (Fin d → ℝ) × (V → Fin d → ℝ)

/-- Definition 517. `W`: the product of the scales and the output matrix after the projection `P`
onto the contrasts of the vocabulary. -/
def readMatrix {d : ℕ} {V κ : Type*} [Fintype V] [DecidableEq V] [Fintype κ]
    (P : Matrix κ V ℝ) (b : ReadBlock d V) : Matrix κ (Fin d) ℝ :=
  P * Matrix.of b.2 * Matrix.diagonal b.1

/-- Definition 518. `G_A = J^* J`: the metric of the representation, in a basis of the space `U_1`
of functions of the prefix, where `J` is the matrix of the operator of the complete state. -/
def metricA {d r : ℕ} (J : Matrix (Fin d) (Fin r) ℝ) : Matrix (Fin r) (Fin r) ℝ :=
  J.transpose * J

/-- Definition 518. `G_B = T^* (W W^*)^+ T`: the metric of the reading, where `T` is the matrix of
the target operator. -/
def metricB {d r : ℕ} {κ : Type*} [Fintype κ] (T : Matrix κ (Fin r) ℝ)
    (W : Matrix κ (Fin d) ℝ) : Matrix (Fin r) (Fin r) ℝ :=
  T.transpose * pinv (W * W.transpose) * T

/-- Definition 518. The coordinates of a symmetric matrix of order `r` in the space of dimension
`s = r (r + 1) / 2` of symmetric matrices: the entries on the unordered pairs. -/
def symCoords {r : ℕ} (M : Matrix (Fin r) (Fin r) ℝ) : Sym2 (Fin r) → ℝ :=
  fun σ => Sym2.lift ⟨fun i k => (M i k + M k i) / 2, fun i k => by
    show (M i k + M k i) / 2 = (M k i + M i k) / 2
    rw [add_comm]⟩ σ

section Model
open MeasureTheory InformationTheory

/-! ### The model of Definitions 517 and 518 over a parameter space -/

/-- Definitions 517 and 518. The last normalization and the reading of the output over a parameter space `Θ`:
a finite set `Ξ` of prefixes with the diagnostic law `law` and the training law `train` that covers it with the
weight `ω`, positive target laws `p`, an orthonormal basis `f` of the space `U_1` of centered functions of the
prefix, the input `x θ ξ` of the normalization and the block `b θ` of the reading. In the paper `θ = (a, b)`,
`x` depends on `a` and the block of the reading on `b`; the results hold for any continuous dependence. -/
structure MetricModel (Ξ A Θ : Type*) [Fintype Ξ] [Fintype A] [TopologicalSpace Θ] (d r : ℕ) where
  law : FinWeight Ξ
  train : FinWeight Ξ
  ω : ℝ
  ω_pos : 0 < ω
  dom : ∀ ξ, ω * law.mass ξ ≤ train.mass ξ
  p : Ξ → A → ℝ
  p_pos : ∀ ξ a, 0 < p ξ a
  p_sum : ∀ ξ, ∑ a, p ξ a = 1
  f : Fin r → Ξ → ℝ
  f_mean : ∀ i, ∑ ξ, law.mass ξ * f i ξ = 0
  f_orth : ∀ i j, ∑ ξ, law.mass ξ * (f i ξ * f j ξ) = if i = j then 1 else 0
  ε : ℝ
  ε_pos : 0 < ε
  x : Θ → Ξ → Fin d → ℝ
  x_cont : ∀ ξ k, Continuous fun θ => x θ ξ k
  b : Θ → ReadBlock d A
  b_cont : Continuous b

/-- The projection onto the contrasts of the vocabulary. -/
def centerMat (A : Type*) [Fintype A] [DecidableEq A] : Matrix A A ℝ :=
  Matrix.of fun a a' => (if a = a' then 1 else 0) - 1 / (Fintype.card A : ℝ)

/-- The sum of the squares of the entries. -/
def sqSum {m n : Type*} [Fintype m] [Fintype n] (M : Matrix m n ℝ) : ℝ := ∑ i, ∑ j, M i j ^ 2

namespace MetricModel
variable {Ξ A Θ : Type*} [Fintype Ξ] [Fintype A] [DecidableEq A] [TopologicalSpace Θ] {d r : ℕ}
  (M : MetricModel Ξ A Θ d r)

/-- Definition 517: the last complete state `z = N(x)`, `N(x) = x / √(ε + ‖x‖²/d)`. -/
def z (θ : Θ) (ξ : Ξ) (k : Fin d) : ℝ := M.x θ ξ k / Real.sqrt (M.ε + (∑ j, M.x θ ξ j ^ 2) / d)

/-- The logits: the scales of the normalization and the free output matrix applied to the state. -/
def logits (θ : Θ) (ξ : Ξ) (a : A) : ℝ := ∑ k, (M.b θ).2 a k * (M.b θ).1 k * M.z θ ξ k

/-- Definition 517: the reading matrix `W` after the projection onto the contrasts. -/
def W (θ : Θ) : Matrix A (Fin d) ℝ := readMatrix (centerMat A) (M.b θ)

/-- Definition 518: the matrix of the target operator `T f = E[f P_E log p]`. -/
def T : Matrix A (Fin r) ℝ := Matrix.of fun a i => ∑ ξ, M.law.mass ξ * (M.f i ξ * centeredLog (M.p ξ) a)

/-- Definition 518: the matrix of the operator of the complete state `J f = E[f z]`. -/
def J (θ : Θ) : Matrix (Fin d) (Fin r) ℝ := Matrix.of fun k i => ∑ ξ, M.law.mass ξ * (M.f i ξ * M.z θ ξ k)

/-- The excess risk `E D(p ‖ q)` on the training law. -/
def R (θ : Θ) : ℝ := ∑ ξ, M.train.mass ξ * finiteKL (M.p ξ) (softmax (M.logits θ ξ))

/-- Definition 518: the metric of the representation. -/
def GA (θ : Θ) : Matrix (Fin r) (Fin r) ℝ := metricA (M.J θ)

/-- Definition 518: the metric of the reading. -/
def GB (θ : Θ) : Matrix (Fin r) (Fin r) ℝ := metricB M.T (M.W θ)

end MetricModel

/-- The Euclidean space of dimension `s = r (r + 1) / 2` of the coordinates of the symmetric matrices. A linear
change of the coordinates multiplies the densities by a constant and shifts the entropies by a constant. -/
abbrev SymSpace (r : ℕ) := EuclideanSpace ℝ (Sym2 (Fin r))

/-- The point of `SymSpace r` with the coordinates of a symmetric matrix. -/
def symVec {r : ℕ} (M : Matrix (Fin r) (Fin r) ℝ) : SymSpace r :=
  (WithLp.equiv 2 (Sym2 (Fin r) → ℝ)).symm (symCoords M)

/-- Theorem 521: the information about the metric `C = D(P_{XY} ‖ P_X ⊗ ν)`. -/
def metricInfo {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S] (P : Measure Ω) (X Y : Ω → S)
    (ν : Measure S) : ENNReal :=
  klDiv (P.map fun ω => (X ω, Y ω)) ((P.map X).prod ν)

/-- The mutual information `I(X; Y) = D(P_{XY} ‖ P_X ⊗ P_Y)`. -/
def mutualInfoOf {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S] (P : Measure Ω) (X Y : Ω → S) :
    ENNReal :=
  klDiv (P.map fun ω => (X ω, Y ω)) ((P.map X).prod (P.map Y))

/-- The chain rule for the relative entropy with a product reference law (Cover and Thomas, Elements of
Information Theory, 2nd ed., Thm. 2.5.3): `D(ρ ‖ ρ_1 ⊗ ν) = D(ρ ‖ ρ_1 ⊗ ρ_2) + D(ρ_2 ‖ ν)`. Mathlib of this
version does not contain it; it enters Theorems 521 and 523 as a hypothesis. -/
def RelativeEntropyChain (S : Type*) [MeasurableSpace S] : Prop :=
  ∀ (ρ : Measure (S × S)) (ν : Measure S) [IsProbabilityMeasure ρ] [IsProbabilityMeasure ν],
    klDiv ρ (ρ.fst.prod ν) = klDiv ρ (ρ.fst.prod ρ.snd) + klDiv ρ.snd ν

end Model

/-! ### Theorem 523. The gradient flow -/

section Flow
variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The Łojasiewicz gradient inequality for real analytic functions (Łojasiewicz 1965; Absil, Mahony and
Andrews, SIAM J. Optim. 16 (2005), Lemma 2.1): near every point `‖∇f(y)‖ ≥ c |f(y) - f(x)|^η` with `c > 0`
and `η ∈ [1/2, 1)`. Mathlib does not contain it; it enters Theorem 523 as a hypothesis. -/
def LojasiewiczGradient : Prop :=
  ∀ (f : E → ℝ) (x : E), AnalyticAt ℝ f x → ∃ c > 0, ∃ η ∈ Set.Ico (1 / 2 : ℝ) 1,
    ∀ᶠ y in nhds x, c * |f y - f x| ^ η ≤ ‖gradient f y‖

variable {E}

/-- A trajectory of the Euclidean gradient flow `θ' = -∇f(θ)` on `[0, ∞)`. -/
def IsGradientFlow (f : E → ℝ) (γ : ℝ → E) : Prop :=
  ∀ t, 0 ≤ t → HasDerivWithinAt γ (-gradient f (γ t)) (Set.Ici 0) t

end Flow

/-! ### The tables of a common affine reading -/

/-- One complete centered affine reading `ℓ = W a + b` on the natural rows and on the trials of a
catalog. `a x` are the data of the natural row `x`, `aH h` are the data of the history `h` and
`base h` is the natural support `h⁰` of `h` with the same target law. -/
structure AffineTables where
  Row : Type u
  [rowFintype : Fintype Row]
  [rowDecidable : DecidableEq Row]
  Hist : Type u
  [histFintype : Fintype Hist]
  [histDecidable : DecidableEq Hist]
  Feature : Type u
  [featureFintype : Fintype Feature]
  [featureDecidable : DecidableEq Feature]
  A : Type u
  [outputFintype : Fintype A]
  [outputNonempty : Nonempty A]
  a : Row → Feature → ℝ
  aH : Hist → Feature → ℝ
  /-- the natural weights and the weights of the trials. -/
  w : Row → ℝ
  w_pos : ∀ x, 0 < w x
  μ : Hist → ℝ
  μ_nonneg : ∀ h, 0 ≤ μ h
  base : Hist → Row
  W : Matrix A Feature ℝ
  b : A → ℝ
  W_centered : ∀ f, ∑ α, W α f = 0
  b_centered : ∑ α, b α = 0
  /-- the true law of a natural row. -/
  p : Row → A → ℝ
  p_nonneg : ∀ x α, 0 ≤ p x α
  p_sum : ∀ x, ∑ α, p x α = 1
  /-- a sufficient semantic label: the true law depends only on its value. -/
  Label : Type u
  [labelDecidable : DecidableEq Label]
  s : Row → Label
  sufficient : ∀ x x', s x = s x' → p x = p x'

attribute [instance] AffineTables.rowFintype AffineTables.rowDecidable
  AffineTables.histFintype AffineTables.histDecidable AffineTables.featureFintype
  AffineTables.featureDecidable AffineTables.outputFintype AffineTables.outputNonempty
  AffineTables.labelDecidable

namespace AffineTables
variable (T : AffineTables.{u})

/-- `ℓ = W a + b`. -/
def logits (y : T.Feature → ℝ) (α : T.A) : ℝ := T.W.mulVec y α + T.b α

/-- `m_{s(x)}`: the natural conditional mean of the data for the label of `x`. -/
def mean (x : T.Row) (f : T.Feature) : ℝ :=
  (∑ x' ∈ univ.filter (fun x' => T.s x' = T.s x), T.w x' * T.a x' f) /
    ∑ x' ∈ univ.filter (fun x' => T.s x' = T.s x), T.w x'

/-- `X = (√w_x (a_x - m_{s(x)}))_x`: the natural table of intraclass differences. -/
def X : Matrix T.Feature T.Row ℝ :=
  Matrix.of (fun f x => Real.sqrt (T.w x) * (T.a x f - T.mean x f))

/-- `D = (√μ_h (a_h - a_{h⁰}))_h`: the table of mixed contrasts. -/
def D : Matrix T.Feature T.Hist ℝ :=
  Matrix.of (fun f h => Real.sqrt (T.μ h) * (T.aH h f - T.a (T.base h) f))

/-- `H = (√w_x a_x)_x`: the natural table. -/
def H : Matrix T.Feature T.Row ℝ := Matrix.of (fun f x => Real.sqrt (T.w x) * T.a x f)

/-- `B_act`: the weighted sum of squares of the differences of the probabilistic responses of `h`
and `h⁰`. -/
def Bact : ℝ := ∑ h, T.μ h * ∑ α,
  (softmax (T.logits (T.aH h)) α - softmax (T.logits (T.a (T.base h))) α) ^ 2

/-- `L_N`: the natural excess risk. -/
def LN : ℝ := ∑ x, T.w x * finiteKL (T.p x) (softmax (T.logits (T.a x)))

/-- `L* = (√w_x ℓ*_x)_x`, where `ℓ*_x` are the independently defined centered logarithms of the
true laws. -/
def Lstar : Matrix T.A T.Row ℝ :=
  Matrix.of (fun α x => Real.sqrt (T.w x) * centeredLog (T.p x) α)

end AffineTables

/-! ### Proposition 527. Moments of the read contributions -/

section Moments
open MeasureTheory
open scoped InnerProductSpace
variable {Ω : Type*} [MeasurableSpace Ω] {κ : Type*} [Fintype κ]

/-- Proposition 527. The mean `x_s` of a read contribution. -/
def contribMean (μ : Measure Ω) (X : Ω → EuclideanSpace ℝ κ) : EuclideanSpace ℝ κ :=
  ∫ ω, X ω ∂μ

/-- Proposition 527. The variance `V_X(s)` of a read contribution. -/
def contribVar (μ : Measure Ω) (X : Ω → EuclideanSpace ℝ κ) : ℝ :=
  ∫ ω, ‖X ω - contribMean μ X‖ ^ 2 ∂μ

/-- Proposition 527. The covariance `C_s = E ⟨X - x_s, Z - z_s⟩` of two read contributions. -/
def contribCov (μ : Measure Ω) (X Z : Ω → EuclideanSpace ℝ κ) : ℝ :=
  ∫ ω, (⟪X ω - contribMean μ X, Z ω - contribMean μ Z⟫_ℝ) ∂μ

/-- Proposition 527. The mean square of the error of the response `X + Z + b₀` against the target
`ℓ`. -/
def responseError (μ : Measure Ω) (X Z : Ω → EuclideanSpace ℝ κ) (b₀ ℓ : EuclideanSpace ℝ κ) : ℝ :=
  ∫ ω, ‖X ω + Z ω + b₀ - ℓ‖ ^ 2 ∂μ

end Moments

/-! ### Proposition 528. Donors and remainders -/

section Donor

/-- Proposition 528. The logits `ℓ(a, b) = W_A a + W_B b + b₀` of an affine reader. -/
def affineReader {A Fa Fb : Type*} [Fintype A] [Fintype Fa] [Fintype Fb]
    (WA : Matrix A Fa ℝ) (WB : Matrix A Fb ℝ) (b₀ : A → ℝ) (a : Fa → ℝ) (b : Fb → ℝ) : A → ℝ :=
  WA.mulVec a + WB.mulVec b + b₀

/-- Proposition 528. The read values `W_B b` in the Euclidean space of the logits. -/
def readVec {A Fb : Type*} [Fintype A] [Fintype Fb] (WB : Matrix A Fb ℝ) (b : Fb → ℝ) :
    EuclideanSpace ℝ A :=
  (WithLp.equiv 2 (A → ℝ)).symm (WB.mulVec b)

open Classical in
/-- Proposition 528. The quadratic transport distance `W₂²` between the images `e_* q` and `e_* r`
of two finite laws under a map `e` into a metric space: the infimum of the squared cost over the
finite couplings of the two images, which live on the finite set `range e`. -/
def pushforwardW2Sq {D E : Type*} [Fintype D] [PseudoMetricSpace E] (q r : D → ℝ) (e : D → E) :
    ℝ :=
  letI : Fintype (Set.range e) := Fintype.ofFinite _
  P05.finiteW2Sq (fun v : Set.range e => ∑ d, if e d = v then q d else 0)
    (fun v : Set.range e => ∑ d, if e d = v then r d else 0) (fun v => (v : E))

/-- Proposition 528. The data of an affine reader over natural rows and a catalog of remainders:
the natural rows with the data `a_x`, `b_x` of the two groups, their weights `w` and true laws `p`,
the remainders `b` of the catalog and the affine reader. -/
structure DonorSetting where
  Row : Type
  [rowFintype : Fintype Row]
  Rem : Type
  [remFintype : Fintype Rem]
  A : Type
  [aFintype : Fintype A]
  [aNonempty : Nonempty A]
  Fa : Type
  [faFintype : Fintype Fa]
  Fb : Type
  [fbFintype : Fintype Fb]
  /-- the data `a_x` of the group `A` in the natural row `x`. -/
  aRow : Row → Fa → ℝ
  /-- the data `b_x` of the group `B` in the natural row `x`. -/
  bRow : Row → Fb → ℝ
  /-- the data of the group `B` of the remainders of the catalog. -/
  bRem : Rem → Fb → ℝ
  WA : Matrix A Fa ℝ
  WB : Matrix A Fb ℝ
  b₀ : A → ℝ
  /-- the weights of the natural rows. -/
  w : Row → ℝ
  w_nonneg : ∀ x, 0 ≤ w x
  /-- the true law of the natural row `x`, which is also the target of every mixed input
  `(a_x, b)` with the donor row `x`. -/
  p : Row → A → ℝ
  p_nonneg : ∀ x α, 0 ≤ p x α
  p_sum : ∀ x, ∑ α, p x α = 1

attribute [instance] DonorSetting.rowFintype DonorSetting.remFintype DonorSetting.aFintype
  DonorSetting.aNonempty DonorSetting.faFintype DonorSetting.fbFintype

namespace DonorSetting
variable (S : DonorSetting)

/-- Proposition 528. `L_N`: the natural excess risk. -/
def LN : ℝ := ∑ x, S.w x * finiteKL (S.p x) (softmax (affineReader S.WA S.WB S.b₀ (S.aRow x) (S.bRow x)))

/-- Proposition 528. `D_mix^prob`: the mean over the protocol `lam` of the squared deviation of the
probabilities on the mixed input `(a_x, b_r)` from the target law of the donor row `x`. -/
def mixDev (lam : S.Row → S.Rem → ℝ) : ℝ :=
  ∑ x, ∑ r, lam x r * ∑ α,
    (softmax (affineReader S.WA S.WB S.b₀ (S.aRow x) (S.bRem r)) α - S.p x α) ^ 2

/-- Proposition 528. `E_λ ‖W_B (B_r - B_d)‖²`: the mean over the protocol of the squared read
difference of the remainders. -/
def readDev (lam : S.Row → S.Rem → ℝ) : ℝ :=
  ∑ x, ∑ r, lam x r * ∑ α, (S.WB.mulVec (S.bRem r - S.bRow x) α) ^ 2

end DonorSetting

end Donor

end
end LTIntRelease.LTInt.Ch5
