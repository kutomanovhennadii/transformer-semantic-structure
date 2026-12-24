/- Chapter 4, Section 4.5 "Stability, Sensitivity, and Transport": definitions used by the numbered
results of the section. The statements are in `Section05.lean`.

Conventions. A label set `D` is a type, a signature or an observation on `D` is a map from `D`, and its
equality relation `E_f` is `eqRel f` of `Section01/Definitions.lean`. Vectors of a Hilbert space with
an orthonormal coordinate system are functions `n → ℝ`, a table of coordinates is a matrix, and a
matrix acts on Euclidean space by `mcl`. -/
import LTIntRelease.Chapter04.Section01.Definitions
import LTIntRelease.Support.Pseudoinverse
import Mathlib

namespace LTIntRelease.LTInt.Ch4
open Finset
open scoped Matrix
noncomputable section
universe u v w

/-! ### Definition 393. Observation gap and separability of response laws -/

section Gap

variable {Out : Type*} [Fintype Out]

/-- A law (a probability vector) on the finite set of outcomes `Out`. -/
def IsLaw (p : Out → ℝ) : Prop := (∀ y, 0 ≤ p y) ∧ ∑ y, p y = 1

/-- Definition 393. The Kullback-Leibler divergence `KL(p ‖ q)` of two laws on a finite set, with the
natural logarithm; it is `∞` when `q` vanishes at an outcome of positive mass of `p`. -/
def klDiv (p q : Out → ℝ) : ENNReal :=
  if ∀ y, q y = 0 → p y = 0 then ENNReal.ofReal (∑ y, p y * Real.log (p y / q y)) else ⊤

/-- Definition 393. The mean `r = (p + p') / 2` of two laws. -/
def mixLaw (p p' : Out → ℝ) : Out → ℝ := fun y => (p y + p' y) / 2

/-- Definition 393, item 2. The probabilistic gap
`κ = min_{s ≠ s'} max_c [KL(p_{s,c} ‖ r) + KL(p_{s',c} ‖ r)]` over the values `s, s'` of the signature
`P`, where `p s c` is the response law of the signature `s` in the context `c`. -/
def probGap {D S C : Type*} (P : D → S) (p : S → C → Out → ℝ) : ℝ :=
  sInf {t : ℝ | ∃ s s', s ∈ Set.range P ∧ s' ∈ Set.range P ∧ s ≠ s' ∧
    t = ⨆ c : C, (klDiv (p s c) (mixLaw (p s c) (p s' c)) +
      klDiv (p s' c) (mixLaw (p s c) (p s' c))).toReal}

end Gap

section Entropy

variable {D : Type*} [Fintype D]

open Classical in
/-- The mass `ν(f = z)` of the labels on which the observation `f` takes the value `z`. -/
def classMass {Z : Type*} (ν : D → ℝ) (f : D → Z) (z : Z) : ℝ :=
  ∑ d ∈ univ.filter (fun d => f d = z), ν d

open Classical in
/-- Theorem 394: the entropy `H(f) = Σ_z -ν(f=z) log ν(f=z)` (natural logarithm) of the distribution of
the values of the observation `f` under the measure `ν`. -/
def entropy {Z : Type*} (ν : D → ℝ) (f : D → Z) : ℝ :=
  ∑ z ∈ univ.image f, Real.negMulLog (classMass ν f z)

open Classical in
/-- Theorem 394: the conditional entropy `H(R | P) = Σ_s ν(P=s) H(R | P=s)`. -/
def condEntropy {Y S : Type*} (ν : D → ℝ) (R : D → Y) (P : D → S) : ℝ :=
  ∑ s ∈ univ.image P, classMass ν P s *
    ∑ y ∈ univ.image R, Real.negMulLog (classMass ν (fun d => (R d, P d)) (y, s) / classMass ν P s)

end Entropy

/-! ### Definition 396. Metric representation of a relative class -/

section Metric

variable {ι n : Type*} [Fintype ι] [Fintype n] [DecidableEq n]

/-- A matrix `P0` is the orthogonal projector onto its range (the denominator `D_0`). -/
def IsOrthProj (P0 : Matrix n n ℝ) : Prop := P0ᵀ = P0 ∧ P0 * P0 = P0

/-- Definition 396. The table of remainders `Y = X (id - P_{D_0})`. -/
def remainderTable (X : Matrix ι n ℝ) (P0 : Matrix n n ℝ) : Matrix ι n ℝ := X * (1 - P0)

/-- Definition 396. The relative space `B = row Y`, the span of the rows of `Y`. -/
def relativeSpace (Y : Matrix ι n ℝ) : Submodule ℝ (n → ℝ) := LinearMap.range Yᵀ.mulVecLin

/-- Definition 396. The projector `P_B = Y⁺ Y` onto the relative space. -/
def relativeProj (Y : Matrix ι n ℝ) : Matrix n n ℝ := Support.pinv Y * Y

end Metric

/-! ### Definition 398. Two-sided bound of the evaluation -/

section Evaluation

variable {H F : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- Definition 398. The evaluation `E` satisfies on the subspace `W` a two-sided bound with constant `η`. -/
def TwoSidedBound (E : H →ₗ[ℝ] F) (W : Submodule ℝ H) (η : ℝ) : Prop :=
  0 ≤ η ∧ η < 1 ∧ ∀ f ∈ W, (1 - η) * ‖f‖ ^ 2 ≤ ‖E f‖ ^ 2 ∧ ‖E f‖ ^ 2 ≤ (1 + η) * ‖f‖ ^ 2

/-- Definition 398. The ratio `𝓡(v) = dist(v, D_0 + K)² / dist(v, D_0)²`. -/
def distRatio (D0 K : Submodule ℝ H) (v : H) : ℝ :=
  Metric.infDist v ((D0 ⊔ K : Submodule ℝ H) : Set H) ^ 2 / Metric.infDist v (D0 : Set H) ^ 2

/-- Definition 398. The evaluated distance `inf_{u ∈ U} ‖E (v - u)‖` from `v` to the subspace `U`. -/
def evalDist (E : H →ₗ[ℝ] F) (U : Submodule ℝ H) (v : H) : ℝ := ⨅ u : U, ‖E (v - u)‖

/-- Definition 398. The evaluated version `𝓡̂(v)` of the ratio. -/
def evalRatio (E : H →ₗ[ℝ] F) (D0 K : Submodule ℝ H) (v : H) : ℝ :=
  evalDist E (D0 ⊔ K) v ^ 2 / evalDist E D0 v ^ 2

end Evaluation

/-! ### Definition 400. Form of functional sensitivity -/

section Sensitivity

variable {ι n o σ : Type*} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n] [Fintype o]
  [DecidableEq o] [Fintype σ]

/-- The action of a matrix on Euclidean space as a continuous linear map. -/
def mcl {a b : Type*} [Fintype a] [Fintype b] [DecidableEq b] (M : Matrix a b ℝ) :
    EuclideanSpace ℝ b →L[ℝ] EuclideanSpace ℝ a :=
  LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin M)

/-- The matrix `J = DF(x)` of the differential of `F` at `x`. -/
def jacobian (F : EuclideanSpace ℝ ι → EuclideanSpace ℝ o) (x : EuclideanSpace ℝ ι) :
    Matrix o ι ℝ :=
  Matrix.toEuclideanLin.symm (fderiv ℝ F x).toLinearMap

/-- Definition 400. The matrix of the response operator `L f = (√w_s G_s^{1/2} J_s X f)_s`. -/
def responseMat (w : σ → ℝ) (G : σ → Matrix o o ℝ) (hG : ∀ s, (G s).PosSemidef)
    (J : σ → Matrix o ι ℝ) (X : Matrix ι n ℝ) : Matrix (σ × o) n ℝ :=
  Matrix.of fun so j => Real.sqrt (w so.1) * ((hG so.1).sqrt * J so.1 * X) so.2 j

/-- Definition 400. The form of functional sensitivity `K = L* L` on the relative space with
projector `P_B`: the matrix `(L P_B)ᵀ (L P_B)`. -/
def sensitivityForm {m : Type*} [Fintype m] (L : Matrix m n ℝ) (PB : Matrix n n ℝ) : Matrix n n ℝ :=
  (L * PB)ᵀ * (L * PB)

/-- The value `‖u‖_G²` of the output form `G` on `u`. -/
def formSq (G : Matrix o o ℝ) (u : EuclideanSpace ℝ o) : ℝ :=
  (WithLp.equiv 2 (o → ℝ) u) ⬝ᵥ (G *ᵥ (WithLp.equiv 2 (o → ℝ) u))

/-- Definition 400. The direction `X f` in the space of states. -/
def stateDirection (X : Matrix ι n ℝ) (f : n → ℝ) : EuclideanSpace ℝ ι :=
  (WithLp.equiv 2 (ι → ℝ)).symm (X *ᵥ f)

/-- Definition 400. The finite sensitivity `𝓡_t(f) = Σ_s w_s ‖F(x_s + t X f) - F(x_s)‖²_{G_s} / t²`. -/
def finiteSensitivity (F : EuclideanSpace ℝ ι → EuclideanSpace ℝ o) (x : σ → EuclideanSpace ℝ ι)
    (w : σ → ℝ) (G : σ → Matrix o o ℝ) (X : Matrix ι n ℝ) (f : n → ℝ) (t : ℝ) : ℝ :=
  ∑ s, w s * (formSq (G s) (F (x s + t • stateDirection X f) - F (x s)) / t ^ 2)

end Sensitivity

/-! ### Definition 402. Level-wise score functions -/

section Fisher

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {Y : Type*} [Fintype Y]

/-- Definition 402. A finite law `Q_z(y) > 0` of class `C¹` in the state `z`. -/
structure PositiveLaw (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (Y : Type*)
    [Fintype Y] where
  prob : E → Y → ℝ
  pos : ∀ z y, 0 < prob z y
  sum_eq_one : ∀ z, ∑ y, prob z y = 1
  contDiff : ∀ y, ContDiff ℝ 1 (fun z => prob z y)

/-- Definition 402. Nested observations `C_0, ..., C_m` of the outcome: the first is constant, each
next one distinguishes at least as many outcomes as the previous one, the last distinguishes all. -/
structure NestedObservations (Y α : Type*) (m : ℕ) where
  obs : ℕ → Y → α
  first_const : ∀ y y', obs 0 y = obs 0 y'
  nested : ∀ j < m, ∀ y y', obs (j + 1) y = obs (j + 1) y' → obs j y = obs j y'
  last_complete : ∀ y y', obs m y = obs m y' → y = y'

/-- Definition 402. The score function `s(v) = D_v log Q_z(y)`. -/
def scoreFn (Q : PositiveLaw E Y) (z v : E) (y : Y) : ℝ :=
  fderiv ℝ (fun z' => Real.log (Q.prob z' y)) z v

open Classical in
/-- Definition 402. The conditional expectation `Π` of a function `g` on the outcomes with respect to
the observation `C` under the law `q`. -/
def condExp {α : Type*} (q : Y → ℝ) (C : Y → α) (g : Y → ℝ) (y : Y) : ℝ :=
  (∑ y' ∈ univ.filter (fun y' => C y' = C y), q y' * g y') /
    ∑ y' ∈ univ.filter (fun y' => C y' = C y), q y'

open Classical in
/-- The law of the observation `C` under the law `q`. -/
def obsLaw {α : Type*} (q : Y → ℝ) (C : Y → α) (a : α) : ℝ :=
  ∑ y ∈ univ.filter (fun y => C y = a), q y

/-- Definition 402. The Fisher form `I(v, w) = E_Q[s(v) s(w)]`. -/
def fisherForm (Q : PositiveLaw E Y) (z v w : E) : ℝ :=
  ∑ y, Q.prob z y * scoreFn Q z v y * scoreFn Q z w y

/-- Definition 402. The contribution `s_j(v) = (Π_j - Π_{j-1}) s(v)` of level `j`. -/
def levelScore {α : Type*} {m : ℕ} (Q : PositiveLaw E Y) (O : NestedObservations Y α m) (j : ℕ)
    (z v : E) (y : Y) : ℝ :=
  condExp (Q.prob z) (O.obs j) (scoreFn Q z v) y - condExp (Q.prob z) (O.obs (j - 1)) (scoreFn Q z v) y

/-- Definition 402. The Fisher form of level `j`, `I_j(v, w) = E_Q[s_j(v) s_j(w)]`. -/
def levelFisher {α : Type*} {m : ℕ} (Q : PositiveLaw E Y) (O : NestedObservations Y α m) (j : ℕ)
    (z v w : E) : ℝ :=
  ∑ y, Q.prob z y * levelScore Q O j z v y * levelScore Q O j z w y

/-- Definition 402. The space `K_j = ker DQ(C_j)` of the directions in which the law of the
observation `C_j` does not change to first order. -/
def obsKernel {α : Type*} {m : ℕ} (Q : PositiveLaw E Y) (O : NestedObservations Y α m) (j : ℕ)
    (z : E) : Submodule ℝ E :=
  ⨅ a : α, LinearMap.ker (fderiv ℝ (fun z' => obsLaw (Q.prob z') (O.obs j) a) z : E →ₗ[ℝ] ℝ)

/-- The map `[v] ↦ [T v]` of the quotients `p / q → p' / q'` induced by a linear map `T` that
sends `p` into `p'` and `q` into `q'` (and `0` otherwise). -/
def inducedQuotMap {E' : Type*} [AddCommGroup E'] [Module ℝ E'] (T : E →ₗ[ℝ] E')
    (p q : Submodule ℝ E) (p' q' : Submodule ℝ E') :
    (↥p ⧸ q.comap p.subtype) →ₗ[ℝ] (↥p' ⧸ q'.comap p'.subtype) :=
  open Classical in
  if h : (∀ v ∈ p, T v ∈ p') ∧ (∀ v ∈ q, T v ∈ q') then
    Submodule.mapQ _ _ (T.restrict h.1) (by
      intro v hv
      exact h.2 v.1 hv)
  else 0

end Fisher

/-! ### Definition 404. Within-fiber variability -/

section Variability

variable {D : Type*} [Fintype D]

open Classical in
/-- Definition 404. The conditional mean `E[W | I]` at the label `d` under the weights `ν`. -/
def condMean {A V : Type*} [AddCommGroup V] [Module ℝ V] (ν : D → ℝ) (I : D → A) (W : D → V)
    (d : D) : V :=
  (classMass ν I (I d))⁻¹ • ∑ d' ∈ univ.filter (fun d' => I d' = I d), ν d' • W d'

/-- Definition 404. The within-fiber variability `V = E ‖W - E[W | I]‖²`. -/
def fiberVariability {A V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (ν : D → ℝ)
    (I : D → A) (W : D → V) : ℝ :=
  ∑ d, ν d * ‖W d - condMean ν I W d‖ ^ 2

/-- The pair condition of Theorem 405 for the transition `T` with the constants `m`, `b`: on all pairs
of states of one `I`-class `m ‖a - a'‖ ≤ ‖T a - T a'‖ ≤ b ‖a - a'‖`. -/
def FiberBounds {A V V' : Type*} [NormedAddCommGroup V] [NormedAddCommGroup V'] (I : D → A)
    (W : D → V) (T : V → V') (m b : ℝ) : Prop :=
  ∀ d d', I d = I d' →
    m * ‖W d - W d'‖ ≤ ‖T (W d) - T (W d')‖ ∧ ‖T (W d) - T (W d')‖ ≤ b * ‖W d - W d'‖

end Variability

/-! ### Definition 407. Observational distance and local transfer defect -/

section Transfer

variable {S : ℕ → Type u} {Y : Type v} [MetricSpace Y]

/-- Definition 407. The distance `d_j` of the observational factor: the distance of the values of the
observation `R`. It is a function on the quotient by `E_R`. -/
def quotDist {X : Type*} (R : X → Y) : Quotient (eqRel R) → Quotient (eqRel R) → ℝ :=
  Quotient.lift₂ (fun a b => dist (R a) (R b)) (by
    intro a b a' b' ha hb
    have ha' : R a = R a' := ha
    have hb' : R b = R b' := hb
    simp only [ha', hb'])

/-- The composite `T_{e+k-1} ⋯ T_e` of the transitions. -/
def transport (T : ∀ j, S j → S (j + 1)) (e : ℕ) : ∀ k : ℕ, S e → S (e + k)
  | 0 => id
  | k + 1 => fun x => T (e + k) (transport T e k x)

/-- Definition 407. The local transfer defect
`d_j^tr = d_{j+1}(T_j A_j x_j, A_{j+1} T_j x_j)` of the boundary `j`. -/
def transferDefect (R : ∀ j, S j → Y) (T : ∀ j, S j → S (j + 1)) (A : ∀ j, S j → S j)
    (x : ∀ j, S j) (j : ℕ) : ℝ :=
  dist (R (j + 1) (T j (A j (x j)))) (R (j + 1) (A (j + 1) (T j (x j))))

end Transfer

/-! ### Definition 411. Admissible curve and input reading -/

section Curve

variable {ι o r : Type*} [Fintype ι] [DecidableEq ι] [Fintype o] [DecidableEq o] [Fintype r]
  [DecidableEq r]

open scoped Matrix.L2OpNorm

/-- Definition 411 and the right-hand side of the estimate (Theorem 412, item 1):
`‖V P‖ ‖P v‖ + ‖V J⁺‖ ‖db(w)/dτ‖` at the parameter `τ`, with `J = Db(w)|_T`, `V = DG(w)|_T`,
`T` the tangent space with the orthogonal projector `PT`, and `P` the projector onto `ker J`. -/
def sectionBound (G : EuclideanSpace ℝ ι → EuclideanSpace ℝ o)
    (b : EuclideanSpace ℝ ι → EuclideanSpace ℝ r) (w : ℝ → EuclideanSpace ℝ ι)
    (PT P : ℝ → Matrix ι ι ℝ) (τ : ℝ) : ℝ :=
  ‖jacobian G (w τ) * PT τ * P τ‖ * ‖mcl (P τ) (deriv w τ)‖ +
    ‖jacobian G (w τ) * PT τ * Support.pinv (jacobian b (w τ) * PT τ)‖ *
      ‖deriv (fun τ' => b (w τ')) τ‖

/-- Definition 411. A smooth section `w : [lo, hi] → ℝ^ι` of an admissible curve for the complete
response `G` and the input reading `b`: `PT τ` is the orthogonal projector onto the tangent space
`T_{w(τ)}` and contains the velocity `w'(τ)`, `P τ` is the orthogonal projector onto the kernel of
`J = Db(w(τ))|_T`, that is onto the directions of `T` that do not change `b` to first order. The
response `G ∘ w` is continuously differentiable, and the bound of Theorem 412 is integrable. The
physical metric of the paper is the Euclidean metric of the state space in orthonormal coordinates,
and the tangent spaces inherit it. -/
structure AdmissibleSection (G : EuclideanSpace ℝ ι → EuclideanSpace ℝ o)
    (b : EuclideanSpace ℝ ι → EuclideanSpace ℝ r) where
  w : ℝ → EuclideanSpace ℝ ι
  PT : ℝ → Matrix ι ι ℝ
  P : ℝ → Matrix ι ι ℝ
  lo : ℝ
  hi : ℝ
  lo_lt : lo < hi
  w_diff : ∀ τ ∈ Set.Icc lo hi, DifferentiableAt ℝ w τ
  G_diff : ∀ τ ∈ Set.Icc lo hi, DifferentiableAt ℝ G (w τ)
  b_diff : ∀ τ ∈ Set.Icc lo hi, DifferentiableAt ℝ b (w τ)
  tangent_proj : ∀ τ ∈ Set.Icc lo hi, IsOrthProj (PT τ)
  velocity_admissible : ∀ τ ∈ Set.Icc lo hi, mcl (PT τ) (deriv w τ) = deriv w τ
  kernel_proj : ∀ τ ∈ Set.Icc lo hi, IsOrthProj (P τ) ∧
    ∀ u, mcl (P τ) u = u ↔ (mcl (PT τ) u = u ∧ fderiv ℝ b (w τ) u = 0)
  response_cont : ContinuousOn (deriv (fun τ => G (w τ))) (Set.Icc lo hi)
  bound_integrable : IntervalIntegrable (sectionBound G b w PT P) MeasureTheory.volume lo hi

/-- Theorem 412, item 2. The chain of admissible smooth and finite comparisons from the base state
`z₀` to the state `z`; the number `B` is the sum `𝓑(z, z₀)` of the integrals of the bound over the
smooth sections and of the established bounds `β` of the finite transitions. -/
inductive ResponseChain (G : EuclideanSpace ℝ ι → EuclideanSpace ℝ o)
    (b : EuclideanSpace ℝ ι → EuclideanSpace ℝ r) :
    EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → ℝ → Prop
  | refl (z : EuclideanSpace ℝ ι) : ResponseChain G b z z 0
  | smooth {z₀ z₁ : EuclideanSpace ℝ ι} {B : ℝ} (sec : AdmissibleSection G b)
      (h : sec.w sec.lo = z₁) (prev : ResponseChain G b z₀ z₁ B) :
      ResponseChain G b z₀ (sec.w sec.hi)
        (B + ∫ τ in sec.lo..sec.hi, sectionBound G b sec.w sec.PT sec.P τ)
  | finite {z₀ z₁ : EuclideanSpace ℝ ι} {B : ℝ} (z₂ : EuclideanSpace ℝ ι) (β : ℝ)
      (h : ‖G z₂ - G z₁‖ ≤ β) (prev : ResponseChain G b z₀ z₁ B) :
      ResponseChain G b z₀ z₂ (B + β)

end Curve

end
end LTIntRelease.LTInt.Ch4
