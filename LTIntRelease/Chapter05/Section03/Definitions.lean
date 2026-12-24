/- Chapter 5, Section 5.3 of the paper: "Loss of information inside the computation".
Definitions of the section, in the finite setting: Definition 457 (complete state), Definition 460
(relative entropy), Definition 461 (excess loss and its components), Definition 463 (separation of
classes and recovery error), Definition 469 (natural risk and spread of responses), Definition 471
(score function). Definitions 459 and 466 are not formalized: ports and catalogs of realizations are
not used by the theorems of this section.
The entropy, the conditional entropy and the conditional mutual information of a finite law are
needed by Section 5.5 as well; they are defined here. -/
import Mathlib
import LTIntRelease.Chapter05.Core.LadderInformation

namespace LTIntRelease.LTInt.Ch5
open Finset Classical P04
noncomputable section

/-! ### Finite laws, entropy and mutual information -/

/-- A probability law on a finite set `Ω`; random variables are functions on `Ω`. -/
structure FiniteLaw (Ω : Type*) [Fintype Ω] where
  mass : Ω → ℝ
  nonneg : ∀ ω, 0 ≤ mass ω
  sum_one : ∑ ω, mass ω = 1

namespace FiniteLaw
variable {Ω : Type*} [Fintype Ω] (μ : FiniteLaw Ω)

/-- `E f`: the expectation of a function on `Ω`. -/
def expect (f : Ω → ℝ) : ℝ := ∑ ω, μ.mass ω * f ω

/-- `P(U = a)`. -/
def prob {α : Type*} (U : Ω → α) (a : α) : ℝ :=
  ∑ ω ∈ univ.filter (fun ω => U ω = a), μ.mass ω

/-- `P(U = a ∣ V = b)`; it is `0` when `P(V = b) = 0`. -/
def condProb {α β : Type*} (U : Ω → α) (V : Ω → β) (a : α) (b : β) : ℝ :=
  μ.prob (fun ω => (U ω, V ω)) (a, b) / μ.prob V b

/-- `H(U) = E[-ln P(U)]`, natural logarithm. -/
def entropy {α : Type*} (U : Ω → α) : ℝ :=
  μ.expect fun ω => -Real.log (μ.prob U (U ω))

/-- `H(U ∣ V) = E[-ln P(U ∣ V)]`. -/
def condEntropy {α β : Type*} (U : Ω → α) (V : Ω → β) : ℝ :=
  μ.expect fun ω => -Real.log (μ.condProb U V (U ω) (V ω))

/-- `I(U; V ∣ W) = E ln [P(U, V ∣ W) / (P(U ∣ W) P(V ∣ W))]`. -/
def condMutualInfo {α β γ : Type*} (U : Ω → α) (V : Ω → β) (W : Ω → γ) : ℝ :=
  μ.expect fun ω => Real.log (μ.condProb (fun ω => (U ω, V ω)) W (U ω, V ω) (W ω) /
    (μ.condProb U W (U ω) (W ω) * μ.condProb V W (V ω) (W ω)))

/-- `I(U; V)`: the conditional mutual information given a constant. -/
def mutualInfo {α β : Type*} (U : Ω → α) (V : Ω → β) : ℝ :=
  μ.condMutualInfo U V (fun _ => ())

/-- `U` and `V` are conditionally independent given `W`. -/
def CondIndep {α β γ : Type*} (U : Ω → α) (V : Ω → β) (W : Ω → γ) : Prop :=
  ∀ u v w, μ.condProb (fun ω => (U ω, V ω)) W (u, v) w =
    μ.condProb U W u w * μ.condProb V W v w

/-- `U` and `V` are independent. -/
def Indep {α β : Type*} (U : Ω → α) (V : Ω → β) : Prop :=
  ∀ u v, μ.prob (fun ω => (U ω, V ω)) (u, v) = μ.prob U u * μ.prob V v

end FiniteLaw

/-! ### Definition 460. Relative entropy -/

/-- Definition 460: the relative entropy `D(p ‖ q)` of two laws on a finite set. This is
`P04.finiteKL`; for laws with `q > 0` on the support of `p` it equals the sum of the paper
(`finiteKL_eq_sum_log` in `Lemmas.lean`). -/
abbrev relEntropy {W : Type*} [Fintype W] (p q : W → ℝ) : ℝ := finiteKL p q

/-! ### Definition 461. Excess loss and its components -/

section Excess
variable {Ω : Type*} [Fintype Ω] (μ : FiniteLaw Ω)
  {ξ γ η ζ : Type*} [Fintype η]

/-- `p_x^c`: the true law of the continuation `Y` after the prefix `x` and the context `c`. -/
def trueLaw (X : Ω → ξ) (C : Ω → γ) (Y : Ω → η) (x : ξ) (c : γ) : η → ℝ :=
  fun y => μ.condProb Y (fun ω => (X ω, C ω)) y (x, c)

/-- `Δ = E D(p_X^C ‖ q_Z^C)`: the excess of the logarithmic loss of the prediction `q z c` from the
complete state `Z` and the context `C`. -/
def excessLoss (X : Ω → ξ) (C : Ω → γ) (Y : Ω → η) (Z : Ω → ζ) (q : ζ → γ → η → ℝ) : ℝ :=
  μ.expect fun ω => relEntropy (trueLaw μ X C Y (X ω) (C ω)) (q (Z ω) (C ω))

/-- `E D(P(Y ∈ · ∣ Z, C) ‖ q_Z^C)`: the mean relative entropy between the law given the preserved
information and the prediction. -/
def readingLoss (C : Ω → γ) (Y : Ω → η) (Z : Ω → ζ) (q : ζ → γ → η → ℝ) : ℝ :=
  μ.expect fun ω => relEntropy (fun y => μ.condProb Y (fun ω => (Z ω, C ω)) y (Z ω, C ω))
    (q (Z ω) (C ω))

/-- The standing assumption of Definitions 460 and 461: the prediction `q z c` is a law on the
continuations, positive on the support of the true law `p_x^c` at every attained `(x, z, c)`. -/
def AdmissiblePrediction (X : Ω → ξ) (C : Ω → γ) (Y : Ω → η) (Z : Ω → ζ)
    (q : ζ → γ → η → ℝ) : Prop :=
  ∀ ω, 0 < μ.mass ω → (∀ y, 0 ≤ q (Z ω) (C ω) y) ∧ ∑ y, q (Z ω) (C ω) y = 1 ∧
    ∀ y, 0 < trueLaw μ X C Y (X ω) (C ω) y → 0 < q (Z ω) (C ω) y

/-- The same assumption for a fixed context: the prediction `q z` is a law on the continuations,
positive on the support of the true law `P(Y ∣ X)` at every attained `(x, z)`. -/
def AdmissibleReading (X : Ω → ξ) (Y : Ω → η) (Z : Ω → ζ) (q : ζ → η → ℝ) : Prop :=
  ∀ ω, 0 < μ.mass ω → (∀ y, 0 ≤ q (Z ω) y) ∧ ∑ y, q (Z ω) y = 1 ∧
    ∀ y, 0 < μ.condProb Y X y (X ω) → 0 < q (Z ω) y

variable {B : Type*}

/-- Definition 163: a hierarchy of observations `C_j = g j (Y)`, `j = 0, …, m`: `C_0` is constant,
`C_m` is injective, and `C_{j-1}` is determined by `C_j`. -/
structure IsObservationHierarchy (m : ℕ) (g : ℕ → η → B) : Prop where
  const_zero : ∀ y y', g 0 y = g 0 y'
  injective_last : Function.Injective (g m)
  coarser : ∀ j, j < m → ∀ y y', g (j + 1) y = g (j + 1) y' → g j y = g j y'

/-- `q_l(C_j = b ∣ Z = z, C_{j-1} = a)`: the conditional distribution on the events `C_j` induced by
the prediction `q z` of the continuation. -/
def inducedCond (q : ζ → η → ℝ) (g : ℕ → η → B) (j : ℕ) (z : ζ) (b a : B) : ℝ :=
  (∑ y ∈ univ.filter (fun y => g j y = b ∧ g (j - 1) y = a), q z y) /
    ∑ y ∈ univ.filter (fun y => g (j - 1) y = a), q z y

/-- `Δ_j = E ln [P(C_j ∣ X, C_{j-1}) / q_l(C_j ∣ Z_l, C_{j-1})]`: the excess loss at the level `j`. -/
def levelExcess (X : Ω → ξ) (Y : Ω → η) (Z : Ω → ζ) (q : ζ → η → ℝ) (g : ℕ → η → B)
    (j : ℕ) : ℝ :=
  μ.expect fun ω => Real.log
    (μ.condProb (fun ω => g j (Y ω)) (fun ω => (X ω, g (j - 1) (Y ω)))
        (g j (Y ω)) (X ω, g (j - 1) (Y ω)) /
      inducedCond q g j (Z ω) (g j (Y ω)) (g (j - 1) (Y ω)))

/-- `I_{j,l} = I(C_j; X ∣ Z_l, C_{j-1})`: the loss of information at the level `j`. -/
def levelInformationLoss (X : Ω → ξ) (Y : Ω → η) (Z : Ω → ζ) (g : ℕ → η → B) (j : ℕ) : ℝ :=
  μ.condMutualInfo (fun ω => g j (Y ω)) X (fun ω => (Z ω, g (j - 1) (Y ω)))

/-- `E_{j,l} = E ln [P(C_j ∣ Z_l, C_{j-1}) / q_l(C_j ∣ Z_l, C_{j-1})]`: the reading error at the
level `j`. -/
def levelReadingError (Y : Ω → η) (Z : Ω → ζ) (q : ζ → η → ℝ) (g : ℕ → η → B) (j : ℕ) : ℝ :=
  μ.expect fun ω => Real.log
    (μ.condProb (fun ω => g j (Y ω)) (fun ω => (Z ω, g (j - 1) (Y ω)))
        (g j (Y ω)) (Z ω, g (j - 1) (Y ω)) /
      inducedCond q g j (Z ω) (g j (Y ω)) (g (j - 1) (Y ω)))

end Excess

/-! ### Definition 463. Separation of classes and recovery error -/

section Separation
variable {Ω : Type*} [Fintype Ω] (μ : FiniteLaw Ω)
  {ξ γ η ζ : Type*} [Fintype γ] [Fintype η]

/-- `𝖲(x) = (p_x^c)_c`: the predictive factor of the prefix `X ω`, the tuple of its contextual
laws. -/
def predictiveFactor (X : Ω → ξ) (C : Ω → γ) (Y : Ω → η) (ω : Ω) : γ → η → ℝ :=
  fun c => trueLaw μ X C Y (X ω) c

/-- The attained values of `𝖲`: those of positive mass. -/
def attainedClasses {σ : Type*} (S : Ω → σ) : Finset σ :=
  (univ.image S).filter fun s => 0 < μ.prob S s

/-- `d²`: the smallest squared distance `∑_c ν(c) ‖p_s^c - p_t^c‖₂²` between two different attained
classes, with `ν` the law of the context. -/
def separationSq (C : Ω → γ) (S : Ω → γ → η → ℝ) : ℝ :=
  sInf (↑((attainedClasses μ S).offDiag.image fun st =>
    ∑ c, μ.prob C c * ∑ y, (st.1 c y - st.2 c y) ^ 2) : Set ℝ)

/-- `P_e = E (1 - max_s π_s)`, `π_s = P(𝖲 = s ∣ Z)`. -/
def recoveryError {σ : Type*} (S : Ω → σ) (Z : Ω → ζ) : ℝ :=
  μ.expect fun ω => 1 - ⨆ s : attainedClasses μ S, μ.condProb S Z s.1 (Z ω)

end Separation

/-- Fano's inequality (Cover and Thomas, Elements of Information Theory, Theorem 2.10.1), for an
arbitrary finite law, an arbitrary variable `S'` with the alphabet of its attained values, an
arbitrary variable `Z'` and an arbitrary estimator `est` of `S'` from `Z'` with values in the
alphabet: `H(S' ∣ Z') ≤ h(P_e) + P_e ln(|alphabet| - 1)`, `P_e = P(est(Z') ≠ S')`. It is taken as a
hypothesis because Mathlib does not contain it. -/
def FanoInequality.{u} : Prop :=
  ∀ (Ω' Sv Zv : Type u) [Fintype Ω'] (ν : FiniteLaw Ω') (S' : Ω' → Sv) (Z' : Ω' → Zv)
    (est : Zv → Sv), (∀ z, est z ∈ attainedClasses ν S') →
    ν.condEntropy S' Z' ≤
      Real.binEntropy (ν.expect fun ω => if est (Z' ω) = S' ω then 0 else 1) +
        (ν.expect fun ω => if est (Z' ω) = S' ω then 0 else 1) *
          Real.log ((attainedClasses ν S').card - 1)

/-! ### Definition 469. Natural risk and spread of responses -/

section Natural
variable {ι σ η : Type*} [Fintype ι] [Fintype η]

/-- The squared Euclidean distance of two laws on the same finite set. -/
def sqDist (u v : η → ℝ) : ℝ := ∑ y, (u y - v y) ^ 2

/-- `w_s`: the mass of the class `s`. -/
def classMass (w : ι → ℝ) (s : ι → σ) (c : σ) : ℝ :=
  ∑ x ∈ univ.filter (fun x => s x = c), w x

/-- `q̄_s`: the conditional mean of the predictions `q_x` given `s(x) = s`. -/
def classMean (w : ι → ℝ) (s : ι → σ) (q : ι → η → ℝ) (c : σ) : η → ℝ :=
  fun y => (∑ x ∈ univ.filter (fun x => s x = c), w x * q x y) / classMass w s c

/-- `L_N = ∑_x w_x D(p_{s(x)} ‖ q_x)`: the natural excess risk. -/
def naturalExcessRisk (w : ι → ℝ) (s : ι → σ) (p : σ → η → ℝ) (q : ι → η → ℝ) : ℝ :=
  ∑ x, w x * relEntropy (p (s x)) (q x)

/-- `V_N = ∑_x w_x ‖q_x - q̄_{s(x)}‖²`: the natural functional variability. -/
def naturalVariability (w : ι → ℝ) (s : ι → σ) (q : ι → η → ℝ) : ℝ :=
  ∑ x, w x * sqDist (q x) (classMean w s q (s x))

/-- `D_N = ∑_x w_x ‖q_x - p_{s(x)}‖²`: the natural squared error. -/
def naturalSqError (w : ι → ℝ) (s : ι → σ) (p : σ → η → ℝ) (q : ι → η → ℝ) : ℝ :=
  ∑ x, w x * sqDist (q x) (p (s x))

end Natural

/-! ### Definition 471. Score function -/

section Score
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {η B : Type*} [Fintype η]

/-- `Q_z(C_j = b)`: the mass of the event `C_j = b` under the law `Q z`. -/
def levelMass (Q : E → η → ℝ) (g : ℕ → η → B) (j : ℕ) (z : E) (b : B) : ℝ :=
  ∑ y ∈ univ.filter (fun y => g j y = b), Q z y

/-- `Q_z(C_j ∣ C_{j-1})` at the outcome `y`. -/
def levelCond (Q : E → η → ℝ) (g : ℕ → η → B) (j : ℕ) (z : E) (y : η) : ℝ :=
  levelMass Q g j z (g j y) / levelMass Q g (j - 1) z (g (j - 1) y)

/-- `s(v) = ∂_v ln Q_z(Y)`: the score function of the complete continuation at `z₀`. -/
def score (Q : E → η → ℝ) (z₀ v : E) (y : η) : ℝ :=
  fderiv ℝ (fun z => Real.log (Q z y)) z₀ v

/-- `s_j(v) = ∂_v ln Q_z(C_j ∣ C_{j-1})`: the score function of the level `j`. -/
def levelScore (Q : E → η → ℝ) (g : ℕ → η → B) (j : ℕ) (z₀ v : E) (y : η) : ℝ :=
  fderiv ℝ (fun z => Real.log (levelCond Q g j z y)) z₀ v

/-- `Π_j f = E_{Q_z}[f ∣ C_j]`. -/
def levelProj (Q : E → η → ℝ) (g : ℕ → η → B) (j : ℕ) (z : E) (f : η → ℝ) (y : η) : ℝ :=
  (∑ y' ∈ univ.filter (fun y' => g j y' = g j y), Q z y' * f y') / levelMass Q g j z (g j y)

/-- `D_j f = Π_j f - Π_{j-1} f`. -/
def levelIncrement (Q : E → η → ℝ) (g : ℕ → η → B) (j : ℕ) (z : E) (f : η → ℝ) (y : η) : ℝ :=
  levelProj Q g j z f y - levelProj Q g (j - 1) z f y

/-- `𝓘(v, w) = E_{Q_z} s(v) s(w)`: the Fisher information. -/
def fisherForm (Q : E → η → ℝ) (z₀ v w : E) : ℝ :=
  ∑ y, Q z₀ y * score Q z₀ v y * score Q z₀ w y

/-- `𝓘_j(v, w) = E_{Q_z} s_j(v) s_j(w)`: the contribution of the level `j`. -/
def levelFisherForm (Q : E → η → ℝ) (g : ℕ → η → B) (j : ℕ) (z₀ v w : E) : ℝ :=
  ∑ y, Q z₀ y * levelScore Q g j z₀ v y * levelScore Q g j z₀ w y

/-- `K_j`: the directions that preserve the law of `C_j` to first order. -/
def levelKernel (Q : E → η → ℝ) (g : ℕ → η → B) (j : ℕ) (z₀ : E) : Submodule ℝ E :=
  ⨅ b : B, LinearMap.ker
    ((fderiv ℝ (fun z => levelMass Q g j z b) z₀ : E →L[ℝ] ℝ) : E →ₗ[ℝ] ℝ)

/-- The kernel `ker 𝓘_j` of the form of the level `j`. -/
def levelFisherKernel (Q : E → η → ℝ) (g : ℕ → η → B) (j : ℕ) (z₀ : E) : Set E :=
  {v | ∀ w, levelFisherForm Q g j z₀ v w = 0}

/-- The risk `E_P[-ln Q_z(Y)]` for the true law `P`. -/
def fullRisk (P : η → ℝ) (Q : E → η → ℝ) (z : E) : ℝ := ∑ y, P y * -Real.log (Q z y)

/-- The risk of the level `j`: `E_P[-ln Q_z(C_j ∣ C_{j-1})]`. -/
def levelRisk (P : η → ℝ) (Q : E → η → ℝ) (g : ℕ → η → B) (j : ℕ) (z : E) : ℝ :=
  ∑ y, P y * -Real.log (levelCond Q g j z y)

end Score

end
end LTIntRelease.LTInt.Ch5
