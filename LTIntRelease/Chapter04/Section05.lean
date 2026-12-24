/- Chapter 4, Section 4.5 of the paper: "Gap, sensitivity and transfer".
Results: 394 `gap_preservation`, 397 `metric_representation_transport`, 399 (items 4 and 5)
`evaluation_stability`, 401 `functional_sensitivity`, 403 `fisher_decomposition`, 405
`fiber_variability_transport`, 408 `observational_transport`, 412 `response_estimate`,
413 `response_corollary`.
Definitions 393, 396, 398, 400, 402, 404, 407, 411 are comments at their places; 395 and 406 are
examples and 409 is a definition used only by the known Lemma 410, they are not formalized.
KNOWN, not proved here: Theorem 399, items 1 to 3 (Wedin 1972; Knyazev and Argentati 2006) and
item 6 (Courant-Fischer), and Lemma 410. -/
import LTIntRelease.Chapter04.Section05.Lemmas
import LTIntRelease.Chapter04.Core.OperationalTransfer

namespace LTIntRelease.LTInt.Ch4
open LTIntRelease.LTInt.P03
open Finset Filter Topology
open scoped Matrix
noncomputable section

universe u v w

/-! ### Definition 393. Probabilistic gap -/

/- Definition 393: the divergence `klDiv`, the mixture `mixLaw` and the gap `probGap` in
`Section05/Definitions.lean`. -/

/-! ### Theorem 394. Preservation of the gap -/

/-- Theorem 394. Preservation of the gap. `P` is the declared invariant, `R` the observation and
`eqRel` the relation of equal values (Definition 307). Item 1: a gap `γ` of the ideal observation
`R₀` between different values of `P` and an observation error `e < γ / 2` give `E_R ⊆ E_P`.
Item 2: the probabilistic gap `κ` is positive when the laws of different values of `P` differ for
some context (the invariant takes at least two values, as in Definition 393). Item 3: if the
weighted divergence loss is below `m κ` then `E_R ⊆ E_P`. Items 4 to 6: for a positive probability
`ν` on the cases with `E_R ⊆ E_P` the entropy difference `H(R) - H(P)` equals the conditional entropy
`H(R | P) ≥ 0`, vanishes exactly for `E_R = E_P`, and is at least `2 (min ν) log 2` for a strict
inclusion. Item 1 is `operationalGap_preserves`. -/
theorem gap_preservation {D : Type u} [Fintype D] {S : Type v} {Y : Type w} [PseudoMetricSpace Y]
    {C Out : Type*} [Fintype C] [Fintype Out] (P : D → S) (R : D → Y) :
    -- 1. a gap of the ideal observation is preserved
    (∀ (R₀ : D → Y) (γ e : ℝ), 0 < γ → (∀ x y, P x ≠ P y → γ ≤ dist (R₀ x) (R₀ y)) →
      (∀ x, dist (R x) (R₀ x) ≤ e) → e < γ / 2 → eqRel R ≤ eqRel P) ∧
    -- 2. positivity of the probabilistic gap
    (∀ p : S → C → Out → ℝ, (∀ x c, IsLaw (p (P x) c)) → (∃ x y, P x ≠ P y) →
      (∀ s ∈ Set.range P, ∀ s' ∈ Set.range P, s ≠ s' → ∃ c, p s c ≠ p s' c) → 0 < probGap P p) ∧
    -- 3. a small divergence loss preserves distinguishability
    (∀ (p : S → C → Out → ℝ) (Q : Y → C → Out → ℝ) (μ : D → C → ℝ) (m : ℝ),
      (∀ x c, IsLaw (p (P x) c)) → (∀ x c, IsLaw (Q (R x) c)) → 0 < m → (∀ x c, m ≤ μ x c) →
      ∑ x, ∑ c, ENNReal.ofReal (μ x c) * klDiv (p (P x) c) (Q (R x) c) <
        ENNReal.ofReal (m * probGap P p) → eqRel R ≤ eqRel P) ∧
    (∀ ν : D → ℝ, (∀ d, 0 < ν d) → ∑ d, ν d = 1 → eqRel R ≤ eqRel P →
      -- 4. the entropy difference
      (entropy ν R - entropy ν P = condEntropy ν R P ∧ 0 ≤ condEntropy ν R P) ∧
      -- 5. equality of the entropies
      (entropy ν R = entropy ν P ↔ eqRel R = eqRel P) ∧
      -- 6. the entropy gap for a strict inclusion
      (eqRel R ≠ eqRel P → 2 * (⨅ d, ν d) * Real.log 2 ≤ entropy ν R - entropy ν P)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro R₀ γ e _ hsep herr he a b hab
    exact operationalGap_preserves P R₀ R γ e hsep herr (by linarith) a b hab
  · intro p hp h2 hsep
    exact probGap_pos hp h2 hsep
  · intro p Q μ m hp hQ hm hμ h
    exact kl_threshold P R p Q μ m hp hQ hm hμ h
  · intro ν hν _ hle
    exact entropy_items ν hν R P hle

/-! ### Definition 396. Metric representation of a relative class -/

/- Definition 396: `remainderTable`, `relativeSpace`, `relativeProj` in `Section05/Definitions.lean`;
`IsOrthProj P0` says that `P0` is the orthogonal projector onto the denominator `D_0`. -/

/-! ### Lemma 397. Transport of the metric representation -/

/-- Lemma 397. Transport of the metric representation. If `X' = A X + S` with an invertible `A` and
the rows of `S` in the denominator `D_0`, then the table of remainders is `Y' = A Y`, the relative
space is unchanged and the projector `P_B` is unchanged. -/
theorem metric_representation_transport {ι n : Type*} [Fintype ι] [DecidableEq ι] [Fintype n]
    [DecidableEq n] (X S : Matrix ι n ℝ) (A : Matrix ι ι ℝ) (hA : IsUnit A) (P0 : Matrix n n ℝ)
    (hP0 : IsOrthProj P0) (hS : ∀ i, (fun j => S i j) ∈ LinearMap.range P0.mulVecLin) :
    remainderTable (A * X + S) P0 = A * remainderTable X P0 ∧
    relativeSpace (remainderTable (A * X + S) P0) = relativeSpace (remainderTable X P0) ∧
    relativeProj (remainderTable (A * X + S) P0) = relativeProj (remainderTable X P0) := by
  refine ⟨remainderTable_add_of_rows A hP0 hS, ?_, ?_⟩
  · rw [remainderTable_add_of_rows A hP0 hS]
    exact relativeSpace_mul_unit hA _
  · rw [remainderTable_add_of_rows A hP0 hS]
    exact relativeProj_mul_unit hA _

/-! ### Definition 398. Two-sided bound of the evaluation -/

/- Definition 398: `TwoSidedBound`, `distRatio`, `evalDist`, `evalRatio` in
`Section05/Definitions.lean`. -/

/-! ### Theorem 399. Stability of the evaluation -/

/- Theorem 399, items 1 to 3 (the perturbation of the projectors, Wedin 1972, and the principal angles,
Knyazev and Argentati 2006) and item 6 (Courant-Fischer) are standard facts and are not proved here. -/

/-- Theorem 399, items 4 and 5. The evaluation `E` satisfies on the subspace `W` the two-sided bound
with the constant `η` (Definition 398), and the denominator `D0` and the sum `D0 + K` lie in `W`.
Item 4: for `v ∈ W` and every subspace `U ⊆ W`, the squared evaluated distance to `U` is between
`(1 - η)` and `(1 + η)` times the squared distance. Item 5: for `v ∈ W` not in the closure of `D0`,
the evaluated ratio differs from the ratio by at most `2 η / (1 + η)`. -/
theorem evaluation_stability {H F : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (E : H →ₗ[ℝ] F) (W D0 K : Submodule ℝ H) (η : ℝ)
    (hE : TwoSidedBound E W η) (hD : D0 ≤ W) (hK : K ≤ W) :
    -- 4. the squared distances to a subspace of the sum
    (∀ v ∈ W, ∀ U : Submodule ℝ H, U ≤ W →
      (1 - η) * Metric.infDist v (U : Set H) ^ 2 ≤ evalDist E U v ^ 2 ∧
      evalDist E U v ^ 2 ≤ (1 + η) * Metric.infDist v (U : Set H) ^ 2) ∧
    -- 5. the evaluated ratio
    (∀ v ∈ W, 0 < Metric.infDist v (D0 : Set H) →
      |evalRatio E D0 K v - distRatio D0 K v| ≤ 2 * η / (1 + η)) := by
  refine ⟨fun v hv U hU => evalDist_sq_bounds hE hv hU, ?_⟩
  intro v hv hpos
  obtain ⟨hη0, hη1, -⟩ := id hE
  have hDK : D0 ⊔ K ≤ W := sup_le hD hK
  have h1 := evalDist_sq_bounds hE hv hDK
  have h2 := evalDist_sq_bounds hE hv hD
  unfold evalRatio distRatio
  refine ratio_diff_le hη0 hη1 (pow_pos hpos 2) (sq_nonneg _) ?_ ?_ h1.1 h1.2 h2.1 h2.2
  · have hle : Metric.infDist v ((D0 ⊔ K : Submodule ℝ H) : Set H) ≤ Metric.infDist v (D0 : Set H) :=
      Metric.infDist_le_infDist_of_subset (SetLike.coe_subset_coe.2 le_sup_left) ⟨0, D0.zero_mem⟩
    exact pow_le_pow_left₀ Metric.infDist_nonneg hle 2
  · exact pow_le_pow_left₀ (evalDist_nonneg E _ v) (evalDist_mono E le_sup_left v) 2

/-! ### Definition 400. Form of functional sensitivity -/

/- Definition 400: `responseMat`, `sensitivityForm`, `finiteSensitivity` (with `stateDirection`,
`formSq`, `jacobian`, `mcl`) in `Section05/Definitions.lean`. The coordinates of the state space are
orthonormal, the output forms `G_s` are positive semidefinite matrices and `F` maps the Euclidean
space of states to the Euclidean space of outputs. -/

/-! ### Theorem 401. Functional sensitivity -/

open scoped Matrix.L2OpNorm in
/-- Theorem 401. Functional sensitivity. `Y = X (1 - P_0)` is the table of remainders, `P_B = Y⁺ Y`
the projector onto the relative space `B`, `J_s = DF(x_s)`, `L` the response operator and `K = (L P_B)ᵀ L P_B`
the form of sensitivity. The differentiability of `F` at the states `x_s` is assumed (the paper
assumes a continuously differentiable `F`; the statement is a generalization). Item 6 states the
perturbation bound on the norm of `K`; the clause on the eigenvalues of `K` is Weyl's inequality
applied to this proved bound, it is a known theorem and is not formalized. In item 8 the weights are
positive with sum one, and `t ≠ 0`. -/
theorem functional_sensitivity {ι n o σ : Type*} [Fintype ι] [DecidableEq ι] [Fintype n]
    [DecidableEq n] [Fintype o] [DecidableEq o] [Fintype σ]
    (X : Matrix ι n ℝ) (P0 : Matrix n n ℝ) (hP0 : IsOrthProj P0)
    (w : σ → ℝ) (hw : ∀ s, 0 < w s) (hw1 : ∑ s, w s = 1)
    (G : σ → Matrix o o ℝ) (hG : ∀ s, (G s).PosSemidef)
    (F : EuclideanSpace ℝ ι → EuclideanSpace ℝ o) (x : σ → EuclideanSpace ℝ ι)
    (hF : ∀ s, DifferentiableAt ℝ F (x s)) :
    let Y := remainderTable X P0
    let PB := relativeProj Y
    let J := fun s => jacobian F (x s)
    let L := responseMat w G hG J X
    let K := sensitivityForm L PB
    -- 1. positive semidefinite, and the formula
    (K.PosSemidef ∧ K = PB * Xᵀ * (∑ s, w s • ((J s)ᵀ * G s * J s)) * X * PB) ∧
    -- 2. the sum of squares of the linear responses
    (∀ f ∈ relativeSpace Y,
      f ⬝ᵥ K *ᵥ f = ∑ s, w s * ∑ i, ((hG s).sqrt *ᵥ (J s *ᵥ (X *ᵥ f))) i ^ 2 ∧
      f ⬝ᵥ K *ᵥ f = ∑ s, w s * ((J s *ᵥ (X *ᵥ f)) ⬝ᵥ (G s *ᵥ (J s *ᵥ (X *ᵥ f))))) ∧
    -- 3. invariance under a consistent affine change of coordinates
    (∀ {o' : Type*} [Fintype o'] [DecidableEq o'] (A : Matrix ι ι ℝ) (S : Matrix ι n ℝ)
      (c : σ → EuclideanSpace ℝ ι) (G' : σ → Matrix o' o' ℝ) (hG' : ∀ s, (G' s).PosSemidef)
      (T : σ → Matrix o' o ℝ) (F' : EuclideanSpace ℝ ι → EuclideanSpace ℝ o')
      (x' : σ → EuclideanSpace ℝ ι),
      IsUnit A → (∀ i, (fun j => S i j) ∈ LinearMap.range P0.mulVecLin) →
      (∀ s, x' s = mcl A (x s) + c s) → (∀ s, DifferentiableAt ℝ F' (x' s)) →
      (∀ s, ∀ᶠ z in 𝓝 (x s), F' (mcl A z + c s) = mcl (T s) (F z)) →
      (∀ s, (T s)ᵀ * G' s * T s = G s) →
      sensitivityForm (responseMat w G' hG' (fun s => jacobian F' (x' s)) (A * X + S))
        (relativeProj (remainderTable (A * X + S) P0)) = K) ∧
    -- 4. the kernel
    ((∀ f ∈ relativeSpace Y, (K *ᵥ f = 0 ↔ ∀ s, G s *ᵥ (J s *ᵥ (X *ᵥ f)) = 0)) ∧
      ((∀ s, (G s).PosDef) →
        ∀ f ∈ relativeSpace Y, (K *ᵥ f = 0 ↔ ∀ s, J s *ᵥ (X *ᵥ f) = 0))) ∧
    -- 5. positive definiteness of the form of a positive definite state metric
    (∀ Gs : Matrix ι ι ℝ, Gs.PosDef → ∀ f ∈ relativeSpace Y, f ≠ 0 →
      0 < f ⬝ᵥ (PB * Xᵀ * Gs * X * PB) *ᵥ f) ∧
    -- 6. perturbation of the response operator
    (∀ (L' : Matrix (σ × o) n ℝ) (δ : ℝ), ‖(L' - L) * PB‖ ≤ δ →
      ‖sensitivityForm L' PB - K‖ ≤ (2 * ‖L * PB‖ + δ) * δ) ∧
    -- 7. the limit of the finite sensitivity
    (∀ f ∈ relativeSpace Y,
      Tendsto (finiteSensitivity F x w G X f) (𝓝[≠] 0) (𝓝 (f ⬝ᵥ K *ᵥ f))) ∧
    -- 8. the bound for Lipschitz derivatives
    (∀ f ∈ relativeSpace Y, ∀ (t : ℝ) (M₀ : NNReal), t ≠ 0 →
      (∀ s, ∀ u ∈ segment ℝ (x s) (x s + t • stateDirection X f), DifferentiableAt ℝ F u) →
      (∀ s, LipschitzOnWith M₀ (fun u => (mcl (hG s).sqrt).comp (fderiv ℝ F u))
        (segment ℝ (x s) (x s + t • stateDirection X f))) →
      |Real.sqrt (finiteSensitivity F x w G X f t) - Real.sqrt (f ⬝ᵥ K *ᵥ f)| ≤
        |t| * M₀ * ‖stateDirection X f‖ ^ 2 / 2) := by
  intro Y PB J L K
  have hPB : PBᵀ = PB := (relativeProj_isOrthProj Y).1
  have hw0 : ∀ s, 0 ≤ w s := fun s => (hw s).le
  have hmem : ∀ f ∈ relativeSpace Y, PB *ᵥ f = f := fun f hf => relativeProj_mulVec_of_mem hf
  have hsum : ∀ f ∈ relativeSpace Y, ∑ s, w s * formSq (G s) (fderiv ℝ F (x s) (stateDirection X f)) =
      f ⬝ᵥ K *ᵥ f := by
    intro f hf
    refine Eq.trans (sum_congr rfl fun s _ => ?_) (sensitivity_quad w hw0 G hG J X hPB (hmem f hf)).symm
    exact congrArg (w s * ·) (formSq_jacobian (G s) F (x s) X f)
  refine ⟨⟨sensitivityForm_posSemidef L PB, sensitivityForm_formula w hw0 G hG J X hPB⟩, ?_, ?_,
    ⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · -- 2
    intro f hf
    have h2 := sensitivity_quad w hw0 G hG J X hPB (hmem f hf)
    have h1 : ∑ s, w s * ∑ i, ((hG s).sqrt *ᵥ (J s *ᵥ (X *ᵥ f))) i ^ 2 =
        ∑ s, w s * ((J s *ᵥ (X *ᵥ f)) ⬝ᵥ (G s *ᵥ (J s *ᵥ (X *ᵥ f)))) :=
      sum_congr rfl fun s _ => by rw [sqrt_sum_sq (hG s)]
    exact ⟨h2.trans h1.symm, h2⟩
  · -- 3
    intro o' _ _ A S c G' hG' T F' x' hA hS hx' hF' hev hT
    have hrel : relativeProj (remainderTable (A * X + S) P0) = PB := by
      rw [remainderTable_add_of_rows A hP0 hS]
      exact relativeProj_mul_unit hA _
    rw [hrel]
    have hJ : ∀ s, jacobian F' (x' s) * A = T s * J s := by
      intro s
      rw [hx' s]
      exact jacobian_chain A (c s) (x s) (T s) (hF s) (by rw [← hx' s]; exact hF' s) (hev s)
    exact sensitivityForm_transport w hw0 G hG J X G' hG' (fun s => jacobian F' (x' s)) (A * X + S)
      A T hPB (affine_mul_relativeProj A hP0 hS) hJ hT
  · -- 4, first part
    exact fun f hf => sensitivity_kernel w hw G hG J X hPB (hmem f hf)
  · -- 4, second part
    intro hpd f hf
    refine (sensitivity_kernel w hw G hG J X hPB (hmem f hf)).trans (forall_congr' fun s => ?_)
    exact ⟨fun h => eq_zero_of_posDef (hpd s) h, fun h => by rw [h, Matrix.mulVec_zero]⟩
  · -- 5
    exact fun Gs hGs f hf hf0 => sensitivity_pos hP0 Gs hGs hf hf0
  · -- 6
    exact fun L' δ h => sensitivityForm_perturb L L' PB δ h
  · -- 7
    intro f hf
    have := finiteSensitivity_tendsto F x w G X f hF
    rwa [hsum f hf] at this
  · -- 8
    intro f hf t M₀ ht hdiff hlip
    have h := finiteSensitivity_lipschitz w hw0 hw1 G hG F x X f t M₀ ht hdiff hlip
    rwa [hsum f hf] at h

/-! ### Definition 402. Level-wise score functions -/

/- Definition 402: `PositiveLaw`, `NestedObservations`, `scoreFn`, `condExp`, `obsLaw`, `fisherForm`,
`levelScore`, `levelFisher`, `obsKernel`, `inducedQuotMap` in `Section05/Definitions.lean`. The set of
outcomes is finite, and the definitions do not depend on the use in Lemma 403. -/

/-! ### Lemma 403. Decomposition of the Fisher form -/

/-- Lemma 403. Decomposition of the Fisher form. `Q` is a positive law of class `C¹` on a finite set
of outcomes and `O` the nested observations `C_0, ..., C_m`. Item 1: the Fisher form is the sum of the
level forms. Item 2: the space `K_j` of first-order invariance of the law of `C_j` is the set of `v`
with `Σ_{i ≤ j} I_i(v, ·) = 0`. Item 3: `K_j ⊆ K_{j-1}`, the form `I_j` vanishes between `K_j` and
`K_{j-1}`, and is positive definite on the quotient. Item 4: the transport along a map `F` with
`Q = Q' ∘ F`. Item 5: the induced map of the quotients `K_{j-1} / K_j` is injective and isometric.
Item 6: the induced maps are compatible with compositions, and need not be surjective (an example
with the maps `F = 0`, the uniform law `Q₁` and the law `Q₂(true) = (2 + sin z) / 4`). -/
theorem fisher_decomposition {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {Y : Type*}
    [Fintype Y] {α : Type*} {m : ℕ} (Q : PositiveLaw E Y) (O : NestedObservations Y α m) (z : E) :
    -- 1. the Fisher form decomposes
    (∀ v w, fisherForm Q z v w = ∑ j ∈ Icc 1 m, levelFisher Q O j z v w) ∧
    -- 2. the spaces of first-order invariance
    (∀ j ≤ m, ((obsKernel Q O j z : Submodule ℝ E) : Set E) =
      {v | ∀ w, ∑ i ∈ Icc 1 j, levelFisher Q O i z v w = 0}) ∧
    -- 3. positive definiteness on the quotient
    (∀ j, 1 ≤ j → j ≤ m →
      obsKernel Q O j z ≤ obsKernel Q O (j - 1) z ∧
      (∀ v ∈ obsKernel Q O j z, ∀ w ∈ obsKernel Q O (j - 1) z, levelFisher Q O j z v w = 0) ∧
      (∀ v ∈ obsKernel Q O (j - 1) z,
        0 ≤ levelFisher Q O j z v v ∧ (levelFisher Q O j z v v = 0 ↔ v ∈ obsKernel Q O j z))) ∧
    -- 4. transport along an actual transition
    (∀ {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] (Q' : PositiveLaw E' Y)
      (F : E → E'), (∀ z', Q.prob z' = Q'.prob (F z')) → DifferentiableAt ℝ F z →
      (∀ j, 1 ≤ j → j ≤ m → ∀ v w,
        levelFisher Q O j z v w = levelFisher Q' O j (F z) (fderiv ℝ F z v) (fderiv ℝ F z w)) ∧
      (∀ j ≤ m, obsKernel Q O j z =
        (obsKernel Q' O j (F z)).comap (fderiv ℝ F z : E →ₗ[ℝ] E'))) ∧
    -- 5. the induced injective isometric map of the quotients
    (∀ {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] (Q' : PositiveLaw E' Y)
      (F : E → E'), (∀ z', Q.prob z' = Q'.prob (F z')) → DifferentiableAt ℝ F z →
      ∀ j, 1 ≤ j → j ≤ m →
        (∀ v ∈ obsKernel Q O (j - 1) z, fderiv ℝ F z v ∈ obsKernel Q' O (j - 1) (F z)) ∧
        (∀ v ∈ obsKernel Q O j z, fderiv ℝ F z v ∈ obsKernel Q' O j (F z)) ∧
        (∀ (v : E) (hv : v ∈ obsKernel Q O (j - 1) z)
          (hv' : fderiv ℝ F z v ∈ obsKernel Q' O (j - 1) (F z)),
          inducedQuotMap (fderiv ℝ F z : E →ₗ[ℝ] E') (obsKernel Q O (j - 1) z) (obsKernel Q O j z)
            (obsKernel Q' O (j - 1) (F z)) (obsKernel Q' O j (F z))
            (Submodule.Quotient.mk ⟨v, hv⟩) = Submodule.Quotient.mk ⟨fderiv ℝ F z v, hv'⟩) ∧
        Function.Injective (inducedQuotMap (fderiv ℝ F z : E →ₗ[ℝ] E') (obsKernel Q O (j - 1) z)
          (obsKernel Q O j z) (obsKernel Q' O (j - 1) (F z)) (obsKernel Q' O j (F z))) ∧
        (∀ v ∈ obsKernel Q O (j - 1) z, ∀ w ∈ obsKernel Q O (j - 1) z,
          levelFisher Q' O j (F z) (fderiv ℝ F z v) (fderiv ℝ F z w) = levelFisher Q O j z v w)) ∧
    -- 6. consistency with compositions, and the map need not be surjective
    (∀ {E' E'' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [NormedAddCommGroup E'']
      [NormedSpace ℝ E''] (Q' : PositiveLaw E' Y) (Q'' : PositiveLaw E'' Y) (F : E → E')
      (F' : E' → E''), (∀ z', Q.prob z' = Q'.prob (F z')) → (∀ z', Q'.prob z' = Q''.prob (F' z')) →
      DifferentiableAt ℝ F z → DifferentiableAt ℝ F' (F z) → ∀ j, 1 ≤ j → j ≤ m →
        inducedQuotMap (fderiv ℝ (F' ∘ F) z : E →ₗ[ℝ] E'') (obsKernel Q O (j - 1) z)
          (obsKernel Q O j z) (obsKernel Q'' O (j - 1) (F' (F z))) (obsKernel Q'' O j (F' (F z))) =
        (inducedQuotMap (fderiv ℝ F' (F z) : E' →ₗ[ℝ] E'') (obsKernel Q' O (j - 1) (F z))
          (obsKernel Q' O j (F z)) (obsKernel Q'' O (j - 1) (F' (F z)))
          (obsKernel Q'' O j (F' (F z)))) ∘ₗ
        (inducedQuotMap (fderiv ℝ F z : E →ₗ[ℝ] E') (obsKernel Q O (j - 1) z)
          (obsKernel Q O j z) (obsKernel Q' O (j - 1) (F z)) (obsKernel Q' O j (F z)))) ∧
    (∃ (Q₁ Q₂ : PositiveLaw ℝ Bool) (O₁ : NestedObservations Bool Bool 1) (F : ℝ → ℝ) (z₁ : ℝ),
      (∀ z', Q₁.prob z' = Q₂.prob (F z')) ∧ DifferentiableAt ℝ F z₁ ∧
      ¬ Function.Surjective (inducedQuotMap (fderiv ℝ F z₁ : ℝ →ₗ[ℝ] ℝ) (obsKernel Q₁ O₁ 0 z₁)
        (obsKernel Q₁ O₁ 1 z₁) (obsKernel Q₂ O₁ 0 (F z₁)) (obsKernel Q₂ O₁ 1 (F z₁)))) := by
  have hq := Q.pos z
  refine ⟨fun v w => fisherForm_eq_sum Q O z v w, ?_, ?_, ?_, ?_, ?_, fisher_counterexample⟩
  · -- 2
    intro j hj
    ext v
    show v ∈ obsKernel Q O j z ↔ ∀ w, ∑ i ∈ Icc 1 j, levelFisher Q O i z v w = 0
    rw [mem_obsKernel_iff]
    constructor
    · intro h w
      have h0 : condExp (Q.prob z) (O.obs j) (scoreFn Q z v) = 0 := funext h
      rw [tele Q O z v w j hj, h0, ipw_zero_left]
    · intro h y
      have h1 := h v
      rw [tele Q O z v v j hj] at h1
      exact ipw_self_eq_zero hq h1 y
  · -- 3
    intro j hj1 hjm
    obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    have hj' : j' < m := by omega
    simp only [Nat.add_sub_cancel]
    have first : ∀ v ∈ obsKernel Q O (j' + 1) z, v ∈ obsKernel Q O j' z := by
      intro v hv
      have hA : condExp (Q.prob z) (O.obs (j' + 1)) (scoreFn Q z v) = 0 :=
        funext ((mem_obsKernel_iff Q O (j' + 1) z v).1 hv)
      have hp := ipw_level hq O hj' (scoreFn Q z v) (scoreFn Q z v)
      rw [hA, ipw_zero_left] at hp
      have h1 := ipw_self_nonneg hq (condExp (Q.prob z) (O.obs j') (scoreFn Q z v))
      have h2 := ipw_self_nonneg hq (0 - condExp (Q.prob z) (O.obs j') (scoreFn Q z v))
      have hz : ipw (Q.prob z) (condExp (Q.prob z) (O.obs j') (scoreFn Q z v))
          (condExp (Q.prob z) (O.obs j') (scoreFn Q z v)) = 0 := by linarith
      exact (mem_obsKernel_iff Q O j' z v).2 (ipw_self_eq_zero hq hz)
    have second : ∀ v ∈ obsKernel Q O (j' + 1) z, ∀ w, levelFisher Q O (j' + 1) z v w = 0 := by
      intro v hv w
      have hA : condExp (Q.prob z) (O.obs (j' + 1)) (scoreFn Q z v) = 0 :=
        funext ((mem_obsKernel_iff Q O (j' + 1) z v).1 hv)
      have ha : condExp (Q.prob z) (O.obs j') (scoreFn Q z v) = 0 :=
        funext ((mem_obsKernel_iff Q O j' z v).1 (first v hv))
      unfold levelFisher levelScore
      simp [hA, ha]
    refine ⟨first, fun v hv w _ => second v hv w, ?_⟩
    intro v hv
    have ha : condExp (Q.prob z) (O.obs j') (scoreFn Q z v) = 0 :=
      funext ((mem_obsKernel_iff Q O j' z v).1 hv)
    have hlf : levelFisher Q O (j' + 1) z v v = ipw (Q.prob z)
        (fun y => levelScore Q O (j' + 1) z v y) (fun y => levelScore Q O (j' + 1) z v y) := rfl
    refine ⟨by rw [hlf]; exact ipw_self_nonneg hq _, ⟨fun h0 => ?_, fun hv' => second v hv' v⟩⟩
    rw [hlf] at h0
    have h1 := ipw_self_eq_zero hq h0
    refine (mem_obsKernel_iff Q O (j' + 1) z v).2 fun y => ?_
    have h2 := h1 y
    unfold levelScore at h2
    simp only [Nat.add_sub_cancel, ha, Pi.zero_apply, sub_zero] at h2
    exact h2
  · -- 4
    intro E' _ _ Q' F h hF
    exact ⟨fun j _ _ v w => levelFisher_comp Q Q' O F h z hF j v w,
      fun j _ => obsKernel_comap Q Q' O F h z hF j⟩
  · -- 5
    intro E' _ _ Q' F h hF j _ _
    have hc : ∀ i, ∀ v ∈ obsKernel Q O i z, fderiv ℝ F z v ∈ obsKernel Q' O i (F z) := by
      intro i v hv
      rw [obsKernel_comap Q Q' O F h z hF i] at hv
      exact hv
    refine ⟨hc (j - 1), hc j, ?_, ?_, ?_⟩
    · intro v hv hv'
      exact inducedQuotMap_mk _ _ _ _ _ (hc (j - 1)) (hc j) v hv hv'
    · refine inducedQuotMap_injective _ _ _ _ _ (hc (j - 1)) (hc j) ?_
      intro v _ hv'
      rw [obsKernel_comap Q Q' O F h z hF j]
      exact hv'
    · intro v _ w _
      exact (levelFisher_comp Q Q' O F h z hF j v w).symm
  · -- 6, composition
    intro E' E'' _ _ _ _ Q' Q'' F F' h1 h2 hF hF' j _ _
    have hc1 : ∀ i, ∀ v ∈ obsKernel Q O i z, fderiv ℝ F z v ∈ obsKernel Q' O i (F z) := by
      intro i v hv
      rw [obsKernel_comap Q Q' O F h1 z hF i] at hv
      exact hv
    have hc2 : ∀ i, ∀ v ∈ obsKernel Q' O i (F z),
        fderiv ℝ F' (F z) v ∈ obsKernel Q'' O i (F' (F z)) := by
      intro i v hv
      rw [obsKernel_comap Q' Q'' O F' h2 (F z) hF' i] at hv
      exact hv
    have hc : (fderiv ℝ (F' ∘ F) z : E →ₗ[ℝ] E'') =
        (fderiv ℝ F' (F z) : E' →ₗ[ℝ] E'') ∘ₗ (fderiv ℝ F z : E →ₗ[ℝ] E') := by
      rw [fderiv_comp z hF' hF]
      rfl
    rw [hc]
    exact inducedQuotMap_comp _ _ _ _ _ _ _ _ (hc1 (j - 1)) (hc1 j) (hc2 (j - 1)) (hc2 j)

/-! ### Definition 404. Within-fiber variability -/

/- Definition 404: `condMean`, `fiberVariability`; the pair condition of Theorem 405 is `FiberBounds`
in `Section05/Definitions.lean`. -/

/-! ### Theorem 405. Transport of the within-fiber variability -/

/-- Theorem 405. Transport of the within-fiber variability. `ν` is a probability on the cases and
`W j` the state at the boundary `j`, with `W (j + 1) = T j ∘ W j`, in a Hilbert space `V j`. Item 1: if
`m_j ‖a - a'‖ ≤ ‖T_j a - T_j a'‖ ≤ b_j ‖a - a'‖` on the pairs of one class, `0 ≤ m_j`, then
`m_j² V_j ≤ V_{j+1} ≤ b_j² V_j`; the sign of `m_j` is needed, since for a negative `m_j` the lower bound
of the norm is vacuous and the inequality fails. Item 2: for positive `m_j` on `[e, l)` the variability at
the early boundary is bounded by that at the late boundary divided by `(∏ m_j)²`. Item 1 uses
`operationalPair_square_bound`. -/
theorem fiber_variability_transport {D A : Type*} [Fintype D] (ν : D → ℝ) (hν : ∀ d, 0 ≤ ν d)
    (hν1 : ∑ d, ν d = 1) (I : D → A) {V : ℕ → Type*} [∀ j, NormedAddCommGroup (V j)]
    [∀ j, InnerProductSpace ℝ (V j)] (T : ∀ j, V j → V (j + 1)) (W : ∀ j, D → V j)
    (hW : ∀ j d, W (j + 1) d = T j (W j d)) (m b : ℕ → ℝ) :
    -- 1. one transition
    (∀ j, 0 ≤ m j → FiberBounds I (W j) (T j) (m j) (b j) →
      m j ^ 2 * fiberVariability ν I (W j) ≤ fiberVariability ν I (W (j + 1)) ∧
      fiberVariability ν I (W (j + 1)) ≤ b j ^ 2 * fiberVariability ν I (W j)) ∧
    -- 2. from the early boundary `e` to the late boundary `l`
    (∀ e l, e ≤ l → (∀ j ∈ Ico e l, 0 < m j ∧ FiberBounds I (W j) (T j) (m j) (b j)) →
      fiberVariability ν I (W e) ≤ fiberVariability ν I (W l) / (∏ j ∈ Ico e l, m j) ^ 2) := by
  have item1 : ∀ j, 0 ≤ m j → FiberBounds I (W j) (T j) (m j) (b j) →
      m j ^ 2 * fiberVariability ν I (W j) ≤ fiberVariability ν I (W (j + 1)) ∧
      fiberVariability ν I (W (j + 1)) ≤ b j ^ 2 * fiberVariability ν I (W j) := by
    intro j hmj hfb
    have pair : ∀ d d', I d = I d' →
        m j ^ 2 * ‖W j d - W j d'‖ ^ 2 ≤ ‖W (j + 1) d - W (j + 1) d'‖ ^ 2 ∧
        ‖W (j + 1) d - W (j + 1) d'‖ ^ 2 ≤ b j ^ 2 * ‖W j d - W j d'‖ ^ 2 := by
      intro d d' hI
      obtain ⟨h1, h2⟩ := hfb d d' hI
      rw [hW j d, hW j d']
      exact operationalPair_square_bound _ _ _ _ (norm_nonneg _) hmj h1 h2
    exact ⟨fiberVariability_pairs_mono' ν hν I (W j) (W (j + 1)) (m j ^ 2)
        fun d d' hI => (pair d d' hI).1,
      fiberVariability_pairs_mono ν hν I (W j) (W (j + 1)) (b j ^ 2)
        fun d d' hI => (pair d d' hI).2⟩
  refine ⟨item1, ?_⟩
  intro e l hel hyp
  induction l, hel using Nat.le_induction with
  | base => simp
  | succ l hel ih =>
    have hyp' : ∀ j ∈ Ico e l, 0 < m j ∧ FiberBounds I (W j) (T j) (m j) (b j) :=
      fun j hj => hyp j (by simp only [mem_Ico] at hj ⊢; omega)
    have ih := ih hyp'
    obtain ⟨hm, hfb⟩ := hyp l (by simp only [mem_Ico]; omega)
    have h1 := (item1 l hm.le hfb).1
    have hP : 0 < ∏ j ∈ Ico e l, m j := prod_pos fun j hj => (hyp' j hj).1
    rw [prod_Ico_succ_top hel, mul_pow]
    have h2 : fiberVariability ν I (W l) ≤ fiberVariability ν I (W (l + 1)) / m l ^ 2 := by
      rw [le_div_iff₀ (pow_pos hm 2)]
      linarith
    calc fiberVariability ν I (W e) ≤ fiberVariability ν I (W l) / (∏ j ∈ Ico e l, m j) ^ 2 := ih
      _ ≤ (fiberVariability ν I (W (l + 1)) / m l ^ 2) / (∏ j ∈ Ico e l, m j) ^ 2 := by
          gcongr
      _ = fiberVariability ν I (W (l + 1)) / ((∏ j ∈ Ico e l, m j) ^ 2 * m l ^ 2) := by
          rw [div_div, mul_comm (m l ^ 2)]

/-! ### Definition 407. Transfer defect -/

/- Definition 407: `quotDist` (the distance `d_j` of the observational factor), `transport` (the composite
of the transitions) and `transferDefect` (the local transfer defect) in `Section05/Definitions.lean`. -/

/-! ### Theorem 408. Observational transport -/

/-- Theorem 408. Observational transport. `S j` are the state spaces, `R j` the observations into a
metric space `Y`, `T j` the transitions with `R j = R (j + 1) ∘ T j`, `A j` the local operators and
`x j = T^j x_0` the reference states. Item 1: `T_j` induces an isometric embedding of the observational
factors. Item 2: the diagram defect over `k` boundaries from `e` is bounded by the sum of the local
transfer defects (it uses `operationalDefect_telescope`). Item 3: zero local defects give zero diagram
defect. Item 4: an aligned diagram preserves the defects. -/
theorem observational_transport {S : ℕ → Type u} {Y : Type v} [MetricSpace Y]
    (R : ∀ j, S j → Y) (T : ∀ j, S j → S (j + 1)) (hR : ∀ j a, R j a = R (j + 1) (T j a))
    (A : ∀ j, S j → S j) (x : ∀ j, S j) (hx : ∀ j, x (j + 1) = T j (x j)) :
    -- 1. isometric embedding of the observational factors
    (∀ j, ∃ φ : Quotient (eqRel (R j)) → Quotient (eqRel (R (j + 1))),
      (∀ a, φ (Quotient.mk _ a) = Quotient.mk _ (T j a)) ∧ Function.Injective φ ∧
      ∀ p q, quotDist (R (j + 1)) (φ p) (φ q) = quotDist (R j) p q) ∧
    -- 2. the bound of the diagram defect
    (∀ e k, dist (R (e + k) (transport T e k (A e (x e)))) (R (e + k) (A (e + k) (x (e + k)))) ≤
      ∑ j ∈ range k, transferDefect R T A x (e + j)) ∧
    -- 3. zero local defects
    (∀ e k, (∀ j ∈ range k, transferDefect R T A x (e + j) = 0) →
      R (e + k) (transport T e k (A e (x e))) = R (e + k) (A (e + k) (x (e + k)))) ∧
    -- 4. an aligned diagram preserves the defects
    (∀ {S' : ℕ → Type*} {Y' : Type*} [MetricSpace Y'] (R' : ∀ j, S' j → Y')
      (T' : ∀ j, S' j → S' (j + 1)) (A' : ∀ j, S' j → S' j) (x' : ∀ j, S' j)
      (φ : ∀ j, S j → S' j) (ψ : Y → Y'),
      (∀ a b, dist (ψ a) (ψ b) = dist a b) → (∀ j a, φ (j + 1) (T j a) = T' j (φ j a)) →
      (∀ j a, φ j (A j a) = A' j (φ j a)) → (∀ j a, R' j (φ j a) = ψ (R j a)) →
      (∀ j, x' j = φ j (x j)) → ∀ j, transferDefect R' T' A' x' j = transferDefect R T A x j) := by
  have hobs : ∀ e k a, R (e + k) (transport T e k a) = R e a := by
    intro e k
    induction k with
    | zero => intro a; rfl
    | succ k ih => intro a; exact (hR (e + k) _).symm.trans (ih a)
  have item2 : ∀ e k, dist (R (e + k) (transport T e k (A e (x e))))
      (R (e + k) (A (e + k) (x (e + k)))) ≤ ∑ j ∈ range k, transferDefect R T A x (e + j) := by
    intro e k
    have h := operationalDefect_telescope (fun i => R (e + i) (A (e + i) (x (e + i)))) k
    have e1 : R (e + k) (transport T e k (A e (x e))) = R (e + 0) (A (e + 0) (x (e + 0))) :=
      hobs e k _
    rw [e1]
    refine h.trans (le_of_eq (sum_congr rfl fun j _ => ?_))
    show dist (R (e + j) (A (e + j) (x (e + j)))) (R (e + (j + 1)) (A (e + (j + 1)) (x (e + (j + 1))))) =
      transferDefect R T A x (e + j)
    have hx' : x (e + (j + 1)) = T (e + j) (x (e + j)) := hx (e + j)
    rw [hR (e + j) (A (e + j) (x (e + j))), hx']
    rfl
  refine ⟨?_, item2, ?_, ?_⟩
  · intro j
    have hcomp : ∀ a b, eqRel (R j) a b → eqRel (R (j + 1)) (T j a) (T j b) := by
      intro a b hab
      have hab' : R j a = R j b := hab
      show R (j + 1) (T j a) = R (j + 1) (T j b)
      rw [← hR j a, ← hR j b]
      exact hab'
    refine ⟨Quotient.map (T j) hcomp, fun a => rfl, ?_, ?_⟩
    · intro p q
      induction p using Quotient.inductionOn with
      | h a =>
        induction q using Quotient.inductionOn with
        | h b =>
          intro hpq
          have hpq' : R (j + 1) (T j a) = R (j + 1) (T j b) := Quotient.exact hpq
          apply Quotient.sound
          show R j a = R j b
          rw [hR j a, hR j b]
          exact hpq'
    · intro p q
      induction p using Quotient.inductionOn with
      | h a =>
        induction q using Quotient.inductionOn with
        | h b =>
          show dist (R (j + 1) (T j a)) (R (j + 1) (T j b)) = dist (R j a) (R j b)
          rw [← hR j a, ← hR j b]
  · intro e k hk
    have h := item2 e k
    rw [sum_eq_zero hk] at h
    exact dist_le_zero.1 h
  · intro S' Y' _ R' T' A' x' φ ψ hψ hT hA hRψ hx' j
    unfold transferDefect
    rw [hx' j, ← hA j (x j), ← hT j (A j (x j)), hRψ (j + 1) (T j (A j (x j))), ← hT j (x j),
      ← hA (j + 1) (T j (x j)), hRψ (j + 1) (A (j + 1) (T j (x j)))]
    exact hψ _ _

/-! ### Definition 409. Quadratic sensitivity -/

/- Definition 409 is used only by Lemma 410 and is not defined here. -/

/-! ### Lemma 410. Trace of the compression -/

/- Lemma 410 is a standard fact (the trace of the compression of a form to a sum of subspaces, linear
algebra) and is not proved here. -/

/-! ### Definition 411. Admissible curve and input reading -/

/- Definition 411: `AdmissibleSection` and `sectionBound` in `Section05/Definitions.lean`. -/

/-! ### Theorem 412. Derivative estimate and integration along the curve -/

section Curve

variable {ι o r : Type*} [Fintype ι] [DecidableEq ι] [Fintype o] [DecidableEq o] [Fintype r]
  [DecidableEq r]

open scoped Matrix.L2OpNorm in
/-- Theorem 412. Derivative estimate with the pseudoinverse. `G` is the complete response, `b` the
input reading. Item 1: along an admissible section `‖(G ∘ w)'‖ ≤ ‖V P‖ ‖P w'‖ + ‖V J⁺‖ ‖(b ∘ w)'‖`
with `V = DG|_T` and `J = Db|_T`, `J⁺` the pseudoinverse. Item 2: for a chain of smooth and finite
comparisons from `z₀` to `z`, `‖G z - G z₀‖ ≤ B`, the sum of the integrals of the bound and of the
bounds of the finite comparisons. Item 3: if the reading `b` is constant along the section, the integral
of the bound is the integral of `‖DG P‖ ‖w'‖`. -/
theorem response_estimate (G : EuclideanSpace ℝ ι → EuclideanSpace ℝ o)
    (b : EuclideanSpace ℝ ι → EuclideanSpace ℝ r) :
    -- 1. the derivative estimate
    (∀ sec : AdmissibleSection G b, ∀ τ ∈ Set.Icc sec.lo sec.hi,
      let V := jacobian G (sec.w τ) * sec.PT τ
      let J := jacobian b (sec.w τ) * sec.PT τ
      ‖deriv (fun τ' => G (sec.w τ')) τ‖ ≤
        ‖V * sec.P τ‖ * ‖mcl (sec.P τ) (deriv sec.w τ)‖ +
          ‖V * Support.pinv J‖ * ‖deriv (fun τ' => b (sec.w τ')) τ‖) ∧
    -- 2. integration along a chain
    (∀ z₀ z B, ResponseChain G b z₀ z B → ‖G z - G z₀‖ ≤ B) ∧
    -- 3. constant input reading
    (∀ sec : AdmissibleSection G b, (∀ τ ∈ Set.Icc sec.lo sec.hi, b (sec.w τ) = b (sec.w sec.lo)) →
      ∫ τ in sec.lo..sec.hi, sectionBound G b sec.w sec.PT sec.P τ =
        ∫ τ in sec.lo..sec.hi, ‖jacobian G (sec.w τ) * sec.P τ‖ * ‖deriv sec.w τ‖) :=
  ⟨fun sec _ hτ => estimate_one sec hτ, fun _ _ _ h => chain_bound h,
    fun sec hb => constant_reading sec hb⟩

/-! ### Corollary 413. Constant response on a class -/

open scoped Matrix.L2OpNorm in
/-- Corollary 413. Item 1: if the reading `b` is constant on a class `cls`, any two states of the class
are joined by a finite chain of admissible smooth sections inside the class, and `DG P = 0` along all
such sections, then `G` is constant on the class. Item 2: the response at `z` is within `e₀ + B` of any
point `P₀` when the response at the base state `z₀` is within `e₀` of it and `B` is the sum of the chain
from `z₀` to `z`. -/
theorem response_corollary (G : EuclideanSpace ℝ ι → EuclideanSpace ℝ o)
    (b : EuclideanSpace ℝ ι → EuclideanSpace ℝ r) :
    -- 1. constant response on a class with `V P = 0`
    (∀ cls : Set (EuclideanSpace ℝ ι), (∀ z ∈ cls, ∀ z' ∈ cls, b z = b z') →
      (∀ z ∈ cls, ∀ z' ∈ cls, Relation.ReflTransGen (fun u u' => ∃ sec : AdmissibleSection G b,
        sec.w sec.lo = u ∧ sec.w sec.hi = u' ∧ ∀ τ ∈ Set.Icc sec.lo sec.hi, sec.w τ ∈ cls) z z') →
      (∀ sec : AdmissibleSection G b, (∀ τ ∈ Set.Icc sec.lo sec.hi, sec.w τ ∈ cls) →
        ∀ τ ∈ Set.Icc sec.lo sec.hi, jacobian G (sec.w τ) * sec.P τ = 0) →
      ∀ z ∈ cls, ∀ z' ∈ cls, G z = G z') ∧
    -- 2. the bound from a base error
    (∀ (z₀ z : EuclideanSpace ℝ ι) (B e₀ : ℝ) (P₀ : EuclideanSpace ℝ o),
      ResponseChain G b z₀ z B → ‖G z₀ - P₀‖ ≤ e₀ → ‖G z - P₀‖ ≤ e₀ + B) := by
  refine ⟨?_, ?_⟩
  · intro cls hb hconn hzero z hz z' hz'
    have key : ∀ u u', (∃ sec : AdmissibleSection G b, sec.w sec.lo = u ∧ sec.w sec.hi = u' ∧
        ∀ τ ∈ Set.Icc sec.lo sec.hi, sec.w τ ∈ cls) → G u = G u' := by
      rintro u u' ⟨sec, hlo, hhi, hmem⟩
      have hbc : ∀ τ ∈ Set.Icc sec.lo sec.hi, b (sec.w τ) = b (sec.w sec.lo) :=
        fun τ hτ => hb _ (hmem τ hτ) _ (hmem sec.lo ⟨le_rfl, sec.lo_lt.le⟩)
      have h1 := section_change_le sec
      rw [constant_reading sec hbc] at h1
      have h2 : ∫ τ in sec.lo..sec.hi, ‖jacobian G (sec.w τ) * sec.P τ‖ * ‖deriv sec.w τ‖ = 0 := by
        have : ∫ τ in sec.lo..sec.hi, ‖jacobian G (sec.w τ) * sec.P τ‖ * ‖deriv sec.w τ‖ =
            ∫ τ in sec.lo..sec.hi, (0 : ℝ) := by
          refine intervalIntegral.integral_congr fun τ hτ => ?_
          rw [Set.uIcc_of_le sec.lo_lt.le] at hτ
          simp only [hzero sec hmem τ hτ, norm_zero, zero_mul]
        rw [this, intervalIntegral.integral_zero]
      rw [h2] at h1
      have h3 : G (sec.w sec.hi) - G (sec.w sec.lo) = 0 := norm_le_zero_iff.1 h1
      rw [← hlo, ← hhi]
      exact (sub_eq_zero.1 h3).symm
    have hrt := hconn z hz z' hz'
    clear hz hz' hconn
    induction hrt with
    | refl => rfl
    | tail _ hbc ih => exact ih.trans (key _ _ hbc)
  · intro z₀ z B e₀ P₀ hch he
    have h1 := chain_bound hch
    have h2 := norm_sub_le_norm_sub_add_norm_sub (G z) (G z₀) P₀
    linarith

end Curve

end
end LTIntRelease.LTInt.Ch4
