/- Chapter 1, Section 1.3 of the paper: "Consistent Transformations and Symmetries".
Definitions 22, 24, 25, 26, 27, 29, 31, 34, 40, 41, 43 (in `Section03/Definitions.lean`).
Theorem 33, Theorem 35, Proposition 36, Proposition 37, Proposition 38, Lemma 39, Theorem 44. -/
import LTIntRelease.Chapter01.Section03.Lemmas

namespace LTIntRelease.LTInt.Ch1
open LTIntRelease.LTabs
open Asymptotics Filter Matrix
open scoped Topology Manifold ContDiff
noncomputable section
universe uG uH u

/- Definition 22: `changedStep`, `changedDomain` in `Section03/Definitions.lean`. -/

/- Definition 24: `A02.BiCausal` and `A02.PrefixCompatible` in
`Support/LTabs/A02/Coordinates.lean`. -/

/- Definition 25: `reparamStep`, `reparamDomain`, `DomainOver` in `Section03/Definitions.lean`
(on top of `A02.Reparam` in `Support/LTabs/A02/Reparam.lean`). -/

/- Definition 26: `transportedNormFn`, `transportedDistance`, `reparamDistance` in
`Section03/Definitions.lean`. -/

/- Definition 27: `observation`, `IsSymmetry`, `ActionPreserves` in `Section03/Definitions.lean`. -/

/- Definition 29: `orbitSet`, `stabilizerSet`, `fiberSet` in `Section03/Definitions.lean`. -/

/- Definition 31: `neutralDirections`, `orbitMap`, `orbitalDirections`, `IsOrbitCurve`,
`curveDirections` in `Section03/Definitions.lean`. -/

/-! ### Theorem 33. Exact and infinitesimal neutrality -/

/-- Theorem 33. Let `Θ ⊆ E` be open, every `f_x` continuously differentiable on `Θ`, and let a
group action of `G` on `Θ` preserve the observation. Then the orbital directions (of a Lie group
with a `C¹` action, and of any declared family of differentiable orbit curves) lie in the neutral
directions, the orbit keeps the observation exactly, a neutral direction changes every `f_x` by
`o(|t|)` along the line, and the estimate is uniform on every finite set of inputs. -/
theorem exact_and_infinitesimal_neutrality
    {Inp : Type*} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Y : Inp → Type*} [∀ x, NormedAddCommGroup (Y x)] [∀ x, NormedSpace ℝ (Y x)]
    [∀ x, FiniteDimensional ℝ (Y x)]
    (Θ : Set E) (hΘ : IsOpen Θ) (f : ∀ x, E → Y x) (hf : ∀ x, ContDiffOn ℝ 1 (f x) Θ)
    (G : Type*) [Group G] [MulAction G Θ]
    (hG : ActionPreserves G (fun x (θ : Θ) => f x θ)) :
    -- 1. the orbital directions are neutral
    (∀ θ : Θ,
      (∀ {EG : Type uG} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [FiniteDimensional ℝ EG]
          {HG : Type uH} [TopologicalSpace HG] (I : ModelWithCorners ℝ EG HG)
          [TopologicalSpace G] [ChartedSpace HG G] [LieGroup I ∞ G],
        (∀ η : Θ, ContMDiff I 𝓘(ℝ, E) 1 (orbitMap G η)) →
          orbitalDirections G I θ ≤ neutralDirections f θ) ∧
      (∀ 𝒞 : Set (ℝ → E), (∀ γ ∈ 𝒞, IsOrbitCurve G θ γ) →
          curveDirections 𝒞 ≤ neutralDirections f θ)) ∧
    -- 2. moving along the orbit preserves the observation exactly
    (∀ θ : Θ, orbitSet G θ ⊆ fiberSet (fun x (θ : Θ) => f x θ) θ) ∧
    -- 3. a neutral direction gives `o(|t|)` along the line, for each fixed input
    (∀ (θ : Θ) (v : E), v ∈ neutralDirections f θ → ∀ x : Inp,
        (fun t : ℝ => f x ((θ : E) + t • v) - f x θ) =o[𝓝 0] (fun t : ℝ => |t|)) ∧
    -- 4. for a finite set of inputs the estimate of item 3 is uniform
    (∀ (θ : Θ) (v : E), v ∈ neutralDirections f θ → ∀ S : Finset Inp, ∀ ε > 0,
        ∀ᶠ t in 𝓝 (0 : ℝ), ∀ x ∈ S, ‖f x ((θ : E) + t • v) - f x θ‖ ≤ ε * |t|) := by
  refine ⟨fun θ => ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · intro EG _ _ _ HG _ I _ _ _ hC1
    exact orbitalDirections_le_neutral G I hΘ f hf hG hC1 θ
  · intro 𝒞 h𝒞
    exact curveDirections_le_neutral Θ hΘ f hf G hG θ 𝒞 h𝒞
  · rintro θ η ⟨g, rfl⟩
    funext x
    exact preserves_apply f G hG g θ x
  · intro θ v hv x
    exact line_isLittleO Θ hΘ f hf θ v hv x
  · intro θ v hv S ε hε
    exact line_uniform Θ hΘ f hf θ v hv S ε hε

/- Definition 34: `CoordinateAgreementInstances`, `CoordinateAgreementFamilies`,
`CausalAgreementInstances`, `CausalAgreement`, the relations `CoordinatesAgreeInstances`,
`CoordinatesAgreeFamilies`, `CausallyAgreeInstances`, `CausallyAgreeFamilies`,
`RealizableSymmetry`, `ArchitecturallyRealized`, `FunctionalEquivalence` in
`Section03/Definitions.lean`. -/

/-! ### Theorem 35. Compatible action on a computation -/

set_option linter.unusedVariables false in
/-- Theorem 35. For each admissible length `n` (`0 < n ≤ cap`) let the computation `K n` be given by
a finite acyclic graph, and let `g` be an admissible transformation of the shared parameters, with
invertible maps `C n e` on the spaces of the edges. If the operator of every vertex satisfies the
equivariance condition on its admissible arguments, the domains of definition are preserved in both
directions, the maps on the positional states `pres e` are two-sided causal, and, when prefix
consistency is required, they commute with the restrictions to the first positions, then the states
reached by the computation are transformed by `x'_e = C_e x_e`; the observation is preserved when
the boundary maps are identities, and is equivariant in general. Condition 5 of the paper (on each
input edge the computation with `g θ` receives `x'_e = C_e x_e`) is the premise of the last part of
item 1 of the conclusion. The statement is for an arbitrary
graph computation `GraphComputation` (it covers different maps on different edges of one vertex).
The computation of Definition 1 is such a graph computation: `ArchitectureProfile.graphComputation`
(`Section03/Definitions.lean`) with the bridge lemma `ArchitectureProfile.graphComputation_isRun_iff`
(`Section03/Lemmas/Profile.lean`), and the version of this theorem for an architecture profile `σ`,
obtained by the substitution `K n = σ.graphComputation n`, `cap = C_σ`, is
`compatible_action_on_profile`; the preservation of the output `σ.output` of Definition 1 is
`compatible_action_preserves_output` (both in `Section03/Lemmas/Profile.lean`). -/
theorem compatible_action_on_computation
    {V Ed Θ : Type u} [Finite V] [Finite Ed] (cap : ℕ) (K : ℕ → GraphComputation V Ed Θ)
    (g : Θ ≃ Θ) (C : ∀ n e, (K n).space e ≃ (K n).space e)
    -- the positional states: the edges `e` with `Pos e` carry the states of the positions
    (Pos : Ed → Prop) (Ep : ∀ e, Pos e → ℕ → Type u)
    (pres : ∀ e (h : Pos e) n, (K n).space e ≃ A01.FamilyState (Ep e h) n)
    -- whether prefix consistency is required
    (needPrefix : Prop)
    -- 1. the equivariance condition at each vertex
    (h_node : ∀ n, 0 < n → n ≤ cap → ∀ v (x : ∀ e : (K n).graph.ins v, (K n).space e) (θ : Θ),
      (x, θ) ∈ (K n).dom v →
        (K n).op v (fun e : (K n).graph.ins v => C n e (x e)) ((K n).sel v (g θ)) =
          fun e : (K n).graph.outs v => C n e ((K n).op v x ((K n).sel v θ) e))
    -- 2. the domains of definition are preserved in both directions
    (h_dom : ∀ n, 0 < n → n ≤ cap → ∀ v (x : ∀ e : (K n).graph.ins v, (K n).space e) (θ : Θ),
      (x, θ) ∈ (K n).dom v ↔
        ((fun e : (K n).graph.ins v => C n e (x e)), g θ) ∈ (K n).dom v)
    -- 3. the maps on positional states are two-sided causal
    (h_causal : ∀ n, 0 < n → n ≤ cap → ∀ e (h : Pos e),
      A02.BiCausal ((((pres e h n).symm.trans (C n e)).trans (pres e h n) :
        A01.FamilyState (Ep e h) n ≃ A01.FamilyState (Ep e h) n)))
    -- 4. when prefix consistency is required, they commute with the restrictions
    (h_prefix : needPrefix → ∀ e (h : Pos e),
      A02.PrefixCompatible cap (fun n => ((pres e h n).symm.trans (C n e)).trans (pres e h n))) :
    ∀ n, 0 < n → n ≤ cap →
      -- 1. all states that the computation reaches are transformed by the rule `x'_e = C_e x_e`
      ((∀ θ s, (K n).IsRun θ s → (K n).IsRun (g θ) (fun e => C n e (s e))) ∧
        (∀ θ s', (K n).IsRun (g θ) s' → (K n).IsRun θ (fun e => (C n e).symm (s' e))) ∧
        -- condition 5: on each input edge the computation with the parameters `g θ`
        -- receives `x'_e = C_e x_e`
        (∀ θ s s', (K n).IsRun θ s → (K n).IsRun (g θ) s' →
          (∀ e ∈ (K n).inputEdges, s' e = C n e (s e)) → s' = fun e => C n e (s e))) ∧
      -- 2. if the maps on the input and on the observed output boundaries are identities,
      -- the observation is preserved
      (∀ O : Set Ed, (∀ e ∈ (K n).inputEdges ∪ O, C n e = Equiv.refl _) →
        ∀ θ x y, (K n).Observes O (g θ) x y ↔ (K n).Observes O θ x y) ∧
      -- 3. in general the observation is equivariant
      (∀ (O : Set Ed) θ (x y : ∀ e, (K n).space e),
        (K n).Observes O (g θ) (fun e => C n e (x e)) (fun e => C n e (y e)) ↔
          (K n).Observes O θ x y) := by
  intro n hn hcap
  exact GraphComputation.compatible_states (K := K n) g (C n) (h_node n hn hcap)
    (h_dom n hn hcap)

/-! ### Proposition 36. Residual addition -/

/-- Proposition 36. For the residual addition `R(x, z) = x + z` on a common space and linear maps
`C_x`, `C_z`, `C_out`, the node condition `R(C_x x, C_z z) = C_out R(x, z)` holds if
`C_x = C_z = C_out`, and, for free arguments, it forces `C_x = C_out` and `C_z = C_out`. -/
theorem residual_addition {W : Type*} [AddCommGroup W] [Module ℝ W]
    (Cx Cz Cout : W →ₗ[ℝ] W) :
    -- 1. `C_x = C_z = C_out` gives the node condition
    (Cx = Cout → Cz = Cout → ∀ x z : W, Cx x + Cz z = Cout (x + z)) ∧
    -- 2. for free arguments the equalities are necessary
    ((∀ x z : W, Cx x + Cz z = Cout (x + z)) → Cx = Cout ∧ Cz = Cout) := by
  refine ⟨fun h1 h2 x z => ?_, fun h => (A08.residual_add_iff Cx Cz Cout).1 h⟩
  rw [h1, h2, map_add]

/-! ### Proposition 37. Exact pairs for RMS normalization -/

/-- Proposition 37. Exact pairs of `C, C' ∈ GL(d)` with `n_ε(Cx) = C' n_ε(x)`, where `n_ε` is
`normMap` of Definition 19: for `ε > 0` they are `C' = C` with `C` orthogonal; for `ε = 0` on
`x ≠ 0` they are `C = λQ`, `C' = Q`, `λ > 0`, `QᵀQ = I`. Vectors are `Fin d → ℝ` with
`‖x‖₂² = ∑ x_j²`. -/
theorem rms_exact_pairs (d : ℕ) (hd : 1 ≤ d) (C C' : Matrix.GeneralLinearGroup (Fin d) ℝ) :
    -- 1. fixed `ε > 0`
    (∀ ε : ℝ, 0 < ε →
      ((∀ x : Fin d → ℝ, normMap ε ((C : Matrix (Fin d) (Fin d) ℝ) *ᵥ x) =
          (C' : Matrix (Fin d) (Fin d) ℝ) *ᵥ normMap ε x) ↔
        (C' = C ∧
          (C : Matrix (Fin d) (Fin d) ℝ)ᵀ * (C : Matrix (Fin d) (Fin d) ℝ) = 1))) ∧
    -- 2. `ε = 0` on the domain `x ≠ 0`
    ((∀ x : Fin d → ℝ, x ≠ 0 → normMap 0 ((C : Matrix (Fin d) (Fin d) ℝ) *ᵥ x) =
        (C' : Matrix (Fin d) (Fin d) ℝ) *ᵥ normMap 0 x) ↔
      ∃ lam : ℝ, 0 < lam ∧ ∃ Q : Matrix (Fin d) (Fin d) ℝ, Qᵀ * Q = 1 ∧
        (C : Matrix (Fin d) (Fin d) ℝ) = lam • Q ∧ (C' : Matrix (Fin d) (Fin d) ℝ) = Q) :=
  ⟨fun ε hε => rms_item1 d hd C C' ε hε, rms_item2 d hd C C'⟩

/-! ### Proposition 38. Exact pairs for normalization with centering -/

/-- Proposition 38. With the centering `P = I - 𝟏𝟏ᵀ/d` (`centeringMatrix`, `centering` of
Definition 19), `E = im P`, `L = ker P` and the normalization operator `n_ε(Px)` (`normMap` of
Definition 19), exact pairs `C, C' ∈ GL(d)` with `n_ε(PCx) = C' n_ε(Px)`: for `ε > 0` they are
`PC = C'P` with `C'|_E` orthogonal; for `ε = 0`, `d ≥ 2`, on the domain `Px ≠ 0`, which `C`
preserves in both directions, the equality holds exactly when `C(L) = L`, `C'(E) = E`,
`PC|_E = λQ`, `C'|_E = Q`; for `d = 1` and `ε = 0` the domain is empty. -/
theorem ln_exact_pairs (d : ℕ) (hd : 1 ≤ d) (C C' : Matrix.GeneralLinearGroup (Fin d) ℝ) :
    -- 1. `ε > 0`
    (∀ ε : ℝ, 0 < ε →
      ((∀ x : Fin d → ℝ, normMap ε (centering d ((C : Matrix (Fin d) (Fin d) ℝ) *ᵥ x)) =
          (C' : Matrix (Fin d) (Fin d) ℝ) *ᵥ normMap ε (centering d x)) ↔
        (centeringMatrix d * (C : Matrix (Fin d) (Fin d) ℝ) =
            (C' : Matrix (Fin d) (Fin d) ℝ) * centeringMatrix d ∧
          (∀ y ∈ centeredSpace d, (C' : Matrix (Fin d) (Fin d) ℝ) *ᵥ y ∈ centeredSpace d) ∧
          ∀ y ∈ centeredSpace d, ∑ j, (((C' : Matrix (Fin d) (Fin d) ℝ) *ᵥ y) j) ^ 2 =
            ∑ j, (y j) ^ 2))) ∧
    -- 2. `ε = 0`, `d ≥ 2`, on the domain `Px ≠ 0`, which `C` preserves in both directions
    (2 ≤ d →
      (((∀ x : Fin d → ℝ, centering d ((C : Matrix (Fin d) (Fin d) ℝ) *ᵥ x) = 0 ↔
          centering d x = 0) ∧
        ∀ x : Fin d → ℝ, centering d x ≠ 0 →
          normMap 0 (centering d ((C : Matrix (Fin d) (Fin d) ℝ) *ᵥ x)) =
            (C' : Matrix (Fin d) (Fin d) ℝ) *ᵥ normMap 0 (centering d x)) ↔
        ((fun x => (C : Matrix (Fin d) (Fin d) ℝ) *ᵥ x) '' meanSpace d = meanSpace d ∧
          (fun x => (C' : Matrix (Fin d) (Fin d) ℝ) *ᵥ x) '' centeredSpace d = centeredSpace d ∧
          ∃ lam : ℝ, 0 < lam ∧
            (∀ y ∈ centeredSpace d, centering d ((C : Matrix (Fin d) (Fin d) ℝ) *ᵥ y) =
              lam • ((C' : Matrix (Fin d) (Fin d) ℝ) *ᵥ y)) ∧
            ∀ y ∈ centeredSpace d, ∑ j, (((C' : Matrix (Fin d) (Fin d) ℝ) *ᵥ y) j) ^ 2 =
              ∑ j, (y j) ^ 2))) ∧
    -- 3. for `d = 1` and `ε = 0` the domain is empty
    (d = 1 → {x : Fin d → ℝ | centering d x ≠ 0} = ∅) :=
  ⟨fun ε hε => ln_item1 d hd C C' ε hε, fun h2 => ln_item2_iff d h2 C C', ln_item3 d⟩

/-! ### Lemma 39. Symmetries of attention -/

/-- Lemma 39. For the positive-branch weight rows `a_j = w_j/W`, `a'_j = w'_j/W'` and values
`v_j`, `v'_j`: (1) `a' = a` iff the potentials are proportional, that is, their logarithms differ by
a common shift; (2) the equality of the aggregates is equivalent to
`∑ a'_j (v'_j - v_j) = -∑ (a'_j - a_j) v_j`; (3) the contragredient change `Q' = CQ`, `K' = C^{-ᵀ}K`
preserves the scalar product. -/
theorem attention_symmetries {J : Type*} [Fintype J] [Nonempty J] (w w' : J → ℝ)
    (hw : ∀ j, 0 < w j) (hw' : ∀ j, 0 < w' j) {V : Type*} [AddCommGroup V] [Module ℝ V]
    (v v' : J → V) {d : ℕ} (C : Matrix.GeneralLinearGroup (Fin d) ℝ) (q k : Fin d → ℝ) :
    -- 1. equality of the rows is proportionality of the potentials, i.e. a common shift of logarithms
    (((∀ j, w' j / ∑ i, w' i = w j / ∑ i, w i) ↔ ∃ κ : ℝ, 0 < κ ∧ ∀ j, w' j = κ * w j) ∧
      ((∃ κ : ℝ, 0 < κ ∧ ∀ j, w' j = κ * w j) ↔
        ∃ c : ℝ, ∀ j, Real.log (w' j) = Real.log (w j) + c)) ∧
    -- 2. the equality of the aggregates after a joint change of the weights and the values
    ((∑ j, (w' j / ∑ i, w' i) • v' j = ∑ j, (w j / ∑ i, w i) • v j) ↔
      ∑ j, (w' j / ∑ i, w' i) • (v' j - v j) =
        -∑ j, ((w' j / ∑ i, w' i) - (w j / ∑ i, w i)) • v j) ∧
    -- 3. the contragredient change of queries and keys preserves the scalar product
    (((C : Matrix (Fin d) (Fin d) ℝ) *ᵥ q) ⬝ᵥ
        ((((C⁻¹ : Matrix.GeneralLinearGroup (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ))ᵀ *ᵥ k) =
      q ⬝ᵥ k) :=
  ⟨⟨weights_eq_iff w w' hw hw', proportional_iff_log_shift w w' hw hw'⟩,
    aggregate_iff (fun j => w j / ∑ i, w i) (fun j => w' j / ∑ i, w' i) v v',
    contragredient_dot C q k⟩

/- Definition 40: `trajectory`, `IsAdmissibleTrajectory`, `IsAttained` in
`Section03/Definitions.lean`. -/

/- Definition 41: `A01.CausalBridgeOn` in `Support/LTabs/A01/Algebra.lean`. -/

/- Definition 43: `A01.diagramDefect` in `Support/LTabs/A01/Algebra.lean`, and the common
admissible domain of the defect `defectDomain` in `Section03/Definitions.lean`. -/

/-! ### Theorem 44. Commutativity of consistent computations -/

set_option linter.unusedVariables false in
/-- Theorem 44. Let the two computations (`F` with the domains `UF` and parameters `θ`, `G` with
the domains `UG` and parameters `θ'`) be admissible along the trajectory from `x₀` and from
`y₀ = C_0^br x₀`, and let the commutativity defect vanish at all attained states of the
trajectory. Then `C_L^br Φ_F(x₀) = Φ_G(C_0^br x₀)`, and if the output maps satisfy
`H_F = H_G ∘ C_L^br` at the attained output, then `H_F(Φ_F(x₀)) = H_G(Φ_G(y₀))`. The causality of
the maps `C^br` is not used, so the statement holds for arbitrary maps. -/
theorem commutativity_of_consistent_computations {X Y : ℕ → Type*} [∀ l, AddCommGroup (Y l)]
    {Θ Θ' Z : Type*} (F : A01.ParamStep X Θ) (G : A01.ParamStep Y Θ')
    (UF : ∀ l, Set (X l × Θ)) (UG : ∀ l, Set (Y l × Θ'))
    (Cbr : ∀ l, X l → Y l) (θ : Θ) (θ' : Θ') (L : ℕ) (x₀ : X 0)
    (hF : IsAdmissibleTrajectory F UF θ x₀ L)
    (hG : IsAdmissibleTrajectory G UG θ' (Cbr 0 x₀) L)
    (hδ : ∀ l < L, A01.diagramDefect (fun x => F l (x, θ)) (fun y => G l (y, θ'))
      (Cbr l) (Cbr (l + 1)) (trajectory F θ x₀ l) = 0) :
    -- 1.
    Cbr L (trajectory F θ x₀ L) = trajectory G θ' (Cbr 0 x₀) L ∧
    -- 2.
    ∀ (HF : X L → Z) (HG : Y L → Z), HF (trajectory F θ x₀ L) = HG (Cbr L (trajectory F θ x₀ L)) →
      HF (trajectory F θ x₀ L) = HG (trajectory G θ' (Cbr 0 x₀) L) := by
  have hrun : ∀ l, trajectory F θ x₀ l = A01.simpleRun (fun l x => F l (x, θ)) l x₀ :=
    trajectory_eq_simpleRun F θ x₀
  have hrun' : ∀ l, trajectory G θ' (Cbr 0 x₀) l =
      A01.simpleRun (fun l y => G l (y, θ')) l (Cbr 0 x₀) :=
    trajectory_eq_simpleRun G θ' (Cbr 0 x₀)
  have h1 : Cbr L (trajectory F θ x₀ L) = trajectory G θ' (Cbr 0 x₀) L := by
    rw [hrun, hrun']
    apply A01.commute_run_of_zero_defect (fun l x => F l (x, θ)) (fun l y => G l (y, θ')) Cbr x₀ L
    intro l hl
    have h := hδ l hl
    rw [hrun l] at h
    exact h
  refine ⟨h1, fun HF HG h => ?_⟩
  rw [h, h1]

end
end LTIntRelease.LTInt.Ch1
