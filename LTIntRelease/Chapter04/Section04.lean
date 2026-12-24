/- Chapter 4, Section 4.4 of the paper: "Structural Interaction and the Formation of Functional
Classes".

Formalized results (number, theorem name):
  368  formation_criterion
  373  exact_relative_order           (items 1-4, 7, 8)
  376  coordinate_support_overlap
  379  operator_order_laws            (items 1-8)
  390  quadratic_identification       (item 3)

KNOWN, not proved here:
  373 items 5 and 6 (orthogonal Hoeffding decomposition over subsets of independent coordinates,
      Hoeffding 1948, Efron and Stein 1981),
  383 (Moebius inversion on the finite Boolean lattice), 385 (Pythagoras for the orthogonal
  projection), 387 (telescoping sum; the former code has `operationalDefect_telescope`),
  390 items 1 and 2 (quadratic forms of rank two, Sylvester's law of inertia),
  392 (potential on a finite graph).
-/
import LTIntRelease.Chapter04.Section04.Lemmas

namespace LTIntRelease.LTInt.Ch4
noncomputable section
open Module
universe u v w

/-! ### Definition 367. Formation module -/

/- Definition 367: `coordinateHull`, `ancestralHull`, `formationModule` in
`Section04/Definitions.lean`. -/

/-! ### Theorem 368. Formation criterion and transport of the denominator -/

/-- Theorem 368. Formation criterion and transport of the common denominator. The node `v` has
the table `Xt v` of its coordinates on the probes `D`, its hull is `V v`, and `D₀` is the common
denominator. -/
theorem formation_criterion {N D : Type*} (edge : N → N → Prop) (D₀ : Submodule ℝ (D → ℝ))
    {κ : N → Type u} (Xt : ∀ i, κ i → D → ℝ) (V : N → Submodule ℝ (D → ℝ))
    (hV : ∀ i, V i = coordinateHull (Xt i)) :
    -- 1. a nonzero class arises in `B_v` if and only if `V_v ⊄ U_v`
    (∀ v, (∃ x ∈ formationModule edge D₀ V v, x ≠ 0) ↔ ¬ V v ≤ ancestralHull edge D₀ V v) ∧
    -- 2. the dimension of the formation module
    (∀ v, FiniteDimensional ℝ (V v) →
      (finrank ℝ (formationModule edge D₀ V v) : ℤ) =
        finrank ℝ (V v) - finrank ℝ ↥(V v ⊓ ancestralHull edge D₀ V v)) ∧
    -- 3. an affine node whose inputs and constants lie in `U_v` forms nothing
    (∀ (v : N) (ι : Type u) [Fintype ι] (x : ι → D → ℝ),
      (∀ i, x i ∈ ancestralHull edge D₀ V v) → (1 : D → ℝ) ∈ ancestralHull edge D₀ V v →
      (∀ k, ∃ (a : ι → ℝ) (b : ℝ), Xt v k = ∑ i, a i • x i + b • (1 : D → ℝ)) →
      formationModule edge D₀ V v = ⊥) ∧
    -- 4. transport of the common denominator
    (∀ (Xt' : ∀ i, κ i → D → ℝ) (V' : N → Submodule ℝ (D → ℝ))
        (_ : ∀ i, V' i = coordinateHull (Xt' i))
        [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)]
        (A : ∀ i, Matrix (κ i) (κ i) ℝ) (S : ∀ i, κ i → D → ℝ),
      (∀ i, IsUnit (A i)) → (∀ i k, S i k ∈ D₀) →
      (∀ i k, Xt' i k = ∑ l, A i k l • Xt i l + S i k) →
      ∀ v, ancestralHull edge D₀ V' v = ancestralHull edge D₀ V v ∧
        ancestralHull edge D₀ V' v ⊔ V' v = ancestralHull edge D₀ V v ⊔ V v ∧
        ∃ h : ancestralHull edge D₀ V' v = ancestralHull edge D₀ V v,
          Submodule.map (Submodule.quotEquivOfEq _ _ h).toLinearMap
            (formationModule edge D₀ V' v) = formationModule edge D₀ V v) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro v
    exact (Submodule.ne_bot_iff _).symm.trans (not_congr (P03.operationalBirth_zero_iff _ _))
  · intro v hfd
    haveI := hfd
    exact formation_finrank (ancestralHull edge D₀ V v) (V v)
  · intro v ι _ x hx h1 hk
    refine (P03.operationalBirth_zero_iff _ _).2 ?_
    rw [hV v]
    refine Submodule.span_le.2 ?_
    rintro _ ⟨k, rfl⟩
    obtain ⟨a, b, hab⟩ := hk k
    rw [hab]
    exact Submodule.add_mem _ (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hx i))
      (Submodule.smul_mem _ _ h1)
  · intro Xt' V' hV' _ _ A S hA hS hX v
    have hcongr : ∀ i, V' i ⊔ D₀ = V i ⊔ D₀ := by
      intro i
      rw [hV' i, hV i]
      exact formation_hull_transport D₀ (Xt i) (Xt' i) (A i) (S i) (hA i) (hS i) (hX i)
    have h1 := formation_hull_congr edge D₀ V V' hcongr v
    have hD := formation_D₀_le_hull edge D₀ V v
    have h2 : ancestralHull edge D₀ V' v ⊔ V' v = ancestralHull edge D₀ V v ⊔ V v := by
      rw [h1]
      refine le_antisymm (sup_le le_sup_left ?_) (sup_le le_sup_left ?_)
      · calc V' v ≤ V' v ⊔ D₀ := le_sup_left
          _ = V v ⊔ D₀ := hcongr v
          _ ≤ ancestralHull edge D₀ V v ⊔ V v := sup_le le_sup_right (hD.trans le_sup_left)
      · calc V v ≤ V v ⊔ D₀ := le_sup_left
          _ = V' v ⊔ D₀ := (hcongr v).symm
          _ ≤ ancestralHull edge D₀ V v ⊔ V' v := sup_le le_sup_right (hD.trans le_sup_left)
    exact ⟨h1, h2, h1, formation_map_quotEquivOfEq _ _ _ _ h1 h2⟩

/-! ### Examples 369, 372, 374, 377, 381 are not formalized. -/

/-! ### Definition 370. Accumulated hull and localization (not used by the results below) -/

/-! ### Definition 371. Filtration by order of interaction -/

/- Definition 371: `coordSpace`, `orderSpace`, `relativeOrder`, `gradedOrder` in
`Section04/Definitions.lean`. -/

/-! ### Theorem 373. Exact relative order -/

/-- Theorem 373. Exact relative order, items 1-4, 7, 8. Items 5 and 6 (the orthogonal
decomposition `ℋ = ⊕_S ℋ_S` of a complete finite product with a positive product measure and the
dimension `∏_{i ∈ S} (|X_i| - 1)` of `ℋ_S`) are the classical Hoeffding decomposition (Hoeffding
1948, Efron and Stein 1981) and are not included. Item 7 is proved without a measure: the
isomorphism is induced by the sum map `(f_S) ↦ ∑ f_S`, which involves no measure, hence the
quotient does not depend on the choice of the positive product measure. -/
theorem exact_relative_order {ι : Type*} [Fintype ι] {X : ι → Type*} (D : Set (∀ i, X i))
    (U W : Submodule ℝ (D → ℝ)) (hUW : U ≤ W) :
    -- 1. an increasing multiplicative filtration
    (Monotone (orderSpace D) ∧
      ∀ k l : ℕ, ∀ f ∈ orderSpace D k, ∀ g ∈ orderSpace D l,
        f * g ∈ orderSpace D ((min (Fintype.card ι) (k + l) : ℕ) : ℤ)) ∧
    -- 2. the filtration of the relative space is increasing and terminates in all of `B`
    (Monotone (relativeOrder D U W) ∧
      relativeOrder D U W (Fintype.card ι) = W.map U.mkQ) ∧
    -- 3. the meaning of a nonzero element of `Gr_k B`
    (∀ k : ℤ, ∀ x : gradedOrder D U W k, x ≠ 0 →
      ∃ b : relativeOrder D U W k, Submodule.mkQ _ b = x ∧
        ∀ b' : relativeOrder D U W k, Submodule.mkQ _ b' = x →
          (∃ f ∈ orderSpace D k, U.mkQ f = (b' : (D → ℝ) ⧸ U)) ∧
          ¬ ∃ f ∈ orderSpace D (k - 1), U.mkQ f = (b' : (D → ℝ) ⧸ U)) ∧
    -- 4. the dimension of the graded component
    (FiniteDimensional ℝ (D → ℝ) → ∀ k : ℤ,
      (finrank ℝ (gradedOrder D U W k) : ℤ) =
        finrank ℝ (relativeOrder D U W k) - finrank ℝ (relativeOrder D U W (k - 1))) ∧
    -- 7. on a complete finite product `F_{≤k}/F_{≤k-1} ≃ ⊕_{|S|=k} F_S / ∑_{T ⊊ S} F_T`
    (∀ [∀ i, Fintype (X i)] (k : ℕ),
      ∃ e : (∀ S : {S : Finset ι // S.card = k},
              ↥(coordSpace (Set.univ : Set (∀ i, X i)) S.1) ⧸
                (⨆ (T : Finset ι) (_ : T ⊂ S.1), coordSpace (Set.univ : Set (∀ i, X i)) T).comap
                  (coordSpace (Set.univ : Set (∀ i, X i)) S.1).subtype) ≃ₗ[ℝ]
            (↥(orderSpace (Set.univ : Set (∀ i, X i)) k) ⧸
              (orderSpace (Set.univ : Set (∀ i, X i)) ((k : ℤ) - 1)).comap
                (orderSpace (Set.univ : Set (∀ i, X i)) k).subtype),
        ∀ f : ∀ S : {S : Finset ι // S.card = k},
            ↥(coordSpace (Set.univ : Set (∀ i, X i)) S.1),
          ∃ hf : ∑ S, (f S : ↥(Set.univ : Set (∀ i, X i)) → ℝ) ∈
              orderSpace (Set.univ : Set (∀ i, X i)) k,
            e (fun S => Submodule.mkQ _ (f S)) = Submodule.mkQ _ ⟨_, hf⟩) ∧
    -- 8. the natural map of relative spaces preserves the filtration
    (∀ (U₁ W₁ U₂ W₂ : Submodule ℝ (D → ℝ)), U₁ ≤ W₁ → U₂ ≤ W₂ → ∀ (hU : U₁ ≤ U₂) (hW : W₁ ≤ W₂)
        (k : ℤ) (b : ↥(W₁.map U₁.mkQ)),
      (b : (D → ℝ) ⧸ U₁) ∈ relativeOrder D U₁ W₁ k →
        ((P03.relativeFlag_transition U₁ W₁ U₂ W₂ hU hW b : ↥(W₂.map U₂.mkQ)) :
          (D → ℝ) ⧸ U₂) ∈ relativeOrder D U₂ W₂ k) := by
  refine ⟨⟨orderSpace_mono D, ?_⟩, ⟨relativeOrder_mono D U W, relativeOrder_card D U W⟩,
    ?_, ?_, ?_, ?_⟩
  · intro k l f hf g hg
    exact orderSpace_mul D (Fintype.card ι) (fun S => Finset.card_le_univ S) k l hf hg
  · intro k x hx
    exact relativeOrder_graded_nonzero D U W hUW k x hx
  · intro hfd k
    exact relativeOrder_graded_finrank D U W hfd k
  · intro _ k
    classical
    exact Hoeffding.graded_iso k
  · intro U₁ W₁ U₂ W₂ h1 h2 hU hW k b hb
    exact relativeOrder_transition D U₁ W₁ U₂ W₂ h1 h2 hU hW k b hb

/-! ### Examples 372, 374 are not formalized. -/

/-! ### Definition 375. Pure and mixed coordinate supports -/

/- Definition 375: `supportImage`, `pureSupport`, `IndepAccessible`, and the projectors
`decompProj` of the decomposition in `Section04/Definitions.lean`. -/

/-! ### Theorem 376. Overlap and independent accessibility of coordinate supports -/

/-- Theorem 376. The decomposition `ℋ = ⊕_S ℋ_S` is any established direct decomposition (the
decomposition of item 5 of Theorem 373 is the instance of the paper). -/
theorem coordinate_support_overlap {H : Type*} [AddCommGroup H] [Module ℝ H] {κ : Type*}
    [Fintype κ] [DecidableEq κ] (Hs : κ → Submodule ℝ H) (hdec : DirectSum.IsInternal Hs)
    (U : Submodule ℝ H) (B : Submodule ℝ (H ⧸ U)) :
    -- 1. for a chosen set of indices the sum of the `K_S` is direct iff `U ∩ ⊕ ℋ_S = ⊕ (U ∩ ℋ_S)`
    (∀ 𝒮 : Finset κ,
      (∀ c : κ → H ⧸ U, (∀ S ∈ 𝒮, c S ∈ supportImage U Hs S) → ∑ S ∈ 𝒮, c S = 0 →
          ∀ S ∈ 𝒮, c S = 0) ↔
        U ⊓ (⨆ S ∈ 𝒮, Hs S) = ⨆ S ∈ 𝒮, (U ⊓ Hs S)) ∧
    -- 2. for the complete decomposition: invariance of `U` under the original projectors
    ((U ⊓ (⨆ S ∈ (Finset.univ : Finset κ), Hs S) = ⨆ S ∈ (Finset.univ : Finset κ), (U ⊓ Hs S)) ↔
      ∀ S, ∀ u ∈ U, decompProj Hs hdec S u ∈ U) ∧
    -- 3. in that case `B` is the sum of its pure supports iff it is stable under the induced
    -- projectors
    ((U ⊓ (⨆ S ∈ (Finset.univ : Finset κ), Hs S) = ⨆ S ∈ (Finset.univ : Finset κ), (U ⊓ Hs S)) →
      ∃ P : κ → (H ⧸ U) →ₗ[ℝ] (H ⧸ U),
        (∀ S x, P S (U.mkQ x) = U.mkQ (decompProj Hs hdec S x)) ∧
        ∀ P' : κ → (H ⧸ U) →ₗ[ℝ] (H ⧸ U),
          (∀ S x, P' S (U.mkQ x) = U.mkQ (decompProj Hs hdec S x)) →
          (B = ⨆ S, pureSupport U Hs B S ↔ ∀ S, ∀ b ∈ B, P' S b ∈ B)) ∧
    -- 4. the dimension of the span of the coordinate classes is the rank of `L`
    (∀ (α : Type u) [Fintype α] (q : ℕ) (L : Matrix α (Fin q) ℝ) (f : Fin q → H ⧸ U)
        (g : α → H ⧸ U), LinearIndependent ℝ f → (∀ a, g a = ∑ j, L a j • f j) →
      finrank ℝ ↥(Submodule.span ℝ (Set.range g)) = L.rank) ∧
    -- 5. all `[f_j]` are independently accessible iff `rank L = q`
    (∀ (α : Type u) [Fintype α] (q : ℕ) (L : Matrix α (Fin q) ℝ) (f : Fin q → H ⧸ U)
        (g : α → H ⧸ U), LinearIndependent ℝ f → (∀ a, g a = ∑ j, L a j • f j) →
      ((∀ j, IndepAccessible g (f j)) ↔ L.rank = q)) := by
  refine ⟨fun 𝒮 => support_direct_iff Hs hdec U 𝒮, support_invariant_iff Hs hdec U, ?_, ?_, ?_⟩
  · intro hc
    exact support_induced Hs hdec U B hc
  · intro α _ q L f g hf hg
    exact support_span_finrank L f g hf hg
  · intro α _ q L f g hf hg
    exact support_independent_iff L f g hf hg

/-! ### Example 377 is not formalized. -/

/-! ### Definition 378. Degree of composition and order multiplier -/

/- Definition 378: `PolyGraph`, `PolyGraph.compositionDegree`, `PolyGraph.compPoly`,
`PolyGraph.actual`, `PolyGraph.approx` (items 4, 5), and `CGraph`, `CGraph.Contract`,
`CGraph.orderBound`, `CGraph.PathProd`, `truncTable` (items 6-8) in
`Section04/Definitions.lean`. -/

/-! ### Theorem 379. Operator laws of order and localization -/

/-- Theorem 379, items 1-8. Items 6-8 are formulated on a finite graph `G : CGraph n` of tables
`W v : SignGroup N → G.V v` whose non-boundary nodes satisfy the declared contracts of Theorem 366
(`CGraph.Contract`, with the multiplier `r v`); the boundary consists of the nodes with
`isInput = true`. The order laws of the contracts are those of Theorem 366 (Section 4.3), and the
orders in the conclusions are not hypotheses. An aggregation with weights constant in `g` is an
instance of the affine contract. -/
theorem operator_order_laws :
    -- 1. the product of centered components
    (∀ {ι : Type u} [Fintype ι] [DecidableEq ι] {X : ι → Type v} [∀ i, Fintype (X i)]
        (w : ∀ i, X i → ℝ), (∀ i a, 0 < w i a) →
      ∀ (S T : Finset ι) (f g : ↥(Set.univ : Set (∀ i, X i)) → ℝ),
        f ∈ centeredComponent w S → g ∈ centeredComponent w T →
        f * g ∈ ⨆ (J : Finset ι) (_ : symmDiff S T ≤ J ∧ J ≤ S ∪ T), centeredComponent w J) ∧
    -- 2. a polynomial operator of degree at most `d` on inputs of order at most `m`
    (∀ {ι : Type u} {X : ι → Type v} (D : Set (∀ i, X i)) {κ : Type w} (y : κ → (D → ℝ))
        (m d : ℕ), (∀ j, y j ∈ orderSpace D m) → ∀ P : MvPolynomial κ ℝ, P.totalDegree ≤ d →
      (fun x => MvPolynomial.eval (fun j => y j x) P) ∈ orderSpace D ((d * m : ℕ) : ℤ)) ∧
    -- 3. on a binary sign product the output indices are symmetric differences
    (∀ {ι : Type u} [Fintype ι] [DecidableEq ι] {κ : Type v} (y : κ → ((ι → ℤˣ) → ℝ))
        (c : κ → Finset ι → ℝ), (∀ j, y j = ∑ I, c j I • signChar I) →
      ∀ (d : ℕ) (P : MvPolynomial κ ℝ), P.totalDegree ≤ d →
        (∃ c' : Finset ι → ℝ,
            (fun x => MvPolynomial.eval (fun j => y j x) P) = ∑ J, c' J • signChar J) ∧
        ∀ c' : Finset ι → ℝ,
          (fun x => MvPolynomial.eval (fun j => y j x) P) = ∑ J, c' J • signChar J →
          ∀ J, c' J ≠ 0 → ∃ (e : ℕ) (_ : e ≤ d) (I : Fin e → Finset ι),
            (∀ s, ∃ j, c j (I s) ≠ 0) ∧ J = (List.ofFn I).foldr symmDiff ∅) ∧
    -- 4. the degree of the composition along the graph
    (∀ (n : ℕ) (G : PolyGraph n) (v : Fin n) (c : G.κ v),
      (G.compPoly v c).totalDegree ≤ G.compositionDegree v) ∧
    -- 5. the recursion of the composition error
    (∀ (n : ℕ) (G : PolyGraph n) (x : ∀ v, G.κ v → ℝ) (δ L : Fin n → NNReal),
      (∀ v, G.isInput v = false →
        ‖G.F v (fun p => G.actual x p.1) - G.applyP v (fun p => G.actual x p.1)‖₊ ≤ δ v) →
      (∀ v, G.isInput v = false →
        ‖G.applyP v (fun p => G.actual x p.1) - G.applyP v (fun p => G.approx x p.1)‖₊ ≤
          L v * ‖(fun p : G.pred v => G.actual x p.1 - G.approx x p.1)‖₊) →
      ∀ v, G.isInput v = false →
        ‖G.actual x v - G.approx x v‖₊ ≤
          δ v + L v * (G.pred v).sup (fun p => ‖G.actual x p - G.approx x p‖₊)) ∧
    -- 6. the order of a table is at most `M_v`, the product of the multipliers along the graph
    (∀ (n N : ℕ) (G : CGraph n) (W : ∀ v, SignGroup N → G.V v) (r : Fin n → ℕ),
      (∀ v, G.isInput v = false → G.Contract N W v (r v)) →
      ∀ v, tableOrder (W v) ≤ G.orderBound N r W v) ∧
    -- 7. a nonzero coefficient of cardinality `k ≥ 1` over inputs of order at most `1` requires a
    -- path from the boundary to `v` with the product of multipliers at least `k`
    (∀ (n N : ℕ) (G : CGraph n) (W : ∀ v, SignGroup N → G.V v) (r : Fin n → ℕ),
      (∀ v, G.isInput v = false → G.Contract N W v (r v)) →
      (∀ u, G.isInput u = true → tableOrder (W u) ≤ 1) →
      ∀ (v : Fin n) (I : Finset (Fin N)), coefficient (W v) I ≠ 0 → 1 ≤ I.card →
        ∃ m, G.PathProd r v m ∧ I.card ≤ m) ∧
    -- 8. after the removal of the components of order at least `⌈k/B⌉` at the boundary, the
    -- coefficients of cardinality `k` at `v` vanish
    (∀ (n N : ℕ) (G : CGraph n) (W W' : ∀ v, SignGroup N → G.V v) (r : Fin n → ℕ),
      (∀ v, G.isInput v = false → G.Contract N W' v (r v)) →
      ∀ (B k : ℕ), 1 ≤ B → B < k → ∀ v : Fin n, (∀ m, G.PathProd r v m → m ≤ B) →
      (∀ u, G.isInput u = true → W' u = truncTable (W u) ⌈(k : ℝ) / B⌉₊) →
      ∀ I : Finset (Fin N), I.card = k → coefficient (W' v) I = 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro ι _ _ X _ w hw S T f g hf hg
    exact Hoeffding.centered_mul w hw S T hf hg
  · intro ι X D κ y m d hy P hP
    exact Poly.poly_order D y m d hy P hP
  · intro ι _ _ κ y c hy d P hP
    exact Poly.sign_expansion c hy d P hP
  · intro n G v c
    exact Poly.compPoly_degree G v c
  · intro n G x δ L h1 h2 v hv
    exact Poly.error_recursion G x δ L h1 h2 v hv
  · intro n N G W r hC v
    exact Contracts.order_le_bound hC v
  · intro n N G W r hC hb v I hI hk
    exact Contracts.path_of_support hC hb v I hI hk
  · intro n N G W W' r hC B k hB hk v hpath hbd I hI
    exact Contracts.coefficient_zero_of_removal W W' hC B k hB hk v hpath hbd I hI

/-! ### Definition 380 (functional ensemble) and Example 381 are not formalized. -/

/-! ### Definition 382 (joint finite differences) is not used by a formalized result. -/

/- Proposition 383 is a standard fact (Moebius inversion on the finite Boolean lattice and a
telescoping sum) and is not proved here. -/

/-! ### Definition 384 (contextual participation) is not used by a formalized result. -/

/- Lemma 385 is a standard fact (Pythagoras for the orthogonal projection) and is not proved here. -/

/-! ### Definition 386 (conditional difference) is not used by a formalized result. -/

/- Proposition 387 is a standard fact (a telescoping sum; the former code has
`P03.operationalDefect_telescope`) and is not proved here. -/

/-! ### Definitions 388 (marked response), 389 -/

/- Definition 389: `QuadDecomp`, `QuadDecomp.form`, `QuadDecomp.pair` in
`Section04/Definitions.lean`. -/

/-! ### Theorem 390. Identification of linear factors from quadratic responses -/

/-- Theorem 390, item 3. Items 1 and 2 (rank two and signature `(1,1)` of a product of two
independent covectors, and the converse decomposition of a form of rank two and signature
`(1,1)`) are classical (Sylvester's law of inertia) and are not included. Two decompositions `D`
and `D'` of the same family of forms, both satisfying the conditions of item 3, have the same
dictionary of pairs of lines (there is a bijection of the summands that matches the unordered
pairs of lines), and the profiles of matched summands are proportional. -/
theorem quadratic_identification {B : Type u} [AddCommGroup B] [Module ℝ B]
    [FiniteDimensional ℝ B] {s : ℕ} (D D' : QuadDecomp B s)
    (h : ∀ l v, D.form l v = D'.form l v) :
    ∃ σ : Fin D.r ≃ Fin D'.r, ∀ j, D.pair j = D'.pair (σ j) ∧
      ∃ κ : ℝ, κ ≠ 0 ∧ D'.c (σ j) = κ • D.c j :=
  Quad.quad_unique D D' h

/-! ### Definition 391 (bipartite graph and alternating sum) is not used by a formalized result. -/

/- Proposition 392 is a standard fact (a function on the edges of a finite graph is a difference
of vertex potentials if and only if its alternating sums along cycles vanish) and is not proved
here. -/

end
end LTIntRelease.LTInt.Ch4
