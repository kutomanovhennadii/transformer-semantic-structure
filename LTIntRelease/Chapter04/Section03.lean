/- Chapter 4, Section 4.3 of the paper: "Laws of Transformation of Operational Factors".
Results formalized, number -> theorem:
  346 `partial_operation_descent`, 347 `graph_composition_loss`, 349 `contextual_factor_coherence`,
  352 `strong_contextual_descent`, 355 `relation_descent`, 357 `finite_stable_refinement`,
  359 `kernel_descent`, 364 `relative_module_evaluation`, 366 `character_laws`.
Known results, not proved here: 354, 358, 361 (see the comments at their places). -/
import LTIntRelease.Chapter04.Section03.Lemmas

namespace LTIntRelease.LTInt.Ch4
noncomputable section
universe u v w t

/-! ### Definition 345 and Theorem 346. Descent of a partial operation -/

/- Definition 345: `Saturated`, `IsInduced` in `Section03/Definitions.lean`; weak descent is
the second equality of `IsInduced` on the domain, strong correspondence is `IsInduced` for an
operation on the whole product, coverage is `Function.Surjective Q`. -/

/-- Theorem 346. An induced operation on the attained set `Q(C)` exists and is unique if and only
if the set `U` of definedness is saturated and the output factor is constant on the fibers of `Q`
over `U`; then `dom f = Q(U)` and `im f = r(F(U))`. Here `C` is the type of compatible tuples and
`Q` the coordinatewise application of the quotient maps (a more general `Q`; the paper's case is
`C ⊆ ∏ X_i`). -/
theorem partial_operation_descent {C P Y T : Type*} (Q : C → P) (F : C → Option Y) (r : Y → T) :
    -- 1. and 2. existence and uniqueness
    ((∃! f : Set.range Q → Option T, IsInduced (Set.rangeFactorization Q) F r f) ↔
      (Saturated Q {x | (F x).isSome} ∧
        ∀ x x' y y', Q x = Q x' → F x = some y → F x' = some y' → r y = r y')) ∧
    -- dom f = Q(U), im f = r(F(U))
    ∀ f : Set.range Q → Option T, IsInduced (Set.rangeFactorization Q) F r f →
      {s | (f s).isSome} = {s | ∃ x, (F x).isSome ∧ Q x = s.1} ∧
      {t | ∃ s, f s = some t} = {t | ∃ x y, F x = some y ∧ r y = t} :=
  ⟨partial_descent_iff Q F r, fun f hf => induced_dom_im Q F r f hf⟩

/-! ### Theorem 347. Composition and loss of distinctions -/

/-- Theorem 347. Local operations of a finite typed computation graph (`sh`, `op`, with
compatible domains `C`) with induced operations `f` (strong correspondence: `f k` is given on the
whole product of the classes of the arguments and induces on the attained tuples), and successive
complete live boundaries `Z t` with `Z (t+1) = F t ∘ Z t` on one domain `D` with a classifier `I`.
`K_t` is `operationalCommon I (Z t)`, `A(·)` is `fiberAlgebra`. -/
theorem graph_composition_loss {n : ℕ} (sh : Shape n) {X S : Fin n → Type u}
    (q : ∀ k, X k → S k) (op : ∀ k, (∀ j, X (sh.parent k j)) → Option (X k))
    (f : ∀ k, (∀ j, S (sh.parent k j)) → Option (S k))
    (C : ∀ k, Set (∀ j, X (sh.parent k j)))
    (hf : ∀ k, 0 < sh.arity k →
      IsInduced (fun a : C k => fun j => q _ (a.1 j)) (fun a : C k => op k a.1) (q k) (f k))
    {D J : Type*} (I : D → J) {B : ℕ → Type*} (Z : ∀ t, D → B t) (F : ∀ t, B t → B (t + 1))
    (hZ : ∀ t d, Z (t + 1) d = F t (Z t d))
    {X' S' : Fin n → Type u} (q' : ∀ k, X' k → S' k)
    (op' : ∀ k, (∀ j, X' (sh.parent k j)) → Option (X' k))
    (C' : ∀ k, Set (∀ j, X' (sh.parent k j)))
    (cX : ∀ k, X k ≃ X' k) (cS : ∀ k, S k ≃ S' k)
    (hq : ∀ k x, q' k (cX k x) = cS k (q k x))
    (hop : ∀ k a, op' k (fun j => cX _ (a j)) = (op k a).map (cX k))
    (hC : ∀ k a, (fun j => cX _ (a j)) ∈ C' k ↔ a ∈ C k)
    {D' J' : Type*} (I' : D' → J') {B' : ℕ → Type*} (Z' : ∀ t, D' → B' t)
    (a : D ≃ D') (i : J ≃ J') (z : ∀ t, B t ≃ B' t)
    (hI : ∀ d, I' (a d) = i (I d)) (hZ' : ∀ t d, Z' t (a d) = z t (Z t d)) :
    -- 1. the factor of the result is the composition of the induced maps
    (∀ inp, sh.Admissible op C inp → ∀ k y, sh.eval op inp k = some y →
        sh.eval f (fun k => q k (inp k)) k = some (q k y)) ∧
    -- 2. with coverage of the declared domain, definedness is preserved
    ((∀ s : ∀ k, S k,
        ∃ inp, sh.Admissible op C inp ∧ ∀ k, sh.arity k = 0 → q k (inp k) = s k) →
      (∀ inp, sh.Admissible op C inp → ∀ k,
        (sh.eval op inp k).isSome ↔ (sh.eval f (fun k => q k (inp k)) k).isSome) ∧
      ∀ s k, (sh.eval f s k).isSome →
        ∃ inp, sh.Admissible op C inp ∧ (∀ k, sh.arity k = 0 → q k (inp k) = s k) ∧
          (sh.eval op inp k).isSome) ∧
    -- 3. the natural surjection `K_t → K_{t+1}`
    (∀ t, ∃ g : Quotient (P03.operationalCommonSetoid I (Z t)) →
        Quotient (P03.operationalCommonSetoid I (Z (t + 1))),
      Function.Surjective g ∧
        ∀ d, g (P03.operationalCommon I (Z t) d) = P03.operationalCommon I (Z (t + 1)) d) ∧
    -- 4. loss of distinctions along successive boundaries
    (∀ t, P03.fiberAlgebra I ⊓ P03.fiberAlgebra (Z (t + 1)) ≤
      P03.fiberAlgebra I ⊓ P03.fiberAlgebra (Z t)) ∧
    -- 5. transport by invertible transformations: the induced maps ...
    ((∀ k, 0 < sh.arity k →
        IsInduced (fun a : C' k => fun j => q' _ (a.1 j)) (fun a : C' k => op' k a.1) (q' k)
          (fun s => (f k (fun j => (cS _).symm (s j))).map (cS k))) ∧
      (∀ inp k, sh.eval op' (fun k => cX k (inp k)) k = (sh.eval op inp k).map (cX k)) ∧
      (∀ inp, sh.Admissible op' C' (fun k => cX k (inp k)) ↔ sh.Admissible op C inp) ∧
      (∀ s k, sh.eval (fun k s => (f k (fun j => (cS _).symm (s j))).map (cS k))
          (fun k => cS k (s k)) k = (sh.eval f s k).map (cS k))) ∧
    -- ... and the relations
    (∃ e : ∀ t, Quotient (P03.operationalCommonSetoid I (Z t)) ≃
          Quotient (P03.operationalCommonSetoid I' (Z' t)),
      (∀ t d, e t (P03.operationalCommon I (Z t) d) = P03.operationalCommon I' (Z' t) (a d)) ∧
      (∀ t (g : Quotient (P03.operationalCommonSetoid I (Z t)) →
            Quotient (P03.operationalCommonSetoid I (Z (t + 1))))
          (g' : Quotient (P03.operationalCommonSetoid I' (Z' t)) →
            Quotient (P03.operationalCommonSetoid I' (Z' (t + 1)))),
          (∀ d, g (P03.operationalCommon I (Z t) d) =
            P03.operationalCommon I (Z (t + 1)) d) →
          (∀ d, g' (P03.operationalCommon I' (Z' t) d) =
            P03.operationalCommon I' (Z' (t + 1)) d) →
          ∀ x, e (t + 1) (g x) = g' (e t x)) ∧
      ∀ t h, h ∈ P03.fiberAlgebra I ⊓ P03.fiberAlgebra (Z t) ↔
        (h ∘ a.symm) ∈ P03.fiberAlgebra I' ⊓ P03.fiberAlgebra (Z' t)) := by
  have hmono : ∀ t x y, Z t x = Z t y → Z (t + 1) x = Z (t + 1) y := by
    intro t x y h
    rw [hZ, hZ, h]
  refine ⟨fun inp hadm k y hy => graph_eval_class sh q op f C hf inp hadm k y hy,
    fun hcov => ⟨fun inp hadm k => graph_eval_isSome sh q op f C hf inp hadm k,
      fun s k h => graph_eval_cover sh q op f C hf hcov s k h⟩,
    fun t => natural_surjection I (Z t) (Z (t + 1)) (hmono t),
    fun t => inf_le_inf_left _ (fiberAlgebra_le (Z (t + 1)) (Z t) (hmono t)),
    ⟨fun k hk => induced_transport sh q q' op op' f C C' cX cS hq hop hC k (hf k hk),
      fun inp k => eval_transport sh op op' cX hop inp k,
      fun inp => admissible_transport sh op op' cX hop C C' hC inp,
      fun s k => class_transport sh f cS s k⟩,
    ?_⟩
  refine ⟨fun t => Quotient.congr a (fun x y =>
      common_setoid_transport I I' (Z t) (Z' t) a i (z t) hI (hZ' t) x y),
    fun t d => rfl, ?_, ?_⟩
  · intro t g g' hg hg' x
    induction x using Quotient.inductionOn with
    | _ d =>
      have h1 : g (Quotient.mk _ d) = Quotient.mk _ d := hg d
      have h2 : g' (Quotient.mk _ (a d)) = Quotient.mk _ (a d) := hg' (a d)
      rw [h1]
      exact h2.symm
  · intro t h
    rw [Algebra.mem_inf, Algebra.mem_inf]
    exact and_congr (fiberAlgebra_transport I I' a i hI h)
      (fiberAlgebra_transport (Z t) (Z' t) a (z t) (hZ' t) h)

/-! ### Definition 348 and Theorem 349. Coherence of contextual factors -/

/- Definition 348: `overrideOn`, `contextualFactor` in `Section03/Definitions.lean`. -/

/-- Theorem 349. Items 1-3 for every response `O`; item 4 (local factors alone are in general
insufficient) is the existence of an example. The domains are finite sets of indices, the products
are all tuples (the product is complete); finiteness of the types is not needed. -/
theorem contextual_factor_coherence {ι : Type*} [DecidableEq ι] {X : ι → Type*} {𝒞 Y : Type*}
    (O : (∀ i, X i) → 𝒞 → Y) :
    -- 1. the unique map `m_{A,B} : S_A × S_B → S_{A ∪ B}`
    (∀ A B : Finset ι, Disjoint A B →
      ∃! m : Set.range (contextualFactor O A) × Set.range (contextualFactor O B) →
          Set.range (contextualFactor O (A ∪ B)),
        ∀ a b, m (Set.rangeFactorization _ a, Set.rangeFactorization _ b) =
          Set.rangeFactorization _ (overrideOn A a b)) ∧
    -- 2. coherence of these maps
    (∀ m : ∀ A B : Finset ι, Disjoint A B → Set.range (contextualFactor O A) ×
          Set.range (contextualFactor O B) → Set.range (contextualFactor O (A ∪ B)),
      (∀ A B h a b, m A B h (Set.rangeFactorization _ a, Set.rangeFactorization _ b) =
          Set.rangeFactorization _ (overrideOn A a b)) →
      -- permutations
      (∀ A B h u v, (m A B h (u, v)).1 = (m B A h.symm (v, u)).1) ∧
      -- parentheses
      (∀ A B C (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C) u v w,
        (m (A ∪ B) C (Finset.disjoint_union_left.2 ⟨hAC, hBC⟩) (m A B hAB (u, v), w)).1 =
        (m A (B ∪ C) (Finset.disjoint_union_right.2 ⟨hAB, hAC⟩) (u, m B C hBC (v, w))).1) ∧
      -- the empty domain
      (∀ A u e, (m A ∅ (Finset.disjoint_empty_right A) (u, e)).1 = u.1) ∧
      (∀ A u e, (m ∅ A (Finset.disjoint_empty_left A) (e, u)).1 = u.1)) ∧
    -- 3. overlapping finite cover
    (∀ (m : ℕ) (A : Fin m → Finset ι) (x x' : ∀ i, X i),
      (∀ j, contextualFactor O (A j) x = contextualFactor O (A j) x') →
      (∀ j k, j ≠ k → ∀ i ∈ A j ∩ A k, x i = x' i) →
      contextualFactor O (Finset.univ.biUnion A) x =
        contextualFactor O (Finset.univ.biUnion A) x') ∧
    -- 4. local factors alone are in general insufficient
    (∃ (ι' : Type) (_ : DecidableEq ι') (X' : ι' → Type) (𝒞' Y' : Type)
        (O' : (∀ i, X' i) → 𝒞' → Y') (A B : Finset ι') (x x' : ∀ i, X' i),
      contextualFactor O' A x = contextualFactor O' A x' ∧
      contextualFactor O' B x = contextualFactor O' B x' ∧
      contextualFactor O' (A ∪ B) x ≠ contextualFactor O' (A ∪ B) x') :=
  ⟨fun A B hAB => contextual_unique_map O A B hAB, fun m hm => contextual_coherence O m hm,
    fun m A x x' hloc hov => contextual_cover O A x x' hloc hov, contextual_insufficient⟩

/-! ### Definition 351 and Proposition 352. Strong contextual descent -/

/- Definition 351: `ContextEquiv`, `IsContext`, `contextEquiv_setoid` in
`Chapter02/Core/Observation.lean`; the induced operation `inducedOp` in
`Section03/Definitions.lean`. -/

/-- Proposition 352. The contexts are the one-hole contexts generated by the declared (possibly
multi-argument) partial actions of the signature `S` and the base observations `O`. -/
theorem strong_contextual_descent {Q : Type u} {C : Q → Type v} {Y : Q → Type t}
    (S : P01.Signature.{u, v, w} Q C) (O : ∀ q, C q → Y q) :
    -- 1. the largest strong congruence that preserves the base observations
    (P01.StrongCongruence S (fun q a b => P01.ContextEquiv S O q (some a) (some b)) ∧
      (∀ q (a b : C q), P01.ContextEquiv S O q (some a) (some b) → O q a = O q b) ∧
      ∀ E : ∀ q, C q → C q → Prop, P01.StrongCongruence S E →
        (∀ q a b, E q a b → O q a = O q b) →
        ∀ q a b, E q a b → P01.ContextEquiv S O q (some a) (some b)) ∧
    -- 2. induced partial actions with preservation of definedness
    (∀ {q : Q} (f : S.Op q),
      ∃! g : (∀ i, Quotient (P01.contextEquiv_setoid S O (S.arg f i))) →
          Option (Quotient (P01.contextEquiv_setoid S O q)),
        ∀ a, g (fun i => Quotient.mk _ (a i)) =
          (S.run f a).map (Quotient.mk (P01.contextEquiv_setoid S O q))) ∧
    -- 3. the factor of a composition equals the composition of the factors
    (∀ {r : Q} (g : S.Op r) (j : Fin (S.arity g)) (f : S.Op (S.arg g j))
        (a : ∀ i, C (S.arg g i)) (b : ∀ i, C (S.arg f i)),
      ((S.run f b).bind (fun x => S.run g (P01.replaceArg a j x))).map
          (Quotient.mk (P01.contextEquiv_setoid S O r)) =
        (inducedOp S O f (fun i => Quotient.mk _ (b i))).bind (fun s =>
          inducedOp S O g (P01.replaceArg (fun i => Quotient.mk _ (a i)) j s))) ∧
    -- 4. multi-argument inputs: replacements one argument at a time keep the domain predicate
    (∀ {q : Q} (f : S.Op q) (a b : ∀ i, C (S.arg f i)),
      (∀ i, P01.ContextEquiv S O _ (some (a i)) (some (b i))) →
        P01.ContextEquiv S O q (S.run f a) (S.run f b) ∧
        (S.run f a).isSome = (S.run f b).isSome) ∧
    (∀ {q : Q} (f : S.Op q) (a : ∀ i, C (S.arg f i)) (j : Fin (S.arity f))
        (x y : C (S.arg f j)),
      P01.ContextEquiv S O _ (some x) (some y) →
        P01.ContextEquiv S O q (S.run f (P01.replaceArg a j x))
          (S.run f (P01.replaceArg a j y))) :=
  ⟨⟨contextEquiv_strongCongruence S O, fun q a b h => contextEquiv_observation S O q a b h,
      fun E hE hO q a b hab => P01.contextEquiv_greatest S O E hE hO hab⟩,
    fun f => induced_unique S O f,
    fun g j f a b => induced_composition S O g j f a b,
    fun f a b h => ⟨P01.contextEquiv_strong S O f a b h,
      P01.contextEquiv_defined S O (P01.contextEquiv_strong S O f a b h)⟩,
    fun f a j x y h => P01.contextEquiv_frame S O f a j h⟩

/-! ### Definition 353 and Lemma 354. Composition of relations -/

/- Definition 353: the relation `R_a` of normal results is the given relation `R` of
Theorem 355; the composition of the relations is `Path.rel` in `Section03/Definitions.lean`. -/

/- Lemma 354 is a standard fact (Mathlib: `Rel.comp_assoc`, and the diagonal relation `Eq` is
the identity of `Rel.comp`) and is not proved here. -/

/-! ### Theorem 355. Descent of a relation and lifting of an actual composition -/

/-- Theorem 355. For the typed family of relations `R_a` of normal results and surjective
quotient maps `π_i`: item 1 for every action; items 2-4 for any family `F̄` of partial operations
that preserve each normal result and admit lifting (by item 1 this is the family of the unique
operations under (B2)). `p.rel R` is the relation of a type-consistent finite composition,
`p.apply F` the composition of the operations on the factors. -/
theorem relation_descent {ι : Type u} {act : ι → ι → Type v} {X A : ι → Type w}
    (π : ∀ i, X i → A i) (hπ : ∀ i, Function.Surjective (π i))
    (R : ∀ ⦃i j⦄, act i j → X i → X j → Prop) :
    -- 1. existence and uniqueness iff (B2)
    (∀ {i j} (a : act i j),
      (∃! F : A i → Option (A j),
          (∀ z y, R a z y → F (π i z) = some (π j y)) ∧
          (∀ z c, F (π i z) = some c → ∃ y, R a z y ∧ π j y = c)) ↔
      ((∀ z z', π i z = π i z' →
          {c | ∃ y, R a z y ∧ π j y = c} = {c | ∃ y, R a z' y ∧ π j y = c}) ∧
        ∀ z, {c | ∃ y, R a z y ∧ π j y = c}.encard ≤ 1)) ∧
    ∀ F : ∀ ⦃i j⦄, act i j → A i → Option (A j),
      (∀ {i j} (a : act i j),
        (∀ z y, R a z y → F a (π i z) = some (π j y)) ∧
        (∀ z c, F a (π i z) = some c → ∃ y, R a z y ∧ π j y = c)) →
      -- 2. every composition is preserved on the factor
      (∀ {i k} (p : Path act i k) z y, p.rel R z y → p.apply F (π i z) = some (π k y)) ∧
      -- 3. a defined composition lifts to a chain of actual states from any representative
      (∀ {i k} (p : Path act i k) z c, p.apply F (π i z) = some c →
        ∃ y, p.rel R z y ∧ π k y = c) ∧
      -- 4. an attained admissible intermediate result can be used at the next step
      (∀ {i j k} (a : act i j) (b : act j k) z y c, R a z y → F b (π j y) = some c →
        ∃ w, R b y w ∧ π k w = c) :=
  ⟨fun a => step_descent_iff (π _) (hπ _) (π _) (R a),
    fun F hF => ⟨path_rel_apply π R F (fun a => (hF a).1),
      path_apply_lift π R F (fun a => (hF a).2),
      fun {_ j _} _ b _ y c _ hc => (hF b).2 y c hc⟩⟩

/-! ### Definition 356 and Proposition 357. Finite stable refinement -/

/- Definition 356: `refineStep`, `refinementSeq` in `Section03/Definitions.lean`. A system `T`
is stable when `refineStep R T = T`. -/

/-- Proposition 357. `N` is the number of states of all types, `N_0` the number of initial
classes. -/
theorem finite_stable_refinement {ι : Type u} {act : ι → ι → Type v} {X : ι → Type w}
    (R : ∀ ⦃i j⦄, act i j → X i → X j → Prop) (E0 : ∀ i, Setoid (X i))
    [Finite (Σ i, X i)] :
    -- 1. at most `N - N_0` strict refinements yield a stable system
    (∃ n ≤ Nat.card (Σ i, X i) - Nat.card (Σ i, Quotient (E0 i)),
      (∀ m < n, refinementSeq R E0 (m + 1) ≠ refinementSeq R E0 m) ∧
      refineStep R (refinementSeq R E0 n) = refinementSeq R E0 n) ∧
    -- 2. it is the coarsest stable equivalence that preserves the base observations
    (∀ n, refineStep R (refinementSeq R E0 n) = refinementSeq R E0 n →
      (∀ i, refinementSeq R E0 n i ≤ E0 i) ∧
      ∀ T : ∀ i, Setoid (X i), refineStep R T = T → (∀ i, T i ≤ E0 i) →
        ∀ i, T i ≤ refinementSeq R E0 n i) :=
  ⟨exists_stable_refinement R E0, fun n _ =>
    ⟨refinementSeq_le R E0 n, fun T hT hle i => stable_le_refinementSeq R E0 T hT hle n i⟩⟩

/-! ### Lemma 358 and Theorem 359. Descent of a finite stochastic kernel -/

/- Lemma 358 is a standard fact (Mathlib: `MeasureTheory.Measure.map_map`) and is not proved
here. -/

/-- Theorem 359. Typed family of finite stochastic kernels `K_a` on the joint types and `k_a` on
the quotient types. The law after a composition `p` is the image of the initial law under the
composite kernel `Path.kernel K p`; `Normalized` means a probability vector. -/
theorem kernel_descent {ι : Type u} {act : ι → ι → Type v} {X A : ι → Type w}
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
    (π : ∀ i, X i → A i) (K : ∀ ⦃i j⦄, act i j → X i → X j → ℝ)
    (k : ∀ ⦃i j⦄, act i j → A i → A j → ℝ) :
    -- 1. transport of measures commutes with the quotient maps iff (C1)
    (∀ {i j} (a : act i j),
      (∀ z t, ∑ y ∈ Finset.univ.filter (fun y => π j y = t), K a z y = k a (π i z) t) ↔
      ∀ μ : X i → ℝ, (∀ z, 0 ≤ μ z) → ∑ z, μ z = 1 →
        P01R.push (π j) (P01R.interpreted (K a) μ) = P01R.interpreted (k a) (P01R.push (π i) μ)) ∧
    -- 2. (C1) is preserved under type-consistent composition
    ((∀ {i j} (a : act i j) z t,
        ∑ y ∈ Finset.univ.filter (fun y => π j y = t), K a z y = k a (π i z) t) →
      ∀ {i l} (p : Path act i l) z t,
        ∑ y ∈ Finset.univ.filter (fun y => π l y = t), p.kernel K z y = p.kernel k (π i z) t) ∧
    -- 3.-5. accumulation of the total variation distance
    ∀ (hK : ∀ {i j} (a : act i j) z, LTIntRelease.Literature.ModernCausal.Stochastic.Normalized (K a z))
      (hk : ∀ {i j} (a : act i j) s, LTIntRelease.Literature.ModernCausal.Stochastic.Normalized (k a s))
      {i l : ι} (p : Path act i l) (μ : X i → ℝ) (ν : A i → ℝ),
      LTIntRelease.Literature.ModernCausal.Stochastic.Normalized μ →
      LTIntRelease.Literature.ModernCausal.Stochastic.Normalized ν →
      -- 3. a coinciding initial law
      (∀ ε : ∀ ⦃i j⦄, act i j → ℝ,
        (∀ {i j} (a : act i j) z,
          LTIntRelease.LTabs.A10.tv (P01R.push (π j) (K a z)) (k a (π i z)) ≤ ε a) →
        P01R.push (π i) μ = ν →
        LTIntRelease.LTabs.A10.tv (P01R.push (π l) (P01R.interpreted (p.kernel K) μ))
          (P01R.interpreted (p.kernel k) ν) ≤ min 1 (p.errSum ε)) ∧
      -- 4. a nonzero initial discrepancy
      (∀ ε : ∀ ⦃i j⦄, act i j → ℝ,
        (∀ {i j} (a : act i j) z,
          LTIntRelease.LTabs.A10.tv (P01R.push (π j) (K a z)) (k a (π i z)) ≤ ε a) →
        LTIntRelease.LTabs.A10.tv (P01R.push (π l) (P01R.interpreted (p.kernel K) μ))
          (P01R.interpreted (p.kernel k) ν) ≤
          min 1 (LTIntRelease.LTabs.A10.tv (P01R.push (π i) μ) ν + p.errSum ε)) ∧
      -- 5. the mean error with respect to the actual input measure
      LTIntRelease.LTabs.A10.tv (P01R.push (π l) (P01R.interpreted (p.kernel K) μ))
          (P01R.interpreted (p.kernel k) ν) ≤
        min 1 (LTIntRelease.LTabs.A10.tv (P01R.push (π i) μ) ν + p.meanError π K k μ) :=
  ⟨fun {_ _} a => ⟨fun h _ _ _ => push_transport π K k a h _,
      fun h z t => kernel_of_push_transport π K k a h z t⟩,
    fun hC => kernel_preserves π K k hC,
    fun hK hk {i l} p μ ν hμ hν =>
      ⟨fun ε hε hμν => le_min (tv_path_le_one π K k hK hk p μ ν hμ hν)
          (by
            have h := tv_path_mean π K k hK hk p μ ν hμ hν
            rw [hμν, tv_self', zero_add] at h
            exact h.trans (meanError_le π K k hK ε hε p μ hμ)),
        fun ε hε => le_min (tv_path_le_one π K k hK hk p μ ν hμ hν)
          ((tv_path_mean π K k hK hk p μ ν hμ hν).trans
            (add_le_add_left (meanError_le π K k hK ε hε p μ hμ) _)),
        le_min (tv_path_le_one π K k hK hk p μ ν hμ hν) (tv_path_mean π K k hK hk p μ ν hμ hν)⟩⟩

/-! ### Definition 360 and Theorem 361. Stabilizer law -/

/- Theorem 361 is a standard fact about orbits and stabilizers (Mathlib:
`MulAction.orbitEquivQuotientStabilizer`, `MulAction.stabilizer_prod`/`Subgroup.mem_iInf`) and is
not proved here. -/

/-! ### Definition 363 and Proposition 364. Relative module and evaluation -/

/- Definition 363: `evalTransition` in `Section03/Definitions.lean`; the transitions of a
relative module are `P03.relativeFlag_transition`. -/

/-- Proposition 364. `H` is the space `Dom → ℝ` of functions on the labels `Dom`. Item 5 holds for
every finite-dimensional subspace `W₀` of `H`. -/
theorem relative_module_evaluation {Dom : Type*} {H' : Type*} [AddCommGroup H'] [Module ℝ H']
    {ι : Type*} [Preorder ι] (D W : ι → Submodule ℝ (Dom → ℝ)) (hD : Monotone D)
    (hW : Monotone W) (hDW : ∀ i, D i ≤ W i) (E : (Dom → ℝ) →ₗ[ℝ] H') :
    -- 1. the natural transition is surjective
    (∀ i, Function.Surjective (evalTransition E (D i) (W i))) ∧
    -- 2. its kernel
    (∀ i, (LinearMap.ker (evalTransition E (D i) (W i))).map ((W i).map (D i).mkQ).subtype =
      (W i ⊓ LinearMap.ker E).map (D i).mkQ) ∧
    -- 3. all transitions are preserved; isomorphism iff `W_i ∩ ker E ⊆ D_i`
    ((∀ i j (hij : i ≤ j),
        (P03.relativeFlag_transition ((D i).map E) ((W i).map E) ((D j).map E) ((W j).map E)
          (Submodule.map_mono (hD hij)) (Submodule.map_mono (hW hij))).comp
            (evalTransition E (D i) (W i)) =
        (evalTransition E (D j) (W j)).comp
          (P03.relativeFlag_transition (D i) (W i) (D j) (W j) (hD hij) (hW hij))) ∧
      ((∀ i, Function.Bijective (evalTransition E (D i) (W i))) ↔
        ∀ i, W i ⊓ LinearMap.ker E ≤ D i)) ∧
    -- 4. in finite dimension: iff the dimensions are preserved
    ((∀ i, FiniteDimensional ℝ (W i)) →
      ((∀ i, Function.Bijective (evalTransition E (D i) (W i))) ↔
        ∀ i, Module.finrank ℝ ((W i).map (D i).mkQ) =
          Module.finrank ℝ (((W i).map E).map ((D i).map E).mkQ))) ∧
    -- 5. a list of at most `dim W₀` probes on which the evaluation is injective
    (∀ W₀ : Submodule ℝ (Dom → ℝ), FiniteDimensional ℝ W₀ →
      ∃ (m : ℕ) (d : Fin m → Dom), m ≤ Module.finrank ℝ W₀ ∧
        Function.Injective ((LinearMap.pi fun l => LinearMap.proj (d l) :
          (Dom → ℝ) →ₗ[ℝ] (Fin m → ℝ)).domRestrict W₀)) :=
  ⟨fun i => evalTransition_surjective E (D i) (W i),
    fun i => evalTransition_ker E (D i) (W i) (hDW i),
    ⟨fun i j hij => evalTransition_natural E (hD hij) (hW hij),
      forall_congr' fun i => evalTransition_bijective_iff E (D i) (W i) (hDW i)⟩,
    fun hfin => forall_congr' fun i => by
      haveI := hfin i
      exact evalTransition_bijective_iff_finrank E (D i) (W i),
    fun W₀ hW₀ => by
      haveI := hW₀
      exact probes_exist W₀⟩

/-! ### Definition 365 and Theorem 366. Character laws of an equivariant diagram -/

/- Definition 365: `SignGroup`, `character`, `projector`, `coefficient`, `charSupport`,
`tableOrder` in `Section03/Definitions.lean`. -/

/-- Theorem 366. -/
theorem character_laws {n : ℕ} {V V' V'' U U' J Chan : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup V'] [Module ℝ V'] [AddCommGroup V''] [Module ℝ V''] [AddCommGroup U]
    [Module ℝ U] [AddCommGroup U'] [Module ℝ U'] [MulAction (SignGroup n) Chan]
    [MulAction.IsPretransitive (SignGroup n) Chan] (ρ : Representation ℝ (SignGroup n) V) :
    -- the projector identities
    (∀ I K : Finset (Fin n),
      projector ρ I * projector ρ K = if I = K then projector ρ I else 0) ∧
    (∑ I : Finset (Fin n), projector ρ I = 1) ∧
    (∀ (g : SignGroup n) (I : Finset (Fin n)), ρ g * projector ρ I = character I g • projector ρ I) ∧
    (∀ W : SignGroup n → V, (∀ g, W g = ρ g (W 1)) →
      (∀ I, coefficient W I = projector ρ I (W 1)) ∧
      ∀ g, W g = ∑ I : Finset (Fin n), character I g • coefficient W I) ∧
    (∀ (ρ' : Representation ℝ (SignGroup n) V') (C : V ≃ₗ[ℝ] V'),
      (∀ g v, C (ρ g v) = ρ' g (C v)) →
      ∀ I, projector ρ' I = C.toLinearMap ∘ₗ projector ρ I ∘ₗ C.symm.toLinearMap) ∧
    -- Item 1. a fixed linear map, a sum, a concatenation, an affine map, an intertwiner
    ((∀ (L : V →ₗ[ℝ] V') (W : SignGroup n → V),
        charSupport (fun g => L (W g)) ⊆ charSupport W) ∧
      (∀ W W₂ : SignGroup n → V, charSupport (fun g => W g + W₂ g) ⊆ charSupport W ∪ charSupport W₂) ∧
      (∀ (W : SignGroup n → V) (W₂ : SignGroup n → V'),
        charSupport (fun g => (W g, W₂ g)) ⊆ charSupport W ∪ charSupport W₂) ∧
      (∀ (L : V →ₗ[ℝ] V') (b : V') (W : SignGroup n → V),
        charSupport (fun g => L (W g) + b) ⊆ charSupport W ∪ {∅}) ∧
      (∀ (ρ' : Representation ℝ (SignGroup n) V') (L : V →ₗ[ℝ] V'),
        (∀ g v, L (ρ g v) = ρ' g (L v)) →
        (∀ I, L ∘ₗ projector ρ I = projector ρ' I ∘ₗ L) ∧
        ∀ b : V', (∀ (x : V) g, ρ' g (L x + b) = L (ρ g x) + b) ↔ ∀ g, ρ' g b = b)) ∧
    -- Item 2. normalized aggregation and normalization
    ((∀ (ρQ : Representation ℝ (SignGroup n) U) (ρK : Representation ℝ (SignGroup n) U')
        (β : U →ₗ[ℝ] U' →ₗ[ℝ] ℝ), (∀ g x y, β (ρQ g x) (ρK g y) = β x y) →
        ∀ (ψ : J → ℝ → ℝ) (M : Finset J) (q : U) (k : J → U') (j : J) (g : SignGroup n),
          attentionWeight β ρQ ρK ψ M q k j g = attentionWeight β ρQ ρK ψ M q k j 1) ∧
      (∀ (ρQ : Representation ℝ (SignGroup n) U) (ρK : Representation ℝ (SignGroup n) U')
        (β : U →ₗ[ℝ] U' →ₗ[ℝ] ℝ), (∀ g x y, β (ρQ g x) (ρK g y) = β x y) →
        ∀ (ψ : J → ℝ → ℝ) (M : Finset J) (q : U) (k : J → U') (v : J → SignGroup n → V),
          charSupport (fun g => ∑ j ∈ M, attentionWeight β ρQ ρK ψ M q k j g • v j g) ⊆
            ⋃ j ∈ M, charSupport (v j)) ∧
      (∀ (s : V → ℝ) (a : ℝ → ℝ) (L : V →ₗ[ℝ] V'), (∀ g v, s (ρ g v) = s v) →
        ∀ W : SignGroup n → V, (∀ g, W g = ρ g (W 1)) →
          charSupport (fun g => a (s (W g)) • L (W g)) ⊆ charSupport W ∧
          ∀ ρ' : Representation ℝ (SignGroup n) V', (∀ g v, L (ρ g v) = ρ' g (L v)) →
            ∀ g, a (s (W g)) • L (W g) = ρ' g (a (s (W 1)) • L (W 1)))) ∧
    -- Item 3. removal of selected projector components
    ((∀ (S : Finset (Finset (Fin n))) (g : SignGroup n),
        ρ g * (1 - ∑ I ∈ S, projector ρ I) = (1 - ∑ I ∈ S, projector ρ I) * ρ g) ∧
      (∀ (S : Finset (Finset (Fin n))) (W : SignGroup n → V), (∀ g, W g = ρ g (W 1)) →
        ∀ (ρ' : Representation ℝ (SignGroup n) V') (T : V → V'),
          (∀ g v, v ∈ LinearMap.range (1 - ∑ I ∈ S, projector ρ I) → T (ρ g v) = ρ' g (T v)) →
          ∀ g, T ((1 - ∑ I ∈ S, projector ρ I) (W g)) =
            ρ' g (T ((1 - ∑ I ∈ S, projector ρ I) (W 1)))) ∧
      (∀ (ρQ : Representation ℝ (SignGroup n) U) (ρK : Representation ℝ (SignGroup n) U')
        (β : U →ₗ[ℝ] U' →ₗ[ℝ] ℝ), (∀ g x y, β (ρQ g x) (ρK g y) = β x y) →
        ∀ (S₁ S₂ : Finset (Finset (Fin n))) (ψ : J → ℝ → ℝ) (M : Finset J) (q : U)
          (k : J → U') (j : J) (g : SignGroup n),
          attentionWeight β ρQ ρK ψ M ((1 - ∑ I ∈ S₁, projector ρQ I) q)
              (fun i => (1 - ∑ I ∈ S₂, projector ρK I) (k i)) j g =
            attentionWeight β ρQ ρK ψ M ((1 - ∑ I ∈ S₁, projector ρQ I) q)
              (fun i => (1 - ∑ I ∈ S₂, projector ρK I) (k i)) j 1) ∧
      (∃ (ρQ ρK : Representation ℝ (SignGroup 1) ℝ) (β : ℝ →ₗ[ℝ] ℝ →ₗ[ℝ] ℝ)
          (_ : ∀ g x y, β (ρQ g x) (ρK g y) = β x y) (S₁ S₂ : Finset (Finset (Fin 1)))
          (ψ : Fin 2 → ℝ → ℝ) (M : Finset (Fin 2)) (q : ℝ) (k : Fin 2 → ℝ) (j : Fin 2),
        attentionWeight β ρQ ρK ψ M ((1 - ∑ I ∈ S₁, projector ρQ I) q)
            (fun i => (1 - ∑ I ∈ S₂, projector ρK I) (k i)) j 1 ≠
          attentionWeight β ρQ ρK ψ M q k j 1)) ∧
    -- Item 4. an identical pointwise nonlinearity on the channels of an orbit of cardinality `2^r`
    (∀ (r : ℕ), Nat.card Chan = 2 ^ r →
      ∀ W : SignGroup n → (Chan → ℝ), (∀ g, W g = permRep n Chan g (W 1)) →
      ∀ φ : ℝ → ℝ,
        (∀ I ∈ charSupport (fun g c => φ (W g c)),
          indexVector I ∈ Submodule.span (ZMod 2) (indexVector '' charSupport W)) ∧
        (∀ I ∈ charSupport (fun g c => φ (W g c)),
          ∃ s : Finset (Finset (Fin n)), (↑s : Set (Finset (Fin n))) ⊆ charSupport W ∧
            s.card ≤ r ∧ LinearIndependent (ZMod 2) (fun x : s => indexVector x.1) ∧
            indexVector I = ∑ x ∈ s, indexVector x) ∧
        ∀ m, tableOrder W ≤ m → tableOrder (fun g c => φ (W g c)) ≤ r * m) ∧
    -- Item 5. a bilinear map and an arbitrary equivariant node
    ((∀ (B : V →ₗ[ℝ] V' →ₗ[ℝ] V'') (W₁ : SignGroup n → V) (W₂ : SignGroup n → V')
        (J₀ : Finset (Fin n)),
        coefficient (fun g => B (W₁ g) (W₂ g)) J₀ =
          ∑ p ∈ Finset.univ.filter (fun p : Finset (Fin n) × Finset (Fin n) => symmDiff p.1 p.2 = J₀),
            B (coefficient W₁ p.1) (coefficient W₂ p.2)) ∧
      (∀ (B : V →ₗ[ℝ] V' →ₗ[ℝ] V'') (W₁ : SignGroup n → V) (W₂ : SignGroup n → V'),
        tableOrder (fun g => B (W₁ g) (W₂ g)) ≤ tableOrder W₁ + tableOrder W₂) ∧
      (∀ (Φ : V → V' → V'') (W₁ : SignGroup n → V) (W₂ : SignGroup n → V'),
        ∀ J₀ ∈ charSupport (fun g => Φ (W₁ g) (W₂ g)),
          indexVector J₀ ∈ Submodule.span (ZMod 2)
            (indexVector '' (charSupport W₁ ∪ charSupport W₂))) ∧
      (∃ (ρ₁ ρ₂ : Representation ℝ (SignGroup 2) ℝ) (W₁ W₂ : SignGroup 2 → ℝ),
        (∀ g, W₁ g = ρ₁ g (W₁ 1)) ∧ (∀ g, W₂ g = ρ₂ g (W₂ 1)) ∧
        tableOrder W₁ ≤ 1 ∧ tableOrder W₂ ≤ 1 ∧ 1 < tableOrder (fun g => W₁ g * W₂ g))) :=
  ⟨fun I K => projector_mul ρ I K, projector_sum ρ, fun g I => rho_mul_projector ρ g I,
    fun W hW => ⟨fun I => coefficient_equivariant ρ W hW I, fun g => (fourier_inversion W g).symm⟩,
    fun ρ' C hC I => projector_change ρ ρ' C hC I,
    ⟨fun L W => charSupport_map L W, fun W W₂ => charSupport_add W W₂,
      fun W W₂ => charSupport_prod W W₂, fun L b W => charSupport_affine L b W,
      fun ρ' L hL => ⟨projector_intertwine ρ ρ' L hL, fun b => intertwiner_affine ρ ρ' L hL b⟩⟩,
    ⟨fun ρQ ρK β hβ ψ M q k j g => attention_invariant β ρQ ρK hβ ψ M q k j g,
      fun ρQ ρK β hβ ψ M q k v => charSupport_aggregate β ρQ ρK hβ ψ M q k v,
      fun s a L hs W hW => charSupport_normalized ρ s a L hs W hW⟩,
    ⟨fun S g => projector_removal_commute ρ S g,
      fun S W hW ρ' T hT g => removal_equivariant ρ S W hW ρ' T hT g,
      fun ρQ ρK β hβ S₁ S₂ ψ M q k j g => attention_invariant β ρQ ρK hβ ψ M _ _ j g,
      attention_removal_counterexample⟩,
    fun r hr W hW φ => orbit_nonlinearity r hr W hW φ,
    ⟨fun B W₁ W₂ J₀ => coefficient_bilinear B W₁ W₂ J₀,
      fun B W₁ W₂ => tableOrder_bilinear B W₁ W₂,
      fun Φ W₁ W₂ => charSupport_nonlinear_span Φ W₁ W₂, product_order_example⟩⟩

end
end LTIntRelease.LTInt.Ch4
