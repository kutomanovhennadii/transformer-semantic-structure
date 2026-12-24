/- Chapter 4, Section 4.8 "Completeness of the Operational System of Invariant Structures".
Results of this file, in the order of the paper:
  444  operational_completeness  Theorem (Completeness of the operational system of invariant structures)
  445  restriction_of_algebra    Lemma (Restriction of the algebra of a factor) -/
import LTIntRelease.Chapter04.Section03
import LTIntRelease.Chapter04.Section04
import LTIntRelease.Chapter04.Section06
import LTIntRelease.Chapter04.Section08.Lemmas

namespace LTIntRelease.LTInt.Ch4
noncomputable section
universe u v w

/-! ### Definition 443. Operational data and operational system -/

/- Definition 443: `OperationalData`, `OperationalSystem`, `IsTypedIso` in `Section08/Definitions.lean`. -/

/-! ### Theorem 444. Completeness of the operational system -/

/-- Theorem 444. Completeness of the operational system of invariant structures. For the operational data `A`
an operational system exists, and two systems are related by exactly one joint typed isomorphism; items 1-5
hold for every system `𝒦`. The theorem collects the previous results of the chapter. The statements of the
paper that only refer to them are the theorems themselves: Theorems 323-343 (item 1), Theorems 346-366
(item 2), Theorems 373, 376, 379, 390 and Propositions 364, 392 (item 3), Theorems 418, 421 (item 5), and
item 6 (quantitative consequences), which is the list of Theorems 399-411, 424 and 426 under their
contracts. -/
theorem operational_completeness (A : OperationalData.{u}) :
    -- existence and uniqueness up to a joint typed isomorphism
    Nonempty (OperationalSystem A) ∧
    (∀ 𝒦 𝒦' : OperationalSystem A,
      ∃! φ : ∀ q S J, 𝒦.K q S J ≃ 𝒦'.K q S J, IsTypedIso 𝒦 𝒦' φ) ∧
    ∀ 𝒦 : OperationalSystem A,
    -- 1. local selection
    (∀ (q : A.Ty) (S : Set (A.Cl q)) (J : Set (A.Ob q)),
      eqRel (𝒦.k q S J) =
          (⨅ i : S, eqRel (A.classifier q i)) ⊔ ⨅ j : J, eqRel (A.reading q j) ∧
      factorAlgebra (𝒦.k q S J) = factorAlgebra (A.jointI q S) ⊓ factorAlgebra (A.jointR q J) ∧
      ∀ [Fintype (A.D q)] [DecidableEq (A.D q)],
        (∃ ψ : 𝒦.K q S J ≃ (probeGraph (A.jointI q S) (A.jointR q J)).ConnectedComponent,
          ∀ d, ψ (𝒦.k q S J d) = (probeGraph (A.jointI q S) (A.jointR q J)).connectedComponentMk
            (Sum.inl ⟨A.jointI q S d, d, rfl⟩)) ∧
        (∀ (p : ℕ) (V : Submodule ℝ (A.D q → ℝ)) (B : Matrix (A.D q) (Fin p) ℝ), IsBasisMatrix V B →
          ∀ ρ : A.D q → A.D q, IsRootChoice (A.jointR q J) ρ →
            selectedClass V (A.jointR q J) = Submodule.map (Matrix.mulVecLin B)
                (LinearMap.ker (Matrix.mulVecLin (contrastMatrix ρ * B))) ∧
              Module.finrank ℝ (selectedClass V (A.jointR q J)) = p - (contrastMatrix ρ * B).rank) ∧
        ∀ (V : Submodule ℝ (A.D q → ℝ)) (W : Set (Set.range (A.jointR q J) → ℝ)),
          {h | h ∈ V ∧ ∃ w ∈ W, ∀ d, h d = w ⟨A.jointR q J d, d, rfl⟩} =
            (V : Set (A.D q → ℝ)) ∩ (pullbackMap (A.jointR q J)) '' W) ∧
    -- 2. jointness and transformations
    ((∀ (q : A.Ty) (S S' : Set (A.Cl q)) (J J' : Set (A.Ob q)), S ⊆ S' → J ⊆ J' →
        ∃! s : 𝒦.K q S' J' → 𝒦.K q S J,
          Function.Surjective s ∧ ∀ d, s (𝒦.k q S' J' d) = 𝒦.k q S J d) ∧
      (∀ (q : A.Ty) (S S' S'' : Set (A.Cl q)) (J J' J'' : Set (A.Ob q))
        (s : 𝒦.K q S' J' → 𝒦.K q S J) (s' : 𝒦.K q S'' J'' → 𝒦.K q S' J')
        (s'' : 𝒦.K q S'' J'' → 𝒦.K q S J), (∀ d, s (𝒦.k q S' J' d) = 𝒦.k q S J d) →
          (∀ d, s' (𝒦.k q S'' J'' d) = 𝒦.k q S' J' d) →
          (∀ d, s'' (𝒦.k q S'' J'' d) = 𝒦.k q S J d) → ∀ x, s'' x = s (s' x)) ∧
      (∃ (I : Bool × Bool → Bool) (R : Fin 2 → Bool × Bool → Bool),
        ¬ AccessibleThrough (fun d (j : Fin 2) => commonMap I (R j) d)
          (commonMap I (jointObs (Y := fun _ => Bool) R Set.univ))) ∧
      (∀ (o : A.Op) (c : A.Choice),
        ((∃! f : Set.range (𝒦.tuple c o) → Option (𝒦.factor c (A.res o)),
            IsInduced (Set.rangeFactorization (𝒦.tuple c o)) (A.op o) (𝒦.k _ _ _) f) ↔
          (Saturated (𝒦.tuple c o) {a | (A.op o a).isSome} ∧
            ∀ a a' y y', 𝒦.tuple c o a = 𝒦.tuple c o a' → A.op o a = some y → A.op o a' = some y' →
              𝒦.k (A.res o) (c _).1 (c _).2 y = 𝒦.k (A.res o) (c _).1 (c _).2 y')) ∧
        ((∃ f : Set.range (𝒦.tuple c o) → Option (𝒦.factor c (A.res o)),
            ∀ a y, A.op o a = some y →
              f (Set.rangeFactorization (𝒦.tuple c o) a) = some (𝒦.k _ _ _ y)) ↔
          ∀ a a' y y', 𝒦.tuple c o a = 𝒦.tuple c o a' → A.op o a = some y → A.op o a' = some y' →
            𝒦.k (A.res o) (c _).1 (c _).2 y = 𝒦.k (A.res o) (c _).1 (c _).2 y')) ∧
      (∀ {C P Y T W V : Type u} (Q : C → P) (F : C → Option Y) (r : Y → T) (f : P → Option T)
        (G : Y → Option W) (r' : W → V) (g : T → Option V), IsInduced Q F r f → IsInduced r G r' g →
          IsInduced Q (fun x => (F x).bind G) r' (fun p => (f p).bind g)) ∧
      (∀ (q : A.Ty) (S : Set (A.Cl q)) (B : ℕ → Type u) (Z : ∀ t, A.D q → B t)
        (F : ∀ t, B t → B (t + 1)), (∀ t d, Z (t + 1) d = F t (Z t d)) →
          ∀ t, ∃ g : CommonFactor (A.jointI q S) (Z t) → CommonFactor (A.jointI q S) (Z (t + 1)),
            Function.Surjective g ∧
              ∀ d, g (commonMap (A.jointI q S) (Z t) d) = commonMap (A.jointI q S) (Z (t + 1)) d)) ∧
    -- 3. formation
    (∀ (q : A.Ty),
      (∀ {N : Type u} (edge : N → N → Prop) (D₀ : Submodule ℝ (A.D q → ℝ)) {κ : N → Type u}
          (Xt : ∀ i, κ i → A.D q → ℝ) (V : N → Submodule ℝ (A.D q → ℝ)),
        (∀ i, V i = coordinateHull (Xt i)) →
        (∀ v, (∃ x ∈ formationModule edge D₀ V v, x ≠ 0) ↔ ¬ V v ≤ ancestralHull edge D₀ V v) ∧
        ∀ (Xt' : ∀ i, κ i → A.D q → ℝ) (V' : N → Submodule ℝ (A.D q → ℝ))
            (_ : ∀ i, V' i = coordinateHull (Xt' i))
            [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)]
            (M : ∀ i, Matrix (κ i) (κ i) ℝ) (T : ∀ i, κ i → A.D q → ℝ),
          (∀ i, IsUnit (M i)) → (∀ i k, T i k ∈ D₀) →
          (∀ i k, Xt' i k = ∑ l, M i k l • Xt i l + T i k) →
          ∀ v, ∃ h : ancestralHull edge D₀ V' v = ancestralHull edge D₀ V v,
            Submodule.map (Submodule.quotEquivOfEq _ _ h).toLinearMap
              (formationModule edge D₀ V' v) = formationModule edge D₀ V v) ∧
      ∀ (J : Set (A.Ob q)) (h : A.D q → ℝ), h ∈ factorAlgebra (A.jointR q J) →
        factorAlgebra (fun d => (A.jointR q J d, h d)) = factorAlgebra (A.jointR q J)) ∧
    -- 4. sufficient carriers
    (∀ (q : A.Ty) (S : Set (A.Cl q)) (J : Set (A.Ob q)) (T : Type u) (P : A.D q → T),
      (∀ (Q : Type u) (H : A.D q → Q),
        (IsCarrier (A.jointR q J) P H ↔ (eqRel (A.jointR q J) ≤ eqRel H ∧ eqRel H ≤ eqRel P)) ∧
        (IsCarrier (A.jointR q J) P H ↔ (factorAlgebra P ≤ factorAlgebra H ∧
          factorAlgebra H ≤ factorAlgebra (A.jointR q J))) ∧
        (IsInvariantCarrier (A.jointI q S) (A.jointR q J) P H ↔
          (eqRel (A.jointI q S) ⊔ eqRel (A.jointR q J) ≤ eqRel H ∧ eqRel H ≤ eqRel P))) ∧
      (∀ E : Setoid (A.D q), eqRel (A.jointR q J) ≤ E → E ≤ eqRel P →
        ∃ H : A.D q → Quotient E, eqRel H = E ∧ IsCarrier (A.jointR q J) P H) ∧
      ((∃ (Q : Type u) (H : A.D q → Q), IsCarrier (A.jointR q J) P H) ↔
        eqRel (A.jointR q J) ≤ eqRel P) ∧
      (∀ [Fintype (A.D q)] [DecidableEq T],
        (eqRel (A.jointR q J) ≤ eqRel P →
          Nat.card {E : Setoid (A.D q) // eqRel (A.jointR q J) ≤ E ∧ E ≤ eqRel P} =
            ∏ s : Set.range P, bell (Set.ncard (A.jointR q J '' (P ⁻¹' {s.1})))) ∧
        (eqRel (A.jointI q S) ⊔ eqRel (A.jointR q J) ≤ eqRel P →
          Nat.card {E : Setoid (A.D q) //
              eqRel (A.jointI q S) ⊔ eqRel (A.jointR q J) ≤ E ∧ E ≤ eqRel P} =
            ∏ s : Set.range P,
              bell (Set.ncard (commonMap (A.jointI q S) (A.jointR q J) '' (P ⁻¹' {s.1}))))) ∧
      (SufficientCoalition (A.reading q) P J ↔
        targetPairs P ⊆ ⋃ j ∈ J, separatedPairs (A.reading q j)) ∧
      (MinimalCoalition (A.reading q) P J ↔ SufficientCoalition (A.reading q) P J ∧
        ∀ j ∈ J, ∃ p ∈ targetPairs P, p ∈ separatedPairs (A.reading q j) ∧
          ∀ i ∈ J, i ≠ j → p ∉ separatedPairs (A.reading q i))) ∧
    -- 5. extension and interventions
    (∀ {O : Type u} (D : Set O) {Y Z T X : Type u} (J : D → Y) (R : O → Z) (P : O → T) (I : O → X),
      ((∃ (W : Type u) (Js : O → W), IsExtension D J R Js) ↔
        ∀ a b : D, R a.1 = R b.1 → J a = J b) ∧
      ((∃ (W : Type u) (Js : O → W), IsTargetExtension D J R P Js) ↔
        (eqRel R ≤ eqRel P ∧ (∀ a b : D, R a.1 = R b.1 → J a = J b) ∧
          ∀ a b : D, J a = J b → P a.1 = P b.1)) ∧
      ((∃ (W : Type u) (Js : O → W), IsTargetExtension D J R P Js ∧ AccessibleThrough I Js) ↔
        (eqRel I ⊔ eqRel R ≤ eqRel P ∧
          (∀ a b : D, (eqRel I ⊔ eqRel R).r a.1 b.1 → J a = J b) ∧
          ∀ a b : D, J a = J b → P a.1 = P b.1)) ∧
      ((eqRel R ≤ eqRel P ∧ (∀ a b : D, R a.1 = R b.1 → J a = J b) ∧
          ∀ a b : D, J a = J b → P a.1 = P b.1) →
        IsMostDistinguishing (extensionRelations D J R P)
          (Quotient.mk (eqRel R ⊔ oldRelation D J))) ∧
      ∀ E : Setoid O, E ∈ extensionRelations D J R P ↔
        (eqRel R ⊔ oldRelation D J ≤ E ∧ (∀ a b : D, E.r a.1 b.1 → J a = J b) ∧ E ≤ eqRel P)) ∧
    (∀ {Q : Type u} (X : Q → Type u) [Finite Q] [∀ q, Finite (X q)]
        (S : LTIntRelease.LTInt.P01.Signature.{u, u, u} Q X)
        (C : ∀ (q : Q) (f : S.Op q), Set (∀ i : Fin (S.arity f), X (S.arg f i)))
        (L U : ∀ q, Setoid (X q)) (F : ∀ q, X q → X q → Prop),
      IsLeast {E : ∀ q, Setoid (X q) | (∀ q, L q ≤ E q) ∧ P03.restrictedPositiveCongruence S C E}
        (P03.restrictedPositiveClosure S C L) ∧
      ((∃ E : ∀ q, Setoid (X q), (∀ q, L q ≤ E q) ∧ P03.restrictedPositiveCongruence S C E ∧
          P03.restrictedDefinedness S C E ∧ PairChecks U F E) ↔
        (P03.restrictedDefinedness S C (P03.restrictedPositiveClosure S C L) ∧
          PairChecks U F (P03.restrictedPositiveClosure S C L)))) := by
  refine ⟨⟨canonicalSystem A⟩, typed_iso_unique, fun 𝒦 =>
    ⟨?_, ⟨?_, ?_, joint_stronger_example, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩⟩
  · intro q S J
    refine ⟨?_, ?_, ?_⟩
    · have h1 := ((joint_reading (A.jointI q S) (A.reading q)).1 J).2
      have h2 := ((joint_reading (A.jointI q S) (A.classifier q)).1 S).1
      calc eqRel (𝒦.k q S J) = commonSetoid (A.jointI q S) (A.jointR q J) := system_eqRel 𝒦 q S J
        _ = eqRel (A.jointI q S) ⊔ ⨅ j : J, eqRel (A.reading q j) := h1
        _ = _ := congrArg (· ⊔ ⨅ j : J, eqRel (A.reading q j)) h2
    · rw [system_algebra 𝒦 q S J]
      exact (common_factor.{u, u, u, u} (A.jointI q S) (A.jointR q J)).1
    · intro _ _
      have h := finite_common_factor (A.jointI q S) (A.jointR q J)
      refine ⟨?_, h.2.1, fun V W => (h.2.2 V W).1⟩
      obtain ⟨φ, hφ⟩ := h.1.1
      obtain ⟨χ, hχ⟩ := exists_equiv_of_fibers (𝒦.k q S J) (commonMap (A.jointI q S) (A.jointR q J))
        (𝒦.surjective q S J) (commonMap_surjective _ _) (system_fibers 𝒦 q S J)
      exact ⟨χ.trans φ, fun d => by rw [Equiv.trans_apply, hχ, hφ]⟩
  · intro q S S' J J' hS hJ
    refine exists_unique_surjective_factor _ _ (𝒦.surjective q S' J') (𝒦.surjective q S J)
      fun a b hab => ?_
    refine (isCommonFactor_iff _ _ _).1 (?_ : IsCommonFactor (A.jointI q S') (A.jointR q J') _) a b
      ((system_fibers 𝒦 q S' J' a b).1 hab)
    refine ⟨(accessibleThrough_iff _ _).2 fun x y hxy => ?_,
      (accessibleThrough_iff _ _).2 fun x y hxy => ?_⟩
    · exact (accessibleThrough_iff _ _).1 (𝒦.common q S J).1 x y
        (funext fun i => congrFun hxy ⟨i.1, hS i.2⟩)
    · exact (accessibleThrough_iff _ _).1 (𝒦.common q S J).2 x y
        (funext fun j => congrFun hxy ⟨j.1, hJ j.2⟩)
  · intro q S S' S'' J J' J'' s s' s'' h h' h'' x
    obtain ⟨d, rfl⟩ := 𝒦.surjective q S'' J'' x
    rw [h'', h', h]
  · intro o c
    exact ⟨(partial_operation_descent (𝒦.tuple c o) (A.op o) (𝒦.k (A.res o) (c _).1 (c _).2)).1,
      weak_descent_iff (𝒦.tuple c o) (A.op o) (𝒦.k (A.res o) (c _).1 (c _).2)⟩
  · intro C P Y T W V Q F r f G r' g hf hg
    exact induced_comp hf hg
  · intro q S B Z F hZ t
    exact ((accessibility_criteria (A.jointI q S) (Z t)).2.2 (Z (t + 1))
      ((accessibleThrough_iff _ _).2 fun a b hab => by rw [hZ, hZ, hab])).2
  · intro q
    refine ⟨?_, ?_⟩
    · intro N edge D₀ κ Xt V hV
      have h := formation_criterion edge D₀ Xt V hV
      refine ⟨h.1, ?_⟩
      intro Xt' V' hV' _ _ M T hM hT hX v
      exact (h.2.2.2 Xt' V' hV' M T hM hT hX v).2.2
    · intro J h hh
      ext g
      rw [mem_factorAlgebra_iff, mem_factorAlgebra_iff]
      refine forall_congr' fun a => forall_congr' fun b => imp_congr ?_ Iff.rfl
      exact ⟨fun e => congrArg Prod.fst e, fun e => Prod.ext e (hh a b e)⟩
  · intro q S J T P
    have h := sufficient_carriers.{u, u, u, u, u, u} (A.jointI q S) (A.jointR q J) P
    have hc := coalitions (A.reading q) P J
    refine ⟨fun Q H => ⟨h.1.1 Q H, h.1.2.1 Q H, h.2.2.2.1.1 Q H⟩, h.1.2.2.1, h.2.1, ?_, hc.1, hc.2⟩
    intro _ _
    exact ⟨h.2.2.2.2.1, h.2.2.2.2.2⟩
  · intro O D Y Z T X J R P I
    have h := extension_of_factor_systems.{u, u, u, u, u, u, u} D J R P
    refine ⟨h.1, h.2.1, ?_, h.2.2.1, h.2.2.2.2.2.1⟩
    have h2 := (extension_of_factor_systems.{u, u, u, u, u, u, u} D J (commonMap I R) P).2.1
    have e : eqRel (commonMap I R) = eqRel I ⊔ eqRel R :=
      Setoid.ext fun a b => commonMap_eq_iff I R a b
    have e' : ∀ a b, commonMap I R a = commonMap I R b ↔ (eqRel I ⊔ eqRel R).r a b :=
      commonMap_eq_iff I R
    rw [e] at h2
    simp only [e'] at h2
    rw [← h2]
    refine exists_congr fun W => exists_congr fun Js => ?_
    have hcf : AccessibleThrough (commonMap I R) Js ↔ AccessibleThrough I Js ∧ AccessibleThrough R Js :=
      (accessibleThrough_iff _ _).trans (isCommonFactor_iff I R Js).symm
    unfold IsTargetExtension IsExtension
    rw [hcf]
    tauto
  · intro Q X _ _ S C L U F
    have h := (extension_of_factor_systems.{u, u, u, u, u, u, u} (∅ : Set PUnit.{u + 1})
      (fun _ => PUnit.unit.{u + 1}) (fun _ => PUnit.unit.{u + 1})
      (fun _ => PUnit.unit.{u + 1})).2.2.2.2.2.2.2.1 X S C L U F
    exact ⟨h.1, h.2.2.1⟩

/-! ### Lemma 445. Restriction of the algebra of a factor -/

/-- Lemma 445. Restriction of the algebra of a factor. Let `D ⊆ D*`, let `Y` be an observation on `D*`,
`Y|_D` its restriction to `D`, and `P` a signature on `D`; `res_D` is the restriction of functions from
`D*` to `D`, and `𝒜(f)` is `factorAlgebra f` (Definition 307). Item 1: `res_D 𝒜(Y) = 𝒜(Y|_D)`. Item 2:
`res_D 𝒜(Y) = 𝒜(P)` exactly when the relations `E_{Y|_D}` and `E_P` are equal. Item 3:
`𝒜(P) ⊆ res_D 𝒜(Y)` exactly when `E_{Y|_D} ⊆ E_P`. -/
theorem restriction_of_algebra {Dstar : Type u} {Θ : Type v} {Z : Type w} (D : Set Dstar)
    (Y : Dstar → Θ) (P : D → Z) :
    -- 1. the restriction of the complete algebra is the algebra of the restriction
    (fun f : Dstar → ℝ => fun x : D => f x) '' (factorAlgebra Y : Set (Dstar → ℝ)) =
      (factorAlgebra (fun x : D => Y x) : Set (D → ℝ)) ∧
    -- 2. equality of the restricted algebra with `𝒜(P)` iff equality of the relations
    ((fun f : Dstar → ℝ => fun x : D => f x) '' (factorAlgebra Y : Set (Dstar → ℝ)) =
        (factorAlgebra P : Set (D → ℝ)) ↔ eqRel (fun x : D => Y x) = eqRel P) ∧
    -- 3. inclusion of `𝒜(P)` iff inclusion of the relations
    ((factorAlgebra P : Set (D → ℝ)) ⊆
        (fun f : Dstar → ℝ => fun x : D => f x) '' (factorAlgebra Y : Set (Dstar → ℝ)) ↔
      eqRel (fun x : D => Y x) ≤ eqRel P) := by
  classical
  have h1 : (fun f : Dstar → ℝ => fun x : D => f x) '' (factorAlgebra Y : Set (Dstar → ℝ)) =
      (factorAlgebra (fun x : D => Y x) : Set (D → ℝ)) := by
    ext g
    constructor
    · rintro ⟨f, hf, rfl⟩ a b hab
      exact hf a b hab
    · intro hg
      refine ⟨fun x => if h : ∃ y : D, Y y = Y x then g (Classical.choose h) else 0, ?_, ?_⟩
      · intro x x' hxx
        have hiff : (∃ y : D, Y y = Y x) ↔ ∃ y : D, Y y = Y x' := by
          rw [hxx]
        by_cases hx : ∃ y : D, Y y = Y x
        · have hx' := hiff.1 hx
          simp only [hx, hx', dite_true]
          exact hg _ _
            ((Classical.choose_spec hx).trans (hxx.trans (Classical.choose_spec hx').symm))
        · have hx' : ¬ ∃ y : D, Y y = Y x' := fun h => hx (hiff.2 h)
          simp only [hx, hx', dite_false]
      · funext x
        have hx : ∃ y : D, Y y = Y x := ⟨x, rfl⟩
        simp only [hx, dite_true]
        exact hg _ _ (Classical.choose_spec hx)
  refine ⟨h1, ?_, ?_⟩
  · rw [h1]
    constructor
    · intro h
      exact le_antisymm ((factorAlgebra_subset_iff P _).1 h.symm.subset)
        ((factorAlgebra_subset_iff _ P).1 h.subset)
    · intro h
      apply Set.Subset.antisymm
      · exact (factorAlgebra_subset_iff _ P).2 (le_of_eq h.symm)
      · exact (factorAlgebra_subset_iff P _).2 (le_of_eq h)
  · rw [h1]
    exact factorAlgebra_subset_iff P _

end
end LTIntRelease.LTInt.Ch4
