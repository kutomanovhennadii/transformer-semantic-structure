/- Chapter 4, Section 4.1 "Algebra of Operational Factors".
Results of this file, in the order of the paper:
  312  common_factor               Theorem (Common factor)
  313  accessibility_criteria       Corollary
  315  finite_common_factor         Theorem (Finite form of the common factor and selection of a class)
  317  canonicity                   Proposition (Canonicity under compatibility with the graph)
Not formalized: Definition 306, Definition 309 (Mathlib), Definition 310, the examples 308 and 316. -/
import LTIntRelease.Chapter04.Section01.Lemmas

namespace LTIntRelease.LTInt.Ch4
noncomputable section
universe u v w z

/-! ### Definition 306. Domain of probes, observation, and response -/

/- Definition 306: convention of `Section01/Definitions.lean`. -/

/-! ### Definition 307. Observation factor -/

/- Definition 307: `eqRel`, `factorAlgebra`, `AccessibleThrough` in `Section01/Definitions.lean`. -/

/-! ### Definition 309. Operations on equivalence relations -/

/- Definition 309: `⊓` and `⊔` of `Setoid` in Mathlib. -/

/-! ### Definition 310. Complete classifier -/

/- Definition 310: an arbitrary observation `I`; see `Section01/Definitions.lean`. -/

/-! ### Definition 311. Common factor -/

/- Definition 311: `IsCommonFactor`, `commonSetoid`, `CommonFactor`, `commonMap`,
`CoincideUpToBijection` in `Section01/Definitions.lean`. -/

/-! ### Theorem 312. Common factor -/

/-- Theorem 312. The algebra of the maximal common factor is the intersection of the algebras; the
natural map factors uniquely through `I` and `R`; it is universal among common factors; every
`h ∘ k` is a common factor; and `K(I,R)` is unique up to a consistent bijection. In Item 5 the
carriers `K'` lie in the universe of `D`. -/
theorem common_factor {D : Type u} {X : Type v} {Y : Type w} (I : D → X) (R : D → Y) :
    -- 1. the algebra of the maximal common factor
    factorAlgebra (commonMap I R) = factorAlgebra I ⊓ factorAlgebra R ∧
    -- 2. unique surjections `i : I(D) → K(I,R)` and `r : R(D) → K(I,R)` with `k = i ∘ I = r ∘ R`
    ((∃! i : Set.range I → CommonFactor I R,
        Function.Surjective i ∧ ∀ d, i ⟨I d, d, rfl⟩ = commonMap I R d) ∧
      (∃! r : Set.range R → CommonFactor I R,
        Function.Surjective r ∧ ∀ d, r ⟨R d, d, rfl⟩ = commonMap I R d)) ∧
    -- 3. universality: a unique surjection `h : K(I,R) → H(D)` with `H = h ∘ k`
    (∀ (Z : Type z) (H : D → Z), IsCommonFactor I R H →
      ∃! h : CommonFactor I R → Set.range H,
        Function.Surjective h ∧ ∀ d, h (commonMap I R d) = ⟨H d, d, rfl⟩) ∧
    -- 4. conversely, every `h ∘ k` is a common factor
    (∀ (Z : Type z) (h : CommonFactor I R → Z), IsCommonFactor I R (h ∘ commonMap I R)) ∧
    -- 5. uniqueness up to a consistent bijection
    (∀ (K' : Type u) (k' : D → K'), IsCommonFactor I R k' →
      (∀ (Z : Type u) (H : D → Z), IsCommonFactor I R H → AccessibleThrough k' H) →
        CoincideUpToBijection (commonMap I R) k') := by
  have hk : Function.Surjective (commonMap I R) := commonMap_surjective I R
  refine ⟨P03.operationalCommon_algebra I R, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · exact exists_unique_surjective_factor (fun d => (⟨I d, d, rfl⟩ : Set.range I))
      (commonMap I R) (rangeMk_surjective I) hk
      (fun a b hab => (commonMap_eq_iff I R a b).2
        (eqRel_le_commonSetoid_left I R (congrArg Subtype.val hab)))
  · exact exists_unique_surjective_factor (fun d => (⟨R d, d, rfl⟩ : Set.range R))
      (commonMap I R) (rangeMk_surjective R) hk
      (fun a b hab => (commonMap_eq_iff I R a b).2
        (eqRel_le_commonSetoid_right I R (congrArg Subtype.val hab)))
  · intro Z H hH
    exact exists_unique_surjective_factor (commonMap I R)
      (fun d => (⟨H d, d, rfl⟩ : Set.range H)) hk (rangeMk_surjective H)
      (fun a b hab => Subtype.ext ((isCommonFactor_iff I R H).1 hH a b hab))
  · intro Z h
    exact (isCommonFactor_iff I R _).2 (fun a b hab => congrArg h hab)
  · intro K' k' hk' huniv
    have h1 := (accessibleThrough_iff k' (commonMap I R)).1
      (huniv (CommonFactor I R) (commonMap I R) ((isCommonFactor_iff I R _).2 (fun a b h => h)))
    have h2 := (isCommonFactor_iff I R k').1 hk'
    exact (coincide_unique (commonMap I R) k' (fun a b => ⟨h2 a b, h1 a b⟩)).exists

/-! ### Corollary 313 -/

/-- Corollary 313. `I` is accessible through `R` iff `E_R ⊆ E_I`; there is no nonconstant common
factor iff `E_I ∨ E_R = D²`; if `R'` is determined through `R` then `E_R ⊆ E_{R'}` and there is a
natural surjection `K(I,R) → K(I,R')`. -/
theorem accessibility_criteria {D : Type u} {X : Type v} {Y : Type w} {Y' : Type z}
    (I : D → X) (R : D → Y) :
    -- 1. `I` is accessible through `R` iff `E_R ⊆ E_I`
    (AccessibleThrough R I ↔ eqRel R ≤ eqRel I) ∧
    -- 2. no nonconstant common factor iff `E_I ∨ E_R = D²`
    ((∀ (Z : Type u) (H : D → Z), IsCommonFactor I R H → ∀ a b, H a = H b) ↔
      eqRel I ⊔ eqRel R = ⊤) ∧
    -- 3. a coarser observation `R'` determined through `R`
    (∀ R' : D → Y', AccessibleThrough R R' →
      eqRel R ≤ eqRel R' ∧
      ∃ s : CommonFactor I R → CommonFactor I R',
        Function.Surjective s ∧ ∀ d, s (commonMap I R d) = commonMap I R' d) := by
  refine ⟨?_, ?_, ?_⟩
  · exact (accessibleThrough_iff R I).trans (eqRel_le_iff R I).symm
  · constructor
    · intro hconst
      have hall : ∀ a b, commonMap I R a = commonMap I R b :=
        hconst _ (commonMap I R) ((isCommonFactor_iff I R _).2 fun a b h => h)
      refine eq_top_iff.2 (fun a b _ => ?_)
      exact (commonMap_eq_iff I R a b).1 (hall a b)
    · intro htop Z H hH a b
      refine (isCommonFactor_iff I R H).1 hH a b ((commonMap_eq_iff I R a b).2 ?_)
      have h : (eqRel I ⊔ eqRel R).r a b := by
        rw [htop]
        exact trivial
      exact h
  · intro R' hR'
    have hle : eqRel R ≤ eqRel R' :=
      (eqRel_le_iff R R').2 ((accessibleThrough_iff R R').1 hR')
    have hc : commonSetoid I R ≤ commonSetoid I R' := sup_le_sup_left hle (eqRel I)
    exact ⟨hle, commonFactorMap I R R' hc, commonFactorMap_surjective I R R' hc,
      fun d => commonFactorMap_commonMap I R R' hc d⟩

/-! ### Definition 314. Bipartite graph of probes and selection in a class of candidates -/

/- Definition 314: `probeGraph`, `IsBasisMatrix`, `IsRootChoice`, `contrastMatrix`, `selectedClass`,
`pullbackMap` in `Section01/Definitions.lean`. -/

/-! ### Theorem 315. Finite form of the common factor and selection of a given class -/

/-- Theorem 315. For finite `D`: the classes of `K(I,R)` correspond to the connected components of
the bipartite graph of probes and `dim 𝒜(k)` is their number; `V^R = B ker(C_R B)` with
`dim V^R = p - rank(C_R B)` for every choice of roots; the representable functions of a class `W`
form `V ∩ R^*W`, and `R^*` is injective. -/
theorem finite_common_factor {D : Type u} [Fintype D] [DecidableEq D] {X : Type v} {Y : Type w}
    (I : D → X) (R : D → Y) :
    -- 1. components of the bipartite graph
    ((∃ φ : CommonFactor I R ≃ (probeGraph I R).ConnectedComponent,
        ∀ d, φ (commonMap I R d) =
          (probeGraph I R).connectedComponentMk (Sum.inl ⟨I d, d, rfl⟩)) ∧
      Module.finrank ℝ (factorAlgebra (commonMap I R)) =
        Nat.card (probeGraph I R).ConnectedComponent) ∧
    -- 2. the selected class of a candidate space
    (∀ (p : ℕ) (V : Submodule ℝ (D → ℝ)) (B : Matrix D (Fin p) ℝ), IsBasisMatrix V B →
      ∀ ρ : D → D, IsRootChoice R ρ →
        selectedClass V R =
            Submodule.map (Matrix.mulVecLin B)
              (LinearMap.ker (Matrix.mulVecLin (contrastMatrix ρ * B))) ∧
          Module.finrank ℝ (selectedClass V R) = p - (contrastMatrix ρ * B).rank) ∧
    -- 3. a class `W` of result functions
    (∀ (V : Submodule ℝ (D → ℝ)) (W : Set (Set.range R → ℝ)),
      {h | h ∈ V ∧ ∃ w ∈ W, ∀ d, h d = w ⟨R d, d, rfl⟩} =
          (V : Set (D → ℝ)) ∩ (pullbackMap R) '' W ∧
        Function.Injective (pullbackMap R)) := by
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨φ, hφ⟩ := exists_equiv_components I R
    exact ⟨⟨φ, hφ⟩, (finrank_factorAlgebra_commonMap I R).trans (Nat.card_congr φ)⟩
  · intro p V B hB ρ hρ
    exact ⟨selectedClass_eq_map R V B hB ρ hρ, finrank_selectedClass R V B hB ρ hρ⟩
  · intro V W
    refine ⟨?_, ?_⟩
    · ext h
      constructor
      · rintro ⟨hV, w, hw, hh⟩
        exact ⟨hV, w, hw, funext fun d => (hh d).symm⟩
      · rintro ⟨hV, w, hw, rfl⟩
        exact ⟨hV, w, hw, fun d => rfl⟩
    · intro w w' hww
      funext x
      obtain ⟨_, d, rfl⟩ := x
      exact congrFun hww d

/-! ### Proposition 317. Canonicity under compatibility with the graph -/

/-- Proposition 317. A bijection of labels compatible with `I` and `R` induces a unique bijection
`[d] ↦ [a d]` of the common factors; it transports the algebras and the universal arrows `i`, `r`
of Theorem 312; and it transports the selected class together with its dimension. -/
theorem canonicity {D : Type u} {D' : Type z} {X : Type v} {Y : Type w} {X' : Type v} {Y' : Type w}
    (I : D → X) (R : D → Y) (I' : D' → X') (R' : D' → Y') (a : D ≃ D')
    (i : Set.range I ≃ Set.range I') (r : Set.range R ≃ Set.range R')
    (hI : ∀ d, (i ⟨I d, d, rfl⟩ : X') = I' (a d)) (hR : ∀ d, (r ⟨R d, d, rfl⟩ : Y') = R' (a d)) :
    -- 1. the consistent bijection `[d] ↦ [a d]` of the common factors
    (∃! φ : CommonFactor I R ≃ CommonFactor I' R',
      ∀ d, φ (commonMap I R d) = commonMap I' R' (a d)) ∧
    -- 2. it transports the algebras and the universal arrows
    (∀ φ : CommonFactor I R ≃ CommonFactor I' R',
      (∀ d, φ (commonMap I R d) = commonMap I' R' (a d)) →
        (∀ h : D' → ℝ, h ∈ factorAlgebra (commonMap I' R') ↔
            h ∘ a ∈ factorAlgebra (commonMap I R)) ∧
          (∀ (iK : Set.range I → CommonFactor I R) (iK' : Set.range I' → CommonFactor I' R'),
            (∀ d, iK ⟨I d, d, rfl⟩ = commonMap I R d) →
            (∀ d', iK' ⟨I' d', d', rfl⟩ = commonMap I' R' d') →
              ∀ x, φ (iK x) = iK' (i x)) ∧
          (∀ (rK : Set.range R → CommonFactor I R) (rK' : Set.range R' → CommonFactor I' R'),
            (∀ d, rK ⟨R d, d, rfl⟩ = commonMap I R d) →
            (∀ d', rK' ⟨R' d', d', rfl⟩ = commonMap I' R' d') →
              ∀ x, φ (rK x) = rK' (r x))) ∧
    -- 3. the selected class and its dimension
    (∀ (V : Submodule ℝ (D → ℝ)) (V' : Submodule ℝ (D' → ℝ)),
      V' = Submodule.map (LinearMap.funLeft ℝ ℝ a.symm) V →
        selectedClass V' R' = Submodule.map (LinearMap.funLeft ℝ ℝ a.symm) (selectedClass V R) ∧
          Module.finrank ℝ (selectedClass V' R') = Module.finrank ℝ (selectedClass V R)) := by
  have hIiff := transport_iff I I' a i hI
  have hRiff := transport_iff R R' a r hR
  have hfwd := commonSetoid_le_comap I R I' R' a (fun x y h => (hIiff x y).1 h)
    (fun x y h => (hRiff x y).1 h)
  have hbwd : ∀ x y, (commonSetoid I' R').r (a x) (a y) → (commonSetoid I R).r x y := by
    intro x y h
    have h' := commonSetoid_le_comap I' R' I R a.symm
      (fun x' y' h' => (hIiff (a.symm x') (a.symm y')).2 (by simpa using h'))
      (fun x' y' h' => (hRiff (a.symm x') (a.symm y')).2 (by simpa using h')) _ _ h
    simpa using h'
  let φ0 : CommonFactor I R ≃ CommonFactor I' R' :=
    Quotient.congr a (fun x y => ⟨hfwd x y, hbwd x y⟩)
  have hφ0 : ∀ d, φ0 (commonMap I R d) = commonMap I' R' (a d) := fun d => rfl
  refine ⟨⟨φ0, hφ0, fun φ' hφ' => ?_⟩, ?_, ?_⟩
  · refine Equiv.ext fun q => ?_
    obtain ⟨d, rfl⟩ := commonMap_surjective I R q
    rw [hφ', hφ0]
  · intro φ hφ
    have key : ∀ x y, commonMap I R x = commonMap I R y ↔
        commonMap I' R' (a x) = commonMap I' R' (a y) := by
      intro x y
      rw [← hφ x, ← hφ y]
      exact φ.injective.eq_iff.symm
    refine ⟨?_, ?_, ?_⟩
    · intro h
      rw [mem_factorAlgebra_iff, mem_factorAlgebra_iff]
      constructor
      · intro H x y hxy
        exact H (a x) (a y) ((key x y).1 hxy)
      · intro H x' y' hxy
        have := H (a.symm x') (a.symm y') ((key _ _).2 (by simpa using hxy))
        simpa using this
    · intro iK iK' h1 h2 x
      obtain ⟨_, d, rfl⟩ := x
      have e : i ⟨I d, d, rfl⟩ = ⟨I' (a d), a d, rfl⟩ := Subtype.ext (hI d)
      rw [h1 d, e, h2 (a d), hφ d]
    · intro rK rK' h1 h2 x
      obtain ⟨_, d, rfl⟩ := x
      have e : r ⟨R d, d, rfl⟩ = ⟨R' (a d), a d, rfl⟩ := Subtype.ext (hR d)
      rw [h1 d, e, h2 (a d), hφ d]
  · intro V V' hV'
    subst hV'
    have hT : Function.Injective (LinearMap.funLeft ℝ ℝ a.symm) :=
      LinearMap.funLeft_injective_of_surjective ℝ ℝ _ a.symm.surjective
    have h1 : selectedClass (Submodule.map (LinearMap.funLeft ℝ ℝ a.symm) V) R' =
        Submodule.map (LinearMap.funLeft ℝ ℝ a.symm) (selectedClass V R) := by
      unfold selectedClass
      rw [Submodule.map_inf _ hT, map_funLeft_factor R R' a r hR]
    refine ⟨h1, ?_⟩
    rw [h1]
    exact (Submodule.equivMapOfInjective _ hT _).finrank_eq.symm

end
end LTIntRelease.LTInt.Ch4
