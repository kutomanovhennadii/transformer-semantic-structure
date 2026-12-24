/- Chapter 4, Section 4.6 "Extension of Factor Systems and Consistent Interventions".
Results of this file, in the order of the paper:
  416  extension_of_factor_systems        Theorem (Extension of factor systems)
  418  natural_remainder                  Theorem (Natural remainder and definability of the response)
  421  consistent_removal                 Theorem (Consistent removal and mixed contrasts)
  424  relative_transport_norm            Theorem (Relative transport norm of the response)
  426  finite_tangent_mixed_response      Theorem (Finite and tangent mixed response)
Not formalized: Definitions 414, 417, 420, 422, 425 are in `Section06/Definitions.lean`; the examples are
not formalized. Known and not proved here: Theorem 418, item 1 (third isomorphism theorem) and item 5
(rank condition of functional observability); Theorem 421, item 4 (anchored decomposition, Kuo et al.
2010, Moebius inversion on the subsets); Theorem 424, item 2 (finite Kantorovich-Rubinstein duality,
Bubenik and Elchesen; it enters the sharpness of item 4 as the named hypothesis `RelativeDuality`). -/
import LTIntRelease.Chapter04.Section06.Lemmas

namespace LTIntRelease.LTInt.Ch4
noncomputable section
open LTIntRelease.LTInt.P01
open scoped Topology
universe u v w z a b c

/-! ### Definition 414. Extension of a factor -/

/- Definition 414: `IsExtension`, `IsTargetExtension`, `oldRelation`, `extensionRelations`,
`IsMostDistinguishing`, `IsCoarsest` in `Section06/Definitions.lean`. -/

/-! ### Theorem 416. Extension of factor systems -/

/-- Theorem 416. Here `D ⊆ D*` is the set `D` in the type `O = D*`, `J` is an observation on `D`, `R`
is the observation `R*`, and `P` is the target signature `P*`; the extensions and the relations
`E_J`, `E_R` are those of `Section06/Definitions.lean`. Items 3 and 4 are stated with the target `P*`;
without a target one takes `P*` constant. In item 6 the finite many-sorted system is a signature `S`
with finite sorts `X q`, compatible tuples `C`, the initial relations `L` (the relations `E_min` of the
sorts with the mandatory identifications), the upper bounds `U` (the relations `E_{P*}`) and the
forbidden pairs `F` (the distinct old classes and the other forbidden identifications). The least
closed relation exists, is reached by the finite iteration `closureIter`, and the feasibility of the
extension is equivalent to the checks on this closure, for the strong variant of descent (with the
coincidence of definedness) and for the weak variant (only pairs of defined results). Item 7: if a
check fails on the closure, it fails on every coarsening of `L` closed under the operations. -/
theorem extension_of_factor_systems {O : Type u} (D : Set O) {Y : Type v} {Z : Type w}
    {T : Type z} (J : D → Y) (R : O → Z) (P : O → T) :
    -- 1. existence of an extension
    ((∃ (W : Type u) (Js : O → W), IsExtension D J R Js) ↔
      ∀ a b : D, R a.1 = R b.1 → J a = J b) ∧
    -- 2. existence of an extension sufficient for the target
    ((∃ (W : Type u) (Js : O → W), IsTargetExtension D J R P Js) ↔
      (eqRel R ≤ eqRel P ∧ (∀ a b : D, R a.1 = R b.1 → J a = J b) ∧
        ∀ a b : D, J a = J b → P a.1 = P b.1)) ∧
    -- 3. the most distinguishing extension: existence, equality relation `E_R ∨ Ẽ_J`, uniqueness
    ((eqRel R ≤ eqRel P ∧ (∀ a b : D, R a.1 = R b.1 → J a = J b) ∧
        ∀ a b : D, J a = J b → P a.1 = P b.1) →
      IsMostDistinguishing (extensionRelations D J R P)
        (Quotient.mk (eqRel R ⊔ oldRelation D J))) ∧
    (∀ (W : Type u) (Js : O → W), IsMostDistinguishing (extensionRelations D J R P) Js →
      eqRel Js = eqRel R ⊔ oldRelation D J) ∧
    (∀ (W W' : Type u) (Js : O → W) (Js' : O → W'),
      IsMostDistinguishing (extensionRelations D J R P) Js →
      IsMostDistinguishing (extensionRelations D J R P) Js' → CoincideUpToBijection Js Js') ∧
    -- 4. all extensions: the coarsenings that do not merge old classes and stay below `E_{P*}`
    (∀ E : Setoid O, E ∈ extensionRelations D J R P ↔
      (eqRel R ⊔ oldRelation D J ≤ E ∧ (∀ a b : D, E.r a.1 b.1 → J a = J b) ∧ E ≤ eqRel P)) ∧
    -- 5. the coarsest extension need not be unique
    (∃ (D' : Set (Fin 3)) (J' : D' → Bool) (R' : Fin 3 → Fin 3) (W₁ W₂ : Type)
        (J₁ : Fin 3 → W₁) (J₂ : Fin 3 → W₂),
      IsCoarsest (extensionRelations D' J' R' (fun _ : Fin 3 => ())) J₁ ∧
      IsCoarsest (extensionRelations D' J' R' (fun _ : Fin 3 => ())) J₂ ∧
      ¬ CoincideUpToBijection J₁ J₂) ∧
    -- 6. the closure procedure for a finite many-sorted system with partial operations
    (∀ {Q : Type a} (X : Q → Type b) [Finite Q] [∀ q, Finite (X q)] (S : Signature.{a, b, c} Q X)
        (C : ∀ (q : Q) (f : S.Op q), Set (∀ i : Fin (S.arity f), X (S.arg f i)))
        (L U : ∀ q, Setoid (X q)) (F : ∀ q, X q → X q → Prop),
      IsLeast {E : ∀ q, Setoid (X q) |
          (∀ q, L q ≤ E q) ∧ P03.restrictedPositiveCongruence S C E}
        (P03.restrictedPositiveClosure S C L) ∧
      (∃ n, ∀ m, n ≤ m → closureIter S C L m = P03.restrictedPositiveClosure S C L) ∧
      ((∃ E : ∀ q, Setoid (X q), (∀ q, L q ≤ E q) ∧ P03.restrictedPositiveCongruence S C E ∧
          P03.restrictedDefinedness S C E ∧ PairChecks U F E) ↔
        (P03.restrictedDefinedness S C (P03.restrictedPositiveClosure S C L) ∧
          PairChecks U F (P03.restrictedPositiveClosure S C L))) ∧
      ((∃ E : ∀ q, Setoid (X q), (∀ q, L q ≤ E q) ∧ P03.restrictedPositiveCongruence S C E ∧
          PairChecks U F E) ↔
        PairChecks U F (P03.restrictedPositiveClosure S C L))) ∧
    -- 7. a detected contradiction is not removed by any admissible coarsening
    (∀ {Q : Type a} (X : Q → Type b) (S : Signature.{a, b, c} Q X)
        (C : ∀ (q : Q) (f : S.Op q), Set (∀ i : Fin (S.arity f), X (S.arg f i)))
        (L U : ∀ q, Setoid (X q)) (F : ∀ q, X q → X q → Prop) (E : ∀ q, Setoid (X q)),
      (∀ q, L q ≤ E q) → P03.restrictedPositiveCongruence S C E →
      (¬ (P03.restrictedDefinedness S C (P03.restrictedPositiveClosure S C L) ∧
          PairChecks U F (P03.restrictedPositiveClosure S C L)) →
        ¬ (P03.restrictedDefinedness S C E ∧ PairChecks U F E)) ∧
      (¬ PairChecks U F (P03.restrictedPositiveClosure S C L) → ¬ PairChecks U F E)) := by
  refine ⟨exists_extension_iff' D J R, exists_extension_iff D J R P, ?_, ?_, ?_, ?_,
    coarsest_not_unique, ?_, ?_⟩
  · rintro ⟨hP, hRJ, hJP⟩
    unfold IsMostDistinguishing
    refine ⟨?_, fun E hE => ?_⟩
    · rw [ker_quotient_mk]
      exact sup_old_mem D J R P hP hRJ hJP
    · rw [ker_quotient_mk]
      exact le_of_mem_extensionRelations D J R P hE
  · intro W Js h
    exact mostDistinguishing_ker D J R P Js h
  · intro W W' Js Js' h h'
    have e := (mostDistinguishing_ker D J R P Js h).trans
      (mostDistinguishing_ker D J R P Js' h').symm
    exact coincide_of_ker Js Js' fun a b => iff_of_eq (congrArg (fun E : Setoid O => E.r a b) e)
  · intro E
    rw [mem_extensionRelations]
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨sup_le h1 (oldRelation_le D J E fun a b hab => (h2 a b).2 hab),
        fun a b h => (h2 a b).1 h, h3⟩
    · rintro ⟨h1, h2, h3⟩
      exact ⟨le_sup_left.trans h1, fun a b => ⟨h2 a b, fun hab =>
        h1 ((le_sup_right : oldRelation D J ≤ eqRel R ⊔ oldRelation D J)
          (Or.inr ⟨a, b, rfl, rfl, hab⟩))⟩, h3⟩
  · intro Q X _ _ S C L U F
    refine ⟨⟨⟨P03.restrictedClosure_contains S C L, P03.restrictedClosure_positive S C L⟩,
        fun E hE => P03.restrictedClosure_least S C L E hE.1 hE.2⟩,
      closureIter_stable S C L, P03.restrictedClosure_feasible_iff S C L U F, ?_⟩
    constructor
    · rintro ⟨E, hL, hE, hc⟩
      exact closure_checks_of S C hL hE hc
    · intro hc
      exact ⟨_, P03.restrictedClosure_contains S C L, P03.restrictedClosure_positive S C L, hc⟩
  · intro Q X S C L U F E hL hE
    exact ⟨fun hn ⟨hd, hc⟩ => hn ⟨closure_definedness_of S C hL hE hd,
        closure_checks_of S C hL hE hc⟩,
      fun hn hc => hn (closure_checks_of S C hL hE hc)⟩

/-! ### Definition 417. Natural domain and natural remainder -/

/- Definition 417: `vanishingIdeal`, `vanishing`, `naturalRemainder`, `naturalTransition`,
`DeterminedByNatural` in `Section06/Definitions.lean`. -/

/-! ### Theorem 418. Natural remainder and definability of the response -/

open Classical in
/-- Theorem 418, items 2, 3, 4 and 6. Item 1 (the exact sequence, the third isomorphism theorem) and
item 5 (the rank condition of functional observability, Montanari et al.) are standard and are not
included. In item 2 the linear response takes values in an arbitrary real vector space `M` (the case
of real values is `M = ℝ`). In items 3 and 4 the real space is `ℝ^ι` with `ι` finite, the polynomials
are the unital algebra generated by the coordinate functions, and the finite sets `N`, `I` of
distinct points are finsets. In item 4 a linear combination of values is given by a finite family
of terms `cₖ f(xₖ)`, `xₖ ∈ N ∪ I`, in which a point may occur several times, and the total
coefficient of a point is the sum of the `cₖ` over the terms at this point. In item 6 the matrices `Y`,
`C` have rows indexed by the physical components, `w ᵥ* Y = wᵀ Y`; the hypothesis is that `wᵀ C` does
not depend on the choice of `w` for the given `wᵀ Y` (the case of item 5). -/
theorem natural_remainder :
    -- 2. a linear response is determined by the natural table iff it annihilates the remainder
    (∀ {X : Type u} (A : Subalgebra ℝ (X → ℝ)) (N I : Set X) {M : Type z} [AddCommGroup M]
        [Module ℝ M] (ℓ : (A ⧸ vanishing A (N ∪ I)) →ₗ[ℝ] M),
      DeterminedByNatural A N I ℓ ↔ ∀ r ∈ naturalRemainder A N I, ℓ r = 0) ∧
    -- 3. for finite sets of points the natural remainder is isomorphic to `ℝ^{I \ N}`
    (∀ {ι : Type} [Fintype ι] (A : Subalgebra ℝ ((ι → ℝ) → ℝ)), polynomialAlgebra ι ≤ A →
      ∀ N I : Finset (ι → ℝ),
        Nonempty (naturalRemainder A (N : Set (ι → ℝ)) (I : Set (ι → ℝ)) ≃ₗ[ℝ]
          ((((I : Set (ι → ℝ)) \ (N : Set (ι → ℝ)) : Set (ι → ℝ))) → ℝ))) ∧
    -- 4. a finite linear combination of values is determined by the natural table iff the total
    -- coefficient of each point outside `N` is zero
    (∀ {ι : Type} [Fintype ι] (A : Subalgebra ℝ ((ι → ℝ) → ℝ)), polynomialAlgebra ι ≤ A →
      ∀ (N I : Finset (ι → ℝ)) {κ : Type} [Fintype κ] (x : κ → (ι → ℝ)) (c : κ → ℝ)
        (hx : ∀ k, x k ∈ (N : Set (ι → ℝ)) ∪ (I : Set (ι → ℝ))),
        DeterminedByNatural A (N : Set (ι → ℝ)) (I : Set (ι → ℝ))
            (combinationResponse A (N : Set (ι → ℝ)) (I : Set (ι → ℝ)) x c hx) ↔
          ∀ p ∈ (I : Set (ι → ℝ)) \ (N : Set (ι → ℝ)), ∑ k, (if x k = p then c k else 0) = 0) ∧
    -- 6. the map `row Y → row C` is unique and consistent with the replacements `Y ↦ AY`, `C ↦ AC`
    (∀ {m n p : Type} [Fintype m] [Fintype n] [Fintype p] [DecidableEq m] (Y : Matrix m n ℝ)
        (C : Matrix m p ℝ),
      (∀ w w' : m → ℝ, Matrix.vecMul w Y = Matrix.vecMul w' Y →
        Matrix.vecMul w C = Matrix.vecMul w' C) →
      ∃ L : rowSpace Y →ₗ[ℝ] rowSpace C,
        (∀ w : m → ℝ, ((L ⟨Matrix.vecMul w Y, w, rfl⟩ : rowSpace C) : p → ℝ) = Matrix.vecMul w C) ∧
        (∀ L' : rowSpace Y →ₗ[ℝ] rowSpace C,
          (∀ w : m → ℝ, ((L' ⟨Matrix.vecMul w Y, w, rfl⟩ : rowSpace C) : p → ℝ) =
            Matrix.vecMul w C) → L' = L) ∧
        ∀ A : Matrix m m ℝ, IsUnit A → rowSpace (A * Y) = rowSpace Y ∧
          rowSpace (A * C) = rowSpace C ∧
          ∀ (w : m → ℝ) (h : Matrix.vecMul w (A * Y) ∈ rowSpace Y),
            ((L ⟨Matrix.vecMul w (A * Y), h⟩ : rowSpace C) : p → ℝ) = Matrix.vecMul w (A * C)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro X A N I M _ _ ℓ
    exact determined_iff A N I ℓ
  · intro ι _ A hA N I
    exact remainder_equiv A hA N I
  · intro ι _ A hA N I κ _ x c hx
    first
      | exact combination_determined_iff A hA N I x c hx
      | convert combination_determined_iff A hA N I x c hx
  · intro m n p _ _ _ _ Y C h
    exact rowSpace_map Y C h

/-! ### Definition 420. Removal and mixed contrasts -/

/- Definition 420: `RemovalData`, `RemovalFamily`, `RemovalFamily.matrix`, `tableMul`,
`rankOneProjector`, `rankOneRemoval`, `SupportDictionary`, `dictionaryRows`, `OrthToRows`, `anchor`,
`mixedContrast` in `Section06/Definitions.lean`. -/

/-! ### Theorem 421. Consistent removal and mixed contrasts -/

/-- Theorem 421, items 1, 2, 3, 5, 6 and 7. Item 4 (the anchored decomposition, Kuo et al. 2010,
Moebius inversion on the subsets of `{1, ..., m}`) is standard and is not included. Item 1 holds for
every idempotent `P` acting on the label functions, item 2 for every matrix `A`. In item 3 the state
space is `ℝ^p × ℝ^q` with the supports `a ∈ ℝ^p` and the modifiable components `z ∈ ℝ^q`; the
continuous injective map `g` takes values in an arbitrary real normed space `W` (the paper's case is
`W = ℝ^p × ℝ^q`, where `g` is a bijection); the removal along `f` acts on the whole table of a list of
states and on the table of its images; the condition `f ⟂ D_X` is `OrthToRows`, and the removals along
`f ≠ 0`. In items 5 and 6 the admissible parameters are a set `Adm` closed under the passage
`t ↦ (t_T, 1)` (which is needed for the contrasts to be defined); the response `Y` is arbitrary. In
item 6 the alignment of the family is `X'(t) = e(X(t))` with the readings `r' ∘ e = r`, and the
contrasts are transported by a linear output map `L`. In item 7 the table of states `s` has the
rows of the dictionary in `D₀`. -/
theorem consistent_removal :
    -- 1. `(1 - P) B = B ∩ ker P`
    (∀ {ι : Type} [Fintype ι] [DecidableEq ι] (R : RemovalData ι) (B : Submodule ℝ (ι → ℝ)),
      (∀ x ∈ B, R.P.mulVec x ∈ B) →
        B.map (Matrix.toLin' (1 - R.P)) = B ⊓ LinearMap.ker (Matrix.toLin' R.P)) ∧
    -- 2. removal commutes with the alignment `X' = A X + S`
    (∀ {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (R : RemovalData ι)
        (X S : Matrix κ ι ℝ) (A : Matrix κ κ ℝ), IsUnit A → (∀ k, S k ∈ R.D₀) →
      (A * X + S) * (1 - R.P) = A * (X * (1 - R.P)) + S) ∧
    -- 3. the criterion `g(a, z) = J z + C h(a)`
    (∀ {p q k : ℕ} (D : SupportDictionary p k) {W : Type z} [NormedAddCommGroup W]
        [NormedSpace ℝ W] (g : (Fin p → ℝ) × (Fin q → ℝ) → W), Continuous g → Function.Injective g →
      ((∀ (n : ℕ) (s : Fin n → (Fin p → ℝ) × (Fin q → ℝ)) (f : Fin n → ℝ), f ≠ 0 →
          OrthToRows D (fun i => (s i).1) f →
          (fun i => g (rankOneRemoval f s i)) = rankOneRemoval f (fun i => g (s i))) ↔
        ∃ (J : (Fin q → ℝ) →ₗ[ℝ] W) (C : (Fin k → ℝ) →ₗ[ℝ] W), Function.Injective J ∧
          ∀ a z, g (a, z) = J z + C (D.h a))) ∧
    -- 5. an affine response has zero mixed contrasts of orders at least two
    (∀ {m : ℕ} (Adm : Set (Fin m → ℝ)), (∀ t ∈ Adm, ∀ T : Finset (Fin m), anchor T t ∈ Adm) →
      ∀ {V : Type z} [AddCommGroup V] [Module ℝ V] (Y : (Fin m → ℝ) → V) (c₀ : V) (c : Fin m → V),
        (∀ t ∈ Adm, Y t = c₀ + ∑ i, (t i - 1) • c i) →
        ∀ S : Finset (Fin m), 2 ≤ S.card → ∀ t ∈ Adm, mixedContrast Y S t = 0) ∧
    -- 6. the contrasts are preserved under alignment, or transported by a linear output map
    (∀ {m : ℕ} (Adm : Set (Fin m → ℝ)), (∀ t ∈ Adm, ∀ T : Finset (Fin m), anchor T t ∈ Adm) →
      (∀ {V : Type z} [AddCommGroup V] [Module ℝ V] {𝕏 𝕏' : Type w} (Xf : (Fin m → ℝ) → 𝕏)
          (Xf' : (Fin m → ℝ) → 𝕏') (e : 𝕏 → 𝕏') (r : 𝕏 → V) (r' : 𝕏' → V),
        (∀ t ∈ Adm, Xf' t = e (Xf t)) → (∀ x, r' (e x) = r x) →
        ∀ (S : Finset (Fin m)), ∀ t ∈ Adm,
          mixedContrast (fun t => r' (Xf' t)) S t = mixedContrast (fun t => r (Xf t)) S t) ∧
      (∀ {V V' : Type z} [AddCommGroup V] [Module ℝ V] [AddCommGroup V'] [Module ℝ V']
          (L : V →ₗ[ℝ] V') (Y : (Fin m → ℝ) → V) (S : Finset (Fin m)) (t : Fin m → ℝ),
        mixedContrast (fun t => L (Y t)) S t = L (mixedContrast Y S t))) ∧
    -- 7. the form `g(a, z) = J z + C h(a)` aligns the whole family `X(t)`
    (∀ {ι : Type} [Fintype ι] [DecidableEq ι] {m p q k : ℕ} (R : RemovalFamily ι m)
        (D : SupportDictionary p k) (s : ι → (Fin p → ℝ) × (Fin q → ℝ)) {W : Type z}
        [AddCommGroup W] [Module ℝ W] (J : (Fin q → ℝ) →ₗ[ℝ] W) (C : (Fin k → ℝ) →ₗ[ℝ] W)
        (g : (Fin p → ℝ) × (Fin q → ℝ) → W),
      (∀ a z, g (a, z) = J z + C (D.h a)) → (∀ j, (fun l => D.h (s l).1 j) ∈ R.D₀) →
      ∀ t : Fin m → ℝ, (fun i => g (tableMul s (R.matrix t) i)) =
        tableMul (fun i => g (s i)) (R.matrix t)) := by
  refine ⟨fun R B hB => removal_exact R B hB, fun R X S A _ hS => removal_align R X S A hS, ?_, ?_,
    fun Adm hAdm => ⟨fun Xf Xf' e r r' hX hr S t ht => mixedContrast_align Adm hAdm Xf Xf' e r r' hX hr S t ht,
      fun L Y S t => mixedContrast_linear L Y S t⟩,
    ?_⟩
  · intro p q k D W _ _ g hg hinj
    exact ⟨fun H => criterion_forward D g hg hinj H,
      fun ⟨J, C, _, hgJ⟩ n s f _ hO => removal_commutes D J C g hgJ s f hO⟩
  · intro m Adm hAdm V _ _ Y c₀ c hY S hS t ht
    exact mixedContrast_affine Adm hAdm Y c₀ c hY S hS t ht
  · intro ι _ _ m p q k R D s W _ _ J C g hg hD t
    exact family_aligns R D s J C g hg hD t

/-! ### Definition 422. Relative transport norm -/

/- Definition 422: `transportNorm`, `totalVariation`, `Collapsed`, `collapse`, `collapsedDist`,
`relativeNorm` (with `posPart`, `negPart`, `IsPlan`, `planCost`, `transportCost`) in
`Section06/Definitions.lean`. -/

/-! ### Theorem 424. Relative transport norm of the response -/

/-- Theorem 424, items 1, 3, 4 and 5. Item 2 (the dual representation, the finite
Kantorovich-Rubinstein duality; Bubenik and Elchesen, relative Kantorovich-Rubinstein norm,
arXiv 2026, Theorem 7.6) is standard and is not proved. It enters only the sharpness in item 4,
through the hypothesis `RelativeDuality N ν`, which is exactly the equality of item 2 for the given
`N` and `ν`. The port values form a metric space `V`, `ν` is a finitely supported signed measure on
`V` of zero mass (the images of probes with equal values are merged), `N` is a finite nonempty set,
`g` acts on `V`, and `∫ g dν = ∑ₓ ν(x) g(x)`. The transport norm is the infimum over the transport
plans; for measures of zero mass a plan exists (so the existence of a plan required in item 1 holds).
Sharpness in item 4 is stated as: for a constant natural table `c` and every `ε > 0` there are two
`L`-Lipschitz extensions of `c` whose responses differ by at least `2 L 𝒟_N(ν) - ε`. -/
theorem relative_transport_norm {V : Type u} [MetricSpace V] (N : Finset V) (hN : N.Nonempty)
    (ν : V →₀ ℝ) (hν : ν.sum (fun _ w => w) = 0) :
    -- 1. transport estimate with an arbitrary measure `σ` of zero mass on `N`
    (∀ (L : NNReal) (g : V → ℝ), LipschitzWith L g → ∀ (t e : V → ℝ),
        (∀ n ∈ N, |g n - t n| ≤ e n) → ∀ σ : V →₀ ℝ, (↑σ.support : Set V) ⊆ (N : Set V) →
        σ.sum (fun _ w => w) = 0 →
        |ν.sum (fun x w => w * g x) - σ.sum (fun x w => w * t x)| ≤
          L * transportNorm (ν - σ) + ∑ n ∈ N, |σ n| * e n) ∧
    -- 3. the norm is zero iff the mass of each atom outside `N` is zero
    (relativeNorm N ν = 0 ↔ ∀ x, x ∉ N → ν x = 0) ∧
    -- 4. two `L`-Lipschitz extensions of one natural observation; sharpness for a constant table
    ((∀ (L : NNReal) (g g₀ : V → ℝ), LipschitzWith L g → LipschitzWith L g₀ →
        (∀ n ∈ N, g n = g₀ n) →
        |ν.sum (fun x w => w * (g x - g₀ x))| ≤ 2 * L * relativeNorm N ν) ∧
      (RelativeDuality N ν → ∀ (L : NNReal) (c ε : ℝ), 0 < ε →
        ∃ g g₀ : V → ℝ, LipschitzWith L g ∧ LipschitzWith L g₀ ∧ (∀ n ∈ N, g n = c ∧ g₀ n = c) ∧
          2 * L * relativeNorm N ν - ε ≤ |ν.sum (fun x w => w * (g x - g₀ x))|)) ∧
    -- 5. two Lipschitz responses that are `e`-close on `N`
    (∀ (L L₀ : NNReal) (g g₀ : V → ℝ) (e : ℝ), LipschitzWith L g → LipschitzWith L₀ g₀ →
      (∀ n ∈ N, |g n - g₀ n| ≤ e) →
      |ν.sum (fun x w => w * (g x - g₀ x))| ≤ (L + L₀) * relativeNorm N ν + e * totalVariation ν) :=
  ⟨fun L g hg t e hge σ hσN hσ => transport_estimate N ν hν L g hg t e hge σ hσN hσ,
    relativeNorm_eq_zero N hN ν hν,
    ⟨fun L g g₀ hg hg₀ hgg => extension_gap_bound N hN ν hν L g g₀ hg hg₀ hgg,
      fun hdual L c ε hε => extension_gap_sharp N ν hdual L c ε hε⟩,
    fun L L₀ g g₀ e hg hg₀ hge => lipschitz_close N hN ν hν L L₀ g g₀ e hg hg₀ hge⟩

/-! ### Definition 425. Late and early mixed responses -/

/- Definition 425: `ProjectorPair`, `d2`, `lateMixed`, `earlyTable`, `transportedDirection`,
`earlyMixed` in `Section06/Definitions.lean`. -/

/-! ### Theorem 426. Finite and tangent mixed response -/

/-- Theorem 426, items 1 to 9. The tables have columns indexed by the labels `ι` in normed spaces of
states (`ι → S` with the supremum norm); `Z_U = X P_U`, `Z_V = X P_V`; `D²g(X)[a, b]` is `d2`. The
admissible domain of small interventions is a neighbourhood of the table (`ContDiffAt`), and the
limits are two-sided (`t s ≠ 0`). In item 4 the operation `g` acts columnwise by `γ` and the bounds
are the bounds of the operator `Dγ` and of the bilinear map `D²γ` at the states of the labels; the
weighted norm `l2norm` with weights `w ≥ 0` is the `L²` norm, `⨆ l, ‖Z_V l‖` is the supremum over
the labels, and `W` is any table (in the paper `W` is the transported direction, `E = W - Z_U`). In
items 4 and 5 `Q` is a contracting linear output projector acting on the whole output table (a
continuous linear map of `ι → So` with `l2norm w (Q Y) ≤ l2norm w Y`; the columnwise case is a special
case), and the conclusion of item 5 is the nonvanishing of `Q C_e`. In items 6 and 7 the
chain of operations `G_j` has the boundaries `j = 0, 1, ...` with the early boundary `j = 0`, `P`
stands for `P_U`, `E_j = W_j - X_j P`. In item 8 the operation is `X ↦ a X + s` (the linear map `a`
of the states applied to each column, plus a shift table `s` whose rows, that is the images
`φ ∘ s` under all linear functionals `φ`, lie in `D₀`) and `P_U = R.P`. In item 9 the bypass is the
identity, the block is `X ↦ X + f(X)`. -/
theorem finite_tangent_mixed_response {ι : Type} [Fintype ι] [DecidableEq ι] (Pr : ProjectorPair ι)
    {S Sa So O O' : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S] [NormedAddCommGroup Sa]
    [NormedSpace ℝ Sa] [NormedAddCommGroup So] [NormedSpace ℝ So] [NormedAddCommGroup O]
    [NormedSpace ℝ O] [NormedAddCommGroup O'] [NormedSpace ℝ O'] :
    -- 1. limit of the late mixed response
    (∀ (g : (ι → S) → O) (X : ι → S), ContDiffAt ℝ 2 g X →
      Filter.Tendsto
        (fun q : ℝ × ℝ => (q.1 * q.2)⁻¹ •
          lateMixed g X (tableMul X Pr.PU) (tableMul X Pr.PV) q.1 q.2)
        (𝓝[{q : ℝ × ℝ | q.1 ≠ 0 ∧ q.2 ≠ 0}] 0)
        (𝓝 (d2 g X (tableMul X Pr.PU) (tableMul X Pr.PV)))) ∧
    -- 2. a nonzero projected limit gives a nonzero projected response
    (∀ (g : (ι → S) → O) (X : ι → S), ContDiffAt ℝ 2 g X → ∀ Q : O →L[ℝ] O',
      Q (d2 g X (tableMul X Pr.PU) (tableMul X Pr.PV)) ≠ 0 →
      ∃ δ > 0, ∀ t s : ℝ, 0 < t → t < δ → 0 < s → s < δ →
        Q (lateMixed g X (tableMul X Pr.PU) (tableMul X Pr.PV) t s) ≠ 0) ∧
    -- 3. limit of the early mixed response
    (∀ (g : (ι → S) → O) (F : (ι → Sa) → (ι → S)) (Xa : ι → Sa), ContDiffAt ℝ 2 g (F Xa) →
      ContDiffAt ℝ 1 F Xa →
      Filter.Tendsto (fun q : ℝ × ℝ => (q.1 * q.2)⁻¹ • earlyMixed g F Xa Pr.PU Pr.PV q.1 q.2)
        (𝓝[{q : ℝ × ℝ | q.1 ≠ 0 ∧ q.2 ≠ 0}] 0)
        (𝓝 (d2 g (F Xa) (transportedDirection F Xa Pr.PU) (tableMul (F Xa) Pr.PV) +
          fderiv ℝ g (F Xa) (tableMul (transportedDirection F Xa Pr.PU) Pr.PV)))) ∧
    -- 4. the estimate of `Q (H_e - H_l)` in `L²` for the columnwise operation
    (∀ (γ : S → So) (Q : (ι → So) →L[ℝ] (ι → So)) (X W : ι → S) (w : ι → ℝ) (M₂ K₁ : ℝ),
      0 ≤ M₂ → 0 ≤ K₁ →
      (∀ l, ContDiffAt ℝ 2 γ (X l)) → (∀ l a b, ‖d2 γ (X l) a b‖ ≤ M₂ * ‖a‖ * ‖b‖) →
      (∀ l a, ‖fderiv ℝ γ (X l) a‖ ≤ K₁ * ‖a‖) → (∀ Y, l2norm w (Q Y) ≤ l2norm w Y) →
      (∀ l, 0 ≤ w l) →
      l2norm w (Q (d2 (colMap γ) X W (tableMul X Pr.PV) +
          fderiv ℝ (colMap γ) X (tableMul W Pr.PV) -
          d2 (colMap γ) X (tableMul X Pr.PU) (tableMul X Pr.PV))) ≤
        M₂ * (⨆ l, ‖tableMul X Pr.PV l‖) * l2norm w (W - tableMul X Pr.PU) +
          K₁ * l2norm w (tableMul (W - tableMul X Pr.PU) Pr.PV)) ∧
    -- 5. a strict estimate keeps the early mixed response nonzero
    (∀ (γ : S → So) (Q : (ι → So) →L[ℝ] (ι → So)) (F : (ι → Sa) → (ι → S)) (Xa : ι → Sa)
        (w : ι → ℝ) (M₂ K₁ : ℝ), 0 ≤ M₂ → 0 ≤ K₁ → ContDiffAt ℝ 1 F Xa →
      (∀ l, ContDiffAt ℝ 2 γ (F Xa l)) →
      (∀ l a b, ‖d2 γ (F Xa l) a b‖ ≤ M₂ * ‖a‖ * ‖b‖) →
      (∀ l a, ‖fderiv ℝ γ (F Xa l) a‖ ≤ K₁ * ‖a‖) → (∀ Y, l2norm w (Q Y) ≤ l2norm w Y) →
      (∀ l, 0 ≤ w l) →
      M₂ * (⨆ l, ‖tableMul (F Xa) Pr.PV l‖) *
            l2norm w (transportedDirection F Xa Pr.PU - tableMul (F Xa) Pr.PU) +
          K₁ * l2norm w (tableMul (transportedDirection F Xa Pr.PU - tableMul (F Xa) Pr.PU) Pr.PV) <
        l2norm w (Q (d2 (colMap γ) (F Xa) (tableMul (F Xa) Pr.PU) (tableMul (F Xa) Pr.PV))) →
      ∃ δ > 0, ∀ t s : ℝ, 0 < t → t < δ → 0 < s → s < δ →
        Q (earlyMixed (colMap γ) F Xa Pr.PU Pr.PV t s) ≠ 0) ∧
    -- 6. and 7. the recursion for the defect of the transported tangent direction and its bound
    (∀ (Sc : ℕ → Type) [∀ j, NormedAddCommGroup (Sc j)] [∀ j, NormedSpace ℝ (Sc j)]
        (G : ∀ j, (ι → Sc j) → (ι → Sc (j + 1))) (X W : ∀ j, ι → Sc j) (P : Matrix ι ι ℝ),
      (∀ j, X (j + 1) = G j (X j)) → W 0 = tableMul (X 0) P →
      (∀ j, W (j + 1) = fderiv ℝ (G j) (X j) (W j)) →
      (∀ j, W (j + 1) - tableMul (X (j + 1)) P =
        fderiv ℝ (G j) (X j) (W j - tableMul (X j) P) +
          (fderiv ℝ (G j) (X j) (tableMul (X j) P) - tableMul (X (j + 1)) P)) ∧
      (∀ n, ‖W n - tableMul (X n) P‖ ≤ ∑ j ∈ Finset.range n,
        (∏ i ∈ Finset.Ico (j + 1) n, ‖fderiv ℝ (G i) (X i)‖) *
          ‖fderiv ℝ (G j) (X j) (tableMul (X j) P) - tableMul (X (j + 1)) P‖)) ∧
    -- 8. an affine operation consistent with the supports has zero local tangent defect
    (∀ (R : RemovalData ι) (a : S →L[ℝ] So) (s : ι → So),
      (∀ φ : So →L[ℝ] ℝ, (fun l => φ (s l)) ∈ R.D₀) → ∀ X : ι → S,
        fderiv ℝ (fun Y : ι → S => colCLM a Y + s) X (tableMul X R.P) -
          tableMul (colCLM a X + s) R.P = 0) ∧
    -- 9. an identity bypass does not change the local tangent defect
    (∀ (P : Matrix ι ι ℝ) (f : (ι → S) → (ι → S)) (X : ι → S), DifferentiableAt ℝ f X →
      fderiv ℝ (fun Y => Y + f Y) X (tableMul X P) - tableMul (X + f X) P =
        fderiv ℝ f X (tableMul X P) - tableMul (f X) P) :=
  ⟨fun g X hg => late_limit Pr g X hg,
    fun g X hg Q hQ => late_ne Pr g X hg Q hQ,
    fun g F Xa hg hF => early_limit Pr.PU Pr.PV g F Xa hg hF,
    fun γ Q X W w M₂ K₁ hM hK hγ hd2 hd1 hQ hw =>
      estimate_columns Pr γ Q X W w M₂ K₁ hM hK hγ hd2 hd1 hQ hw,
    fun γ Q F Xa w M₂ K₁ hM hK hF hγ hd2 hd1 hQ hw hs =>
      early_ne_columns Pr γ Q F Xa w M₂ K₁ hM hK hF hγ hd2 hd1 hQ hw hs,
    fun Sc _ _ G X W P _ hW0 hW => ⟨defect_step Sc G X W P hW, defect_bound Sc G X W P hW0 hW⟩,
    fun R a s hs X => affine_defect R a s hs X,
    fun P f X hf => bypass_defect P f X hf⟩

end
end LTIntRelease.LTInt.Ch4
