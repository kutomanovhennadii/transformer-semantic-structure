/- Chapter 4, Section 4.2 "Joint Invariant Systems".
Results of this file, in the order of the paper:
  323  joint_reading        Theorem (Joint reading)
  326  sufficient_carriers  Theorem (Complete interval of sufficient carriers)
  330  coalitions           Lemma (Sufficient and minimal coalitions)
  337  orbit_factor         Theorem (Orbit factor of an actual reading)
  343  classification       Theorem (Classification of accessible invariant structures)
KNOWN numbers (standard facts, not proved here): 328, 333, 335, 338, 342.
Not formalized: the definitions 318, 320, 321, 331, 334, 340 and the examples. -/
import LTIntRelease.Chapter04.Section01
import LTIntRelease.Chapter04.Section02.Lemmas

namespace LTIntRelease.LTInt.Ch4
noncomputable section
universe u v w z q q'

/-! ### Definitions 318, 320, 321, 322 -/

/- Definitions 318, 320, 321: conventions of `Section02/Definitions.lean`. Definition 322:
`jointObs` in `Section02/Definitions.lean`. -/

/-! ### Theorem 323. Joint reading -/

/-- Theorem 323. For a family of observations `R_j` and a set `J` of indices (here an arbitrary
index type, of which the paper's `{1, …, m}` is the instance): the equality relation and the
common factor of the joint observation are given by the intersection of the relations; for
`J ⊆ J'` there are canonical, consistent surjections `K(I,R_{J'}) → K(I,R_J)`; the joint signature
of the separate factors is accessible through `K(I,R_J)`; and the converse holds iff the
distributivity equality holds. -/
theorem joint_reading {D : Type u} {ι : Type z} {X : Type v} {Y : ι → Type w} (I : D → X)
    (R : ∀ j, D → Y j) :
    -- 1. the equality relation and the maximal common factor of `R_J`
    (∀ J : Set ι, eqRel (jointObs R J) = ⨅ j : J, eqRel (R j) ∧
        commonSetoid I (jointObs R J) = eqRel I ⊔ ⨅ j : J, eqRel (R j)) ∧
    -- 2. canonical surjections, consistent under successive inclusions
    (∃ s : ∀ J J' : Set ι, J ⊆ J' →
          CommonFactor I (jointObs R J') → CommonFactor I (jointObs R J),
      (∀ J J' (h : J ⊆ J'), Function.Surjective (s J J' h)) ∧
      (∀ J J' (h : J ⊆ J') d,
        s J J' h (commonMap I (jointObs R J') d) = commonMap I (jointObs R J) d) ∧
      (∀ J J' J'' (h : J ⊆ J') (h' : J' ⊆ J'') x,
        s J J'' (h.trans h') x = s J J' h (s J' J'' h' x))) ∧
    -- 3. the joint signature of the separate factors is accessible through `k(I,R_J)`
    (∀ J : Set ι, AccessibleThrough (commonMap I (jointObs R J))
        (fun d (j : J) => commonMap I (R j) d)) ∧
    -- 4. the converse determination holds iff the distributivity equality holds
    (∀ J : Set ι, AccessibleThrough (fun d (j : J) => commonMap I (R j) d)
        (commonMap I (jointObs R J)) ↔
      eqRel I ⊔ ⨅ j : J, eqRel (R j) = ⨅ j : J, (eqRel I ⊔ eqRel (R j))) := by
  have key : ∀ J : Set ι, eqRel (jointObs R J) = ⨅ j : J, eqRel (R j) := by
    intro J
    refine Setoid.ext fun a b => ?_
    rw [iInf_rel_iff]
    exact ⟨fun h j => congrFun h j, fun h => funext fun j => h j⟩
  have hle : ∀ J J' : Set ι, J ⊆ J' →
      eqRel I ⊔ eqRel (jointObs R J') ≤ eqRel I ⊔ eqRel (jointObs R J) :=
    fun J J' h => sup_le_sup_left (fun x y hxy => funext fun j => congrFun hxy ⟨j.1, h j.2⟩)
      (eqRel I)
  have hle2 : ∀ (J : Set ι) (j : J),
      eqRel I ⊔ eqRel (jointObs R J) ≤ eqRel I ⊔ eqRel (R j) :=
    fun J j => sup_le_sup_left (fun x y hxy => congrFun hxy j) (eqRel I)
  refine ⟨fun J => ⟨key J, ?_⟩, ⟨fun J J' h => commonFactorMap I (jointObs R J') (jointObs R J)
      (hle J J' h), ?_, ?_, ?_⟩, ?_, ?_⟩
  · show eqRel I ⊔ eqRel (jointObs R J) = eqRel I ⊔ ⨅ j : J, eqRel (R j)
    rw [key]
  · intro J J' h
    exact commonFactorMap_surjective I _ _ _
  · intro J J' h d
    exact commonFactorMap_commonMap I _ _ _ d
  · intro J J' J'' h h' x
    obtain ⟨d, rfl⟩ := commonMap_surjective I (jointObs R J'') x
    rfl
  · intro J
    refine (accessibleThrough_iff _ _).2 fun a b hab => funext fun j => ?_
    exact (commonMap_eq_iff I (R j) a b).2 (hle2 J j ((commonMap_eq_iff I _ a b).1 hab))
  · intro J
    have hge : eqRel I ⊔ eqRel (jointObs R J) ≤ ⨅ j : J, (eqRel I ⊔ eqRel (R j)) :=
      le_iInf fun j => hle2 J j
    have hlhs : AccessibleThrough (fun d (j : J) => commonMap I (R j) d)
        (commonMap I (jointObs R J)) ↔
        ⨅ j : J, (eqRel I ⊔ eqRel (R j)) ≤ eqRel I ⊔ eqRel (jointObs R J) := by
      rw [accessibleThrough_iff]
      constructor
      · intro h a b hab
        have hab' : ∀ j : J, commonMap I (R j) a = commonMap I (R j) b := fun j =>
          (commonMap_eq_iff I (R j) a b).2 ((iInf_rel_iff _ a b).1 hab j)
        exact (commonMap_eq_iff I _ a b).1 (h a b (funext hab'))
      · intro h a b hab
        refine (commonMap_eq_iff I _ a b).2 (h ((iInf_rel_iff _ a b).2 fun j => ?_))
        exact (commonMap_eq_iff I (R j) a b).1 (congrFun hab j)
    rw [← key J, hlhs]
    exact ⟨fun h => le_antisymm hge h, fun h => h.ge⟩

/-! ### Definition 325. Accessibility, sufficiency, and invariance of a carrier -/

/- Definition 325: `SufficientFor`, `IsCarrier`, `IsInvariantCarrier` in
`Section02/Definitions.lean`. -/

/-! ### Theorem 326. Complete interval of sufficient carriers -/

/-- Theorem 326. Carriers correspond exactly to the relations `E_R ⊆ E_J ⊆ E_P` (Item 1: for every
carrier, and every such relation is the relation of a carrier, and two carriers with the same
relation differ by a unique bijection of the attained images, so that the abstract carriers are
these relations); the interval is nonempty iff `E_R ⊆ E_P`; its extreme carriers are `R` and `P`;
invariant carriers correspond to `E_R ∨ E_I ⊆ E_J ⊆ E_P`; and on a finite `D` the numbers of
abstract carriers are the products of Bell numbers. In Items 2, 5, 6 the number of abstract
carriers is the number of the relations of Item 1, respectively Item 4. -/
theorem sufficient_carriers {D : Type u} {X : Type v} {Y : Type w} {T : Type z} (I : D → X)
    (R : D → Y) (P : D → T) :
    -- 1. carriers and the relations `E_R ⊆ E_J ⊆ E_P`, or `𝒜(P) ⊆ 𝒜(J) ⊆ 𝒜(R)`
    ((∀ (Q : Type q) (J : D → Q),
        IsCarrier R P J ↔ (eqRel R ≤ eqRel J ∧ eqRel J ≤ eqRel P)) ∧
      (∀ (Q : Type q) (J : D → Q),
        IsCarrier R P J ↔
          (factorAlgebra P ≤ factorAlgebra J ∧ factorAlgebra J ≤ factorAlgebra R)) ∧
      (∀ E : Setoid D, eqRel R ≤ E → E ≤ eqRel P →
        ∃ J : D → Quotient E, eqRel J = E ∧ IsCarrier R P J) ∧
      (∀ (Q : Type q) (Q' : Type q') (J : D → Q) (J' : D → Q'), eqRel J = eqRel J' →
        ∃! β : Set.range J ≃ Set.range J', ∀ d, (β ⟨J d, d, rfl⟩ : Q') = J' d)) ∧
    -- 2. the interval is nonempty iff `E_R ⊆ E_P`
    ((∃ (Q : Type u) (J : D → Q), IsCarrier R P J) ↔ eqRel R ≤ eqRel P) ∧
    -- 3. the extreme carriers are `R` and `P`
    (eqRel R ≤ eqRel P → IsCarrier R P R ∧ IsCarrier R P P ∧
      ∀ (Q : Type q) (J : D → Q),
        IsCarrier R P J → eqRel R ≤ eqRel J ∧ eqRel J ≤ eqRel P) ∧
    -- 4. invariant carriers: the lower bound is `E_R ∨ E_I`
    ((∀ (Q : Type q) (J : D → Q),
        IsInvariantCarrier I R P J ↔ (eqRel I ⊔ eqRel R ≤ eqRel J ∧ eqRel J ≤ eqRel P)) ∧
      (∀ E : Setoid D, eqRel I ⊔ eqRel R ≤ E → E ≤ eqRel P →
        ∃ J : D → Quotient E, eqRel J = E ∧ IsInvariantCarrier I R P J)) ∧
    -- 5. the number of abstract carriers on a finite `D`
    (∀ [Fintype D] [DecidableEq T], eqRel R ≤ eqRel P →
      Nat.card {E : Setoid D // eqRel R ≤ E ∧ E ≤ eqRel P} =
        ∏ s : Set.range P, bell (Set.ncard (R '' (P ⁻¹' {s.1})))) ∧
    -- 6. the same for invariant carriers, with `k(I,R)` in place of `R`
    (∀ [Fintype D] [DecidableEq T], eqRel I ⊔ eqRel R ≤ eqRel P →
      Nat.card {E : Setoid D // eqRel I ⊔ eqRel R ≤ E ∧ E ≤ eqRel P} =
        ∏ s : Set.range P, bell (Set.ncard (commonMap I R '' (P ⁻¹' {s.1})))) := by
  have real : ∀ E : Setoid D, ∃ J : D → Quotient E, eqRel J = E := fun E =>
    ⟨Quotient.mk E, Setoid.ext fun a b => ⟨fun h => Quotient.exact h, fun h => Quotient.sound h⟩⟩
  refine ⟨⟨fun Q J => isCarrier_iff R P J, ?_, ?_, ?_⟩, ?_, ?_, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro Q J
    refine (isCarrier_iff R P J).trans (and_comm.trans (and_congr ?_ ?_))
    · exact (eqRel_le_iff J P).trans (P03.fiber_le_iff P J).symm
    · exact (eqRel_le_iff R J).trans (P03.fiber_le_iff J R).symm
  · intro E h1 h2
    obtain ⟨J, hJ⟩ := real E
    exact ⟨J, hJ, (isCarrier_iff R P J).2 (by rw [hJ]; exact ⟨h1, h2⟩)⟩
  · intro Q Q' J J' h
    exact coincide_unique J J' fun a b => Iff.of_eq (congrArg (fun S : Setoid D => S.r a b) h)
  · constructor
    · rintro ⟨Q, J, hc⟩
      exact ((isCarrier_iff R P J).1 hc).1.trans ((isCarrier_iff R P J).1 hc).2
    · intro h
      obtain ⟨J, hJ⟩ := real (eqRel R)
      exact ⟨_, J, (isCarrier_iff R P J).2 (by rw [hJ]; exact ⟨le_rfl, h⟩)⟩
  · intro h
    exact ⟨(isCarrier_iff R P R).2 ⟨le_rfl, h⟩, (isCarrier_iff R P P).2 ⟨h, le_rfl⟩,
      fun Q J hJ => (isCarrier_iff R P J).1 hJ⟩
  · intro Q J
    refine (isInvariantCarrier_iff I R P J).trans ⟨?_, ?_⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨sup_le h3 h1, h2⟩
    · rintro ⟨h, h2⟩
      exact ⟨⟨le_trans le_sup_right h, h2⟩, le_trans le_sup_left h⟩
  · intro E h1 h2
    obtain ⟨J, hJ⟩ := real E
    refine ⟨J, hJ, (isInvariantCarrier_iff I R P J).2 ?_⟩
    rw [hJ]
    exact ⟨⟨le_trans le_sup_right h1, h2⟩, le_trans le_sup_left h1⟩
  · intro _ _ h
    exact count_between R P h
  · intro _ _ h
    have hk : eqRel (commonMap I R) = eqRel I ⊔ eqRel R :=
      Setoid.ext fun a b => commonMap_eq_iff I R a b
    rw [← hk] at h ⊢
    exact count_between (commonMap I R) P h

/-! ### Lemma 328. Subalgebras of functions on a finite domain -/

/- Lemma 328 is a standard fact (unital subalgebras of the algebra of functions on a finite set are
the algebras of partitions) and is not proved here. -/

/-! ### Definition 329. Separable pairs and coalitions -/

/- Definition 329: `targetPairs`, `separatedPairs`, `SufficientCoalition`, `MinimalCoalition` in
`Section02/Definitions.lean`. -/

/-! ### Lemma 330. Sufficient and minimal coalitions -/

/-- Lemma 330. A coalition `J` is sufficient iff every target pair is separated by some member; it
is inclusion-minimal iff it is sufficient and each member separates a target pair that no other
member separates. Stated for an arbitrary family of observations (the catalog of the paper is
finite). -/
theorem coalitions {D : Type u} {ι : Type z} {Y : ι → Type v} {T : Type w} (R : ∀ j, D → Y j)
    (P : D → T) (J : Set ι) :
    -- 1. sufficient coalitions
    (SufficientCoalition R P J ↔ targetPairs P ⊆ ⋃ j ∈ J, separatedPairs (R j)) ∧
    -- 2. inclusion-minimal coalitions
    (MinimalCoalition R P J ↔ SufficientCoalition R P J ∧
      ∀ j ∈ J, ∃ p ∈ targetPairs P, p ∈ separatedPairs (R j) ∧
        ∀ i ∈ J, i ≠ j → p ∉ separatedPairs (R i)) := by
  have key : ∀ J' : Set ι,
      SufficientCoalition R P J' ↔ targetPairs P ⊆ ⋃ j ∈ J', separatedPairs (R j) := by
    intro J'
    refine (accessibleThrough_iff (jointObs R J') P).trans ?_
    have h1 : (∀ a b, jointObs R J' a = jointObs R J' b → P a = P b) ↔
        ∀ a b, (∀ j ∈ J', R j a = R j b) → P a = P b := by
      refine forall₂_congr fun a b => ?_
      constructor
      · intro h hj
        exact h (funext fun j => hj j j.2)
      · intro h hj
        exact h fun j hj' => congrFun hj ⟨j, hj'⟩
    refine h1.trans ((P03.operationalCoalition_coverage P R J').trans ?_)
    constructor
    · intro h p hp
      obtain ⟨j, hj, hne⟩ := h p.1 p.2 hp
      exact Set.mem_biUnion hj hne
    · intro h a b hab
      obtain ⟨j, hj, hne⟩ := Set.mem_iUnion₂.1 (h (show (a, b) ∈ targetPairs P from hab))
      exact ⟨j, hj, hne⟩
  refine ⟨key J, ?_⟩
  refine and_congr_right fun hs => ?_
  constructor
  · intro h j hj
    have hns := h (J \ {j}) (Set.diff_subset.ssubset_of_not_subset fun hsub =>
      (hsub hj).2 (Set.mem_singleton j))
    obtain ⟨p, hp, hpn⟩ := Set.not_subset.1 (fun hh => hns ((key _).2 hh))
    have hmem : ∀ i ∈ J, i ≠ j → ∀ q, q ∈ separatedPairs (R i) →
        q ∈ ⋃ i ∈ J \ {j}, separatedPairs (R i) := fun i hi hij q hq =>
      Set.mem_biUnion (show i ∈ J \ {j} from ⟨hi, hij⟩) hq
    refine ⟨p, hp, ?_, fun i hi hij hpi => hpn (hmem i hi hij p hpi)⟩
    obtain ⟨i, hi, hpi⟩ := Set.mem_iUnion₂.1 ((key J).1 hs hp)
    by_cases hij : i = j
    · exact hij ▸ hpi
    · exact absurd (hmem i hi hij p hpi) hpn
  · intro h J' hJ' hs'
    obtain ⟨j, hj, hjn⟩ := Set.exists_of_ssubset hJ'
    obtain ⟨p, hp, _, hall⟩ := h j hj
    obtain ⟨i, hi, hpi⟩ := Set.mem_iUnion₂.1 ((key J').1 hs' hp)
    exact hall i ((Set.ssubset_iff_subset_ne.1 hJ').1 hi) (fun e => hjn (e ▸ hi)) hpi

/-! ### Definition 331 and Lemma 333. Relative space; representatives in the requirement class -/

/- Lemma 333 is a standard fact (the isomorphism theorem; Mathlib:
`LinearMap.quotientInfEquivSupQuotient`) and is not proved here. -/

/-! ### Definition 334 and Lemma 335. Forbidden coefficients; one linear combination -/

/- Lemma 335 is a standard fact (a finite or countable union of hyperplanes does not cover the
space; Mathlib: `Subspace.biUnion_ne_univ_of_top_nmem` and
`MeasureTheory.Measure.addHaar_submodule`) and is not proved here. -/

/-! ### Definition 336. Induced action and orbit factor -/

/- Definition 336: `InducesAction`, `HasInducedAction` in `Section02/Definitions.lean`. -/

/-! ### Theorem 337. Orbit factor of an actual reading -/

/-- Theorem 337. Let a group `G` act on `D`. Item 1: the action is induced on `R(D)` iff the
condition holds. Item 2: for an induced action `K(I,R)` is the orbit factor `R(D)/G`. Item 3: if `D`
is a real space, the action is affine `g x = L_g x + b_g` and the reading is affine `R x = A x + c`,
then the action is induced on `D/W`, `W` the saturation of the kernel, and `K(I,R)` is the orbit
factor `(D/W)/G`. The classifier `I` is any map whose fibers are the orbits. -/
theorem orbit_factor {D : Type u} {G : Type z} [Group G] [MulAction G D] {X : Type v}
    {Y : Type w} (I : D → X) (R : D → Y) (hI : ∀ a b, I a = I b ↔ ∃ g : G, g • a = b) :
    -- 1. the action is induced iff `R d = R d' → R (g d) = R (g d')`
    (HasInducedAction G R ↔ ∀ (g : G) (d d' : D), R d = R d' → R (g • d) = R (g • d')) ∧
    -- 2. `K(I,R)` is the orbit factor `R(D)/G`
    (∀ [MulAction G (Set.range R)], InducesAction G R →
      ∃ φ : CommonFactor I R ≃ MulAction.orbitRel.Quotient G (Set.range R),
        ∀ d, φ (commonMap I R d) = Quotient.mk (MulAction.orbitRel G (Set.range R)) ⟨R d, d, rfl⟩) ∧
    -- 3. affine action and affine reading on a real space
    (∀ [AddCommGroup D] [Module ℝ D] [AddCommGroup Y] [Module ℝ Y] (L : G → D →ₗ[ℝ] D)
        (b : G → D), (∀ g x, g • x = L g x + b g) →
      ∀ (A : D →ₗ[ℝ] Y) (c : Y), (∀ x, R x = A x + c) →
        ∃ _ : MulAction G (D ⧸ kernelSaturation A L),
          (∀ (g : G) x, g • (Submodule.Quotient.mk x : D ⧸ kernelSaturation A L) =
              Submodule.Quotient.mk (g • x)) ∧
          ∃ φ : CommonFactor I R ≃ MulAction.orbitRel.Quotient G (D ⧸ kernelSaturation A L),
            ∀ x, φ (commonMap I R x) = Quotient.mk (MulAction.orbitRel G (D ⧸ kernelSaturation A L))
              (Submodule.Quotient.mk x)) := by
  have item1 : HasInducedAction G R ↔
      ∀ (g : G) (d d' : D), R d = R d' → R (g • d) = R (g • d') := by
    constructor
    · rintro ⟨inst, hind⟩ g d d' h
      have e : (⟨R d, d, rfl⟩ : Set.range R) = ⟨R d', d', rfl⟩ := Subtype.ext h
      exact congrArg Subtype.val
        ((hind g d).symm.trans ((congrArg (fun x => g • x) e).trans (hind g d')))
    · intro hcond
      exact ⟨inducedMulAction G R hcond, fun g d => inducedSMul_mk G R hcond g d⟩
  refine ⟨item1, ?_, ?_⟩
  · intro inst hind
    have hcond := item1.1 ⟨inst, hind⟩
    refine commonFactor_equiv_orbit I R (fun d => (⟨R d, d, rfl⟩ : Set.range R))
      (rangeMk_surjective R) fun a b => ?_
    rw [commonSetoid_iff_exists I R hI hcond a b]
    refine exists_congr fun g => ?_
    show R (g • a) = R b ↔ g • (⟨R a, a, rfl⟩ : Set.range R) = ⟨R b, b, rfl⟩
    rw [hind g a]
    exact ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
  · intro _ _ _ _ L b hg A c hR
    have hW : ∀ g : G, kernelSaturation A L ≤ Submodule.comap (L g) (kernelSaturation A L) :=
      fun g w hw => L_mem_saturation L b hg A g w hw
    letI inst : MulAction G (D ⧸ kernelSaturation A L) := quotMulAction L b hg _ hW
    refine ⟨inst, fun g x => quotSMul_mk L b hg _ hW g x, ?_⟩
    refine commonFactor_equiv_orbit I R
      (fun x => (Submodule.Quotient.mk x : D ⧸ kernelSaturation A L))
      (fun q => by
        induction q using Submodule.Quotient.induction_on with
        | H x => exact ⟨x, rfl⟩)
      fun x y => ?_
    refine (commonSetoid_iff_affine I R hI L b hg A c hR x y).trans (exists_congr fun g => ?_)
    have h : g • (Submodule.Quotient.mk x : D ⧸ kernelSaturation A L) =
        Submodule.Quotient.mk (g • x) := quotSMul_mk L b hg _ hW g x
    show _ ↔ g • (Submodule.Quotient.mk x : D ⧸ kernelSaturation A L) = Submodule.Quotient.mk y
    rw [h]
    exact (Submodule.Quotient.eq _).symm

/-! ### Lemma 338. Accessibility of linear and quadratic functions -/

/- Lemma 338 is a standard fact of linear algebra (a linear or quadratic function factors through an
affine map iff it vanishes on the kernel in the sense of the lemma) and is not proved here. -/

/-! ### Definition 340 and Proposition 342. Eight operator contracts; operator criteria -/

/- Proposition 342 is a standard fact of linear algebra (kernels of the eight operators) and is not
proved here. The former code of this repository has these kernels in `P02.linear_fiber_iff`,
`P02.affine_fiber_iff`, `P02.joint_fiber_iff`, `P02.react_pair_iff`, `P02.fixed_other_visible`,
`P02.sum_visible`, `P03.collapse_no_left_inverse`, `P03.operationalSum_fiber`,
`P03.operationalBilinear_difference`, `P03.operationalJoint_kernel` and
`P03.operationalCommon_loss`. -/

/-! ### Theorem 343. Classification of accessible invariant structures -/

/-- Theorem 343. For observations `I` and `R` (the contract of Proposition 342 on `R` is not used):
the invariant functions accessible through `R` are exactly `𝒜(I) ∩ 𝒜(R) = 𝒜(k)`; and on a finite
domain the part of a candidate space `V` consisting of such functions is `B ker(C_R B)`, `B` a basis
matrix of `V ∩ 𝒜(I)`, of dimension `p - rank(C_R B)` (Theorem 315). -/
theorem classification {D : Type u} {X : Type v} {Y : Type w} (I : D → X) (R : D → Y) :
    -- 1. the invariant functions accessible through `R`
    (({h : D → ℝ | AccessibleThrough I h ∧ AccessibleThrough R h} =
          ((factorAlgebra I ⊓ factorAlgebra R : Subalgebra ℝ (D → ℝ)) : Set (D → ℝ))) ∧
      (((factorAlgebra I ⊓ factorAlgebra R : Subalgebra ℝ (D → ℝ)) : Set (D → ℝ)) =
          (factorAlgebra (commonMap I R) : Set (D → ℝ)))) ∧
    -- 2. the selection in a class of candidates
    (∀ [Fintype D] [DecidableEq D] (p : ℕ) (V : Submodule ℝ (D → ℝ)) (B : Matrix D (Fin p) ℝ),
      IsBasisMatrix (V ⊓ Subalgebra.toSubmodule (factorAlgebra I)) B →
        ∀ ρ : D → D, IsRootChoice R ρ →
          V ⊓ Subalgebra.toSubmodule (factorAlgebra I ⊓ factorAlgebra R) =
              Submodule.map (Matrix.mulVecLin B)
                (LinearMap.ker (Matrix.mulVecLin (contrastMatrix ρ * B))) ∧
            Module.finrank ℝ
                ↥(V ⊓ Subalgebra.toSubmodule (factorAlgebra I ⊓ factorAlgebra R)) =
              p - (contrastMatrix ρ * B).rank) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · ext h
    show (AccessibleThrough I h ∧ AccessibleThrough R h) ↔
      h ∈ (factorAlgebra I ⊓ factorAlgebra R : Subalgebra ℝ (D → ℝ))
    exact (and_congr ((accessibleThrough_iff I h).trans (mem_factorAlgebra_iff I h).symm)
      ((accessibleThrough_iff R h).trans (mem_factorAlgebra_iff R h).symm)).trans
      Algebra.mem_inf.symm
  · exact congrArg (fun S : Subalgebra ℝ (D → ℝ) => (S : Set (D → ℝ)))
      (common_factor.{u, v, w, 0} I R).1.symm
  · intro _ _ p V B hB ρ hρ
    have h := (finite_common_factor I R).2.1 p (V ⊓ Subalgebra.toSubmodule (factorAlgebra I)) B hB
      ρ hρ
    have e : selectedClass (V ⊓ Subalgebra.toSubmodule (factorAlgebra I)) R =
        V ⊓ Subalgebra.toSubmodule (factorAlgebra I ⊓ factorAlgebra R) := by
      ext x
      simp only [selectedClass, Submodule.mem_inf, Subalgebra.mem_toSubmodule,
        Algebra.mem_inf]
      tauto
    rw [← e]
    exact h

end
end LTIntRelease.LTInt.Ch4
