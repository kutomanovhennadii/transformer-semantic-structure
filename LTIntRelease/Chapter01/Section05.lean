/- Chapter 1, Section 1.5 of the paper: "Structural and Causal Interventions".
Definitions 60, 63, 65, 67, 68, 70, 72, 73. Proposition 62, Proposition 64, Proposition 66,
Theorem 69, Proposition 71, Theorem 75, Proposition 76, Proposition 77, Theorem 78. -/
import LTIntRelease.Chapter01.Section05.Lemmas

namespace LTIntRelease.LTInt.Ch1
open LTIntRelease.LTabs
open scoped BigOperators
open MeasureTheory
noncomputable section
universe u v

/-! ### Definition 60. Structural intervention -/

/- Definition 60: `Mechanism`, `MechType`, `MechIntervention`, `IsTotal`,
`MechIntervention.IsParametric`, `MechIntervention.IsStructural` in `Section05/Definitions.lean`. -/

/-! ### Proposition 62. Composition of interventions -/

/-- Proposition 62. Composition of partial operations: its domain, associativity including the
domains, the identity as the unit, and the monoid of total endomorphisms with its submonoids.
The types `M`, `N`, `P`, `Q` stand for sets of mechanisms of compatible types. -/
theorem composition_of_interventions {M N P Q : Type*}
    (I : A06.Intervention M N) (J : A06.Intervention N P) (K : A06.Intervention P Q) :
    -- 1. the domain of the composition
    (J.comp I).dom = {m | m ∈ I.dom ∧ I.act m ∈ J.dom} ∧
    -- 2. associativity, including the coincidence of the domains of definition
    (K.comp J).comp I = K.comp (J.comp I) ∧
    -- 3. the identity operation is the unit of composition
    ((A06.Intervention.identity N).comp I = I ∧ I.comp (A06.Intervention.identity M) = I) ∧
    -- 4. total endomorphisms of a fixed set form a monoid, and a family of total operations that
    -- contains the unit and is closed under composition forms a submonoid
    ((1 : TotalEnd M).1 = A06.Intervention.identity M ∧
      (∀ A B : TotalEnd M, (A * B).1 = A.1.comp B.1) ∧
      (∀ A B C : TotalEnd M, A * B * C = A * (B * C)) ∧
      (∀ A : TotalEnd M, 1 * A = A ∧ A * 1 = A) ∧
      ∀ F : Set (TotalEnd M), 1 ∈ F → (∀ A ∈ F, ∀ B ∈ F, A * B ∈ F) →
        ∃ S : Submonoid (TotalEnd M), (S : Set (TotalEnd M)) = F) :=
  ⟨rfl, A06.intervention_comp_assoc K J I,
    ⟨A06.intervention_identity_left I, A06.intervention_identity_right I⟩, totalEnd_laws⟩

/-! ### Definition 63. Assignment and word of operations -/

/- Definition 63: the assignment `R_a^v` is `A06.assignSlot` in
`Support/LTabs/A06/Operations.lean`; the word of operations and its result are `wordResult` in
`Section05/Definitions.lean`. -/

/-! ### Proposition 64. Independent assignments and order -/

/-- Proposition 64. Assignments to different slots commute, of two assignments to one slot the
last one takes effect, on a narrowed domain the commutation holds on the common domain of the two
compositions, and commuting operations on a closed set give a result of a finite word that does not
depend on the permutation of the operations. -/
theorem independent_assignments_and_order {J : Type*} [DecidableEq J] {G : J → Type*}
    {M : Type*} :
    -- 1. assignments to different slots commute
    (∀ (a b : J) (v : G a) (w : G b), a ≠ b →
      A06.assignSlot a v ∘ A06.assignSlot b w = A06.assignSlot b w ∘ A06.assignSlot a v) ∧
    -- 2. of two assignments to one slot the last one takes effect
    (∀ (a : J) (v w : G a), A06.assignSlot a v ∘ A06.assignSlot a w = A06.assignSlot a v) ∧
    -- 3. on narrowed domains of admissibility the equality of item 1 holds on the common domain
    -- of the two compositions, and the two compositions are equal as partial maps exactly when
    -- their domains coincide
    (∀ (a b : J) (v : G a) (w : G b), a ≠ b →
      ∀ Ia Ib : A06.Intervention (∀ j, G j) (∀ j, G j),
        Set.EqOn Ia.act (A06.assignSlot a v) Ia.dom →
        Set.EqOn Ib.act (A06.assignSlot b w) Ib.dom →
        Set.EqOn (Ia.comp Ib).act (Ib.comp Ia).act ((Ia.comp Ib).dom ∩ (Ib.comp Ia).dom) ∧
        ((Ia.comp Ib).Agrees (Ib.comp Ia) ↔ (Ia.comp Ib).dom = (Ib.comp Ia).dom)) ∧
    -- 4. operations that pairwise commute on a set closed under them: the result of a finite
    -- word does not depend on the permutation of the operations
    (∀ (X : Set M) (w w' : List (A06.Intervention M M)), w.Perm w' →
      (∀ I ∈ w, ∀ x ∈ X, x ∈ I.dom ∧ I.act x ∈ X) →
      (∀ I ∈ w, ∀ I' ∈ w, ∀ x ∈ X, I.act (I'.act x) = I'.act (I.act x)) →
      ∀ x ∈ X, x ∈ (wordResult w).dom ∧ x ∈ (wordResult w').dom ∧
        (wordResult w).act x = (wordResult w').act x) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a b v w hab
    funext g
    exact A06.assignSlot_comm a b v w g hab
  · intro a v w
    funext g
    exact A06.assignSlot_last a v w g
  · intro a b v w hab Ia Ib hIa hIb
    have hcomm : ∀ x, x ∈ (Ia.comp Ib).dom → x ∈ (Ib.comp Ia).dom →
        (Ia.comp Ib).act x = (Ib.comp Ia).act x := by
      intro x hx hx'
      have h1 : x ∈ Ib.dom ∧ Ib.act x ∈ Ia.dom := hx
      have h2 : x ∈ Ia.dom ∧ Ia.act x ∈ Ib.dom := hx'
      show Ia.act (Ib.act x) = Ib.act (Ia.act x)
      rw [hIa h1.2, hIb h2.2, hIb h1.1, hIa h2.1]
      exact A06.assignSlot_comm a b v w x hab
    exact ⟨fun x hx => hcomm x hx.1 hx.2,
      ⟨fun h => And.left h, fun h => And.intro h (fun m hm => hcomm m hm (h ▸ hm))⟩⟩
  · intro X w w' hp hc hcomm x hx
    exact ⟨wordResult_dom_of_closed X w hc x hx,
      wordResult_dom_of_closed X w' (fun I hI => hc I (hp.mem_iff.2 hI)) x hx,
      wordResult_act_perm X hp hc hcomm x hx⟩

/-! ### Definition 65. Contribution multipliers -/

/- Definition 65: `A06.gateSum` in `Support/LTabs/A06/Operations.lean`. -/

/-! ### Proposition 66. Exact effect of switching off -/

/-- Proposition 66. For the operators `H_g(x) = R(x) + b(x) + ∑ g_j C_j(x)`: switching off the
contributions of `S` leaves the sum of the others, the effect of switching off is minus the sum of
the switched-off contributions, the difference for real multipliers, and the `C¹` dependence on
the state and the multipliers. The multipliers `1_{J \ S}` are written `if j ∈ S then 0 else 1`. -/
theorem exact_effect_of_switching_off {J X Y : Type*} [Fintype J] [DecidableEq J]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (R b : X → Y) (C : J → X → Y) :
    -- 1. switching off leaves the sum of the remaining contributions
    (∀ (S : Finset J) (x : X),
      A06.gateSum R b C (fun j => if j ∈ S then 0 else 1) x = R x + b x + ∑ j ∈ Sᶜ, C j x) ∧
    -- 2. the effect of switching off is the sum of the switched-off contributions, negated
    (∀ (S : Finset J) (x : X),
      A06.gateSum R b C (fun j => if j ∈ S then 0 else 1) x - A06.gateSum R b C (fun _ => 1) x =
        -∑ j ∈ S, C j x) ∧
    -- 3. the difference for real multipliers
    (∀ (g g' : J → ℝ) (x : X),
      A06.gateSum R b C g' x - A06.gateSum R b C g x = ∑ j, (g' j - g j) • C j x) ∧
    -- 4. if the branches are of class C^1 on a common domain, the formula of item 3 is a
    -- continuously differentiable extension in the state and the multipliers
    (∀ D : Set X, ContDiffOn ℝ 1 R D → ContDiffOn ℝ 1 b D → (∀ j, ContDiffOn ℝ 1 (C j) D) →
      ContDiffOn ℝ 1 (fun z : X × (J → ℝ) => A06.gateSum R b C z.2 z.1) (Prod.fst ⁻¹' D) ∧
      ∀ (S : Finset J) (x : X),
        (fun z : X × (J → ℝ) => A06.gateSum R b C z.2 z.1) (x, fun j => if j ∈ S then 0 else 1) =
          R x + b x + ∑ j ∈ Sᶜ, C j x) := by
  have h1 : ∀ (S : Finset J) (x : X),
      A06.gateSum R b C (fun j => if j ∈ S then 0 else 1) x = R x + b x + ∑ j ∈ Sᶜ, C j x := by
    intro S x
    have hfun : (fun j => if j ∈ S then (0 : ℝ) else 1) = fun j => if j ∈ Sᶜ then 1 else 0 := by
      funext j
      by_cases h : j ∈ S <;> simp [h]
    rw [hfun]
    exact A06.gateSum_keep R b C Sᶜ x
  refine ⟨h1, fun S x => A06.gateSum_remove R b C S x,
    fun g g' x => A06.gateSum_delta R b C g g' x, ?_⟩
  intro D hR hb hC
  exact ⟨A06.gate_contDiffOn R b C D hR hb hC, fun S x => h1 S x⟩

/-! ### Definition 67. Admissible configuration function -/

/- Definition 67: `ConfigurationSystem`, `ConfigurationSystem.mechanism`,
`ConfigurationSystem.configFunction` in `Section05/Definitions.lean`. -/

/-! ### Definition 68. Interaction coefficient -/

/- Definition 68: `interactionCoefficient` in `Section05/Definitions.lean`. -/

/-! ### Theorem 69. Finite inversion and additivity -/

/-- Theorem 69. For `𝒟 = 2^E` the configuration function is recovered from the interaction
coefficients, the coefficients are unique among the functions with this property, the coefficients
of order at most two are given explicitly, and all coefficients of order at least two vanish
exactly when the configuration function is additive. The finiteness of `E` is not used. -/
theorem finite_inversion_and_additivity {M E Y : Type*} [DecidableEq E] [AddCommGroup Y]
    [Module ℝ Y] (cs : ConfigurationSystem M E) (hD : cs.D = Set.univ) (q : M → Y) :
    let f := cs.fullFunction hD q
    let μ := interactionCoefficient f
    -- 1. reconstruction of the configuration function from the coefficients
    (∀ S : Finset E, f S = ∑ T ∈ S.powerset, μ T) ∧
    -- 2. uniqueness of the coefficients
    (∀ ν : Finset E → Y, (∀ S : Finset E, f S = ∑ T ∈ S.powerset, ν T) → ν = μ) ∧
    -- 3. the coefficients of order zero, one and two
    (μ ∅ = f ∅ ∧ (∀ a : E, μ {a} = f {a} - f ∅) ∧
      ∀ a b : E, a ≠ b → μ {a, b} = f {a, b} - f {a} - f {b} + f ∅) ∧
    -- 4. the coefficients of order at least two vanish iff the function is additive
    ((∀ T : Finset E, 2 ≤ T.card → μ T = 0) ↔
      ∀ S : Finset E, f S = f ∅ + ∑ a ∈ S, (f {a} - f ∅)) := by
  have key : interactionCoefficient (cs.fullFunction hD q) =
      A06.interaction (cs.fullFunction hD q) := funext (interactionCoefficient_eq _)
  dsimp only
  rw [key]
  generalize cs.fullFunction hD q = f
  refine ⟨fun S => (A06.interaction_reconstruct f S).symm, ?_,
    ⟨A06.interaction_empty f, fun a => A06.interaction_singleton f a,
      fun a b hab => A06.interaction_pair f a b hab⟩, A06.interaction_additive_iff f⟩
  intro ν hν
  exact A06.interaction_unique f ν (fun S => (hν S).symm)

/-! ### Definition 70. Consistent intervention -/

/- Definition 70: `A09.transport` in `Support/LTabs/A09/Operations.lean`. -/

/-! ### Proposition 71. Transport of a composition -/

/-- Proposition 71. The transport of a composition is the composition of the transports, the
transport of the identity is the identity, and the equalities extend to an arbitrary finite
sequence of consistent operations (`A09.chain` is the composition of the first `L` operations of
a sequence `I_0, I_1, ...`). -/
theorem transport_of_a_composition {M N P M' N' P' : Type*}
    (a : M ≃ M') (b : N ≃ N') (c : P ≃ P')
    (I₁ : A06.Intervention M N) (I₂ : A06.Intervention N P)
    {F F' : ℕ → Type*} (e : ∀ l, F l ≃ F' l) (Is : ∀ l, A06.Intervention (F l) (F (l + 1))) :
    -- 1. the transport of a composition is the composition of the transports
    (((A09.transport b c I₂).comp (A09.transport a b I₁)).dom = a '' (I₂.comp I₁).dom ∧
      ((A09.transport b c I₂).comp (A09.transport a b I₁)).act =
        ⇑c ∘ (I₂.comp I₁).act ∘ ⇑a.symm) ∧
    -- 2. the transport of the identity operation is the identity
    A09.transport a a (A06.Intervention.identity M) = A06.Intervention.identity M' ∧
    -- 3. the same for an arbitrary finite sequence of operations
    ∀ L : ℕ,
      A09.transport (e 0) (e L) (A09.chain Is L) =
        A09.chain (fun l => A09.transport (e l) (e (l + 1)) (Is l)) L ∧
      (A09.chain (fun l => A09.transport (e l) (e (l + 1)) (Is l)) L).dom =
        e 0 '' (A09.chain Is L).dom ∧
      (A09.chain (fun l => A09.transport (e l) (e (l + 1)) (Is l)) L).act =
        ⇑(e L) ∘ (A09.chain Is L).act ∘ ⇑(e 0).symm := by
  have hcomp := A09.transport_comp a b c I₁ I₂
  refine ⟨⟨?_, ?_⟩, A09.transport_identity a, fun L => ?_⟩
  · rw [← hcomp]
    exact (Equiv.image_eq_preimage a _).symm
  · rw [← hcomp]
    rfl
  · have hch := A09.transport_chain e Is L
    refine ⟨hch, ?_, ?_⟩
    · rw [← hch]
      exact (Equiv.image_eq_preimage (e 0) _).symm
    · rw [← hch]
      rfl

/-! ### Definition 72. Configuration and observation -/

/- Definition 72: `ConfigurationObservation` and `ConfigurationObservation.value` in
`Section05/Definitions.lean`. -/

/-! ### Definition 73. Minimal cardinality of a satisfying configuration -/

/- Definition 73: `ConfigurationObservation.satisfying`,
`ConfigurationObservation.minimalCardinality`, `ConfigurationObservation.IsMinimalByCardinality`
and `ConfigurationObservation.IsMinimalByInclusion` in `Section05/Definitions.lean`. -/

/-! ### Theorem 75. Invariance of the configuration characteristic -/

/-- Theorem 75. A bijection `π` of the names of interventions, which carries the admissible
configurations into the admissible configurations and the observations into the observations by a
map `c` that preserves the predicate, carries the satisfying configurations into one another,
preserves the cardinalities and the minimal cardinality, gives bijections of the minimal
configurations, and preserves the number of satisfying configurations of each cardinality. -/
theorem invariance_of_configuration_characteristic {M M' P P' V V' E E' : Type*}
    (π : E ≃ E') (co : ConfigurationObservation M P V E)
    (co' : ConfigurationObservation M' P' V' E') (p : P) (p' : P') (Q : V → Prop)
    (Q' : V' → Prop) (c : V → V')
    (hD : co'.D = A09.configEquiv π '' co.D)
    (hv : ∀ (S : Finset E) (hS : S ∈ co.D) (hS' : A09.configEquiv π S ∈ co'.D),
      co'.value ⟨A09.configEquiv π S, hS'⟩ p' = c (co.value ⟨S, hS⟩ p))
    (hQ : ∀ (S : Finset E) (hS : S ∈ co.D),
      Q' (c (co.value ⟨S, hS⟩ p)) ↔ Q (co.value ⟨S, hS⟩ p)) :
    -- 1. satisfying configurations, their cardinalities and the minimal cardinality
    (co'.satisfying p' Q' = A09.configEquiv π '' co.satisfying p Q ∧
      Finset.card '' co'.satisfying p' Q' = Finset.card '' co.satisfying p Q ∧
      co'.minimalCardinality p' Q' = co.minimalCardinality p Q) ∧
    -- 2. bijections between the minimal configurations
    (Set.BijOn (A09.configEquiv π) {S | co.IsMinimalByCardinality p Q S}
        {S' | co'.IsMinimalByCardinality p' Q' S'} ∧
      Set.BijOn (A09.configEquiv π) {S | co.IsMinimalByInclusion p Q S}
        {S' | co'.IsMinimalByInclusion p' Q' S'}) ∧
    -- 3. the number of satisfying configurations of each cardinality
    ∀ k : ℕ, Nat.card {S : Finset E // S ∈ co.satisfying p Q ∧ S.card = k} =
      Nat.card {S' : Finset E' // S' ∈ co'.satisfying p' Q' ∧ S'.card = k} := by
  have hd : ∀ S : Finset E, A09.configEquiv π S ∈ co'.D ↔ S ∈ co.D := by
    intro S
    rw [hD]
    exact (A09.configEquiv π).injective.mem_set_image
  have hgood : ∀ S : Finset E,
      A09.configEquiv π S ∈ co'.satisfying p' Q' ↔ S ∈ co.satisfying p Q := by
    intro S
    exact A09.config_observation π co.D co'.D (co.slice p) (co'.slice p') c hd
      (fun S hs => hv S hs ((hd S).2 hs)) Q Q' (fun s => hQ s.1 s.2) S
  refine ⟨⟨?_, A09.card_sets_transport π _ _ hgood,
    A09.minCard_transport π co.D co'.D (co.slice p) (co'.slice p') Q Q' hgood⟩, ⟨?_, ?_⟩,
    fun k => Nat.card_congr (A09.cardFiberEquiv π _ _ hgood k)⟩
  · ext S'
    obtain ⟨S, rfl⟩ := (A09.configEquiv π).surjective S'
    rw [hgood]
    exact (A09.configEquiv π).injective.mem_set_image.symm
  · apply bijOn_of_iff
    intro S
    show co'.IsMinimalByCardinality p' Q' (A09.configEquiv π S) ↔
      co.IsMinimalByCardinality p Q S
    rw [ConfigurationObservation.isMinimalByCardinality_iff,
      ConfigurationObservation.isMinimalByCardinality_iff]
    exact A09.cardMinimal_transport π _ _ hgood S
  · apply bijOn_of_iff
    intro S
    show co'.IsMinimalByInclusion p' Q' (A09.configEquiv π S) ↔
      co.IsMinimalByInclusion p Q S
    rw [ConfigurationObservation.isMinimalByInclusion_iff,
      ConfigurationObservation.isMinimalByInclusion_iff]
    exact A09.inclusionMinimal_transport π _ _ hgood S

/-! ### Proposition 76. Transport of constants and projections -/

/-- Proposition 76. Under a linear isomorphism `C`, the constant ablation `K_a` goes to `K_{Ca}`,
the zeroing goes to the zeroing, the transported projection `P' = C P C⁻¹` is a projection, and
the complementary projection is transported likewise. -/
theorem transport_of_constants_and_projections {X X' : Type*} [AddCommGroup X] [Module ℝ X]
    [AddCommGroup X'] [Module ℝ X'] (C : X ≃ₗ[ℝ] X') (P : X →ₗ[ℝ] X) (hP : P ∘ₗ P = P)
    (P' : X' →ₗ[ℝ] X') (hP' : P' = C.toLinearMap ∘ₗ P ∘ₗ C.symm.toLinearMap) :
    -- 1. a constant ablation goes to a constant one
    (∀ a : X, ⇑C ∘ (fun _ : X => a) ∘ ⇑C.symm = fun _ : X' => C a) ∧
    -- 2. zeroing goes to zeroing
    ⇑C ∘ (fun _ : X => (0 : X)) ∘ ⇑C.symm = (fun _ : X' => (0 : X')) ∧
    -- 3. the transported projection is a projection
    P' ∘ₗ P' = P' ∧
    -- 4. the complementary projection is transported likewise
    C.toLinearMap ∘ₗ (LinearMap.id - P) ∘ₗ C.symm.toLinearMap = LinearMap.id - P' := by
  have hP2 : ∀ x, P (P x) = P x := fun x => by simpa using LinearMap.congr_fun hP x
  subst hP'
  refine ⟨fun a => rfl, ?_, ?_, ?_⟩
  · funext x
    simp
  · ext y
    simp [hP2]
  · ext y
    simp

/-! ### Proposition 77. Transport of the mean ablation -/

/-- Proposition 77. For an integrable random variable `H` with values in a finite-dimensional
normed space and a linear isomorphism `C`: the law of `CH` is the transport of the law of `H`, the
mean of `CH` equals `C` of the mean of `H` (both for the integral over the probability space and
for the integral against the law), and consequently the constant ablation by the mean is carried
by `C` into the constant ablation by the mean of `CH`. -/
theorem transport_of_the_mean_ablation {Ω X X' : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] [MeasurableSpace X]
    [BorelSpace X] [NormedAddCommGroup X'] [NormedSpace ℝ X'] [MeasurableSpace X']
    [BorelSpace X'] (μ : Measure Ω) (H : Ω → X) (hH : Integrable H μ) (C : X ≃ₗ[ℝ] X') :
    -- the law of `CH` is the image of the law of `H` under `C`
    (μ.map H).map C = μ.map (fun ω => C (H ω)) ∧
    -- 1. `E[CH] = C E[H]`, over the probability space and against the law
    (∫ ω, C (H ω) ∂μ = C (∫ ω, H ω ∂μ)) ∧
    (∫ y, y ∂(μ.map (fun ω => C (H ω))) = C (∫ x, x ∂(μ.map H))) ∧
    -- 2. replacing the state by its mean is consistent with the linear change of coordinates
    ⇑C ∘ (fun _ : X => ∫ ω, H ω ∂μ) ∘ ⇑C.symm = fun _ : X' => ∫ ω, C (H ω) ∂μ := by
  haveI : CompleteSpace X := FiniteDimensional.complete ℝ X
  haveI : FiniteDimensional ℝ X' := LinearEquiv.finiteDimensional C
  haveI : CompleteSpace X' := FiniteDimensional.complete ℝ X'
  let Cc : X ≃L[ℝ] X' := C.toContinuousLinearEquiv
  have hmeas : Measurable (fun x => C x) := Cc.continuous.measurable
  have hHm : AEMeasurable H μ := hH.aestronglyMeasurable.aemeasurable
  have hCH : AEMeasurable (fun ω => C (H ω)) μ := hmeas.comp_aemeasurable hHm
  have hcomm : ∫ ω, C (H ω) ∂μ = C (∫ ω, H ω ∂μ) := Cc.integral_comp_comm H
  refine ⟨AEMeasurable.map_map_of_aemeasurable hmeas.aemeasurable hHm, hcomm, ?_, ?_⟩
  · have h1 : ∫ y, y ∂(μ.map (fun ω => C (H ω))) = ∫ ω, C (H ω) ∂μ :=
      integral_map hCH aestronglyMeasurable_id
    have h2 : ∫ x, x ∂(μ.map H) = ∫ ω, H ω ∂μ := integral_map hHm aestronglyMeasurable_id
    rw [h1, h2]
    exact hcomm
  · funext x
    exact hcomm.symm

/-! ### Theorem 78. Transport of the joint law -/

/-- Theorem 78. Let `(ξ, η)` be a random pair (the input and the value used in the ablation) and
`(ξ', η')` the new pair. The measurable maps `τ` and `C` and the measurable observations `v`, `v'`
satisfy `v'(τ x, C a) = v(x, a)` on the set `Z` of consistent pairs, and the pair `(ξ, η)` is
almost surely consistent (this is how the phrase "on consistent pairs" of the paper is read); the
law of `(ξ', η')` is the image of the joint law of `(ξ, η)` under `(x, a) ↦ (τ x, C a)`. Then the
law of `v'(ξ', η')` equals the law of `v(ξ, η)`. -/
theorem transport_of_the_joint_law {Ω Ω' α β α' β' V : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace α']
    [MeasurableSpace β'] [MeasurableSpace V] (μ : Measure Ω) (μ' : Measure Ω')
    (ξ : Ω → α) (η : Ω → β) (ξ' : Ω' → α') (η' : Ω' → β')
    (hξ : Measurable ξ) (hη : Measurable η) (hξ' : Measurable ξ') (hη' : Measurable η')
    (τ : α → α') (C : β → β') (hτ : Measurable τ) (hC : Measurable C)
    (v : α × β → V) (v' : α' × β' → V) (_hv : Measurable v) (hv' : Measurable v')
    (Z : Set (α × β)) (hZ : ∀ᵐ ω ∂μ, (ξ ω, η ω) ∈ Z)
    (hvv : ∀ x a, (x, a) ∈ Z → v' (τ x, C a) = v (x, a))
    (hlaw : μ'.map (fun ω' => (ξ' ω', η' ω')) =
      (μ.map (fun ω => (ξ ω, η ω))).map (fun z => (τ z.1, C z.2))) :
    μ'.map (fun ω' => v' (ξ' ω', η' ω')) = μ.map (fun ω => v (ξ ω, η ω)) := by
  have hTC : Measurable (fun z : α × β => (τ z.1, C z.2)) :=
    (hτ.comp measurable_fst).prodMk (hC.comp measurable_snd)
  have hpair : Measurable (fun ω => (ξ ω, η ω)) := hξ.prodMk hη
  have hpair' : Measurable (fun ω' => (ξ' ω', η' ω')) := hξ'.prodMk hη'
  have e1 : μ'.map (fun ω' => v' (ξ' ω', η' ω')) =
      (μ'.map (fun ω' => (ξ' ω', η' ω'))).map v' :=
    (Measure.map_map hv' hpair').symm
  rw [e1, hlaw, Measure.map_map hv' hTC, Measure.map_map (hv'.comp hTC) hpair]
  apply Measure.map_congr
  filter_upwards [hZ] with ω hω
  exact hvv _ _ hω

end
end LTIntRelease.LTInt.Ch1
