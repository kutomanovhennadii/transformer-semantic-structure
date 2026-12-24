/- Chapter 3, Section 3.6 of the paper: "Quotient spaces and nontriviality".
Definition 292; Theorem 293; Proposition 294; Corollary 295; Theorem 296; Corollary 297. The
remark and the examples of the section are not formalized. -/
import LTIntRelease.Chapter03.Section06.Definitions
import LTIntRelease.Chapter03.Section06.Lemmas
import LTIntRelease.Chapter03.Section06.Lemmas.Collision
import LTIntRelease.Chapter03.Section06.Lemmas.Prefix

namespace LTIntRelease.LTInt.Ch3
open LTIntRelease.LTInt.Ch1
open LTIntRelease.LTabs
noncomputable section
universe u v w

/- Definition 292: `Representation.ObservationFactors`, `observationAlgebra` (`B_i`),
`Representation.fullRemainder` (`𝒟_i`) and `Representation.affineRemainder` (`ℰ_i`) in
`Section06/Definitions.lean`. -/

/-- Theorem 293. Completeness and nontriviality of the quotient spaces, for a finite set `Ω` of texts
and an external observation `Y_i` (the family `obs`) that factors through the boundary `X_i`. -/
theorem quotient_spaces_complete {Ω : Type u} [Finite Ω] {n : ℕ} {E : Fin n → Type v}
    [∀ j, AddCommGroup (E j)] [∀ j, Module ℝ (E j)] [∀ j, FiniteDimensional ℝ (E j)]
    {Y : Type w} (obs : ℕ → Ω → Y) :
    -- 1. `𝒟_i` is a complete relative invariant of the bijective comparison of the reached states
    (∀ X X' : Representation Ω E,
      (∀ i : Fin n, X.ObservationFactors (i.val + 1) (obs (i.val + 1))) →
      (∀ i : Fin n, X'.ObservationFactors (i.val + 1) (obs (i.val + 1))) →
      ((reachedBijections Ω E).Equivalent X X' ↔
        ∀ i : Fin n, X.fullRemainder (i.val + 1) (obs (i.val + 1)) =
          X'.fullRemainder (i.val + 1) (obs (i.val + 1)))) ∧
    -- 2. `ℰ_i` is invariant under the affine comparison, and is not necessarily complete by itself
    ((∀ X X' : Representation Ω E, (affineRecodings Ω E).Equivalent X X' →
      ∀ i : Fin n, X.affineRemainder (i.val + 1) (obs (i.val + 1)) =
        X'.affineRemainder (i.val + 1) (obs (i.val + 1))) ∧
      ∃ (X X' : Representation (Fin 3) (fun _ : Fin 1 => ℝ)) (o : ℕ → Fin 3 → Fin 3),
        (∀ i : Fin 1, X.ObservationFactors (i.val + 1) (o (i.val + 1))) ∧
        (∀ i : Fin 1, X'.ObservationFactors (i.val + 1) (o (i.val + 1))) ∧
        (∀ i : Fin 1, X.affineRemainder (i.val + 1) (o (i.val + 1)) =
          X'.affineRemainder (i.val + 1) (o (i.val + 1))) ∧
        ¬ (affineRecodings (Fin 3) (fun _ : Fin 1 => ℝ)).Equivalent X X') ∧
    -- 3. `dim 𝒟_i = |X_i(Ω)| - |Y_i(Ω)|`
    (∀ (X : Representation Ω E) (i : ℕ), X.ObservationFactors i (obs i) →
      (Module.finrank ℝ (X.fullRemainder i (obs i)) : ℤ) =
        Nat.card (X.reached i) - Nat.card (Set.range (obs i))) ∧
    -- 4. `dim ℰ_i = dim M_i - dim (M_i ∩ B_i)`
    (∀ (X : Representation Ω E) (i : ℕ), X.ObservationFactors i (obs i) →
      (Module.finrank ℝ (X.affineRemainder i (obs i)) : ℤ) =
        Module.finrank ℝ (X.affineReadings i) -
          Module.finrank ℝ ↥(X.affineReadings i ⊓ (observationAlgebra (obs i)).toSubmodule)) ∧
    -- 5. the three conditions `ℰ_i ≠ 0`, `𝒟_i ≠ 0` and "`Y_i` identifies two texts with different
    -- states `X_i`" are equivalent
    (∀ (X : Representation Ω E) (i : ℕ), X.ObservationFactors i (obs i) →
      (X.affineRemainder i (obs i) ≠ ⊥ ↔ X.fullRemainder i (obs i) ≠ ⊥) ∧
      (X.fullRemainder i (obs i) ≠ ⊥ ↔
        ∃ ω ω', obs i ω = obs i ω' ∧ X.prefixMap i ω ≠ X.prefixMap i ω')) :=
  ⟨fun X X' hX hX' => item1_293 obs X X' hX hX',
    ⟨fun X X' h i => item2_293 obs X X' h i, counterexample_293⟩,
    fun X i h => finrank_fullRemainder X i (obs i) h,
    fun X i _ => finrank_affineRemainder X i (obs i),
    fun X i _ => item5_293 X i (obs i)⟩

/-- Proposition 294. The contrast operator `Δ_Y` of a choice `o` of the supports of the equality
classes of the observation `Y_i`, for a finite set `Ω` of texts. -/
theorem contrast_operator {Ω : Type u} [Fintype Ω] {n : ℕ} {E : Fin n → Type v}
    [∀ j, AddCommGroup (E j)] [∀ j, Module ℝ (E j)] [∀ j, FiniteDimensional ℝ (E j)]
    {Y : Type w} (X : Representation Ω E) (i : ℕ) (obs : Ω → Y)
    (hX : X.ObservationFactors i obs) (o : Ω → Ω) (ho : IsClassSupport obs o) :
    -- 1. `ker Δ_Y = B_i`
    LinearMap.ker (P03R.contrastL o) = (observationAlgebra obs).toSubmodule ∧
    -- 2. `𝒟_i ≅ Δ_Y(A_i)`, the isomorphism induced by `Δ_Y`
    (∃ e : X.fullRemainder i obs ≃ₗ[ℝ]
        ↥((X.distinctionAlgebra i).toSubmodule.map (P03R.contrastL o)),
      ∀ (f : Ω → ℝ) (q : X.fullRemainder i obs), f ∈ X.distinctionAlgebra i →
        (q : (Ω → ℝ) ⧸ (observationAlgebra obs).toSubmodule) =
          (observationAlgebra obs).toSubmodule.mkQ f →
        (e q : Ω → ℝ) = P03R.contrastL o f) ∧
    -- 3. `ℰ_i ≅ Δ_Y(M_i)`, the isomorphism induced by `Δ_Y`, and `Δ_Y(M_i) = Δ_Y(L_i)`
    ((∃ e : X.affineRemainder i obs ≃ₗ[ℝ] ↥((X.affineReadings i).map (P03R.contrastL o)),
        ∀ (f : Ω → ℝ) (q : X.affineRemainder i obs),
          f ∈ X.affineReadings i ⊔ (observationAlgebra obs).toSubmodule →
          (q : (Ω → ℝ) ⧸ (observationAlgebra obs).toSubmodule) =
            (observationAlgebra obs).toSubmodule.mkQ f →
          (e q : Ω → ℝ) = P03R.contrastL o f) ∧
      (X.affineReadings i).map (P03R.contrastL o) =
        (X.linearReadings i).map (P03R.contrastL o)) ∧
    -- 4. `dim ℰ_i` is the rank of the contrast matrix (for every basis of the space of the states)
    ∀ (ι : Type) [Fintype ι] (b : Basis ι ℝ (PrefixState E i)),
      Module.finrank ℝ (X.affineRemainder i obs) = (X.contrastMatrix i b o).rank := by
  refine ⟨ker_contrast obs o ho, contrast_item2 X i obs o ho,
    ⟨contrast_item3 X i obs o ho, affine_map_contrast X i o⟩, fun ι _ b => ?_⟩
  obtain ⟨e, _⟩ := contrast_item3 X i obs o ho
  rw [← rank_contrast X i b o, ← affine_map_contrast X i o]
  exact e.finrank_eq

/-- Corollary 295. Limit of a broad bijective comparison, for the representations `X` and `X'` of one
family `Ω` of labeled texts at the boundary `B` of the computation and at the boundary of a second
instance `I'` with external data `e'` (`{B with I := I', external := e'}`), under prefix consistency of
the steps and of the input map (`Division.InputPrefixConsistent`), and when both representations are
injective on the prefixes. -/
theorem broad_comparison_limit {σ : ArchitectureProfile} (B : Boundary σ)
    (I' : ArchitectureInstance σ) (e' : σ.Ext) (Ω : B.TextFamily)
    (hΩ' : ∀ a ∈ Ω.texts, σ.Admissible a ({B with I := I', external := e'} : Boundary σ).params)
    (hstep : PrefixConsistentSteps (E := fun ℓ _ => B.D.LiveSpace ℓ) σ.maxLength B.D.numSteps
      (fun ℓ n => B.D.stepDomain n ℓ) (fun ℓ n => B.D.step n ℓ))
    (hinput : Division.InputPrefixConsistent B.D)
    (X X' : Representation Ω.Label (fun _ : Fin B.n => B.PositionSpace))
    (hX : X = B.representation Ω)
    (hX' : X' = ({B with I := I', external := e'} : Boundary σ).representation
      ⟨Ω.texts, Ω.nonempty, hΩ'⟩)
    (hinj : ∀ i ≤ B.n, ∀ ω ω' : Ω.Label, X.prefixMap i ω = X.prefixMap i ω' →
      textPrefix i ω.1 = textPrefix i ω'.1)
    (hinj' : ∀ i ≤ B.n, ∀ ω ω' : Ω.Label, X'.prefixMap i ω = X'.prefixMap i ω' →
      textPrefix i ω.1 = textPrefix i ω'.1) :
    -- 1. `K_i = K'_i` is the equality of the prefixes of length `i`
    (∀ i ≤ B.n,
      X.distinguishability i = {p | textPrefix i p.1.1 = textPrefix i p.2.1} ∧
      X'.distinguishability i = {p | textPrefix i p.1.1 = textPrefix i p.2.1}) ∧
    -- 2. the bijective comparison of the reached states does not separate `X` and `X'`: one family
    -- of bijections aligns them and carries every pair of corresponding readers to each other ...
    (∃ t : (reachedBijections Ω.Label (fun _ : Fin B.n => B.PositionSpace)).Transformation,
      (reachedBijections Ω.Label (fun _ : Fin B.n => B.PositionSpace)).admissible t X X' ∧
      (reachedBijections Ω.Label (fun _ : Fin B.n => B.PositionSpace)).aligns t X X' ∧
      ∀ i ≤ B.n, ∀ (Y : Type) (r : X.Reader i Y) (r' : X'.Reader i Y),
        r.observable = r'.observable →
          ∀ (s : X.reached i) (hs : t i s.1 ∈ X'.reached i), r'.read ⟨t i s.1, hs⟩ = r.read s) ∧
    -- 2. ... and the remainders of a common external observation coincide; their dimension is the
    -- number of the different prefixes minus `|Y_i(Ω)|`, positive if `Y_i` identifies two texts with
    -- different prefixes
    (∀ (Y : Type) (obs : ℕ → Ω.Label → Y), (∀ i ≤ B.n, X.ObservationFactors i (obs i)) →
      ∀ i ≤ B.n, X.fullRemainder i (obs i) = X'.fullRemainder i (obs i) ∧
        (Module.finrank ℝ (X.fullRemainder i (obs i)) : ℤ) =
          Nat.card (Set.range (fun ω : Ω.Label => textPrefix i ω.1)) -
            Nat.card (Set.range (obs i)) ∧
        ((∃ ω ω' : Ω.Label, obs i ω = obs i ω' ∧ textPrefix i ω.1 ≠ textPrefix i ω'.1) →
          0 < Module.finrank ℝ (X.fullRemainder i (obs i)))) ∧
    -- 3. if `M_i` and `M'_i` are the spaces of all the functions of the prefix of length `i`, one
    -- invertible causal affine map aligns the representations
    ((∀ i : Fin B.n,
        X.affineReadings (i.val + 1) = P03.fiberSpace (fun ω : Ω.Label => textPrefix (i.val + 1) ω.1) ∧
        X'.affineReadings (i.val + 1) = P03.fiberSpace (fun ω : Ω.Label => textPrefix (i.val + 1) ω.1)) →
      (affineRecodings Ω.Label (fun _ : Fin B.n => B.PositionSpace)).Equivalent X X') := by
  subst hX hX'
  have hK : ∀ i ≤ B.n,
      (B.representation Ω).distinguishability i =
        {p | textPrefix i p.1.1 = textPrefix i p.2.1} ∧
      (({B with I := I', external := e'} : Boundary σ).representation
          ⟨Ω.texts, Ω.nonempty, hΩ'⟩).distinguishability i =
        {p | textPrefix i p.1.1 = textPrefix i p.2.1} := fun i hi =>
    ⟨distinguishability_eq_prefix B hstep hinput Ω hinj i hi,
      distinguishability_eq_prefix ({B with I := I', external := e'} : Boundary σ) hstep hinput
        ⟨Ω.texts, Ω.nonempty, hΩ'⟩ hinj' i hi⟩
  have hequiv : (reachedBijections Ω.Label (fun _ : Fin B.n => B.PositionSpace)).Equivalent
      (B.representation Ω)
      (({B with I := I', external := e'} : Boundary σ).representation
        ⟨Ω.texts, Ω.nonempty, hΩ'⟩) :=
    (reached_bijections_complete (Ω := Ω.Label)
      (E := fun _ : Fin B.n => B.PositionSpace)).1.2 _ _ (funext fun i => by
        have := hK (i.val + 1) (Nat.succ_le_of_lt i.2)
        exact this.1.trans this.2.symm)
  refine ⟨hK, ?_, ?_, ?_⟩
  · obtain ⟨t, ht1, ht2⟩ := hequiv
    refine ⟨t, ht1, ht2, ?_⟩
    intro i hi Y r r' hrr s hs
    obtain ⟨ω, hω⟩ := s.2
    have e1 : r.read s = r.observable ω := by
      unfold Representation.Reader.observable
      exact congrArg r.read (Subtype.ext hω.symm)
    have e2 : r'.read ⟨t i s.1, hs⟩ = r'.observable ω := by
      unfold Representation.Reader.observable
      refine congrArg r'.read (Subtype.ext ?_)
      show t i s.1 = _
      rw [← hω]
      exact ht2 i hi ω
    rw [e1, e2, hrr]
  · intro Y obs hfac i hi
    have hfac' : (({B with I := I', external := e'} : Boundary σ).representation
        ⟨Ω.texts, Ω.nonempty, hΩ'⟩).ObservationFactors i (obs i) := by
      intro ω ω' h
      have hp := hinj' i hi ω ω' h
      have hmem : (ω, ω') ∈ (B.representation Ω).distinguishability i := by
        rw [(hK i hi).1]
        exact hp
      exact hfac i hi ω ω' hmem
    have hA : (B.representation Ω).distinctionAlgebra i =
        (({B with I := I', external := e'} : Boundary σ).representation
          ⟨Ω.texts, Ω.nonempty, hΩ'⟩).distinctionAlgebra i :=
      (distinctionAlgebra_eq_iff _ _ i).2 (by rw [(hK i hi).1, (hK i hi).2])
    have hfin := finrank_fullRemainder (B.representation Ω) i (obs i) (hfac i hi)
    have hc : Nat.card ((B.representation Ω).reached i) =
        Nat.card (Set.range (fun ω : Ω.Label => textPrefix i ω.1)) := by
      have h1 := P03.fiberSpace_finrank ((B.representation Ω).prefixMap i)
      have h2 := P03.fiberSpace_finrank (fun ω : Ω.Label => textPrefix i ω.1)
      have h3 : P03.fiberSpace ((B.representation Ω).prefixMap i) =
          P03.fiberSpace (fun ω : Ω.Label => textPrefix i ω.1) :=
        (P03.fiber_eq_iff _ _).2 fun a b => by
          have := Set.ext_iff.1 (hK i hi).1 (a, b)
          exact this
      rw [h3] at h1
      exact h1.symm.trans h2
    refine ⟨(fullRemainder_eq_iff _ _ i (obs i) (hfac i hi) hfac').2 hA, ?_, ?_⟩
    · rw [hfin, hc]
    · rintro ⟨ω, ω', hobs, hne⟩
      have hne' : (B.representation Ω).prefixMap i ω ≠ (B.representation Ω).prefixMap i ω' :=
        fun h => hne (hinj i hi ω ω' h)
      have hnb : (B.representation Ω).fullRemainder i (obs i) ≠ ⊥ :=
        ((item5_293 (B.representation Ω) i (obs i)).2).2 ⟨ω, ω', hobs, hne'⟩
      exact Nat.pos_of_ne_zero fun h => hnb (Submodule.finrank_eq_zero.1 h)
  · intro h
    exact ((flags_complete (Ω := Ω.Label) (E := fun _ : Fin B.n => B.PositionSpace)).2).2 _ _
      (funext fun i => by
        show (B.representation Ω).affineReadings (i.val + 1) = _
        exact (h i).1.trans (h i).2.symm)

/-- Theorem 296. Irreversible local collision and equality of the external function. The chain of
two steps of one type (the same state space `Fin n → E` of the sequences of `n` positions) has a
parameter `pA` for which the steps are `F` and `I` and a parameter `pB` for which they are `I` and
`F`; the boundary after the first step is the sequence of states of the positions, with no separate
copy of the original state. The domains of the steps are the whole space. -/
theorem irreversible_collision {E : Type v} [AddCommGroup E] [Module ℝ E] {Y : Type w} {P : Type}
    {n : ℕ} (step : A01.ParamStep (fun _ : ℕ => Fin n → E) P) (pA pB : P) (F : E → E)
    (hA0 : ∀ x, step 0 (x, pA) = fun j => F (x j)) (hA1 : ∀ x, step 1 (x, pA) = x)
    (hB0 : ∀ x, step 0 (x, pB) = x) (hB1 : ∀ x, step 1 (x, pB) = fun j => F (x j))
    (a b c : E) (habc : AffineIndependent ℝ ![a, b, c])
    (ha : F a = a) (hb : F b = a) (hc : F c = c) (ρ : E → Y) (hρ : ρ a ≠ ρ c) :
    -- 1. the sequences of steps `(F, I)` and `(I, F)` have one external function
    (∀ x : Fin n → E,
      (A01.runOn step 2 (x, pA)).1 = (A01.runOn step 2 (x, pB)).1 ∧
      (fun j => ρ ((A01.runOn step 2 (x, pA)).1 j)) = fun j => ρ ((A01.runOn step 2 (x, pB)).1 j)) ∧
    -- 2. the intermediate states on the texts with `a, b` are not aligned by an invertible recoding
    ∀ ω ω' : Fin n → E, ω ≠ ω' →
      (∀ j, ω j = ω' j ∨ (ω j = a ∧ ω' j = b) ∨ (ω j = b ∧ ω' j = a)) →
      ¬ ∃ C : (Fin n → E) ≃ (Fin n → E),
        C ((A01.runOn step 1 (ω, pA)).1) = (A01.runOn step 1 (ω, pB)).1 ∧
        C ((A01.runOn step 1 (ω', pA)).1) = (A01.runOn step 1 (ω', pB)).1 := by
  have r2 : ∀ (z : Fin n → E) (p : P),
      (A01.runOn step 2 (z, p)).1 = step 1 (step 0 (z, p), p) := fun z p => rfl
  refine ⟨fun x => ?_, ?_⟩
  · have hA : (A01.runOn step 2 (x, pA)).1 = fun j => F (x j) := by
      rw [r2, hA0, hA1]
    have hB : (A01.runOn step 2 (x, pB)).1 = fun j => F (x j) := by
      rw [r2, hB0, hB1]
    rw [hA, hB]
    exact ⟨rfl, rfl⟩
  · rintro ω ω' hne hpos ⟨C, h1, h2⟩
    have e1 : (A01.runOn step 1 (ω, pA)).1 = fun j => F (ω j) := hA0 ω
    have e1' : (A01.runOn step 1 (ω', pA)).1 = fun j => F (ω' j) := hA0 ω'
    have e2 : (A01.runOn step 1 (ω, pB)).1 = ω := hB0 ω
    have e2' : (A01.runOn step 1 (ω', pB)).1 = ω' := hB0 ω'
    rw [e1, e2] at h1
    rw [e1', e2'] at h2
    have hFF : (fun j => F (ω j)) = fun j => F (ω' j) := by
      funext j
      rcases hpos j with h | ⟨h3, h4⟩ | ⟨h3, h4⟩
      · rw [h]
      · rw [h3, h4, ha, hb]
      · rw [h3, h4, ha, hb]
    exact hne (h1.symm.trans ((congrArg C hFF).trans h2))

/-- Corollary 297. Linear-exponential gap. Item 1 holds for every representation with spaces of the
positions of finite dimension; item 2 is the model B of Theorem 296 (the texts over `a, b, c` of the
length `n`, the first step the identity, the external observation of the positional readings of the
prefix): `dim 𝒟_i = 3^i - 2^i`, `dim ℰ_i = i` for `i ≤ n`, their ratio is `i / (3^i - 2^i)`, and the
ratio tends to `0`. -/
theorem linear_exponential_gap :
    -- 1. `dim ℰ_i ≤ ∑_{j ≤ i} dim E_j`
    (∀ {Ω : Type u} {n : ℕ} {E : Fin n → Type v} [∀ j, AddCommGroup (E j)]
      [∀ j, Module ℝ (E j)] [∀ j, FiniteDimensional ℝ (E j)] {Y : Type w}
      (X : Representation Ω E) (i : ℕ) (obs : Ω → Y),
      Module.finrank ℝ (X.affineRemainder i obs) ≤
        ∑ j : {j : Fin n // j.val < i}, Module.finrank ℝ (E j.1)) ∧
    -- 2. model B: the dimensions and the limit of the ratio
    ((∀ {E : Type v} [AddCommGroup E] [Module ℝ E] {Y : Type w} {P : Type} {n : ℕ}
      (step : A01.ParamStep (fun _ : ℕ => Fin n → E) P) (pB : P) (F : E → E)
      (hB0 : ∀ x, step 0 (x, pB) = x) (hB1 : ∀ x, step 1 (x, pB) = fun j => F (x j))
      (a b c : E) (habc : AffineIndependent ℝ ![a, b, c])
      (ha : F a = a) (hb : F b = a) (hc : F c = c) (ρ : E → Y) (hρ : ρ a ≠ ρ c) (i : ℕ), i ≤ n →
      Module.finrank ℝ ((intermediateStates step pB ![a, b, c]).fullRemainder i
          (positionalReadings ρ step pB ![a, b, c] i)) = 3 ^ i - 2 ^ i ∧
      Module.finrank ℝ ((intermediateStates step pB ![a, b, c]).affineRemainder i
          (positionalReadings ρ step pB ![a, b, c] i)) = i ∧
      (Module.finrank ℝ ((intermediateStates step pB ![a, b, c]).affineRemainder i
          (positionalReadings ρ step pB ![a, b, c] i)) : ℝ) /
        Module.finrank ℝ ((intermediateStates step pB ![a, b, c]).fullRemainder i
          (positionalReadings ρ step pB ![a, b, c] i)) = (i : ℝ) / ((3 : ℝ) ^ i - 2 ^ i)) ∧
      Filter.Tendsto (fun i : ℕ => (i : ℝ) / ((3 : ℝ) ^ i - 2 ^ i)) Filter.atTop (nhds 0)) := by
  refine ⟨?_, ?_⟩
  · intro Ω n E _ _ _ Y X i obs
    exact finrank_affineRemainder_le X i obs
  · refine ⟨?_, tendsto_ratio⟩
    intro E _ _ Y P n step pB F hB0 hB1 a b c habc ha hb hc ρ hρ i hi
    have hrep : intermediateStates step pB ![a, b, c] = modelBRep ![a, b, c] n := by
      have : ∀ (j : Fin n) (ω : Fin n → Fin 3),
          (A01.runOn step 1 (collisionText ![a, b, c] ω, pB)).1 j = ![a, b, c] (ω j) := by
        intro j ω
        have e : (A01.runOn step 1 (collisionText ![a, b, c] ω, pB)).1 =
            collisionText ![a, b, c] ω := hB0 _
        rw [e]
        rfl
      show Representation.mk _ = Representation.mk _
      congr 1
      funext j ω
      exact this j ω
    have hobs : positionalReadings ρ step pB ![a, b, c] i =
        modelBObs ![ρ a, ρ a, ρ c] n i := by
      funext ω j
      have e : (A01.runOn step 2 (collisionText ![a, b, c] ω, pB)).1 =
          fun k => F (collisionText ![a, b, c] ω k) := by
        show step 1 (step 0 (collisionText ![a, b, c] ω, pB), pB) = _
        rw [hB0, hB1]
      show ρ ((A01.runOn step 2 (collisionText ![a, b, c] ω, pB)).1 j.1) =
        ![ρ a, ρ a, ρ c] (ω j.1)
      rw [e]
      show ρ (F (![a, b, c] (ω j.1))) = _
      generalize ω j.1 = k
      fin_cases k <;> simp [ha, hb, hc]
    have hg02 : (![ρ a, ρ a, ρ c] : Fin 3 → Y) 0 ≠ ![ρ a, ρ a, ρ c] 2 := by
      simpa using hρ
    have hD := modelB_full a b c habc ![ρ a, ρ a, ρ c] rfl hg02 n i hi
    have hE := modelB_affine a b c habc ![ρ a, ρ a, ρ c] rfl hg02 n i hi
    rw [hrep, hobs]
    refine ⟨hD, hE, ?_⟩
    have h2 : 2 ^ i ≤ 3 ^ i := Nat.pow_le_pow_left (by norm_num) i
    rw [hE, hD, Nat.cast_sub h2]
    push_cast
    rfl

end

end LTIntRelease.LTInt.Ch3
