/- Chapter 2, Section 2.6 of the paper: "Equivalence, Distinguishability, and Admissibility of
Substitution". Definitions 134, 136; Theorems 137, 138, 139. -/
import LTIntRelease.Chapter02.Section06.Lemmas

namespace LTIntRelease.LTInt.Ch2
open P01
noncomputable section
universe u v w t z

variable {Q : Type u} {C : Q → Type v} {Y : Q → Type t}

/-! ### Definition 134. Contextual equivalence -/

/- Definition 134: the context of the paper (`ClosedExpr`, `HoleExpr`, `HoleExpr.eval`, the strict
totalization `strictArgs`) and the contextual equivalence `ContextualEquiv` in
`Section06/Definitions.lean`. By `contextualEquiv_iff` in `Section06/Lemmas.lean` (the content of
Remark 142) it is `P01.ContextEquiv` (contexts `P01.IsContext`, setoid `P01.contextEquiv_setoid`) in
`Chapter02/Core/Observation.lean`, which the statements below use. -/

/-! ### Definition 136. Strong congruence -/

/- Definition 136: `P01.StrongCongruence` in `Chapter02/Core/Observation.lean` and
`ContainedInKernel` in `Section06/Definitions.lean`. -/

/-! ### Theorem 137. Greatest strong observational congruence -/

/-- Theorem 137. The contextual equivalences `≈_q` are equivalences, they are preserved by every
constructor together with definedness, they form the greatest strong congruence contained in the
kernels of the observations, and the observations and the partial operations are well defined on
the classes. -/
theorem greatest_strong_observational_congruence (S : Signature.{u, v, w} Q C)
    (O : ∀ q, C q → Y q) :
    -- 1. the relations `≈_q` are equivalences
    (∀ q, Equivalence (fun a b : C q => ContextEquiv S O q (some a) (some b))) ∧
    -- 2. equivalent arguments give results that are both undefined or both defined and equivalent
    (∀ {q : Q} (f : S.Op q) (a b : ∀ i, C (S.arg f i)),
      (∀ i, ContextEquiv S O _ (some (a i)) (some (b i))) →
      LiftRel (fun x y : C q => ContextEquiv S O q (some x) (some y)) (S.run f a) (S.run f b)) ∧
    -- 3. `(≈_q)_q` is the greatest strong congruence contained in the kernels of the observations
    (StrongCongruence S (fun q a b => ContextEquiv S O q (some a) (some b)) ∧
      ContainedInKernel O (fun q a b => ContextEquiv S O q (some a) (some b)) ∧
      ∀ θ : ∀ q, C q → C q → Prop, StrongCongruence S θ → ContainedInKernel O θ →
        ∀ q (a b : C q), θ q a b → ContextEquiv S O q (some a) (some b)) ∧
    -- 4. the observations and the partial operations are well defined on the classes
    ((∀ q (a : C q), classObs S O q (classOf S O q a) = O q a) ∧
      ∀ {q : Q} (f : S.Op q) (a : ∀ i, C (S.arg f i)),
        classOp S O f (fun i => classOf S O _ (a i)) = (S.run f a).map (classOf S O q)) := by
  refine ⟨fun q => (contextEquiv_setoid S O q).iseqv,
    fun f a b h => liftRel_run S O f a b h, ⟨⟨fun q => (contextEquiv_setoid S O q).iseqv,
      fun q f a b h => liftRel_run S O f a b h⟩, contextEquiv_containedInKernel S O,
      fun θ hθ hk q a b hab => contextEquiv_greatest S O θ hθ hk hab⟩,
    classObs_classOf S O, fun f a => classOp_classOf S O f a⟩

/-! ### Theorem 138. Universal property of a sufficient abstraction -/

/-- Theorem 138. Let `h : C q → H` be a representation. 1. All contextual observations are
determined by `h` if and only if `ker h ⊆ ≈_q`. 2. This inclusion is equivalent to the existence
of a map `g` from the image of `h` to the classes with `π_q = g ∘ h`; such a map is unique. 3. If
`C q` is finite and the observations are determined by `h`, then `h` takes at least as many values
as there are classes. -/
theorem universal_property_sufficient_abstraction (S : Signature.{u, v, w} Q C)
    (O : ∀ q, C q → Y q) {q : Q} {H : Type z} (h : C q → H) :
    -- 1. the observations are determined by `h` iff `ker h ⊆ ≈_q`
    (ObservationsDetermined S O h ↔
      ∀ a b, h a = h b → ContextEquiv S O q (some a) (some b)) ∧
    -- 2. the inclusion is equivalent to the existence of `g` with `π_q = g ∘ h` ...
    ((∀ a b, h a = h b → ContextEquiv S O q (some a) (some b)) ↔
      ∃ g : Set.range h → Quotient (contextEquiv_setoid S O q),
        ∀ a, g ⟨h a, ⟨a, rfl⟩⟩ = classOf S O q a) ∧
    --    ... and such a map is unique
    (∀ g g' : Set.range h → Quotient (contextEquiv_setoid S O q),
      (∀ a, g ⟨h a, ⟨a, rfl⟩⟩ = classOf S O q a) →
      (∀ a, g' ⟨h a, ⟨a, rfl⟩⟩ = classOf S O q a) → g = g') ∧
    -- 3. a finite carrier needs at least `|C_q/≈_q|` values of the representation
    (Finite (C q) → ObservationsDetermined S O h →
      Nat.card (Quotient (contextEquiv_setoid S O q)) ≤ Nat.card (Set.range h)) := by
  refine ⟨determined_iff_kernel S O h, ⟨factor_of_kernel S O h, fun ⟨g, hg⟩ =>
    kernel_of_factor S O h g hg⟩, fun g g' hg hg' => factor_unique S O h g g' hg hg', ?_⟩
  intro hfin hd
  obtain ⟨g, hg⟩ := factor_of_kernel S O h ((determined_iff_kernel S O h).mp hd)
  haveI : Finite (Set.range h) := Set.finite_range h
  exact Nat.card_le_card_of_surjective g (factor_surjective S O h g hg)

/-! ### Theorem 139. Refinement of observations -/

/-- Theorem 139. Let `O₁` be componentwise a function of `O₂` (on the same algebra, with the same
strict totalization and contexts). 1. `≈₂ ⊆ ≈₁`. 2. The map `[a]₂ ↦ [a]₁` is well defined,
surjective, and preserves the operations (induced as in Theorem 137) and their definedness. -/
theorem refinement_of_observations {Y₁ Y₂ : Q → Type t} (S : Signature.{u, v, w} Q C)
    (O₁ : ∀ q, C q → Y₁ q) (O₂ : ∀ q, C q → Y₂ q) (g : ∀ q, Y₂ q → Y₁ q)
    (hg : ∀ q a, O₁ q a = g q (O₂ q a)) :
    -- 1. `≈₂ ⊆ ≈₁`
    (∀ q (a b : C q), ContextEquiv S O₂ q (some a) (some b) →
      ContextEquiv S O₁ q (some a) (some b)) ∧
    -- 2. the map `[a]₂ ↦ [a]₁` is well defined ...
    ∃ φ : ∀ q, Quotient (contextEquiv_setoid S O₂ q) → Quotient (contextEquiv_setoid S O₁ q),
      (∀ q (a : C q), φ q (classOf S O₂ q a) = classOf S O₁ q a) ∧
      -- ... surjective ...
      (∀ q, Function.Surjective (φ q)) ∧
      -- ... and preserves the operations and their definedness
      ∀ {q : Q} (f : S.Op q) (s : ∀ i, Quotient (contextEquiv_setoid S O₂ (S.arg f i))),
        (classOp S O₂ f s).map (φ q) = classOp S O₁ f (fun i => φ _ (s i)) := by
  have hO : O₁ = fun q x => g q (O₂ q x) := by
    funext q a
    exact hg q a
  subst hO
  have h1 : ∀ q (a b : C q), ContextEquiv S O₂ q (some a) (some b) →
      ContextEquiv S (fun q x => g q (O₂ q x)) q (some a) (some b) :=
    fun q a b h => finer_context_equiv S O₂ g h
  refine ⟨h1, fun q => observationFactor S O₂ g q, fun q a => rfl,
    fun q => observation_factor_surjective S O₂ g q, ?_⟩
  intro q f s
  show (classOp S O₂ f s).map (observationFactor S O₂ g q) =
    classOp S (fun q x => g q (O₂ q x)) f (fun i => observationFactor S O₂ g _ (s i))
  have hs : ∀ i, observationFactor S O₂ g _ (s i) =
      classOf S (fun q x => g q (O₂ q x)) _ (s i).out := by
    intro i
    conv_lhs => rw [← Quotient.out_eq (s i)]
    rfl
  have hw : classOp S (fun q x => g q (O₂ q x)) f
      (fun i => observationFactor S O₂ g _ (s i)) =
      (S.run f (fun i => (s i).out)).map (classOf S (fun q x => g q (O₂ q x)) q) := by
    have := classOp_classOf S (fun q x => g q (O₂ q x)) f (fun i => (s i).out)
    rw [← this]
    congr 1
    funext i
    exact hs i
  rw [hw]
  unfold classOp
  cases S.run f (fun i => (s i).out) <;> rfl

end

end LTIntRelease.LTInt.Ch2
