/- Chapter 5, Section 5.4 of the paper: "Which differences the boundary must transmit".
Theorem 476 `merging_obstruction`, Corollary 477 `recoverable_classes`, Theorem 480 `port_sets`,
Proposition 481 `computational_contexts`. The definitions are in `Section04/Definitions.lean`. -/
import LTIntRelease.Chapter04.Section07
import LTIntRelease.Chapter05.Section04.Lemmas

namespace LTIntRelease.LTInt.Ch5
open Finset P04 P01
noncomputable section
universe u v w t x y

/-! ### Theorem 476. Obstruction to merging -/

/- Definition 475: `mergingCost` in `Section04/Definitions.lean`. -/

open Classical in
/-- Theorem 476. Obstruction to merging. `Ω` is a finite probability space with the prefix `X`, the
continuation `Y`, the context `C ≡ c₀` and the complete state `Z = f ∘ X`; `q z c₀` is the prediction
from the state `z`; `g` is a hierarchy of observations `C_j = g j (Y)`, and `j ∈ {1, …, m}`. The
masses of the prefixes are `a = P(X = x)` and `b = P(X = x')`, `p` and `p'` are the true laws of the
observation `C_j` after `x` and `x'`, `J = mergingCost a b p p'`, and the actual law of the
observation at the state `z` is the image of the prediction `q z c₀` under `g j`. In item 3 the
domain under consideration is the set `D` of states. -/
theorem merging_obstruction {Ω ξ γ η ζ B : Type*} [Fintype Ω] [Fintype η] [Fintype B]
    [NormedAddCommGroup ζ] [NormedSpace ℝ ζ]
    (μ : FiniteLaw Ω) (X : Ω → ξ) (C : Ω → γ) (Y : Ω → η) (Z : Ω → ζ) (q : ζ → γ → η → ℝ)
    (c₀ : γ) (f : ξ → ζ) (m : ℕ) (g : ℕ → η → B)
    (hC : ∀ ω, C ω = c₀) (hZ : ∀ ω, Z ω = f (X ω)) (hg : IsObservationHierarchy m g)
    (hadm : AdmissiblePrediction μ X C Y Z q) {j : ℕ} (hj : j ∈ Finset.Icc 1 m)
    (x x' : ξ) (hx : 0 < μ.prob X x) (hx' : 0 < μ.prob X x') (hne : x ≠ x') :
    -- 1. for a common prediction `Δ ≥ ∑_{i ≤ j} Δ_i ≥ J_j(x, x')`
    (pushLaw (g j) (q (f x) c₀) = pushLaw (g j) (q (f x') c₀) →
      excessLoss μ X C Y Z q ≥ ∑ i ∈ Icc 1 j, levelExcess μ X Y Z (fun z => q z c₀) g i ∧
      ∑ i ∈ Icc 1 j, levelExcess μ X Y Z (fun z => q z c₀) g i ≥
        mergingCost (μ.prob X x) (μ.prob X x')
          (fun o => μ.condProb (fun ω => g j (Y ω)) X o x)
          (fun o => μ.condProb (fun ω => g j (Y ω)) X o x')) ∧
    -- 2. if `Δ < J_j(x, x')`, the prefixes receive different complete states
    (excessLoss μ X C Y Z q <
        mergingCost (μ.prob X x) (μ.prob X x')
          (fun o => μ.condProb (fun ω => g j (Y ω)) X o x)
          (fun o => μ.condProb (fun ω => g j (Y ω)) X o x') →
      f x ≠ f x') ∧
    -- 3. a Lipschitz bound of the logarithms on the domain `D` gives a lower bound of the distance
    -- of the states
    (∀ (D : Set ζ), f x ∈ D → f x' ∈ D →
      (∀ z ∈ D, ∀ y, 0 < pushLaw (g j) (q z c₀) (g j y)) →
      ∀ Λ : ℝ, 0 < Λ →
      (∀ z ∈ D, ∀ z' ∈ D, ∀ y, |Real.log (pushLaw (g j) (q z c₀) (g j y)) -
          Real.log (pushLaw (g j) (q z' c₀) (g j y))| ≤ Λ * ‖z - z'‖) →
      max 0 (mergingCost (μ.prob X x) (μ.prob X x')
          (fun o => μ.condProb (fun ω => g j (Y ω)) X o x)
          (fun o => μ.condProb (fun ω => g j (Y ω)) X o x') -
          excessLoss μ X C Y Z q) / (min (μ.prob X x) (μ.prob X x') * Λ) ≤ ‖f x - f x'‖) := by
  have hjm : j ≤ m := (Finset.mem_Icc.1 hj).2
  have hprice := pair_price_le μ X C Y Z q c₀ f m g hC hZ hg hadm hjm x x' hne
  have hlev := levels_le_excess μ X C Y Z q c₀ f m g hC hZ hg hadm hjm
  obtain ⟨r0, r1, r2⟩ := attained_reading (j := j) μ X C Y Z q c₀ f g hC hZ hadm x hx
  obtain ⟨r0', r1', r2'⟩ := attained_reading (j := j) μ X C Y Z q c₀ f g hC hZ hadm x' hx'
  have p0 : ∀ z o, 0 ≤ μ.condProb (fun ω => g j (Y ω)) X o z := fun z o => μ.condProb_nonneg _ _ _ _
  have p1 : ∑ o, μ.condProb (fun ω => g j (Y ω)) X o x = 1 := μ.sum_condProb _ X x hx
  have p1' : ∑ o, μ.condProb (fun ω => g j (Y ω)) X o x' = 1 := μ.sum_condProb _ X x' hx'
  have h1 : pushLaw (g j) (q (f x) c₀) = pushLaw (g j) (q (f x') c₀) →
      mergingCost (μ.prob X x) (μ.prob X x') (fun o => μ.condProb (fun ω => g j (Y ω)) X o x)
          (fun o => μ.condProb (fun ω => g j (Y ω)) X o x') ≤
        ∑ i ∈ Icc 1 j, levelExcess μ X Y Z (fun z => q z c₀) g i := by
    intro he
    refine le_trans (mergingCost_le _ _ hx hx' _ _ (pushLaw (g j) (q (f x) c₀)) (p0 x) (p0 x') r0
      p1 p1' r1 r2 fun o ho => ?_) ?_
    · rw [he]
      exact r2' o ho
    · rw [← he] at hprice
      exact hprice
  refine ⟨fun he => ⟨hlev, h1 he⟩, fun hlt he => ?_, ?_⟩
  · have := h1 (by rw [he])
    linarith
  · intro D hxD hx'D hDpos Λ hΛ hL
    -- every value of the observation of positive mass is attained
    have hval : ∀ z, 0 < μ.prob X z → ∀ o, 0 < μ.condProb (fun ω => g j (Y ω)) X o z →
        ∃ y, g j y = o := by
      intro z hz o ho
      have h2 := mul_pos ho hz
      rw [μ.condProb_mul_prob] at h2
      obtain ⟨ω, e, -⟩ := μ.exists_mass_pos _ _ h2
      exact ⟨Y ω, (Prod.mk.inj e).1⟩
    have hd : ∀ z ∈ D, ∀ z' ∈ D, ∀ t, 0 < μ.prob X t → ∀ o,
        0 < μ.condProb (fun ω => g j (Y ω)) X o t →
          |Real.log (pushLaw (g j) (q z c₀) o) - Real.log (pushLaw (g j) (q z' c₀) o)| ≤
            Λ * ‖z - z'‖ := by
      intro z hz z' hz' t ht o ho
      obtain ⟨y, rfl⟩ := hval t ht o ho
      exact hL z hz z' hz' y
    have hpos : ∀ z ∈ D, ∀ t, 0 < μ.prob X t → ∀ o,
        0 < μ.condProb (fun ω => g j (Y ω)) X o t → 0 < pushLaw (g j) (q z c₀) o := by
      intro z hz t ht o ho
      obtain ⟨y, rfl⟩ := hval t ht o ho
      exact hDpos z hz y
    have s1 := finiteKL_shift (fun o => μ.condProb (fun ω => g j (Y ω)) X o x')
      (pushLaw (g j) (q (f x) c₀)) (pushLaw (g j) (q (f x') c₀)) (Λ * ‖f x - f x'‖) (p0 x') p1' r1
      r1' (hpos _ hxD x' hx') r2' (hd _ hxD _ hx'D x' hx')
    have s2 := finiteKL_shift (fun o => μ.condProb (fun ω => g j (Y ω)) X o x)
      (pushLaw (g j) (q (f x') c₀)) (pushLaw (g j) (q (f x) c₀)) (Λ * ‖f x' - f x‖) (p0 x) p1 r1'
      r1 (hpos _ hx'D x hx) r2 (hd _ hx'D _ hxD x hx)
    have m1 := mergingCost_le _ _ hx hx' _ _ (pushLaw (g j) (q (f x) c₀)) (p0 x) (p0 x') r0 p1 p1'
      r1 r2 (hpos _ hxD x' hx')
    have m2 := mergingCost_le _ _ hx hx' _ _ (pushLaw (g j) (q (f x') c₀)) (p0 x) (p0 x') r0' p1
      p1' r1' (hpos _ hx'D x hx) r2'
    rw [norm_sub_rev] at s2
    have t1 := mul_le_mul_of_nonneg_left s1 hx'.le
    have t2 := mul_le_mul_of_nonneg_left s2 hx.le
    rw [mul_add] at t1 t2
    have hn : 0 ≤ Λ * ‖f x - f x'‖ := mul_nonneg hΛ.le (norm_nonneg _)
    rw [div_le_iff₀ (mul_pos (lt_min hx hx') hΛ)]
    refine max_le (by positivity) ?_
    rcases le_total (μ.prob X x) (μ.prob X x') with hle | hle
    · rw [min_eq_left hle]
      linarith
    · rw [min_eq_right hle]
      linarith

/-! ### Corollary 477. Number of recoverable classes -/

/-- Corollary 477. Number of recoverable classes. `I` is the label, `f ∘ I` the required class, `O x`
the set of possible observable responses and `Δ` the excess loss. For every pair of realizations with
different required classes the number `J x x'` satisfies: a common response forces `Δ ≥ J`, and
`Δ < J`. Then the class is recoverable from the response, and the number of the attained classes
does not exceed the number of components of the overlap graph of the responses of the labels. The
set of labels is finite, as the number of components is understood in the paper. -/
theorem recoverable_classes {X A Y H : Type*} [Finite A] (I : X → A) (O : X → Set Y) (f : A → H)
    (J : X → X → ℝ) (Δ : ℝ)
    (hJ₁ : ∀ x x', f (I x) ≠ f (I x') → (O x ∩ O x').Nonempty → J x x' ≤ Δ)
    (hJ₂ : ∀ x x', f (I x) ≠ f (I x') → Δ < J x x') :
    -- 1. the class is recoverable from the response
    P03.Suffix.Reads (P03.Suffix.support I O) f ∧
    -- 2. the number of classes is at most the number of components
    Nat.card (Set.range fun x => f (I x)) ≤
      Nat.card (Ch4.overlapGraph (P03.Suffix.support I O)).ConnectedComponent := by
  have hreads : P03.Suffix.Reads (P03.Suffix.support I O) f :=
    P04.collision_reads I O f J Δ hJ₁ hJ₂
  refine ⟨hreads, ?_⟩
  obtain ⟨g, hg, -⟩ := ((Ch4.extraction I O).1 f).1 hreads
  haveI : Finite (Ch4.overlapGraph (P03.Suffix.support I O)).ConnectedComponent :=
    Finite.of_surjective (Ch4.overlapGraph (P03.Suffix.support I O)).connectedComponentMk
      fun c => by
        induction c using SimpleGraph.ConnectedComponent.ind with
        | _ v => exact ⟨v, rfl⟩
  have hsub : Set.range (fun x => f (I x)) ⊆ Set.range g := by
    rintro _ ⟨x, rfl⟩
    exact ⟨_, hg (I x)⟩
  calc Nat.card (Set.range fun x => f (I x)) ≤ Nat.card (Set.range g) :=
        Nat.card_mono (Set.finite_range g) hsub
    _ ≤ _ := Nat.card_le_card_of_surjective (Set.rangeFactorization g)
        Set.surjective_onto_range

/-! ### Definition 478. Distinguishing ports -/

/- Definition 478: `PortDomain` with `pj`, `qj`, `distinguishing`, `delta` and `excess` in
`Section04/Definitions.lean`. -/

/-! ### Theorem 480. Distinguishing sets of ports -/

/-- Theorem 480. Distinguishing sets of ports. -/
theorem port_sets (D : PortDomain) :
    -- 1. the law `p_j` is determined by the ports `S` exactly when `S` meets `D(a, b)` for every
    -- pair with `δ_j(a, b) > 0`
    (∀ S : Set D.E,
      (∀ a b, (∀ e ∈ S, D.z e a = D.z e b) → D.pj a = D.pj b) ↔
        ∀ a b, 0 < D.delta a b → (S ∩ D.distinguishing a b).Nonempty) ∧
    -- 2. if `q_j` is computed from `S`, the intersection is mandatory for every pair
    -- with `δ_j(a, b)` above the threshold; in particular a single differing port is
    -- necessary
    (∀ S : Set D.E, (∀ a b, (∀ e ∈ S, D.z e a = D.z e b) → D.qj a = D.qj b) →
      ∀ a b,
        Real.sqrt (D.excess / 2 * (1 / D.μ a + 1 / D.μ b)) < D.delta a b →
          (S ∩ D.distinguishing a b).Nonempty ∧
          ∀ e, D.distinguishing a b = {e} → e ∈ S) ∧
    -- 3. recovery of the semantic classes by the threshold `m / 2`
    (∀ (Cx Ou K : Type) [Fintype Cx] [Nonempty Cx] [Fintype Ou] (cls : D.A → K)
      (pc qc : Cx → D.A → Ou → ℝ) (m ε : ℝ),
      (∀ a b, (univ.sup' univ_nonempty fun c => totalVariation (pc c a) (pc c b)) = 0 ↔
        cls a = cls b) →
      IsLeast {r | ∃ a b, 0 < (univ.sup' univ_nonempty fun c => totalVariation (pc c a) (pc c b)) ∧
        r = univ.sup' univ_nonempty fun c => totalVariation (pc c a) (pc c b)} m →
      (∀ c a, totalVariation (pc c a) (qc c a) ≤ ε) → ε < m / 4 →
      ∀ a b, cls a = cls b ↔
        (univ.sup' univ_nonempty fun c => totalVariation (qc c a) (qc c b)) < m / 2) := by
  refine ⟨fun S => ⟨fun h a b hδ => ?_, fun h a b hS => ?_⟩, ?_, ?_⟩
  · -- 1, necessity
    by_contra hne
    have hS : ∀ e ∈ S, D.z e a = D.z e b := fun e he => by
      by_contra hz
      exact hne ⟨e, he, hz⟩
    have h0 : D.delta a b = 0 := (tv_eq_zero_iff _ _).2 (h a b hS)
    exact hδ.ne' h0
  · -- 1, sufficiency
    by_contra hne
    have hpos : 0 < D.delta a b :=
      lt_of_le_of_ne (totalVariation_nonneg _ _) (fun h0 => hne ((tv_eq_zero_iff _ _).1 h0.symm))
    obtain ⟨e, he, hz⟩ := h a b hpos
    exact hz (hS e he)
  · -- 2
    intro S hS a b hthr
    have hab : a ≠ b := by
      rintro rfl
      have h0 : D.delta a a = 0 := (tv_eq_zero_iff _ _).2 rfl
      rw [h0] at hthr
      exact absurd hthr (not_lt.2 (Real.sqrt_nonneg _))
    have hne : (S ∩ D.distinguishing a b).Nonempty := by
      by_contra hne
      have hS' : ∀ e ∈ S, D.z e a = D.z e b := fun e he => by
        by_contra hz
        exact hne ⟨e, he, hz⟩
      have hq : D.qj a = D.qj b := hS a b hS'
      have h0 : totalVariation (D.qj a) (D.qj b) = 0 := (tv_eq_zero_iff _ _).2 hq
      have h1 := tv_triangle (D.pj a) (D.qj a) (D.pj b)
      have h2 := tv_triangle (D.qj a) (D.qj b) (D.pj b)
      have h3 := tv_comm (D.qj b) (D.pj b)
      have h4 := port_error_bound D a b hab
      unfold PortDomain.delta at hthr
      linarith
    refine ⟨hne, fun e he => ?_⟩
    obtain ⟨e', he'S, he'D⟩ := hne
    rw [he] at he'D
    rw [Set.mem_singleton_iff.1 he'D] at he'S
    exact he'S
  · -- 3
    intro Cx Ou K _ _ _ cls pc qc m ε hd hm hε hεm
    exact threshold_recovery cls pc qc m ε hd hm hε hεm

/-! ### Proposition 481. When computational contexts preserve operations -/

/-- Proposition 481. When computational contexts preserve operations. `R` holds the attained
complete states `Z(x)`, the external objects `s(x)` and the standard readers of the permitted
contexts; `hsep` says that the permitted contexts separate the classes of the external factor (the theorem labelled `p01:t06` in the paper).
Item 2 is stated for actual operations `F` on the admissible tuples `adm` that represent the
external operations; the closure of the system of readers under substitution of the operations is
not used in this form, because `hsep` is stated for the permitted contexts themselves. -/
theorem computational_contexts {Q : Type u} {C : Q → Type v} {Y : Q → Type t}
    (S : Signature.{u, v, w} Q C) (O : ∀ q, C q → Y q) (R : ContextReaders.{u, v, w, t, x, y} S O)
    (hsep : ∀ q (a a' : R.X q),
      (∀ t D, D ∈ R.ctx q t → (D (some (R.s q a))).map (O t) = (D (some (R.s q a'))).map (O t)) →
        ContextEquiv S O q (some (R.s q a)) (some (R.s q a'))) :
    -- 1. the factor of the complete states is identified with the external factor
    (∀ q, ∃! e : Set.range (fun a : R.X q => (Quotient.mk (R.readerSetoid q) (R.Z q a))) ≃
        Set.range (fun a : R.X q => (Quotient.mk (contextEquiv_setoid S O q) (R.s q a))),
      ∀ a : R.X q, e ⟨Quotient.mk (R.readerSetoid q) (R.Z q a), a, rfl⟩ =
        ⟨Quotient.mk (contextEquiv_setoid S O q) (R.s q a), a, rfl⟩) ∧
    -- 2. the identification preserves the operations and their definedness
    (∀ (F : ∀ {q : Q} (f : S.Op q), (∀ i, R.St (S.arg f i)) → Option (R.St q))
      (adm : ∀ {q : Q} (f : S.Op q), Set (∀ i, R.St (S.arg f i))),
      -- the actual operations on admissible tuples represent the external operations
      (∀ {q : Q} (f : S.Op q) (a : ∀ i, R.X (S.arg f i)),
        (fun i => R.Z (S.arg f i) (a i)) ∈ adm f →
        ((F f fun i => R.Z (S.arg f i) (a i)).isSome =
          (S.run f fun i => R.s (S.arg f i) (a i)).isSome) ∧
        ∀ z c, (F f fun i => R.Z (S.arg f i) (a i)) = some z →
          (S.run f fun i => R.s (S.arg f i) (a i)) = some c →
            ∃ a' : R.X q, R.Z q a' = z ∧ R.s q a' = c) →
      ∀ {q : Q} (f : S.Op q),
        -- the result of an operation depends only on the classes of the arguments
        (∀ a a' : ∀ i, R.X (S.arg f i),
          (fun i => R.Z (S.arg f i) (a i)) ∈ adm f → (fun i => R.Z (S.arg f i) (a' i)) ∈ adm f →
          (∀ i, Quotient.mk (R.readerSetoid (S.arg f i)) (R.Z (S.arg f i) (a i)) =
            Quotient.mk (R.readerSetoid (S.arg f i)) (R.Z (S.arg f i) (a' i))) →
          ((F f fun i => R.Z (S.arg f i) (a i)).isSome =
              (F f fun i => R.Z (S.arg f i) (a' i)).isSome ∧
            ∀ z z', (F f fun i => R.Z (S.arg f i) (a i)) = some z →
              (F f fun i => R.Z (S.arg f i) (a' i)) = some z' →
                Quotient.mk (R.readerSetoid q) z = Quotient.mk (R.readerSetoid q) z')) ∧
        -- the identification carries the result of the actual operation to the external result
        (∀ a : ∀ i, R.X (S.arg f i), (fun i => R.Z (S.arg f i) (a i)) ∈ adm f →
          ∀ z c (a'' : R.X q), (F f fun i => R.Z (S.arg f i) (a i)) = some z →
            (S.run f fun i => R.s (S.arg f i) (a i)) = some c → R.Z q a'' = z →
              ContextEquiv S O q (some (R.s q a'')) (some c))) := by
  -- the equality of the responses of all readers is the equality of the external classes
  have key : ∀ (q' : Q) (a a' : R.X q'),
      Quotient.mk (R.readerSetoid q') (R.Z q' a) = Quotient.mk (R.readerSetoid q') (R.Z q' a') ↔
      Quotient.mk (contextEquiv_setoid S O q') (R.s q' a) =
        Quotient.mk (contextEquiv_setoid S O q') (R.s q' a') := by
    intro q' a a'
    constructor
    · intro h
      have h' : ∀ t D (hD : D ∈ R.ctx q' t),
          R.reader q' t D hD (R.Z q' a) = R.reader q' t D hD (R.Z q' a') := Quotient.exact h
      refine Quotient.sound (hsep q' a a' fun t D hD => ?_)
      have := h' t D hD
      rwa [R.reader_exact, R.reader_exact] at this
    · intro h
      have h' : ContextEquiv S O q' (some (R.s q' a)) (some (R.s q' a')) := Quotient.exact h
      refine Quotient.sound (fun t D hD => ?_)
      rw [R.reader_exact, R.reader_exact]
      exact h' t D (R.ctx_isContext q' t D hD)
  refine ⟨fun q' => ?_, ?_⟩
  · have hfib : P03.SameFibers (fun a : R.X q' => Quotient.mk (R.readerSetoid q') (R.Z q' a))
        (fun a => Quotient.mk (contextEquiv_setoid S O q') (R.s q' a)) := fun a b => key q' a b
    obtain ⟨e, he⟩ := (P03.rangeEquiv_iff _ _).1 hfib
    refine ⟨e, he, fun e' he' => ?_⟩
    refine Equiv.ext fun ⟨v, hv⟩ => ?_
    obtain ⟨a, rfl⟩ := hv
    exact (he' a).trans (he a).symm
  · intro F adm hrep q f
    refine ⟨fun a a' hadm hadm' hcl => ?_, fun a hadm z c a'' hz hc hZ => ?_⟩
    · have hctx : ∀ i, ContextEquiv S O (S.arg f i) (some (R.s (S.arg f i) (a i)))
          (some (R.s (S.arg f i) (a' i))) := fun i => Quotient.exact ((key _ _ _).1 (hcl i))
      have hrun : ContextEquiv S O q (S.run f fun i => R.s (S.arg f i) (a i))
          (S.run f fun i => R.s (S.arg f i) (a' i)) :=
        contextEquiv_strong S O f _ _ hctx
      obtain ⟨hdef, hex⟩ := hrep f a hadm
      obtain ⟨hdef', hex'⟩ := hrep f a' hadm'
      refine ⟨hdef.trans ((contextEquiv_defined S O hrun).trans hdef'.symm), fun z z' hz hz' => ?_⟩
      have hs : (S.run f fun i => R.s (S.arg f i) (a i)).isSome = true := by
        rw [← hdef, hz]
        rfl
      have hs' : (S.run f fun i => R.s (S.arg f i) (a' i)).isSome = true := by
        rw [← hdef', hz']
        rfl
      obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 hs
      obtain ⟨c', hc'⟩ := Option.isSome_iff_exists.1 hs'
      obtain ⟨b₁, hb₁z, hb₁s⟩ := hex z c hz hc
      obtain ⟨b₂, hb₂z, hb₂s⟩ := hex' z' c' hz' hc'
      refine Quotient.sound (fun t D hD => ?_)
      rw [← hb₁z, ← hb₂z, R.reader_exact, R.reader_exact, hb₁s, hb₂s]
      have := hrun t D (R.ctx_isContext q t D hD)
      rwa [hc, hc'] at this
    · obtain ⟨-, hex⟩ := hrep f a hadm
      obtain ⟨b₁, hb₁z, hb₁s⟩ := hex z c hz hc
      have h1 : Quotient.mk (R.readerSetoid q) (R.Z q a'') =
          Quotient.mk (R.readerSetoid q) (R.Z q b₁) := by rw [hZ, hb₁z]
      have h2 : ContextEquiv S O q (some (R.s q a'')) (some (R.s q b₁)) :=
        Quotient.exact ((key q a'' b₁).1 h1)
      rwa [hb₁s] at h2

end
end LTIntRelease.LTInt.Ch5
