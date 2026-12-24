/- Chapter 4, Section 4.7 of the paper: "Recovery of invariants from the output".
Results: 431 `extraction`, 432 `common_factor_relation`, 433 `finite_record`, 434 `independent_features`,
437 `max_messages`, 438 `table_messages`, 440 `refinement_threshold`, 442 `two_messages_one_component`.
Definitions 427, 429, 430, 436 are comments at their places; 428, 435, 439 are examples and 441 is a
remark, they are not formalized. No numbers of this section are marked KNOWN. -/
import LTIntRelease.Chapter04.Section07.Lemmas

namespace LTIntRelease.LTInt.Ch4
open LTIntRelease.LTInt.P03
noncomputable section

/-! ### Definition 427. Observation of the output at a given boundary -/

/- Definition 427: the cases `x : X`, the label `I x`, the set `O x` of the admissible observations and
the set of responses `U a = ⋃_{I x = a} O x` are `Suffix.support I O` in `Core/Suffix.lean`. -/

/-! ### Definition 429. Recoverable function -/

/- Definition 429: `Suffix.Reads` in `Core/Suffix.lean`. -/

/-! ### Definition 430. Overlap graph of responses -/

/- Definition 430: `overlapGraph` in `Section07/Definitions.lean`; the component of a label is
`G.connectedComponentMk`, the number of components is `Nat.card G.ConnectedComponent`, and the set
`S(y)` is `Suffix.posterior`. -/

/-! ### Theorem 431. Extraction on the entire domain -/

/-- Theorem 431. Extraction on the entire domain. A function on the labels is recoverable if and only if
it has the form `g ∘ K` with a unique `g`, where `K` is the component of the overlap graph; and `K` is
extracted from an admissible response `y` by taking the component of any label of `S(y)`. -/
theorem extraction {X A Y H : Type*} (I : X → A) (O : X → Set Y) :
    -- 1. recoverable iff `g ∘ K`, `g` unique
    (∀ f : A → H, Suffix.Reads (Suffix.support I O) f ↔
      ∃! g : (overlapGraph (Suffix.support I O)).ConnectedComponent → H,
        ∀ a, g ((overlapGraph (Suffix.support I O)).connectedComponentMk a) = f a) ∧
    -- 2. every label of `S(y)` gives the same component
    (∀ y, (∃ a, y ∈ Suffix.support I O a) →
      (Suffix.posterior (Suffix.support I O) y).Nonempty ∧
      ∀ a ∈ Suffix.posterior (Suffix.support I O) y, ∀ b ∈ Suffix.posterior (Suffix.support I O) y,
        (overlapGraph (Suffix.support I O)).connectedComponentMk a =
          (overlapGraph (Suffix.support I O)).connectedComponentMk b) := by
  refine ⟨fun f => ?_, fun y ⟨a, ha⟩ => ?_⟩
  · rw [reads_iff_reachable]
    constructor
    · intro h
      refine ⟨SimpleGraph.ConnectedComponent.lift f (fun v w p _ => h v w ⟨p⟩), fun a => rfl, ?_⟩
      intro g hg
      funext c
      induction c using SimpleGraph.ConnectedComponent.ind with
      | h a => rw [hg a]; rfl
    · rintro ⟨g, hg, -⟩ a b hab
      rw [← hg a, ← hg b, SimpleGraph.ConnectedComponent.eq.2 hab]
  · refine ⟨⟨a, ha⟩, fun a ha b hb => ?_⟩
    exact SimpleGraph.ConnectedComponent.eq.2 (overlap_reachable _ ⟨y, ha, hb⟩)

/-! ### Lemma 432. Relation to the common factor -/

/-- Lemma 432. Relation to the common factor. Here `K` is the component map of the overlap graph and
`E_f` is `eqRel f` (Definition 307). Item 1: for an exact observation `O x = {R x}` the equality relation
of `K ∘ I` on the cases is `E_I ∨ E_R`. Item 2: for an arbitrary tolerance (with nonempty sets `O x`) the
same holds on the pairs `(x, y)` with `y ∈ O x` for the maps `(x, y) ↦ I x` and `(x, y) ↦ y`. The
surjectivity of `I` is `A = I(D)` of Definition 427. -/
theorem common_factor_relation {X A Y : Type*} (I : X → A) (hI : Function.Surjective I)
    (R : X → Y) (O : X → Set Y) :
    -- 1. exact observation
    eqRel (fun x => (overlapGraph (Suffix.support I (fun x => {R x}))).connectedComponentMk (I x)) =
      eqRel I ⊔ eqRel R ∧
    -- 2. arbitrary tolerance, on the pairs `(x, y)` with `y ∈ O x`
    ((∀ x, (O x).Nonempty) →
      eqRel (fun p : {p : X × Y // p.2 ∈ O p.1} =>
          (overlapGraph (Suffix.support I O)).connectedComponentMk (I p.1.1)) =
        eqRel (fun p : {p : X × Y // p.2 ∈ O p.1} => I p.1.1) ⊔
          eqRel (fun p : {p : X × Y // p.2 ∈ O p.1} => p.1.2)) := by
  refine ⟨common_ker I hI R _ fun a y => ⟨fun ⟨x, h, hy⟩ => ⟨x, h, hy.symm⟩,
    fun ⟨x, h, hy⟩ => ⟨x, h, hy.symm⟩⟩, fun hO => ?_⟩
  refine common_ker (fun p : {p : X × Y // p.2 ∈ O p.1} => I p.1.1) ?_ (fun p => p.1.2) _ ?_
  · intro a
    obtain ⟨x, hx⟩ := hI a
    obtain ⟨y, hy⟩ := hO x
    exact ⟨⟨(x, y), hy⟩, hx⟩
  · intro a y
    constructor
    · rintro ⟨x, hx, hy⟩
      exact ⟨⟨(x, y), hy⟩, hx, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨p.1.1, hp, p.2⟩

/-! ### Lemma 433. Finite record of responses -/

/-- Lemma 433. Finite record of responses. There are at most `2^|A| - 1` distinct nonempty sets `S(y)`,
even if the set of responses is infinite, and replacing a response `y` by the set `S(y)` preserves the
overlap graph. -/
theorem finite_record {A Y : Type*} [Fintype A] (U : A → Set Y) :
    -- 1. at most `2^|A| - 1` nonempty sets `S(y)`
    Nat.card {s : Set A | s.Nonempty ∧ ∃ y, Suffix.posterior U y = s} ≤ 2 ^ Fintype.card A - 1 ∧
    -- 2. the overlap graph is preserved
    overlapGraph (fun a => Suffix.posterior U '' U a) = overlapGraph U := by
  refine ⟨?_, ?_⟩
  · have hsub : {s : Set A | s.Nonempty ∧ ∃ y, Suffix.posterior U y = s} ⊆
        (Set.univ \ {∅} : Set (Set A)) := by
      rintro s ⟨hs, -⟩
      refine ⟨Set.mem_univ _, fun h => ?_⟩
      rw [Set.mem_singleton_iff] at h
      subst h
      exact Set.not_nonempty_empty hs
    rw [Set.Nat.card_coe_set_eq]
    calc _ ≤ (Set.univ \ {∅} : Set (Set A)).ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
      _ = (Set.univ : Set (Set A)).ncard - 1 :=
        Set.ncard_diff_singleton_of_mem (Set.mem_univ _) (Set.toFinite _)
      _ = 2 ^ Fintype.card A - 1 := by
        rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_set]
  · refine SimpleGraph.ext (funext fun a => funext fun b => propext ?_)
    refine and_congr_right fun _ => ?_
    constructor
    · rintro ⟨_, ⟨y1, hy1, rfl⟩, ⟨y2, hy2, h2⟩⟩
      refine ⟨y2, ?_, hy2⟩
      have : a ∈ Suffix.posterior U y2 := by rw [h2]; exact hy1
      exact this
    · rintro ⟨y, h1, h2⟩
      exact ⟨Suffix.posterior U y, ⟨y, h1, rfl⟩, ⟨y, h2, rfl⟩⟩

/-! ### Corollary 434. Number of independent features -/

/-- Corollary 434. Number of independent features. For a subspace `V` of `ℝ^A` with a basis `b`, and an
orientation `s e → t e` of the edges of the overlap graph, the dimension of the recoverable part of `V`
modulo the constants equals `dim V - rank (C B) - dim (V ∩ ℝ𝟏)`; for `V = ℝ^A` this dimension is
`q - 1`, where `q` is the number of connected components. -/
theorem independent_features {A Y ι E : Type*} [Fintype A] [DecidableEq A] [Fintype ι] [Fintype E]
    (U : A → Set Y) (V : Submodule ℝ (A → ℝ)) (b : Basis ι ℝ V) (s t : E → A) :
    -- 1. the formula for a subspace `V`
    ((∀ e, (overlapGraph U).Adj (s e) (t e)) →
      (∀ a c, (overlapGraph U).Adj a c → ∃! e, (s e = a ∧ t e = c) ∨ (s e = c ∧ t e = a)) →
      Module.finrank ℝ (Submodule.map (Submodule.span ℝ {(fun _ => (1 : ℝ) : A → ℝ)}).mkQ
          (V ⊓ recoverable U)) =
        Module.finrank ℝ V - (edgeMatrix s t * basisMatrix V b).rank -
          Module.finrank ℝ (V ⊓ Submodule.span ℝ {(fun _ => (1 : ℝ) : A → ℝ)} :
            Submodule ℝ (A → ℝ))) ∧
    -- 2. the full space
    Module.finrank ℝ (Submodule.map (Submodule.span ℝ {(fun _ => (1 : ℝ) : A → ℝ)}).mkQ
        (recoverable U)) = Nat.card (overlapGraph U).ConnectedComponent - 1 := by
  have hc := const_mem_recoverable U
  refine ⟨fun hst hone => ?_, ?_⟩
  · have h1 := finrank_map_mkQ (V ⊓ recoverable U)
      (Submodule.span ℝ {(fun _ => (1 : ℝ) : A → ℝ)})
    have h2 : (V ⊓ recoverable U) ⊓ Submodule.span ℝ {(fun _ => (1 : ℝ) : A → ℝ)} =
        V ⊓ Submodule.span ℝ {(fun _ => (1 : ℝ) : A → ℝ)} := by
      rw [inf_assoc, inf_eq_right.2 hc]
    have h3 := ((edgeMatrix s t).mulVecLin ∘ₗ V.subtype).finrank_range_add_finrank_ker
    rw [ker_edge U V s t hst hone, finrank_comap_subtype, ← rank_edge_basis V b s t] at h3
    rw [h2] at h1
    omega
  · have h1 := finrank_map_mkQ (recoverable U) (Submodule.span ℝ {(fun _ => (1 : ℝ) : A → ℝ)})
    have h2 : recoverable U ⊓ Submodule.span ℝ {(fun _ => (1 : ℝ) : A → ℝ)} =
        Submodule.span ℝ {(fun _ => (1 : ℝ) : A → ℝ)} := inf_eq_right.2 hc
    have hsurj : Function.Surjective (overlapGraph U).connectedComponentMk := by
      intro c
      induction c using SimpleGraph.ConnectedComponent.ind with
      | h a => exact ⟨a, rfl⟩
    have h3 : Module.finrank ℝ (recoverable U) = Nat.card (overlapGraph U).ConnectedComponent := by
      rw [recoverable_eq, fiberSpace_finrank, Set.range_eq_univ.2 hsurj, Nat.card_univ]
    rw [h2, h3] at h1
    by_cases hA : Nonempty A
    · obtain ⟨a0⟩ := hA
      have h4 : Module.finrank ℝ (Submodule.span ℝ {(fun _ => (1 : ℝ) : A → ℝ)}) = 1 :=
        finrank_span_singleton (fun h => one_ne_zero (congrFun h a0))
      omega
    · haveI : IsEmpty A := not_nonempty_iff.mp hA
      haveI : IsEmpty (overlapGraph U).ConnectedComponent :=
        ⟨fun c => by
          induction c using SimpleGraph.ConnectedComponent.ind with
          | h a => exact isEmptyElim a⟩
      have h4 : Nat.card (overlapGraph U).ConnectedComponent = 0 := Nat.card_of_isEmpty
      omega

/-! ### Definition 436. Admissible code -/

/- Definition 436: a set `S` is an error-free code for the sets of responses `U` if and only if
`Suffix.Reads (fun a : S => U a) (fun a => a.val)`; see `Suffix.code_iff` in `Core/Suffix.lean`. -/

/-! ### Proposition 437. Maximum number of messages -/

/-- Proposition 437. Maximum number of messages. The largest number of labels of a set of the source `𝓕`
(which contains the empty set) that can be transmitted without error equals `m`, the largest size of a
set of `𝓕` that is independent in the overlap graph; and `m = α(G)` exactly when the source admits an
independent set of the largest cardinality. -/
theorem max_messages {A Y : Type*} [Fintype A] (U : A → Set Y) (F : Set (Finset A)) (hF : ∅ ∈ F) :
    -- 1. the largest number of labels transmitted without error is `m`
    IsGreatest {n | ∃ S ∈ F, Suffix.Reads (fun a : S => U a) (fun a => a.val) ∧ S.card = n}
      (maxMessages (overlapGraph U) F) ∧
    IsGreatest {n | ∃ S ∈ F, (overlapGraph U).IsIndepSet (S : Set A) ∧ S.card = n}
      (maxMessages (overlapGraph U) F) ∧
    -- 2. `m = α(G)` iff an independent set of the largest cardinality is admitted
    (maxMessages (overlapGraph U) F = (overlapGraph U).indepNum ↔
      ∃ S ∈ F, (overlapGraph U).IsIndepSet (S : Set A) ∧ S.card = (overlapGraph U).indepNum) := by
  have hmax := maxMessages_isGreatest (overlapGraph U) F hF
  have hcode : {n | ∃ S ∈ F, Suffix.Reads (fun a : S => U a) (fun a => a.val) ∧ S.card = n} =
      {n | ∃ S ∈ F, (overlapGraph U).IsIndepSet (S : Set A) ∧ S.card = n} := by
    ext n
    simp only [Set.mem_setOf_eq, Suffix.code_iff, separate_iff_indep]
  refine ⟨hcode ▸ hmax, hmax, ?_⟩
  constructor
  · intro h
    obtain ⟨S, hS, hind, hcard⟩ := hmax.1
    exact ⟨S, hS, hind, hcard.trans h⟩
  · rintro ⟨S, hS, hind, hcard⟩
    obtain ⟨S', hS', hind', hcard'⟩ := hmax.1
    apply le_antisymm
    · rw [← hcard']
      exact hind'.card_le_indepNum
    · rw [← hcard]
      exact hmax.2 ⟨S, hS, hind, rfl⟩

/-! ### Corollary 438. Choice of realizations of a single label -/

/-- Corollary 438. Choice of realizations of a single label. For a family `𝒯` of admissible tables of
cases that contains the empty table, the largest number of messages that a table transmits without error
equals the largest `|I(T)|` over the tables of `𝒯` that satisfy the collision condition. Here a table `T`
keeps for each label of `I(T)` the responses of its cases in `T` only. -/
theorem table_messages {X A Y : Type*} [Finite X] (I : X → A) (O : X → Set Y) (𝒯 : Set (Set X))
    (h𝒯 : ∅ ∈ 𝒯) :
    ∃ m : ℕ,
      -- the largest number of messages transmitted without error
      IsGreatest {n | ∃ T ∈ 𝒯, Suffix.Reads (Suffix.support (fun x : T => I x) (fun x => O x)) id ∧
          (I '' T).ncard = n} m ∧
      -- the maximum of `|I(T)|` over the tables satisfying the condition
      IsGreatest {n | ∃ T ∈ 𝒯, (∀ x ∈ T, ∀ z ∈ T, Suffix.overlap O x z → I x = I z) ∧
          (I '' T).ncard = n} m := by
  have hset : {n | ∃ T ∈ 𝒯, Suffix.Reads (Suffix.support (fun x : T => I x) (fun x => O x)) id ∧
      (I '' T).ncard = n} = {n | ∃ T ∈ 𝒯, (∀ x ∈ T, ∀ z ∈ T, Suffix.overlap O x z → I x = I z) ∧
      (I '' T).ncard = n} := by
    ext n
    simp only [Set.mem_setOf_eq, Suffix.table_iff]
  have hne : {n | ∃ T ∈ 𝒯, (∀ x ∈ T, ∀ z ∈ T, Suffix.overlap O x z → I x = I z) ∧
      (I '' T).ncard = n}.Nonempty :=
    ⟨0, ∅, h𝒯, by simp, by simp⟩
  have hbdd : BddAbove {n | ∃ T ∈ 𝒯, (∀ x ∈ T, ∀ z ∈ T, Suffix.overlap O x z → I x = I z) ∧
      (I '' T).ncard = n} := by
    refine ⟨Nat.card X, ?_⟩
    rintro n ⟨T, -, -, rfl⟩
    calc (I '' T).ncard ≤ T.ncard := Set.ncard_image_le (Set.toFinite _)
      _ ≤ (Set.univ : Set X).ncard := Set.ncard_le_ncard (Set.subset_univ T) (Set.toFinite _)
      _ = Nat.card X := Set.ncard_univ X
  refine ⟨_, ?_, ⟨Nat.sSup_mem hne hbdd, fun n hn => le_csSup hbdd hn⟩⟩
  rw [hset]
  exact ⟨Nat.sSup_mem hne hbdd, fun n hn => le_csSup hbdd hn⟩

/-! ### Proposition 440. Refinement of the observation and the error threshold -/

/-- Proposition 440. Refinement of the observation and the error threshold. Item 1: if every new
response of a label is taken by a single rule `φ` to a former response of the same label, then `q` and
`m` do not decrease and all recoverable functions are preserved. Item 2: for closed balls of radius `η`
in a convex subset of a normed space, the labels `a ≠ b` are adjacent exactly when `δ(a, b) ≤ 2η`.
Item 3: a function `p` is recoverable exactly when `δ(a, b) > 2η` whenever `p a ≠ p b`. The finite set of
cases `X` and the surjectivity of `I` are the setting of Definition 427 (`A = I(D)`). -/
theorem refinement_threshold {X A Y Y' H E : Type*} [Finite X] [NormedAddCommGroup E]
    [NormedSpace ℝ E] (I : X → A) (hI : Function.Surjective I) :
    -- 1. refinement
    (∀ (O : X → Set Y) (O' : X → Set Y') (φ : Y' → Y),
      (∀ a, ∀ y' ∈ Suffix.support I O' a, φ y' ∈ Suffix.support I O a) →
      Nat.card (overlapGraph (Suffix.support I O)).ConnectedComponent ≤
        Nat.card (overlapGraph (Suffix.support I O')).ConnectedComponent ∧
      (∀ F : Set (Finset A), maxMessages (overlapGraph (Suffix.support I O)) F ≤
        maxMessages (overlapGraph (Suffix.support I O')) F) ∧
      (∀ f : A → H, Suffix.Reads (Suffix.support I O) f → Suffix.Reads (Suffix.support I O') f)) ∧
    -- 2. and 3. closed balls in a convex set
    (∀ (R : X → E) (C : Set E), Convex ℝ C → (∀ x, R x ∈ C) → ∀ η : ℝ, 0 ≤ η →
      -- 2. adjacency
      (∀ a b, a ≠ b → ((overlapGraph (Suffix.support I (fun x => Metric.closedBall (R x) η ∩ C))).Adj a b ↔
        labelDistance I R a b ≤ 2 * η)) ∧
      -- 3. recoverability
      (∀ p : A → H, Suffix.Reads (Suffix.support I (fun x => Metric.closedBall (R x) η ∩ C)) p ↔
        ∀ a b, p a ≠ p b → 2 * η < labelDistance I R a b)) := by
  haveI : Finite A := Finite.of_surjective I hI
  refine ⟨?_, ?_⟩
  · intro O O' φ hφ
    have hle := graph_le φ hφ
    exact ⟨card_components_le hle, fun F => maxMessages_mono hle F, fun f hf =>
      Suffix.refine _ _ (fun a b h => overlap_mono φ hφ a b h) f hf⟩
  · intro R C hC hRC η hη
    have key := overlap_iff_dist I hI R C hC hRC (η := η)
    refine ⟨fun a b hab => ⟨fun h => (key a b).1 h.2, fun h => ⟨hab, (key a b).2 h⟩⟩, fun p => ?_⟩
    rw [Suffix.decode_iff]
    constructor
    · intro h a b hpab
      by_contra hle
      push_neg at hle
      exact hpab (h a b ((key a b).2 hle))
    · intro h a b hov
      by_contra hpab
      have h1 := h a b hpab
      have h2 := (key a b).1 hov
      linarith

/-! ### Proposition 442. Two messages with one component -/

/-- Proposition 442. Two messages with one component. There is a two-block causal transformer of
width two (the data `T`) such that on the four prefixes of two binary tokens the label at the boundary
between the blocks distinguishes the number of ones (a label with this property exists, and the result
holds for every classifier `I` of the boundary state with this property and with `A = I(D)`), the source
admits all sets of labels, the next-token distribution is observed in the binary simplex with the closed
tolerance `η` in the maximum norm, and then `(q, m)` is `(3, 3)` for `η < 1/8`, `(1, 2)` for
`1/8 ≤ η < 1/4` and `(1, 1)` for `1/4 ≤ η`. -/
theorem two_messages_one_component :
    ∃ (q v : ℕ) (T : TwoBlockTransformer q v),
      -- the label at the boundary distinguishes the number of ones
      (∃ I : (Fin 2 → Fin 2 → ℝ) → ℝ,
        ∀ a b : Fin 2 → Bool, I (T.boundary a) = I (T.boundary b) ↔ ones a = ones b) ∧
      ∀ (A : Type) (I : (Fin 2 → Fin 2 → ℝ) → A),
        (∀ a b : Fin 2 → Bool, I (T.boundary a) = I (T.boundary b) ↔ ones a = ones b) →
        Function.Surjective (fun a : Fin 2 → Bool => I (T.boundary a)) →
        ∀ η : ℝ, 0 ≤ η →
          -- the overlap graph `G` of the labels: the tolerance is the closed ball of radius `η` in
          -- the maximum norm inside the binary simplex, the source admits all sets of labels
          let G := overlapGraph (Suffix.support (fun a : Fin 2 → Bool => I (T.boundary a))
            (fun a => Metric.closedBall (T.nextToken a (Fin.last 1)) η ∩ stdSimplex ℝ (Fin 2)))
          (η < 1 / 8 → Nat.card G.ConnectedComponent = 3 ∧ maxMessages G Set.univ = 3) ∧
          (1 / 8 ≤ η → η < 1 / 4 → Nat.card G.ConnectedComponent = 1 ∧ maxMessages G Set.univ = 2) ∧
          (1 / 4 ≤ η → Nat.card G.ConnectedComponent = 1 ∧ maxMessages G Set.univ = 1) := by
  have key : ∀ x : Fin 2 → Bool,
      (T0.boundary x 0 0 + T0.boundary x 1 0) / 2 = (ones x : ℝ) - 1 := by
    intro x
    rw [boundary_T0, ones_eq]
    cases h0 : x 0 <;> cases h1 : x 1 <;> norm_num [T0, sgn, h0, h1]
  refine ⟨1, 2, T0, ⟨fun s => (s 0 0 + s 1 0) / 2, ?_⟩, ?_⟩
  · intro a b
    show (T0.boundary a 0 0 + T0.boundary a 1 0) / 2 = (T0.boundary b 0 0 + T0.boundary b 1 0) / 2 ↔
      _
    rw [key, key]
    constructor
    · intro h
      exact_mod_cast sub_left_injective h
    · intro h
      rw [h]
  · intro A I hd hs η _
    exact two_messages_T0 A I hd hs η

end
end LTIntRelease.LTInt.Ch4
