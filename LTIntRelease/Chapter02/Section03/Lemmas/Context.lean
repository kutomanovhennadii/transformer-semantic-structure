/- Helper lemmas of Section 2.3 of the paper: external contexts and tests (Theorem 115, items 1
and 2). -/
import LTIntRelease.Chapter02.Section03.Definitions

namespace LTIntRelease.LTInt.Ch2
universe u v w

variable {Var : Type u} (A : Var → Type v)

/-- The outputs of a context lie in the union of the scopes of the system of a block and the
context, if the interface lies in the block. -/
theorem outputs_subset_system {B₀ : RelBlock A} {I : Set Var} (hI : I ⊆ B₀.scope)
    (K : ExternalContext A) {O : Set Var} (hO : O ⊆ I ∪ K.scopes) :
    O ⊆ P01.UnionScope (fun j => (K.system B₀ j).scope) := by
  intro v hv
  rcases hO hv with hvI | hvK
  · exact ⟨none, hI hvI⟩
  · obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hvK
    exact ⟨some k, hk⟩

/-- If the projections of two blocks to the interface `I` coincide, then every context that meets
both blocks only in `I` observes from the first block only what it observes from the second. -/
theorem observe_subset_of_proj_eq (B B' : RelBlock A) (I : Set Var) (hI : I ⊆ B.scope)
    (hI' : I ⊆ B'.scope) (h : P01.project A hI B.rel = P01.project A hI' B'.rel)
    (K : ExternalContext A) (hK' : K.MeetsOnlyIn B' I) (O : Set Var) (hO : O ⊆ I ∪ K.scopes) :
    K.observe B O ⊆ K.observe B' O := by
  classical
  intro y hy
  have hOB := outputs_subset_system A hI K hO
  have hOB' := outputs_subset_system A hI' K hO
  obtain ⟨g, hg, hgy⟩ := (P01.joinOut_global_iff A (fun j => (K.system B j).scope)
    (fun j => (K.system B j).rel) hOB y).mp hy
  have h0 : P01.restrict A (scope_subset_union (fun j => (K.system B j).scope) none) g ∈
      B.rel := hg none
  have hmem : P01.restrict A hI (P01.restrict A
      (scope_subset_union (fun j => (K.system B j).scope) none) g) ∈ P01.project A hI B.rel :=
    ⟨_, h0, rfl⟩
  rw [h] at hmem
  obtain ⟨r', hr', hrr⟩ := hmem
  -- a variable of the block `B'` that lies in `I` has the same value in `r'` and in `g`
  have hagree : ∀ (v : Var) (hv : v ∈ B'.scope) (hvI : v ∈ I)
      (p : v ∈ P01.UnionScope (fun j => (K.system B j).scope)), r' ⟨v, hv⟩ = g ⟨v, p⟩ :=
    fun v hv hvI p => congrFun hrr ⟨v, hvI⟩
  -- a variable outside `B'` of the union lies in the union of the first system
  have hout : ∀ v : P01.UnionScope (fun j => (K.system B' j).scope), v.1 ∉ B'.scope →
      v.1 ∈ P01.UnionScope (fun j => (K.system B j).scope) := by
    rintro ⟨v, j, hj⟩ hv
    cases j with
    | none => exact absurd hj hv
    | some k => exact ⟨some k, hj⟩
  let g' : P01.Assignment A (P01.UnionScope (fun j => (K.system B' j).scope)) := fun v =>
    if hv : v.1 ∈ B'.scope then r' ⟨v.1, hv⟩ else g ⟨v.1, hout v hv⟩
  refine (P01.joinOut_global_iff A (fun j => (K.system B' j).scope)
    (fun j => (K.system B' j).rel) hOB' y).mpr ⟨g', ?_, ?_⟩
  · intro j
    cases j with
    | none =>
      have : P01.restrict A (scope_subset_union (fun j => (K.system B' j).scope) none) g' = r' := by
        funext v
        exact dif_pos v.2
      show _ ∈ B'.rel
      rw [this]
      exact hr'
    | some k =>
      have : P01.restrict A (scope_subset_union (fun j => (K.system B' j).scope) (some k)) g' =
          P01.restrict A (scope_subset_union (fun j => (K.system B j).scope) (some k)) g := by
        funext v
        by_cases hv : v.1 ∈ B'.scope
        · have hvI : v.1 ∈ I := hK' k ⟨v.2, hv⟩
          exact (dif_pos hv).trans (hagree v.1 hv hvI _)
        · exact dif_neg hv
      show _ ∈ (K.blocks k).rel
      rw [this]
      exact hg (some k)
  · funext ⟨v, hvO⟩
    have hgv : g ⟨v, hOB hvO⟩ = y ⟨v, hvO⟩ := congrFun hgy ⟨v, hvO⟩
    by_cases hv : v ∈ B'.scope
    · have hvI : v ∈ I := by
        rcases hO hvO with hvI | hvK
        · exact hvI
        · obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hvK
          exact hK' k ⟨hk, hv⟩
      exact ((dif_pos hv).trans (hagree v hv hvI _)).trans hgv
    · exact (dif_neg hv).trans hgv

/-- The test `I = u` is passed by a block exactly when `u` belongs to the projection of the block
onto `I`: the join of the block with the test is nonempty. -/
theorem test_observe_iff (B : RelBlock A) (I : Set Var) (hI : I ⊆ B.scope)
    (u : P01.Assignment A I) (y : P01.Assignment A (∅ : Set Var)) :
    y ∈ (testContext A I u).observe B ∅ ↔ u ∈ P01.project A hI B.rel := by
  classical
  have hO : (∅ : Set Var) ⊆ P01.UnionScope (fun j => ((testContext A I u).system B j).scope) :=
    Set.empty_subset _
  change y ∈ P01.joinOut A (fun j => ((testContext A I u).system B j).scope)
    (fun j => ((testContext A I u).system B j).rel) ∅ ↔ _
  rw [P01.joinOut_global_iff A _ _ hO y]
  constructor
  · rintro ⟨g, hg, -⟩
    have h0 : P01.restrict A (scope_subset_union
        (fun j => ((testContext A I u).system B j).scope) none) g ∈ B.rel := hg none
    have h1 : P01.restrict A (scope_subset_union
        (fun j => ((testContext A I u).system B j).scope) (some PUnit.unit)) g = u := hg (some PUnit.unit)
    exact ⟨_, h0, h1⟩
  · rintro ⟨r, hr, hru⟩
    have hout : ∀ v : P01.UnionScope (fun j => ((testContext A I u).system B j).scope),
        v.1 ∉ B.scope → v.1 ∈ I := by
      rintro ⟨v, j, hj⟩ hv
      cases j with
      | none => exact absurd hj hv
      | some k => exact hj
    let g : P01.Assignment A (P01.UnionScope (fun j => ((testContext A I u).system B j).scope)) :=
      fun v => if hv : v.1 ∈ B.scope then r ⟨v.1, hv⟩ else u ⟨v.1, hout v hv⟩
    refine ⟨g, ?_, ?_⟩
    · intro j
      cases j with
      | none =>
        have : P01.restrict A (scope_subset_union
            (fun j => ((testContext A I u).system B j).scope) none) g = r := by
          funext v
          exact dif_pos v.2
        show _ ∈ B.rel
        rw [this]
        exact hr
      | some k =>
        have : P01.restrict A (scope_subset_union
            (fun j => ((testContext A I u).system B j).scope) (some k)) g = u := by
          funext v
          have hv : v.1 ∈ B.scope := hI v.2
          exact (dif_pos hv).trans (congrFun hru v)
        show _ ∈ ({u} : Set (P01.Assignment A I))
        rw [this]
        rfl
    · funext ⟨v, hv⟩
      exact absurd hv (Set.not_mem_empty v)

/-- Theorem 115, item 1: equal projections onto `I` make the blocks indistinguishable in the
contexts of every class. -/
theorem indistinguishable_of_proj_eq (B B' : RelBlock A) (I : Set Var) (hI : I ⊆ B.scope)
    (hI' : I ⊆ B'.scope) (h : P01.project A hI B.rel = P01.project A hI' B'.rel)
    (𝒦 : Set (ExternalContext A)) : Indistinguishable A 𝒦 I B B' := by
  intro K _ hKo hK hK'
  exact Set.Subset.antisymm (observe_subset_of_proj_eq A B B' I hI hI' h K hK' K.out hKo)
    (observe_subset_of_proj_eq A B' B I hI' hI h.symm K hK K.out hKo)

/-- Theorem 115, item 2: indistinguishability by all tests `I = u` gives equal projections. -/
theorem proj_eq_of_tests (B B' : RelBlock A) (I : Set Var) (hI : I ⊆ B.scope)
    (hI' : I ⊆ B'.scope) (𝒦 : Set (ExternalContext A)) (hT : ∀ u, testContext A I u ∈ 𝒦)
    (h : Indistinguishable A 𝒦 I B B') :
    P01.project A hI B.rel = P01.project A hI' B'.rel := by
  have key : ∀ u : P01.Assignment A I, ∀ y : P01.Assignment A (∅ : Set Var),
      y ∈ (testContext A I u).observe B ∅ ↔ y ∈ (testContext A I u).observe B' ∅ := by
    intro u y
    have : (testContext A I u).observe B ∅ = (testContext A I u).observe B' ∅ :=
      h _ (hT u) (Set.empty_subset _) (fun k => Set.inter_subset_left)
        (fun k => Set.inter_subset_left)
    rw [this]
  ext u
  have hy : ∀ y : P01.Assignment A (∅ : Set Var), True := fun _ => trivial
  let y0 : P01.Assignment A (∅ : Set Var) := fun v => absurd v.2 (Set.not_mem_empty v.1)
  rw [← test_observe_iff A B I hI u y0, ← test_observe_iff A B' I hI' u y0]
  exact key u y0

end LTIntRelease.LTInt.Ch2
