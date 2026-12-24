/- Chapter 7, Section 7.4 of the paper: "Existence criterion and exact size of a group". The statements in the order
of the paper. -/
import LTIntRelease.Chapter07.Section04.Lemmas

namespace LTIntRelease.LTInt.Ch7
open Finset P06
noncomputable section

section Statements
variable {I : Type*} [Fintype I] [DecidableEq I] {V : I → Type*} {K B T : Type*}

/-! ### Lemma 714. The finest common partition -/

/-- Lemma 714 (The finest common partition).

`P` in item 4 is any partition of `I` such that every layer is the product of its projections onto the blocks of
`P`: each block is a union of atoms. -/
theorem finest_common_partition (p : Profile I V K B T) :
    -- 1. the closed masks form a Boolean algebra
    (ClosedMask (layers p) ∅ ∧ ClosedMask (layers p) univ ∧
      (∀ g, ClosedMask (layers p) g → ClosedMask (layers p) (univ \ g)) ∧
      ∀ g h, ClosedMask (layers p) g → ClosedMask (layers p) h →
        ClosedMask (layers p) (g ∩ h) ∧ ClosedMask (layers p) (g ∪ h)) ∧
    -- 2. the atoms are its minimal nonempty elements and partition `I`
    ((∀ A, A ∈ atoms (layers p) ↔ ClosedMask (layers p) A ∧ A.Nonempty ∧
        ∀ g, ClosedMask (layers p) g → g.Nonempty → g ⊆ A → g = A) ∧
      (∀ A ∈ atoms (layers p), ∀ A' ∈ atoms (layers p), A ≠ A' → Disjoint A A') ∧
      (atoms (layers p)).biUnion id = univ) ∧
    -- 3. every layer is the product of its projections onto the atoms
    (∀ k z, z ∈ layers p k ↔ ∀ A ∈ atoms (layers p), ∃ u ∈ layers p k, ∀ i ∈ A, u i = z i) ∧
    -- 4. the partition is the finest one with this property
    ∀ P : Finset (Finset I), P.biUnion id = univ → (∀ A ∈ P, ∀ A' ∈ P, A ≠ A' → Disjoint A A') →
      (∀ k z, (∀ A ∈ P, ∃ u ∈ layers p k, ∀ i ∈ A, u i = z i) → z ∈ layers p k) →
      ∀ g ∈ P, ∀ A ∈ atoms (layers p), A ⊆ g ∨ Disjoint A g := by
  refine ⟨⟨closed_empty _, closed_univ _, fun _ => closed_compl, fun _ _ h h' =>
    ⟨closed_inter h h', closed_union h h'⟩⟩, ⟨fun A => ⟨fun hA => ?_, ?_⟩, atom_family_disjoint _,
    atom_family_cover _⟩, fun k z => ?_, fun P hP hd hprod g hg A hA => ?_⟩
  · obtain ⟨i, rfl⟩ := (mem_atoms _ A).1 hA
    exact ⟨atom_closed _ i, ⟨i, self_mem_atom _ i⟩, fun g hg hn hs => closed_atom_minimal hg hs hn⟩
  · rintro ⟨hc, ⟨i, hi⟩, hmin⟩
    exact (mem_atoms _ A).2 ⟨i, hmin _ (atom_closed _ i) ⟨i, self_mem_atom _ i⟩ (closed_contains_atom hc hi)⟩
  · rw [atom_product (layers p) k ⟨p.donor k, Set.mem_insert _ _⟩ z]
    constructor
    · intro h A hA
      obtain ⟨i, rfl⟩ := (mem_atoms _ A).1 hA
      exact h i
    · exact fun h i => h _ ((mem_atoms _ _).2 ⟨i, rfl⟩)
  · have hc : ClosedMask (layers p) g := by
      intro k u v hu hv
      refine hprod k _ fun A' hA' => ?_
      by_cases e : A' = g
      · refine ⟨u, hu, fun i hi => ?_⟩
        show u i = if i ∈ g then u i else v i
        rw [if_pos (e ▸ hi)]
      · refine ⟨v, hv, fun i hi => ?_⟩
        show v i = if i ∈ g then u i else v i
        rw [if_neg (disjoint_left.1 (hd A' hA' g hg e) hi)]
    by_cases h : Disjoint A g
    · exact Or.inr h
    · obtain ⟨i, hiA, hig⟩ := not_disjoint_iff.1 h
      obtain ⟨j, rfl⟩ := (mem_atoms _ A).1 hA
      rw [atom_equal_of_mem hiA]
      exact Or.inl (closed_contains_atom hc hig)

/-! ### Lemma 717. Restoration of entire closed parts -/

/-- Lemma 717 (Restoration of entire closed parts). -/
theorem restoration_of_closed_parts {p : Profile I V K B T} {F : B → (∀ i, V i) → Option T} {Δ : Set (Finset I)}
    (h : WorkingSetup p F Δ) {g A : Finset I} (hg : Works F p.rows Δ g) (hA : ClosedMask (layers p) A) :
    Works F p.rows Δ (g ∪ A) :=
  (h.works_augmented _).1 (work_add_closed p.augmented F Δ g A h.donor_mem hA ((h.works_augmented g).2 hg))

/-! ### Theorem 718. Existence criterion for a proper group -/

/-- Theorem 718 (Existence criterion for a proper group). -/
theorem existence_of_proper_group {p : Profile I V K B T} {F : B → (∀ i, V i) → Option T} {Δ : Set (Finset I)}
    (h : WorkingSetup p F Δ) :
    (∀ A ∈ atoms (layers p), {S | ∃ g, Works F p.rows Δ g ∧ g ∩ A = S} = {S | LocalWorks p F Δ A S}) ∧
    ((∃ g, Proper g ∧ Works F p.rows Δ g) ↔ ∃ A ∈ atoms (layers p), localCost p F Δ A < A.card) := by
  refine ⟨fun A hA => Set.ext fun S => ?_, ?_, ?_⟩
  · show (∃ g, Works F p.rows Δ g ∧ g ∩ A = S) ↔ LocalWorks p F Δ A S
    rw [← h.local_augmented, local_iff_projection p.augmented F Δ A S h.donor_mem (atom_family_closed hA)]
    exact exists_congr fun g => and_congr (h.works_augmented g).symm Iff.rfl
  · rintro ⟨g, hg, hw⟩
    obtain ⟨i, hi⟩ := exists_missing hg.2
    refine ⟨atom (layers p) i, (mem_atoms _ _).2 ⟨i, rfl⟩,
      (localCost_le (work_project_local p F Δ g _ hw)).trans_lt (card_lt_card ?_)⟩
    exact ⟨inter_subset_right, fun hs => hi (mem_inter.1 (hs (self_mem_atom _ i))).1⟩
  · rintro ⟨A, hA, hlt⟩
    obtain ⟨S, hS, e⟩ := h.localCost_mem A
    have hne : S ≠ A := fun e' => by
      rw [← e, e'] at hlt
      exact lt_irrefl _ hlt
    exact ⟨_, restored_proper h hA hS hne, h.extend hA hS⟩

/-! ### Corollary 719. Bounds on the minimal size -/

/-- Corollary 719 (Bounds on the minimal size). In item 2 the variants of reduction are the pairs of an atom and of
its proper subset; the list does not depend on the continuation. -/
theorem bounds_on_minimal_size {p : Profile I V K B T} {F : B → (∀ i, V i) → Option T} {Δ : Set (Finset I)}
    (h : WorkingSetup p F Δ) :
    (∑ A ∈ atoms (layers p), localCost p F Δ A ≤ leastWork p F Δ ∧
      leastWork p F Δ ≤ Fintype.card I - (atoms (layers p)).sup fun A => A.card - localCost p F Δ A) ∧
    (localVariants p).card ≤ ∑ A ∈ atoms (layers p), (2 ^ A.card - 1) ∧
    ((∃ g, Proper g ∧ Works F p.rows Δ g) ↔ ∃ q ∈ localVariants p, LocalWorks p F Δ q.1 q.2) := by
  refine ⟨⟨?_, ?_⟩, localVariants_card, ?_, ?_⟩
  · obtain ⟨g, hg, e⟩ := h.leastWork_mem
    rw [← e]
    exact local_cost_lower p.augmented F Δ g _ ((h.works_augmented g).2 hg)
      fun A _ S hS => localCost_le ((h.local_augmented A S).1 hS)
  · have h1 : ((atoms (layers p)).sup fun A => A.card - localCost p F Δ A) ≤
        Fintype.card I - leastWork p F Δ := by
      refine Finset.sup_le fun A hA => ?_
      obtain ⟨S, hS, e⟩ := h.localCost_mem A
      obtain ⟨g, hg, hc⟩ := local_cost_upper p.augmented F Δ A S h.donor_mem hA ((h.local_augmented A S).2 hS)
      have h2 := leastWork_le ((h.works_augmented g).1 hg)
      have h3 := card_le_univ A
      show A.card - localCost p F Δ A ≤ _
      omega
    have h2 := h.leastWork_le_card
    omega
  · rintro ⟨g, hg, hw⟩
    obtain ⟨i, hi⟩ := exists_missing hg.2
    refine ⟨(atom (layers p) i, g ∩ atom (layers p) i), mem_localVariants.2 ⟨(mem_atoms _ _).2 ⟨i, rfl⟩,
      inter_subset_right, fun e => hi ?_⟩, work_project_local p F Δ g _ hw⟩
    exact (mem_inter.1 (e.symm ▸ self_mem_atom (layers p) i : i ∈ g ∩ atom (layers p) i)).1
  · rintro ⟨⟨A, S⟩, hq, hS⟩
    obtain ⟨hA, _, hne⟩ := mem_localVariants.1 hq
    exact ⟨_, restored_proper h hA hS hne, h.extend hA hS⟩

/-! ### Proposition 720. Restricted catalog and the rectangular case -/

/-- Proposition 720, item 1 (Restricted catalog). `R` is a set of atoms to be restored: each allowed proper solution
extends to every still proper group of this form inside `C`. The local trial checks that the extension
`(I ∖ A) ∪ S` belongs to `C`. -/
theorem restricted_catalog {p : Profile I V K B T} {F : B → (∀ i, V i) → Option T} {Δ : Set (Finset I)}
    (h : WorkingSetup p F Δ) (C : Set (Finset I))
    (hC : ∀ g, Witness F p.rows Δ C g → ∀ R ⊆ atoms (layers p), Proper (g ∪ R.biUnion id) → g ∪ R.biUnion id ∈ C) :
    (∃ g, Witness F p.rows Δ C g) ↔
      ∃ A ∈ atoms (layers p), ∃ S, LocalWorks p F Δ A S ∧ S ≠ A ∧ (univ \ A) ∪ S ∈ C := by
  constructor
  · rintro ⟨g, hg⟩
    obtain ⟨i, hi⟩ := exists_missing hg.1.2
    have hA : atom (layers p) i ∈ atoms (layers p) := (mem_atoms _ _).2 ⟨i, rfl⟩
    have hS := work_project_local p F Δ g (atom (layers p) i) hg.2.2
    have hne : g ∩ atom (layers p) i ≠ atom (layers p) i := fun e =>
      hi (mem_inter.1 (e.symm ▸ self_mem_atom (layers p) i : i ∈ g ∩ atom (layers p) i)).1
    refine ⟨_, hA, _, hS, hne, ?_⟩
    rw [← restore_others (layers p) hA g]
    refine hC g hg _ (erase_subset _ _) ?_
    rw [restore_others (layers p) hA g]
    exact restored_proper h hA hS hne
  · rintro ⟨A, hA, S, hS, hne, hc⟩
    exact ⟨_, restored_proper h hA hS hne, hc, h.extend hA hS⟩

/-- Proposition 720, item 2 (The rectangular case). The natural answers on the domain `R` are the signatures; all
atoms are singletons. A group is working if and only if it contains all essential coordinates. -/
theorem rectangular_case (R : Set (∀ i, V i)) (sig : B → (∀ i, V i) → T) (F : B → (∀ i, V i) → Option T)
    (hF : ∀ b, ∀ x ∈ R, F b x = some (sig b x))
    (hat : ∀ A ∈ atoms (layers (productProfile R sig)), A.card = 1) (g : Finset I) :
    Works F (productProfile R sig).rows (productPairs R sig) g ↔ ∀ i, Essential R sig i → i ∈ g := by
  constructor
  · rintro ⟨hc, _⟩ i ⟨b, x, hx, y, hy, hxy, hne⟩
    obtain ⟨j, hj, hjg⟩ := hc _ ⟨x, hx, y, hy, ⟨b, hne⟩, rfl⟩
    have e : j = i := by
      by_contra hji
      exact (mem_differences _ _ _).1 hj (hxy j hji)
    exact e ▸ hjg
  · intro hg
    refine (profile_work_iff _ _ _ _).2 ⟨?_, ?_⟩
    · rintro d ⟨x, hx, y, hy, ⟨b, hne⟩, rfl⟩
      by_contra hn
      push_neg at hn
      refine hne (sig_eq_of_essential hat hg b hx hy fun i hi => ?_)
      by_contra hxy
      exact hn i ((mem_differences _ _ _).2 hxy) hi
    · rintro ⟨b, a, ha⟩ v hv
      have hv' : v ∈ R := hv
      show F b (mix g a v) = some (sig b a)
      rw [hF b _ (product_mix_mem hat b g ha hv')]
      refine congrArg some (sig_eq_of_essential hat hg b (product_mix_mem hat b g ha hv') ha fun i hi => ?_)
      show (if i ∈ g then a i else v i) = a i
      rw [if_pos hi]

/-! ### Theorem 722. Exact solution through forbidden sets -/

open Classical in
/-- Theorem 722 (Exact solution through forbidden sets).

The vertices `(A, S)`, the group `g(W) = keptBy W`, compatibility and the weight `saving W = ∑ (|A| - |S|)` are taken
for the profile with the control rows, whose layers are `layers p`. `MinimalForbidden` are the minimal nonfaces. The
maxima are attained; formula (exact-min) is written as `k_* = n - saving W` at a maximal `W`. -/
theorem exact_solution_through_forbidden_sets {p : Profile I V K B T} {F : B → (∀ i, V i) → Option T}
    {Δ : Set (Finset I)} (h : WorkingSetup p F Δ) :
    -- 1. the family of compatible sets is hereditary
    (∀ W U : Finset (Vertex p.augmented F Δ), U ⊆ W → Compatible p.augmented F Δ W → Compatible p.augmented F Δ U) ∧
    -- 2. the exact minimum; two different vertices of one atom form a minimal nonface
    ((∀ a b : Vertex p.augmented F Δ, a ≠ b → a.val.1 = b.val.1 →
        MinimalForbidden (Compatible p.augmented F Δ) {a, b}) ∧
      ∃ W : Finset (Vertex p.augmented F Δ), (¬ ∃ U ⊆ W, MinimalForbidden (Compatible p.augmented F Δ) U) ∧
        (∀ W', (¬ ∃ U ⊆ W', MinimalForbidden (Compatible p.augmented F Δ) U) →
          saving p.augmented F Δ W' ≤ saving p.augmented F Δ W) ∧
        leastWork p F Δ = Fintype.card I - saving p.augmented F Δ W) ∧
    -- 3. the minimum among the proper groups of `C`
    ∀ C : Set (Finset I),
      ((¬ ∃ W : Finset (Vertex p.augmented F Δ), (¬ ∃ U ⊆ W, MinimalForbidden (Compatible p.augmented F Δ) U) ∧
          keptBy p.augmented F Δ W ∈ C ∧ 0 < (keptBy p.augmented F Δ W).card ∧
          (keptBy p.augmented F Δ W).card < Fintype.card I) → properCost p.rows F Δ C = ⊤) ∧
      ((∃ W : Finset (Vertex p.augmented F Δ), (¬ ∃ U ⊆ W, MinimalForbidden (Compatible p.augmented F Δ) U) ∧
          keptBy p.augmented F Δ W ∈ C ∧ 0 < (keptBy p.augmented F Δ W).card ∧
          (keptBy p.augmented F Δ W).card < Fintype.card I) →
        ∃ W : Finset (Vertex p.augmented F Δ), ((¬ ∃ U ⊆ W, MinimalForbidden (Compatible p.augmented F Δ) U) ∧
          keptBy p.augmented F Δ W ∈ C ∧ 0 < (keptBy p.augmented F Δ W).card ∧
          (keptBy p.augmented F Δ W).card < Fintype.card I) ∧
          (∀ W', (¬ ∃ U ⊆ W', MinimalForbidden (Compatible p.augmented F Δ) U) →
            keptBy p.augmented F Δ W' ∈ C → 0 < (keptBy p.augmented F Δ W').card →
            (keptBy p.augmented F Δ W').card < Fintype.card I →
            saving p.augmented F Δ W' ≤ saving p.augmented F Δ W) ∧
          properCost p.rows F Δ C = ((Fintype.card I - saving p.augmented F Δ W : ℕ) : ℕ∞)) := by
  have hered : ∀ U W : Finset (Vertex p.augmented F Δ), U ⊆ W → Compatible p.augmented F Δ W →
      Compatible p.augmented F Δ U := fun U W hu hw => compatible_subset p.augmented F Δ h.donor_mem W U hu hw
  have hface : ∀ W, Compatible p.augmented F Δ W ↔
      ¬ ∃ U ⊆ W, MinimalForbidden (Compatible p.augmented F Δ) U := forbidden_faces_iff _ hered
  have hsingle : ∀ a : Vertex p.augmented F Δ, Compatible p.augmented F Δ {a} := fun a => by
    refine ⟨fun x hx y hy _ => (mem_singleton.1 hx).trans (mem_singleton.1 hy).symm, ?_⟩
    have e : keptBy p.augmented F Δ {a} = (univ \ a.val.1) ∪ a.val.2 := by
      unfold keptBy removedBy
      rw [singleton_biUnion]
      ext i
      simp only [mem_sdiff, mem_univ, true_and, mem_union, not_and, not_not]
      constructor
      · intro hi
        by_cases h1 : i ∈ a.val.1
        · exact Or.inr (hi h1)
        · exact Or.inl h1
      · rintro (h1 | h1) h2
        · exact (h1 h2).elim
        · exact h1
    rw [e]
    exact local_extends_work p.augmented F Δ _ _ h.donor_mem (atom_family_closed a.property.1) a.property.2.1
  refine ⟨fun W U => hered U W, ⟨fun a b hab hA => ⟨fun hc => hab ?_, fun U hU => ?_⟩, ?_⟩, fun C => ⟨?_, ?_⟩⟩
  · exact hc.1 a (mem_insert_self _ _) b (mem_insert_of_mem (mem_singleton_self b)) hA
  · obtain ⟨x, hx, hxU⟩ := exists_of_ssubset hU
    rcases mem_insert.1 hx with e | e
    · refine hered U {b} (fun y hy => ?_) (hsingle b)
      exact (mem_insert.1 (hU.1 hy)).resolve_left fun e' => hxU (e.trans e'.symm ▸ hy)
    · have e2 := mem_singleton.1 e
      refine hered U {a} (fun y hy => ?_) (hsingle a)
      rcases mem_insert.1 (hU.1 hy) with e' | e'
      · exact mem_singleton.2 e'
      · exact (hxU (e2.trans (mem_singleton.1 e').symm ▸ hy)).elim
  · obtain ⟨g, W, hg, _, hmin, hW, _, _, hmax, hc⟩ := exact_min_max p.augmented F Δ (fun _ => True)
      ⟨univ, (h.works_augmented _).2 h.full, trivial⟩
    refine ⟨W, (hface W).1 hW, fun W' hW' => hmax W' ((hface W').2 hW') trivial, ?_⟩
    rw [← hc]
    obtain ⟨g', hg', e⟩ := h.leastWork_mem
    exact le_antisymm (leastWork_le ((h.works_augmented g).1 hg))
      (e ▸ hmin g' ((h.works_augmented g').2 hg') trivial)
  · intro hno
    refine sInf_eq_top.2 ?_
    rintro n ⟨g, hg, _⟩
    obtain ⟨W, hW, e⟩ := work_has_reduction p.augmented F Δ g ((h.works_augmented g).2 hg.2.2)
    have h1 := proper_iff_card.1 hg.1
    exact (hno ⟨W, (hface W).1 hW, e.symm ▸ hg.2.1, e.symm ▸ h1.1, e.symm ▸ h1.2⟩).elim
  · rintro ⟨W₀, hW₀, h1, h2, h3⟩
    obtain ⟨g, W, hg, hgC, hmin, hW, hWC, _, hmax, hc⟩ := exact_min_max p.augmented F Δ
      (fun g => g ∈ C ∧ 0 < g.card ∧ g.card < Fintype.card I)
      ⟨_, ((hface W₀).2 hW₀).2, h1, h2, h3⟩
    refine ⟨W, ⟨(hface W).1 hW, hWC⟩, fun W' hW' k1 k2 k3 => hmax W' ((hface W').2 hW') ⟨k1, k2, k3⟩, ?_⟩
    rw [← hc]
    refine le_antisymm (sInf_le ⟨g, ⟨proper_iff_card.2 hgC.2, hgC.1, (h.works_augmented g).1 hg⟩, rfl⟩)
      (le_sInf ?_)
    rintro n ⟨g', hg', rfl⟩
    exact Nat.cast_le.2 (hmin g' ((h.works_augmented g').2 hg'.2.2) ⟨hg'.2.1, proper_iff_card.1 hg'.1⟩)

end Statements

/-! ### Proposition 723. Witness at a complete intermediate boundary -/

/-- Proposition 723 (Witness at a complete intermediate boundary).

`cut b z` is the value at the intermediate boundary `W`, through which all the variable paths pass: the continuation
is the composition of the subsequent operators `ops b` and of the observation `obs b`. `N r` is the set of the
natural inputs whose answer has the required external tuple. In item 2 the relation `E b` is preserved by each
subsequent operator together with definedness and is not distinguished by the observations. -/
theorem witness_at_intermediate_boundary {I : Type*} [Fintype I] [DecidableEq I] {V : I → Type*} {B T W : Type*}
    (F : B → (∀ i, V i) → Option T) (cut : B → (∀ i, V i) → W) (ops : B → List (W → Option W))
    (obs : B → W → Option T) (hF : ∀ b z, F b z = (runSteps (ops b) (cut b z)).bind (obs b))
    (rows : Set (Row I V B T)) (Δ C : Set (Finset I)) (g : Finset I) (hg : Proper g) (hC : g ∈ C) (hΔ : Covers Δ g)
    (N : Row I V B T → Set (∀ i, V i)) (hN : ∀ r ∈ rows, ∀ x ∈ N r, F r.context x = some r.target) :
    ((∀ r ∈ rows, ∃ x ∈ N r, cut r.context x = cut r.context (mix g r.donor r.recipient)) →
      Witness F rows Δ C g) ∧
    ∀ E : B → W → W → Prop, (∀ b, ∀ f ∈ ops b, ∀ u v, E b u v → Option.Rel (E b) (f u) (f v)) →
      (∀ b u v, E b u v → obs b u = obs b v) →
      (∀ r ∈ rows, ∃ x ∈ N r, E r.context (cut r.context x) (cut r.context (mix g r.donor r.recipient))) →
      Witness F rows Δ C g := by
  refine ⟨fun h => ⟨hg, hC, hΔ, fun r hr => ?_⟩, fun E hE hobs h => ⟨hg, hC, hΔ, fun r hr => ?_⟩⟩
  · obtain ⟨x, hx, e⟩ := h r hr
    rw [← hN r hr x hx, hF, hF, e]
  · obtain ⟨x, hx, e⟩ := h r hr
    rw [← hN r hr x hx, hF, hF]
    have h1 := runSteps_rel (ops r.context) (hE r.context) _ _ e
    generalize runSteps (ops r.context) (cut r.context x) = a at h1 ⊢
    generalize runSteps (ops r.context) (cut r.context (mix g r.donor r.recipient)) = c at h1 ⊢
    cases h1 with
    | some h2 => exact (hobs _ _ _ h2).symm
    | none => rfl

/-! ### Proposition 724. Limit of inference from natural data -/

/-- Proposition 724 (Limit of inference from natural data).

`R b` are the natural inputs of the context `b`, `known` the correct answers on them; an extension of the
continuation is an arbitrary map with these natural answers. In each context there is an answer different from all
the mandatory targets in it. -/
theorem limit_of_inference {I : Type*} [Fintype I] [DecidableEq I] {V : I → Type*} {B T : Type*}
    (R : B → Set (∀ i, V i)) (known : B → (∀ i, V i) → T) (rows : Set (Row I V B T)) (Δ C : Set (Finset I))
    (hbad : ∀ b, ∃ t, ∀ r ∈ rows, r.context = b → t ≠ r.target) :
    (∀ F : B → (∀ i, V i) → T, (∀ b, ∀ x ∈ R b, F b x = known b x) →
      ∃ g, Witness (fun b z => some (F b z)) rows Δ C g) ↔
    ∃ g, Proper g ∧ g ∈ C ∧ Covers Δ g ∧ ∀ r ∈ rows, mix g r.donor r.recipient ∈ R r.context ∧
      known r.context (mix g r.donor r.recipient) = r.target := by
  choose bad hbad using hbad
  have h := natural_extension_limit_rows R known bad (fun _ : Finset I => rows) Row.context
    (fun g r => mix g r.donor r.recipient) Row.target (fun g => Proper g ∧ g ∈ C ∧ Covers Δ g)
    fun g r hr => hbad r.context r hr rfl
  constructor
  · intro hF
    obtain ⟨g, ⟨h1, h2, h3⟩, h4⟩ := h.1 fun F hF' => by
      obtain ⟨g, hg⟩ := hF F hF'
      exact ⟨g, ⟨hg.1, hg.2.1, hg.2.2.1⟩, fun r hr => Option.some.inj (hg.2.2.2 r hr)⟩
    exact ⟨g, h1, h2, h3, h4⟩
  · rintro ⟨g, h1, h2, h3, h4⟩ F hF
    obtain ⟨g', ⟨k1, k2, k3⟩, k4⟩ := h.2 ⟨g, ⟨h1, h2, h3⟩, h4⟩ F hF
    exact ⟨g', k1, k2, k3, fun r hr => congrArg some (k4 r hr)⟩

end
end LTIntRelease.LTInt.Ch7
