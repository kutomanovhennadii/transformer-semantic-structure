/- Helper lemmas of Section 3.2 "Functional invariants" (Chapter 3): the readings of the prefixes
grow with the prefix (Definition 244), the reached bijections of Lemma 251 in the words of the paper,
and the recodings of Theorem 246 align every prefix in the sense of Definition 241. -/
import LTIntRelease.Chapter03.Section02.Lemmas.Distinction

namespace LTIntRelease.LTInt.Ch3
set_option linter.unusedSectionVars false
noncomputable section
universe u v w

section Growth
variable {Ω : Type u} {n : ℕ} {E : Fin n → Type v}
  [∀ j, AddCommGroup (E j)] [∀ j, Module ℝ (E j)]

/-- The restriction of a reached state of a prefix to a shorter prefix is a reached state of the
shorter prefix. -/
theorem Representation.restrict_mem_reached (X : Representation Ω E) {m i : ℕ} (h : m ≤ i)
    {s : PrefixState E i} (hs : s ∈ X.reached i) : PrefixState.restrict h s ∈ X.reached m := by
  obtain ⟨ω, rfl⟩ := hs
  exact ⟨ω, rfl⟩

/-- Definition 244. On the empty prefix `L_0 = 0` and `M_0 = A_0 = ℝ1`. -/
theorem Representation.readings_zero (X : Representation Ω E) :
    X.linearReadings 0 = ⊥ ∧ X.affineReadings 0 = Submodule.span ℝ {1} ∧
      Subalgebra.toSubmodule (X.distinctionAlgebra 0) = Submodule.span ℝ {1} := by
  have hL : X.linearReadings 0 = ⊥ := by
    refine Submodule.span_eq_bot.2 ?_
    rintro _ ⟨φ, rfl⟩
    funext ω
    show φ (X.prefixMap 0 ω) = 0
    rw [prefixState_zero_eq (X.prefixMap 0 ω) 0, map_zero]
  refine ⟨hL, ?_, ?_⟩
  · unfold Representation.affineReadings
    rw [Submodule.span_union, Submodule.span_eq, hL, sup_bot_eq]
  · ext f
    rw [Subalgebra.mem_toSubmodule, Submodule.mem_span_singleton]
    constructor
    · intro hf
      rcases isEmpty_or_nonempty Ω with hΩ | hΩ
      · exact ⟨0, funext fun ω => isEmptyElim ω⟩
      · obtain ⟨ω0⟩ := hΩ
        refine ⟨f ω0, funext fun ω => ?_⟩
        have := hf (ω, ω0) (by rw [distinguishability_zero]; trivial)
        simpa using this.symm
    · rintro ⟨c, rfl⟩ p _
      simp

/-- Definition 244. For fixed `Ω` the spaces `L_i`, `M_i`, `A_i` form increasing flags and the
relations `K_i` are successively refined: for `m ≤ i`, `L_m ⊆ L_i`, `M_m ⊆ M_i`, `A_m ⊆ A_i` and
`K_i ⊆ K_m`. -/
theorem Representation.readings_mono (X : Representation Ω E) {m i : ℕ} (h : m ≤ i) :
    X.linearReadings m ≤ X.linearReadings i ∧ X.affineReadings m ≤ X.affineReadings i ∧
      X.distinctionAlgebra m ≤ X.distinctionAlgebra i ∧
      X.distinguishability i ⊆ X.distinguishability m := by
  have hL : X.linearReadings m ≤ X.linearReadings i := by
    obtain ⟨R, hR⟩ : ∃ R : PrefixState E i →ₗ[ℝ] PrefixState E m,
        ∀ s, R s = PrefixState.restrict h s :=
      ⟨LinearMap.pi fun j => LinearMap.proj (⟨j.1, lt_of_lt_of_le j.2 h⟩ : {j : Fin n // j.val < i}),
        fun s => rfl⟩
    apply Submodule.span_le.2
    rintro f ⟨φ, rfl⟩
    refine Submodule.subset_span ⟨φ.comp R, ?_⟩
    funext ω
    show φ.comp R (X.prefixMap i ω) = φ (X.prefixMap m ω)
    rw [LinearMap.comp_apply, hR]
    rfl
  have hK : X.distinguishability i ⊆ X.distinguishability m := by
    intro p hp
    exact congrArg (PrefixState.restrict h) hp
  refine ⟨hL, ?_, ?_, hK⟩
  · exact Submodule.span_mono (Set.union_subset_union_right _ (SetLike.coe_subset_coe.2 hL))
  · intro f hf p hp
    exact hf p (hK hp)

end Growth

section Alignment
variable {Ω : Type u} {n : ℕ} {E : Fin n → Type v}
  [∀ j, AddCommGroup (E j)] [∀ j, Module ℝ (E j)]

/-- Lemma 251 in the words of the paper. Two representations are equivalent for the class of reached
bijections if and only if there are bijections `C_i : S_i → S'_i` of the reached sets themselves,
`i = 0, …, n`, that align the prefixes (Definition 241) and commute with the restrictions to the
shorter prefixes. -/
theorem reachedBijections_equivalent_iff (X X' : Representation Ω E) :
    (reachedBijections Ω E).Equivalent X X' ↔
      ∃ C : ∀ i : Fin (n + 1), X.reached i.val ≃ X'.reached i.val,
        (∀ i, X.AlignsPrefix X' i.val (C i)) ∧
        ∀ (m i : Fin (n + 1)) (h : m.val ≤ i.val) (s : X.reached i.val),
          PrefixState.restrict h (C i s).1 =
            (C m ⟨PrefixState.restrict h s.1, X.restrict_mem_reached h s.2⟩).1 := by
  classical
  constructor
  · rintro ⟨t, hadm, hal⟩
    refine ⟨fun i => Set.BijOn.equiv (t i.val) (hadm i.val (Nat.lt_succ_iff.1 i.2)).1, ?_, ?_⟩
    · intro i ω
      exact hal i.val (Nat.lt_succ_iff.1 i.2) ω
    · intro m i h s
      exact (hadm i.val (Nat.lt_succ_iff.1 i.2)).2 m.val h s.1 s.2
  · rintro ⟨C, hal, hres⟩
    let t : ∀ i : ℕ, PrefixState E i → PrefixState E i := fun i s =>
      if h : i < n + 1 ∧ s ∈ X.reached i then (C ⟨i, h.1⟩ ⟨s, h.2⟩).1 else s
    have ht : ∀ (i : Fin (n + 1)) (s : X.reached i.val), t i.val s.1 = (C i s).1 := by
      intro i s
      show (if h : i.val < n + 1 ∧ s.1 ∈ X.reached i.val then (C ⟨i.val, h.1⟩ ⟨s.1, h.2⟩).1
        else s.1) = _
      rw [dif_pos ⟨i.2, s.2⟩]
    refine ⟨t, fun i hi => ?_, fun i hi ω => ?_⟩
    · have hi' : i < n + 1 := Nat.lt_succ_of_le hi
      refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
      · intro s hs
        have := ht ⟨i, hi'⟩ ⟨s, hs⟩
        rw [this]
        exact (C ⟨i, hi'⟩ ⟨s, hs⟩).2
      · intro s hs s' hs' hss'
        have h1 := ht ⟨i, hi'⟩ ⟨s, hs⟩
        have h2 := ht ⟨i, hi'⟩ ⟨s', hs'⟩
        have : C ⟨i, hi'⟩ ⟨s, hs⟩ = C ⟨i, hi'⟩ ⟨s', hs'⟩ := Subtype.ext (by
          rw [← h1, ← h2]
          exact hss')
        exact congrArg Subtype.val ((C ⟨i, hi'⟩).injective this)
      · intro s' hs'
        obtain ⟨s, hs⟩ := (C ⟨i, hi'⟩).surjective ⟨s', hs'⟩
        exact ⟨s.1, s.2, by rw [ht ⟨i, hi'⟩ s, hs]⟩
      · intro m hm s hs
        have hm' : m < n + 1 := Nat.lt_succ_of_le (hm.trans hi)
        have h1 := ht ⟨i, hi'⟩ ⟨s, hs⟩
        have h2 := ht ⟨m, hm'⟩ ⟨PrefixState.restrict hm s, X.restrict_mem_reached hm hs⟩
        show PrefixState.restrict hm (t i s) = t m (PrefixState.restrict hm s)
        rw [h1, h2]
        exact hres ⟨m, hm'⟩ ⟨i, hi'⟩ hm ⟨s, hs⟩
    · have hi' : i < n + 1 := Nat.lt_succ_of_le hi
      have := ht ⟨i, hi'⟩ ⟨X.prefixMap i ω, ω, rfl⟩
      rw [this]
      exact hal ⟨i, hi'⟩ ω

/-- Theorem 246, item 2. A recoding `x ↦ A x + b` of the class of Theorem 246 aligns every prefix in
the sense of Definition 241: for every `i` the map `C_i : S_i → S'_i` that sends the state `s` of
the first `i` positions to the restriction to the first `i` positions of `A` applied to `s` extended
by zeros, plus the restriction of `b`, is defined on the reached set and satisfies
`C_i(X_i(ω)) = X'_i(ω)` for all texts `ω`. The linear class is the case `b = 0`. -/
theorem affineRecodings_alignsPrefix (X X' : Representation Ω E)
    (t : (affineRecodings Ω E).Transformation)
    (hadm : (affineRecodings Ω E).admissible t X X') (hal : (affineRecodings Ω E).aligns t X X')
    (i : ℕ) :
    ∃ C : X.reached i → X'.reached i, X.AlignsPrefix X' i C ∧
      ∀ s, (C s : PrefixState E i) =
        prefixRestriction E i (t.1 (prefixExtension E i s.1)) + prefixRestriction E i t.2 := by
  have hA : IsBlockLowerTriangular t.1.toLinearMap := hadm
  have hext : ∀ (u : PrefixState E i) (k : Fin n) (hk : k.val < i),
      prefixExtension E i u k = u ⟨k, hk⟩ := fun u k hk => by simp [prefixExtension, hk]
  have hres : ∀ x, prefixRestriction E i (t.1 x) =
      prefixRestriction E i (t.1 (prefixExtension E i (prefixRestriction E i x))) := by
    intro x
    funext j
    show t.1 x j.1 = t.1 (prefixExtension E i (prefixRestriction E i x)) j.1
    apply hA.apply_eq t.1.toLinearMap
    intro k hk
    have hk' : k.val < i := lt_of_le_of_lt hk j.2
    rw [hext _ k hk']
    rfl
  have key : ∀ ω, prefixRestriction E i (t.1 (prefixExtension E i (X.prefixMap i ω))) +
      prefixRestriction E i t.2 = X'.prefixMap i ω := by
    intro ω
    have e1 : X.prefixMap i ω = prefixRestriction E i (X.fullState ω) := rfl
    have e2 : X'.prefixMap i ω = prefixRestriction E i (X'.fullState ω) := rfl
    rw [e1, ← hres, ← map_add, e2, ← hal ω]
  refine ⟨fun s => ⟨prefixRestriction E i (t.1 (prefixExtension E i s.1)) +
      prefixRestriction E i t.2, ?_⟩, fun ω => key ω, fun s => rfl⟩
  obtain ⟨ω, hω⟩ := s.2
  exact ⟨ω, by rw [← key ω, hω]⟩

end Alignment

end

end LTIntRelease.LTInt.Ch3
