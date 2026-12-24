/- Helper lemmas of Section 3.2 "Functional invariants" (Chapter 3): the algebra of distinctions as
the fiber algebra of the prefix map, flat coordinates of the prefix states, the growth of the affine
readings by one block, and the reached bijections of Lemma 251. -/
import LTIntRelease.Chapter03.Section02.Lemmas.Transport

namespace LTIntRelease.LTInt.Ch3
set_option linter.unusedSectionVars false
noncomputable section
universe u v w

/-! ### The algebra of distinctions and the fibers of the prefix map -/

section Fibers
variable {Ω : Type u} {n : ℕ} {E : Fin n → Type v}
  [∀ j, AddCommGroup (E j)] [∀ j, Module ℝ (E j)]

theorem distinctionAlgebra_eq_fiberAlgebra (X : Representation Ω E) (i : ℕ) :
    X.distinctionAlgebra i = P03.fiberAlgebra (X.prefixMap i) :=
  Subalgebra.ext fun _ => ⟨fun h a b hab => h (a, b) hab, fun h p hp => h p.1 p.2 hp⟩

theorem distinguishability_eq_iff (X X' : Representation Ω E) (i : ℕ) :
    X.distinguishability i = X'.distinguishability i ↔
      P03.SameFibers (X.prefixMap i) (X'.prefixMap i) :=
  ⟨fun h a b => Set.ext_iff.1 h (a, b), fun h => Set.ext fun p => h p.1 p.2⟩

theorem distinctionAlgebra_eq_iff (X X' : Representation Ω E) (i : ℕ) :
    X.distinctionAlgebra i = X'.distinctionAlgebra i ↔
      X.distinguishability i = X'.distinguishability i := by
  rw [distinguishability_eq_iff, distinctionAlgebra_eq_fiberAlgebra,
    distinctionAlgebra_eq_fiberAlgebra, ← P03.fiber_eq_iff]
  constructor
  · intro h
    ext f
    exact Subalgebra.ext_iff.1 h f
  · intro h
    exact Subalgebra.ext fun f => Submodule.ext_iff.1 h f

/-- The primitive idempotents of a subalgebra with the same elements as the fiber algebra of a map
are the minimal nonzero idempotents of the fiber algebra. -/
theorem isPrimitiveIdempotent_iff_fiber {O X : Type*} (x : O → X) (S : Subalgebra ℝ (O → ℝ))
    (hS : ∀ f, f ∈ S ↔ f ∈ P03.fiberAlgebra x) (e : S) :
    IsPrimitiveIdempotent e ↔ P03.PrimitiveFiberIdempotent x (e : O → ℝ) := by
  constructor
  · rintro ⟨hid, hne, hmin⟩
    refine ⟨(hS _).1 e.2, ?_, ?_, ?_⟩
    · exact congrArg Subtype.val hid
    · exact fun h => hne (Subtype.ext h)
    · intro f hf hff hfe hf0
      let fS : S := ⟨f, (hS f).2 hf⟩
      have h1 : fS * fS = fS := Subtype.ext hff
      have h2 : fS * e = fS := Subtype.ext hfe
      have h3 : e * e = e := hid
      have hg : IsIdempotentElem (e - fS) := by
        show (e - fS) * (e - fS) = e - fS
        linear_combination h3 - 2 * h2 + h1
      have hm := hmin fS (e - fS) h1 hg (by linear_combination h2 - h1)
        (by linear_combination h2 - h1) (by abel)
      rcases hm with h | h
      · exact absurd (congrArg Subtype.val h) hf0
      · exact congrArg Subtype.val (sub_eq_zero.1 h).symm
  · rintro ⟨hmem, hee, hne, hmin⟩
    refine ⟨Subtype.ext hee, fun h => hne (congrArg Subtype.val h), ?_⟩
    intro f g hf hg hfg hgf hsum
    have hf' : f * f = f := hf
    have hfe : f * e = f := by
      rw [← hsum]
      linear_combination hf' + hfg
    by_cases h0 : f = 0
    · exact Or.inl h0
    · right
      have hf2 := hmin (f : O → ℝ) ((hS (f : O → ℝ)).1 f.2) (congrArg Subtype.val hf')
        (congrArg Subtype.val hfe) (fun h => h0 (Subtype.ext h))
      have hfe' : f = e := Subtype.ext hf2
      have h := hsum
      rw [hfe'] at h
      linear_combination h

theorem fiberIndicator_eq (X : Representation Ω E) (i : ℕ) [DecidableEq (PrefixState E i)]
    (ω : Ω) :
    P03.fiberIndicator (X.prefixMap i) ⟨X.prefixMap i ω, ω, rfl⟩ =
      Set.indicator {ω' | (ω', ω) ∈ X.distinguishability i} (1 : Ω → ℝ) := by
  classical
  funext ω'
  by_cases h : X.prefixMap i ω' = X.prefixMap i ω
  · have hm : ω' ∈ {ω' | (ω', ω) ∈ X.distinguishability i} := h
    rw [Set.indicator_apply, if_pos hm]
    simp [P03.fiberIndicator, h]
  · have hm : ω' ∉ {ω' | (ω', ω) ∈ X.distinguishability i} := h
    rw [Set.indicator_apply, if_neg hm]
    simp [P03.fiberIndicator, h]

theorem prefixState_zero_eq (s t : PrefixState E 0) : s = t :=
  funext fun j => absurd j.2 (Nat.not_lt_zero _)

theorem distinguishability_zero (X : Representation Ω E) :
    X.distinguishability 0 = Set.univ :=
  Set.eq_univ_of_forall fun _ => prefixState_zero_eq _ _

/-- Reached bijections preserve the distinguishability relations of the prefixes `i ≤ n`. -/
theorem distinguishability_eq_of_equivalent (X X' : Representation Ω E)
    (h : (reachedBijections Ω E).Equivalent X X') (i : ℕ) (hi : i ≤ n) :
    X.distinguishability i = X'.distinguishability i := by
  obtain ⟨t, hadm, hal⟩ := h
  have hbij := fun i hi => (hadm i hi).1
  apply Set.ext
  rintro ⟨a, b⟩
  have ha := hal i hi a
  have hb := hal i hi b
  constructor
  · intro hab
    show X'.prefixMap i a = X'.prefixMap i b
    rw [← ha, ← hb]
    exact congrArg (t i) hab
  · intro hab
    show X.prefixMap i a = X.prefixMap i b
    refine (hbij i hi).injOn ⟨a, rfl⟩ ⟨b, rfl⟩ ?_
    rw [ha, hb]
    exact hab

/-- Equal distinguishability relations of the prefixes `i ≤ n` give a family of reached bijections
that aligns the two representations. -/
theorem equivalent_of_distinguishability_eq (X X' : Representation Ω E)
    (h : ∀ i ≤ n, X.distinguishability i = X'.distinguishability i) :
    (reachedBijections Ω E).Equivalent X X' := by
  classical
  let t : ∀ i : ℕ, PrefixState E i → PrefixState E i := fun i s =>
    if hs : s ∈ X.reached i then X'.prefixMap i (Classical.choose hs) else s
  have hK : ∀ i ≤ n, ∀ a b, X.prefixMap i a = X.prefixMap i b ↔
      X'.prefixMap i a = X'.prefixMap i b :=
    fun i hi => (distinguishability_eq_iff X X' i).1 (h i hi)
  have key : ∀ i ≤ n, ∀ ω, t i (X.prefixMap i ω) = X'.prefixMap i ω := by
    intro i hi ω
    have hs : X.prefixMap i ω ∈ X.reached i := ⟨ω, rfl⟩
    show (if hs : X.prefixMap i ω ∈ X.reached i then
      X'.prefixMap i (Classical.choose hs) else X.prefixMap i ω) = _
    rw [dif_pos hs]
    exact (hK i hi _ _).1 (Classical.choose_spec hs)
  refine Exists.intro t (And.intro ?_ ?_)
  · intro i hi
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · rintro s ⟨a, rfl⟩
      rw [key i hi]
      exact ⟨a, rfl⟩
    · rintro s ⟨a, rfl⟩ s' ⟨b, rfl⟩ hab
      rw [key i hi, key i hi] at hab
      exact (hK i hi a b).2 hab
    · rintro s ⟨a, rfl⟩
      exact ⟨X.prefixMap i a, ⟨a, rfl⟩, key i hi a⟩
    · intro m hm s
      rintro ⟨a, rfl⟩
      rw [key i hi a]
      have hmn : m ≤ n := hm.trans hi
      exact (key m hmn a).symm
  · intro i hi ω
    exact key i hi ω

end Fibers

/-! ### Flat coordinates of the prefix states -/

section Flat
variable {Ω : Type u} {n : ℕ} {E : Fin n → Type v}
  [∀ j, AddCommGroup (E j)] [∀ j, Module ℝ (E j)] [∀ j, FiniteDimensional ℝ (E j)]

/-- Flat coordinates of the space of the prefix of length `i`, from a basis. -/
def flatEquiv (E : Fin n → Type v) [∀ j, AddCommGroup (E j)] [∀ j, Module ℝ (E j)]
    [∀ j, FiniteDimensional ℝ (E j)] (i : ℕ) :
    PrefixState E i ≃ₗ[ℝ] (Fin (Module.finrank ℝ (PrefixState E i)) → ℝ) :=
  (Module.finBasis ℝ (PrefixState E i)).equivFun

/-- The states of the prefix of length `i` in flat coordinates. -/
def Representation.flat (X : Representation Ω E) (i : ℕ) :
    Ω → Fin (Module.finrank ℝ (PrefixState E i)) → ℝ :=
  fun ω => flatEquiv E i (X.prefixMap i ω)

theorem range_table_equiv {O : Type*} {S T : Type*} [AddCommGroup S] [Module ℝ S] [AddCommGroup T]
    [Module ℝ T] (e : S ≃ₗ[ℝ] T) (x : O → S) :
    LinearMap.range (P03.coefficientTable (fun a => e (x a))) =
      LinearMap.range (P03.coefficientTable x) := by
  apply le_antisymm
  · rintro f ⟨φ, rfl⟩
    exact ⟨φ.comp e.toLinearMap, rfl⟩
  · rintro f ⟨ψ, rfl⟩
    refine ⟨ψ.comp e.symm.toLinearMap, ?_⟩
    funext a
    show ψ (e.symm (e (x a))) = ψ (x a)
    rw [LinearEquiv.symm_apply_apply]

theorem linearReadings_eq_span_flat (X : Representation Ω E) (i : ℕ) :
    X.linearReadings i = Submodule.span ℝ (P03.coordinates (X.flat i)) := by
  rw [linearReadings_eq_range, ← range_table_equiv (flatEquiv E i)]
  exact P03.coefficientTable_range_eq_span (X.flat i)

theorem affineReadings_eq_flat (X : Representation Ω E) (i : ℕ) :
    X.affineReadings i = P03.affineSpace (X.flat i) := by
  unfold Representation.affineReadings P03.affineSpace
  rw [linearReadings_eq_span_flat]
  apply le_antisymm
  · apply Submodule.span_le.2
    rintro f (hf | hf)
    · exact Submodule.subset_span (Or.inr hf)
    · exact Submodule.span_mono Set.subset_union_left hf
  · apply Submodule.span_le.2
    rintro f (hf | hf)
    · exact Submodule.subset_span (Or.inr (Submodule.subset_span hf))
    · exact Submodule.subset_span (Or.inl hf)

theorem fiberAlgebra_flat (X : Representation Ω E) (i : ℕ) :
    P03.fiberAlgebra (X.flat i) = P03.fiberAlgebra (X.prefixMap i) :=
  Subalgebra.ext fun _ =>
    ⟨fun h a b hab => h a b (by simp only [Representation.flat, hab]),
      fun h a b hab => h a b ((flatEquiv E i).injective hab)⟩

theorem fiberSpace_flat (X : Representation Ω E) (i : ℕ) :
    P03.fiberSpace (X.flat i) = P03.fiberSpace (X.prefixMap i) :=
  Submodule.ext fun _ =>
    ⟨fun h a b hab => h a b (by simp only [Representation.flat, hab]),
      fun h a b hab => h a b ((flatEquiv E i).injective hab)⟩

theorem finrank_prefixState (i : ℕ) :
    Module.finrank ℝ (PrefixState E i) = ∑ j : {j : Fin n // j.val < i}, Module.finrank ℝ (E j.1) :=
  Module.finrank_pi_fintype ℝ

theorem finrank_blockState (p : Fin n) :
    Module.finrank ℝ (BlockState E p.val) = Module.finrank ℝ (E p) := by
  rw [Module.finrank_pi_fintype ℝ, Finset.sum_eq_single (⟨p, rfl⟩ : {j : Fin n // j.val = p.val})]
  · intro j _ hj
    exact absurd (Subtype.ext (Fin.ext j.2)) hj
  · intro h
    exact absurd (Finset.mem_univ _) h

end Flat

/-! ### Growth of the affine readings by one block -/

section Growth
variable {Ω : Type u} {n : ℕ} {E : Fin n → Type v}
  [∀ j, AddCommGroup (E j)] [∀ j, Module ℝ (E j)] [∀ j, FiniteDimensional ℝ (E j)]

/-- The readings of the prefix of length `i + 1` with the constant coordinate `ι` are those of the
prefix of length `i` together with the readings of the block of the position `i`. -/
theorem range_table_succ (ι : ℝ) (X : Representation Ω E) (i : ℕ) :
    LinearMap.range (P03.coefficientTable (fun ω => (ι, X.prefixMap (i + 1) ω))) =
      LinearMap.range (P03.coefficientTable (fun ω => (ι, X.prefixMap i ω))) ⊔
      LinearMap.range (P03.coefficientTable
        (fun ω => (splitEquiv E i (X.prefixMap (i + 1) ω)).2)) := by
  apply le_antisymm
  · rintro f ⟨φ, rfl⟩
    obtain ⟨u, w, hφ⟩ : ∃ (u : Module.Dual ℝ (AugState E i)) (w : Module.Dual ℝ (BlockState E i)),
        φ = (P03.prefixCoefficientDecomp (augSplit E i)).symm (u, w) :=
      ⟨((P03.prefixCoefficientDecomp (augSplit E i)) φ).1,
        ((P03.prefixCoefficientDecomp (augSplit E i)) φ).2, by simp⟩
    subst hφ
    refine Submodule.mem_sup.2
      ⟨P03.coefficientTable (fun ω => (ι, X.prefixMap i ω)) u, ⟨u, rfl⟩,
        P03.coefficientTable (fun ω => (splitEquiv E i (X.prefixMap (i + 1) ω)).2) w, ⟨w, rfl⟩,
        ?_⟩
    funext ω
    exact (P03.prefixCoefficientDecomp_apply (augSplit E i) u w
      (ι, X.prefixMap (i + 1) ω)).symm
  · apply sup_le
    · rintro f ⟨u, rfl⟩
      refine ⟨(P03.prefixCoefficientDecomp (augSplit E i)).symm (u, 0), ?_⟩
      funext ω
      show (P03.prefixCoefficientDecomp (augSplit E i)).symm (u, 0) (ι, X.prefixMap (i + 1) ω) =
        u (ι, X.prefixMap i ω)
      rw [P03.prefixCoefficientDecomp_apply]
      change u (ι, X.prefixMap i ω) + (0 : Module.Dual ℝ (BlockState E i)) _ = _
      simp
    · rintro f ⟨w, rfl⟩
      refine ⟨(P03.prefixCoefficientDecomp (augSplit E i)).symm (0, w), ?_⟩
      funext ω
      show (P03.prefixCoefficientDecomp (augSplit E i)).symm (0, w) (ι, X.prefixMap (i + 1) ω) =
        w (splitEquiv E i (X.prefixMap (i + 1) ω)).2
      rw [P03.prefixCoefficientDecomp_apply]
      simp only [LinearMap.zero_apply, zero_add]
      try rfl

end Growth

end

end LTIntRelease.LTInt.Ch3
