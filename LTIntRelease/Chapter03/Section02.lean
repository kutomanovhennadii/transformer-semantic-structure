/- Chapter 3, Section 3.2 of the paper: "Functional invariants".
Definitions 244, 247; Theorem 246; Lemma 250; Lemma 251. The examples and remarks (245, 248, 249,
252) are not formalized. After Theorem 246 stands its corollary for the computation of Definition 238
(`boundary_linear_flags_iff`). -/
import LTIntRelease.Chapter03.Section02.Definitions
import LTIntRelease.Chapter03.Section02.Lemmas

namespace LTIntRelease.LTInt.Ch3
noncomputable section
universe u v

/- Definition 244: `Representation.linearReadings` (`L_i`), `Representation.affineReadings` (`M_i`),
`Representation.distinguishability` (`K_i`), `Representation.distinctionAlgebra` (`A_i`) and
`Representation.coordinateFunction` in `Section02/Definitions.lean`. The space `H = ℝ^Ω` is
`Ω → ℝ`. -/

/-- Theorem 246. Completeness of the linear and affine flags: for the invertible linear
transformations of the sequence with a block lower-triangular matrix the flag `(L_i)_{i=1}^n` is a
complete invariant of the representation, and for the invertible affine transformations of the same
type the flag `(M_i)_{i=1}^n` is a complete invariant. The theorem is stated for every label set `Ω`
(the paper takes `Ω` finite and nonempty; the representation of the computation of Definition 241 is
an instance). -/
theorem flags_complete {Ω : Type u} {n : ℕ} {E : Fin n → Type v}
    [∀ j, AddCommGroup (E j)] [∀ j, Module ℝ (E j)] [∀ j, FiniteDimensional ℝ (E j)] :
    -- 1. the flag `(L_i)` is a complete invariant for the block lower-triangular linear maps
    (linearRecodings Ω E).IsCompleteInvariant
      (fun X : Representation Ω E => fun i : Fin n => X.linearReadings (i.val + 1)) ∧
    -- 2. the flag `(M_i)` is a complete invariant for the invertible affine maps of the same type
    (affineRecodings Ω E).IsCompleteInvariant
      (fun X : Representation Ω E => fun i : Fin n => X.affineReadings (i.val + 1)) := by
  refine And.intro (And.intro ?_ ?_) (And.intro ?_ ?_)
  · rintro X X' ⟨C, hC, hal⟩
    funext i
    exact (readings_eq_of_affine C hC 0 X X' (fun ω => by rw [add_zero]; exact hal ω)
      (i.val + 1)).2 rfl
  · intro X X' hf
    obtain ⟨A, b, hA, hAb⟩ := exists_blockLowerTriangular_transport 0 X X' (fun i hi => by
      rw [range_table_zero, range_table_zero]
      exact congrFun hf ⟨i, hi⟩)
    exact Exists.intro A ⟨hA, by intro ω; simpa using hAb ω⟩
  · rintro X X' ⟨t, ht, hal⟩
    funext i
    exact (readings_eq_of_affine t.1 ht t.2 X X' hal (i.val + 1)).1
  · intro X X' hf
    obtain ⟨A, b, hA, hAb⟩ := exists_blockLowerTriangular_transport 1 X X' (fun i hi => by
      rw [range_table_one, range_table_one]
      exact congrFun hf ⟨i, hi⟩)
    exact Exists.intro (A, b) ⟨hA, by intro ω; simpa using hAb ω⟩

open LTIntRelease.LTInt.Ch1 in
/-- Theorem 246 for the computation of Definition 238 (a corollary of item 1). Let `B` be a boundary
of the computation, `I'` a second instance of the same profile at the same boundary and external data
(`{B with I := I'}`), and let `Ω` be a family of texts that are admissible for both instances. Then
the flags `(L_i)` of the representations of `B` and of the boundary with the second instance are equal
if and only if one invertible linear map `C` of the sequences with a block lower-triangular matrix
carries the prefix computation of `B` on every text of `Ω` to the prefix computation of the second
instance. The two representations have the same type, since the spaces of the positions are the
spaces of the live arguments of the division, which does not depend on the instance. -/
theorem boundary_linear_flags_iff {σ : ArchitectureProfile} (B : Boundary σ)
    (I' : ArchitectureInstance σ) (Ω : B.TextFamily)
    (hΩ' : ∀ a ∈ Ω.texts, σ.Admissible a ({B with I := I'} : Boundary σ).params) :
    (∀ i : Fin B.n, (B.representation Ω).linearReadings (i.val + 1) =
        (({B with I := I'} : Boundary σ).representation ⟨Ω.texts, Ω.nonempty, hΩ'⟩).linearReadings
          (i.val + 1)) ↔
      ∃ C : ((j : Fin B.n) → B.PositionSpace) ≃ₗ[ℝ] ((j : Fin B.n) → B.PositionSpace),
        IsBlockLowerTriangular C.toLinearMap ∧
          ∀ a ∈ Ω.texts,
            C (B.prefixComputation a) = ({B with I := I'} : Boundary σ).prefixComputation a := by
  have hflag := (flags_complete (Ω := Ω.Label) (E := fun _ : Fin B.n => B.PositionSpace)).1
  constructor
  · intro h
    obtain ⟨C, hC, hal⟩ := hflag.2 (B.representation Ω)
      (({B with I := I'} : Boundary σ).representation ⟨Ω.texts, Ω.nonempty, hΩ'⟩) (funext h)
    exact ⟨C, hC, fun a ha => hal ⟨a, ha⟩⟩
  · rintro ⟨C, hC, hal⟩ i
    have := hflag.1 (B.representation Ω)
      (({B with I := I'} : Boundary σ).representation ⟨Ω.texts, Ω.nonempty, hΩ'⟩)
      (Exists.intro C ⟨hC, fun ω => hal ω.1 ω.2⟩)
    exact congrFun this i

/- Definition 247: `prefixRestriction`, `suffixKernel` and `causalFlag` in
`Section02/Definitions.lean`; that the causal flag increases from the zero subspace to the whole
space (`causalFlag_zero`, `causalFlag_last`, `causalFlag_mono`) and that the invertible maps that
preserve it are exactly the block lower-triangular maps of Theorem 246
(`isBlockLowerTriangular_iff_map_causalFlag`) are in `Section02/Lemmas/Flag.lean`. -/

/-- Lemma 250. Algebra of distinctions, for a finite set `Ω` of texts. The prefix `i` is the prefix of
`i` positions; items 1-4 hold for every `i`, and item 5 compares the prefix of a position with the
prefix before it. -/
theorem algebra_of_distinctions {Ω : Type u} [Finite Ω] {n : ℕ} {E : Fin n → Type v}
    [∀ j, AddCommGroup (E j)] [∀ j, Module ℝ (E j)] [∀ j, FiniteDimensional ℝ (E j)]
    (X : Representation Ω E) :
    -- 1. `A_i` is the unital algebra generated by `M_i`: `A_i = ℝ[M_i]`
    (∀ i : ℕ, X.distinctionAlgebra i = Algebra.adjoin ℝ (X.affineReadings i : Set (Ω → ℝ))) ∧
    -- 2. the primitive idempotents of `A_i` are the indicators of the classes of `K_i`
    (∀ i : ℕ, ∀ e : X.distinctionAlgebra i, IsPrimitiveIdempotent e ↔
      ∃ ω : Ω, (e : Ω → ℝ) = Set.indicator {ω' | (ω', ω) ∈ X.distinguishability i} 1) ∧
    -- 3. `dim A_i = |X_i(Ω)|`
    (∀ i : ℕ, Module.finrank ℝ (X.distinctionAlgebra i) = Nat.card (X.reached i)) ∧
    -- 4. `dim M_i ≤ min (1 + ∑_{j ≤ i} dim E_j, |X_i(Ω)|)`
    (∀ i : ℕ, Module.finrank ℝ (X.affineReadings i) ≤
      min (1 + ∑ j : {j : Fin n // j.val < i}, Module.finrank ℝ (E j.1))
        (Nat.card (X.reached i))) ∧
    -- 5. `0 ≤ dim M_i - dim M_{i-1} ≤ dim E_i` (adding the position `p` to the prefix of length `p`)
    (∀ p : Fin n,
      0 ≤ (Module.finrank ℝ (X.affineReadings (p.val + 1)) : ℤ) -
        Module.finrank ℝ (X.affineReadings p.val) ∧
      (Module.finrank ℝ (X.affineReadings (p.val + 1)) : ℤ) -
        Module.finrank ℝ (X.affineReadings p.val) ≤ Module.finrank ℝ (E p)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i
    rw [distinctionAlgebra_eq_fiberAlgebra, ← fiberAlgebra_flat X i,
      P03.fiberAlgebra_eq_affineAdjoin (X.flat i), affineReadings_eq_flat]
  · intro i e
    classical
    rw [isPrimitiveIdempotent_iff_fiber (X.prefixMap i) (X.distinctionAlgebra i)
      (fun f => by rw [distinctionAlgebra_eq_fiberAlgebra]) e, P03.primitiveFiberIdempotent_iff]
    constructor
    · rintro ⟨⟨z, ω, hω⟩, hz⟩
      subst hω
      exact ⟨ω, hz.trans (fiberIndicator_eq X i ω)⟩
    · rintro ⟨ω, hω⟩
      exact ⟨⟨X.prefixMap i ω, ω, rfl⟩, hω.trans (fiberIndicator_eq X i ω).symm⟩
  · intro i
    rw [distinctionAlgebra_eq_fiberAlgebra, ← Subalgebra.finrank_toSubmodule]
    exact P03.fiberSpace_finrank (X.prefixMap i)
  · intro i
    have hb := P03.affineSpace_finrank_bounds (X.flat i)
    rw [← affineReadings_eq_flat] at hb
    refine le_min ?_ ?_
    · refine (hb.trans (min_le_left _ _)).trans ?_
      rw [Fintype.card_fin, finrank_prefixState]
    · calc Module.finrank ℝ (X.affineReadings i)
          = Module.finrank ℝ (P03.affineSpace (X.flat i)) := by rw [affineReadings_eq_flat]
        _ ≤ Module.finrank ℝ (P03.fiberSpace (X.flat i)) :=
          Submodule.finrank_mono (P03.affine_le_fiber _)
        _ = Module.finrank ℝ (P03.fiberSpace (X.prefixMap i)) := by rw [fiberSpace_flat]
        _ = Nat.card (X.reached i) := P03.fiberSpace_finrank (X.prefixMap i)
  · intro p
    have e1 := range_table_one X (p.val + 1)
    have e2 := range_table_one X p.val
    have hsup : X.affineReadings (p.val + 1) = X.affineReadings p.val ⊔
        LinearMap.range (P03.coefficientTable
          (fun ω => (splitEquiv E p.val (X.prefixMap (p.val + 1) ω)).2)) := by
      rw [← e1, ← e2]
      exact range_table_succ 1 X p.val
    have hg := P03.affinePrefix_growth (X.affineReadings p.val)
      (P03.coefficientTable (fun ω => (splitEquiv E p.val (X.prefixMap (p.val + 1) ω)).2))
    rw [← hsup] at hg
    have hd : Module.finrank ℝ (Module.Dual ℝ (BlockState E p.val)) =
        Module.finrank ℝ (E p) := by
      rw [Subspace.dual_finrank_eq, finrank_blockState]
    rw [hd] at hg
    omega

/-- Lemma 251. Completeness of the invariant of reached bijections. The relations `(K_i)_{i=1}^n`
form a complete invariant relative to the families of bijections `C_i : S_i → S'_i` of the reached
sets that are consistent with the prefix restrictions and with the labels of the texts; equality of
the collections `(K_i)` is equivalent to equality of the collections `(A_i)`, which are therefore
also a complete invariant. -/
theorem reached_bijections_complete {Ω : Type u} {n : ℕ} {E : Fin n → Type v}
    [∀ j, AddCommGroup (E j)] [∀ j, Module ℝ (E j)] :
    -- 1. `(K_i)_{i=1}^n` is a complete invariant
    (reachedBijections Ω E).IsCompleteInvariant
      (fun X : Representation Ω E => fun i : Fin n => X.distinguishability (i.val + 1)) ∧
    -- 2. equality of `(K_i)` is equivalent to equality of `(A_i)` ...
    (∀ X X' : Representation Ω E,
      (∀ i : Fin n, X.distinguishability (i.val + 1) = X'.distinguishability (i.val + 1)) ↔
        (∀ i : Fin n, X.distinctionAlgebra (i.val + 1) = X'.distinctionAlgebra (i.val + 1))) ∧
    -- 2. ... so `(A_i)_{i=1}^n` is also a complete invariant
    (reachedBijections Ω E).IsCompleteInvariant
      (fun X : Representation Ω E => fun i : Fin n => X.distinctionAlgebra (i.val + 1)) := by
  have h1 : (reachedBijections Ω E).IsCompleteInvariant
      (fun X : Representation Ω E => fun i : Fin n => X.distinguishability (i.val + 1)) := by
    refine And.intro (fun X X' h => funext fun i =>
      distinguishability_eq_of_equivalent X X' h _ (Nat.succ_le_of_lt i.2)) (fun X X' hf => ?_)
    refine equivalent_of_distinguishability_eq X X' fun i hi => ?_
    cases i with
    | zero => rw [distinguishability_zero, distinguishability_zero]
    | succ i => exact congrFun hf ⟨i, hi⟩
  refine ⟨h1, fun X X' => forall_congr' fun i => (distinctionAlgebra_eq_iff X X' _).symm, ?_⟩
  exact And.intro (fun X X' h => funext fun i => (distinctionAlgebra_eq_iff X X' _).2
    (congrFun (And.left h1 X X' h) i)) (fun X X' hf => And.right h1 X X' (funext fun i =>
      (distinctionAlgebra_eq_iff X X' _).1 (congrFun hf i)))

end

end LTIntRelease.LTInt.Ch3
