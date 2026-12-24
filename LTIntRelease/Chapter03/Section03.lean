/- Chapter 3, Section 3.3 of the paper: "Marked reading interfaces".
Definition 253; Lemma 254; Lemma 255; Theorem 256. -/
import LTIntRelease.Chapter03.Section03.Definitions
import LTIntRelease.Chapter03.Section03.Lemmas

namespace LTIntRelease.LTInt.Ch3
noncomputable section
universe u v w

/- Definition 253: `Representation.Reader` (the reader `r : S_i → Y`), `Representation.Reader.observable`
(the function `y = r ∘ X_i` on texts) and `Representation.Reader.IsCarried` (the marking: the reader is
carried along with the alignment and the coordinates of the result do not change) in
`Section03/Definitions.lean`. -/

/-- Lemma 254. Alignment of the reading: if a map `C_i : S_i → S'_i` aligns the representations
`X_i` and `X'_i`, then for fixed reading coordinates `r' ∘ C_i = r` on `S_i` if and only if
`r' ∘ X'_i = r ∘ X_i` on `Ω`. -/
theorem alignment_of_reading {Ω : Type u} {n : ℕ} {E : Fin n → Type v} {Y : Type w}
    (X X' : Representation Ω E) (i : ℕ) (C : X.reached i → X'.reached i)
    (hC : X.AlignsPrefix X' i C) (r : X.Reader i Y) (r' : X'.Reader i Y) :
    r.IsCarried r' C ↔ r'.observable = r.observable := by
  have key : ∀ ω, C ⟨X.prefixMap i ω, ω, rfl⟩ = ⟨X'.prefixMap i ω, ω, rfl⟩ :=
    fun ω => Subtype.ext (hC ω)
  constructor
  · intro h
    funext ω
    show r'.read ⟨X'.prefixMap i ω, ω, rfl⟩ = r.read ⟨X.prefixMap i ω, ω, rfl⟩
    rw [← key ω]
    exact h _
  · intro h s
    obtain ⟨v, ω, rfl⟩ := s
    rw [key ω]
    exact congrFun h ω

/-- Lemma 255. Extension of an isomorphism that preserves the reading: for linear readers `R, R'`
with the same image on a finite-dimensional space `Φ`, every isomorphism `c : T → T'` of subspaces
with `R' c = R` on `T` extends to an invertible linear map `C` of `Φ` with `R' C = R`. -/
theorem extend_reading_equiv {Φ : Type u} {Y : Type w} [AddCommGroup Φ] [Module ℝ Φ]
    [FiniteDimensional ℝ Φ] [AddCommGroup Y] [Module ℝ Y] (R R' : Φ →ₗ[ℝ] Y)
    (hRR' : LinearMap.range R = LinearMap.range R') (T T' : Submodule ℝ Φ) (c : T ≃ₗ[ℝ] T')
    (hc : ∀ t : T, R' (c t) = R t) :
    ∃ C : Φ ≃ₗ[ℝ] Φ, (∀ t : T, C t = c t) ∧ ∀ w : Φ, R' (C w) = R w :=
  P03.extend_reader_equiv R R' T T' c hRR' hc

/-- Theorem 256. Complete marked flag invariant. For a table of states `V : U → W`, a joint linear
reader `R : W → Y` and a flag `0 = F_0 ⊆ ⋯ ⊆ F_n = W`, the triple `((V⁻¹F_i)_i, (R F_i)_i, R V)` is a
complete invariant of the action `(V, R) ↦ (C V, R C⁻¹)` of the invertible maps with `C F_i = F_i`;
for `n = 1` it reduces to `(ker V, im R, R V)`. -/
theorem complete_marked_flag_invariant {U : Type u} {W : Type v} {Y : Type w}
    [AddCommGroup U] [Module ℝ U] [FiniteDimensional ℝ U]
    [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]
    [AddCommGroup Y] [Module ℝ Y] [FiniteDimensional ℝ Y]
    (n : ℕ) (F : ℕ → Submodule ℝ W) (hmono : ∀ i < n, F i ≤ F (i + 1)) (h0 : F 0 = ⊥)
    (hn : F n = ⊤) :
    -- 1. the triple of the preimages of the flag, the images of the flag and the composition
    (markedFlagActions U W Y n F).IsCompleteInvariant
      (fun p : (U →ₗ[ℝ] W) × (W →ₗ[ℝ] Y) =>
        ((fun i : Fin (n + 1) => (F i.val).comap p.1, fun i : Fin (n + 1) => (F i.val).map p.2),
          p.2.comp p.1)) ∧
    -- 2. for `n = 1` the triple reduces to `(ker V, im R, R V)`
    (n = 1 →
      (∀ p : (U →ₗ[ℝ] W) × (W →ₗ[ℝ] Y),
        (F 0).comap p.1 = LinearMap.ker p.1 ∧ (F 1).comap p.1 = ⊤ ∧ (F 0).map p.2 = ⊥ ∧
          (F 1).map p.2 = LinearMap.range p.2) ∧
      (markedFlagActions U W Y n F).IsCompleteInvariant
        (fun p : (U →ₗ[ℝ] W) × (W →ₗ[ℝ] Y) =>
          (LinearMap.ker p.1, LinearMap.range p.2, p.2.comp p.1))) := by
  refine And.intro (And.intro ?_ ?_) ?_
  · intro p p' h
    rw [markedFlag_equivalent_iff n F hmono h0 hn] at h
    obtain ⟨hfl, hcomp⟩ := h
    exact Prod.ext (Prod.ext (funext fun i => (hfl i.val (Nat.lt_succ_iff.1 i.2)).1)
      (funext fun i => (hfl i.val (Nat.lt_succ_iff.1 i.2)).2)) hcomp
  · intro p p' h
    rw [markedFlag_equivalent_iff n F hmono h0 hn]
    refine ⟨fun i hi => ⟨?_, ?_⟩, congrArg Prod.snd h⟩
    · exact congrFun (congrArg (fun z => z.1.1) h) ⟨i, Nat.lt_succ_of_le hi⟩
    · exact congrFun (congrArg (fun z => z.1.2) h) ⟨i, Nat.lt_succ_of_le hi⟩
  · rintro rfl
    have e1 : ∀ p p' : (U →ₗ[ℝ] W) × (W →ₗ[ℝ] Y),
        (markedFlagActions U W Y 1 F).Equivalent p p' ↔
          (LinearMap.ker p.1 = LinearMap.ker p'.1 ∧ LinearMap.range p.2 = LinearMap.range p'.2 ∧
            p.2.comp p.1 = p'.2.comp p'.1) := by
      intro p p'
      rw [markedFlag_equivalent_iff 1 F hmono h0 hn p p']
      have hall : ∀ P : ℕ → Prop, (∀ i ≤ 1, P i) ↔ P 0 ∧ P 1 := fun P =>
        ⟨fun h => ⟨h 0 (by omega), h 1 le_rfl⟩, fun h i hi => by
          rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hi with rfl | rfl
          exacts [h.1, h.2]⟩
      rw [hall, h0, hn]
      simp only [Submodule.comap_bot, Submodule.comap_top, Submodule.map_bot, Submodule.map_top,
        and_true, true_and]
      tauto
    refine And.intro ?_ (And.intro ?_ ?_)
    · intro p
      rw [h0, hn]
      exact ⟨Submodule.comap_bot _, Submodule.comap_top _, Submodule.map_bot _,
        Submodule.map_top _⟩
    · intro p p' h
      rw [e1] at h
      exact Prod.ext h.1 (Prod.ext h.2.1 h.2.2)
    · intro p p' h
      rw [e1]
      exact ⟨congrArg Prod.fst h, congrArg (fun z => z.2.1) h, congrArg (fun z => z.2.2) h⟩

/- Theorem 256 for the causal flag of Definition 247: the table of states of a representation as the
linear map `V` is `Representation.table` in `Section03/Definitions.lean`; the criterion for the causal
flag, with the maps `C` that have a block lower-triangular matrix, is `causal_table_reader_complete`
in `Section03/Lemmas.lean` (it uses `causalFlag_zero`, `causalFlag_last`, `causalFlag_mono` and
`isBlockLowerTriangular_iff_map_causalFlag` of `Section02/Lemmas/Flag.lean`). -/

end

end LTIntRelease.LTInt.Ch3
