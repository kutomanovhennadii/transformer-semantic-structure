/- Helper lemmas of Section 3.3 "Marked reading interfaces" (Chapter 3): the equivalence of the
actions of Theorem 256 as the existence of one ambient map, and its description by the flag. -/
import LTIntRelease.Chapter03.Section03.Definitions
import LTIntRelease.Chapter04.Core.MarkedFlagCompletion
import LTIntRelease.Chapter03.Section02.Lemmas.Flag

namespace LTIntRelease.LTInt.Ch3
noncomputable section
universe u v w

section MarkedFlag
variable {U : Type u} {W : Type v} {Y : Type w}
  [AddCommGroup U] [Module ℝ U] [AddCommGroup W] [Module ℝ W] [AddCommGroup Y] [Module ℝ Y]

/-- Two pairs (table, reader) are equivalent for the class `markedFlagActions` if and only if one
invertible map `E` carries the table, the reader and the flag as in the statement of the core
theorem of the chapter 4 library. -/
theorem markedFlag_equivalent_iff_exists (n : ℕ) (F : ℕ → Submodule ℝ W)
    (p p' : (U →ₗ[ℝ] W) × (W →ₗ[ℝ] Y)) :
    (markedFlagActions U W Y n F).Equivalent p p' ↔
      ∃ E : W ≃ₗ[ℝ] W, (∀ u, p'.1 u = E (p.1 u)) ∧ (∀ w, p'.2 (E w) = p.2 w) ∧
        ∀ i ≤ n, ∀ w, E w ∈ F i ↔ w ∈ F i := by
  constructor
  · intro h
    obtain ⟨C, hadm, h1, h2⟩ : ∃ C : W ≃ₗ[ℝ] W, (∀ i ≤ n, (F i).map C.toLinearMap = F i) ∧
        p'.1 = C.toLinearMap.comp p.1 ∧ p'.2 = p.2.comp C.symm.toLinearMap := h
    refine ⟨C, fun u => ?_, fun w => ?_, fun i hi w => ?_⟩
    · exact congrArg (fun f : U →ₗ[ℝ] W => f u) h1
    · have := congrArg (fun f : W →ₗ[ℝ] Y => f (C w)) h2
      simpa using this
    · constructor
      · intro hw
        have hmem : C w ∈ (F i).map C.toLinearMap := by rw [hadm i hi]; exact hw
        obtain ⟨w', hw', he⟩ := hmem
        have : w' = w := C.injective he
        rwa [← this]
      · intro hw
        have hmem : C w ∈ (F i).map C.toLinearMap := ⟨w, hw, rfl⟩
        rwa [hadm i hi] at hmem
  · rintro ⟨E, hv, hr, hF⟩
    refine Exists.intro E (And.intro ?_ ?_)
    · intro i hi
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact (hF i hi x).2 hx
      · intro hy
        exact ⟨E.symm y, (hF i hi _).1 (by rw [E.apply_symm_apply]; exact hy),
          E.apply_symm_apply y⟩
    · show p'.1 = E.toLinearMap.comp p.1 ∧ p'.2 = p.2.comp E.symm.toLinearMap
      refine ⟨LinearMap.ext hv, LinearMap.ext fun y => ?_⟩
      have := hr (E.symm y)
      rw [E.apply_symm_apply] at this
      exact this

/-- For a flag `F_0 ⊆ ⋯ ⊆ F_n` with `F_0 = 0` and `F_n = W` the pairs (table, reader) are equivalent
if and only if the preimages of the flag, the images of the flag and the composition agree. -/
theorem markedFlag_equivalent_iff [FiniteDimensional ℝ W] (n : ℕ) (F : ℕ → Submodule ℝ W)
    (hmono : ∀ i < n, F i ≤ F (i + 1)) (h0 : F 0 = ⊥) (hn : F n = ⊤)
    (p p' : (U →ₗ[ℝ] W) × (W →ₗ[ℝ] Y)) :
    (markedFlagActions U W Y n F).Equivalent p p' ↔
      ((∀ i ≤ n, (F i).comap p.1 = (F i).comap p'.1 ∧ (F i).map p.2 = (F i).map p'.2) ∧
        p.2.comp p.1 = p'.2.comp p'.1) := by
  let F' : ℕ → Submodule ℝ W := fun i => F (min i n)
  have hF' : ∀ i ≤ n, F' i = F i := fun i hi => by simp [F', Nat.min_eq_left hi]
  have hmono' : Monotone F' := by
    apply monotone_nat_of_le_succ
    intro i
    by_cases hi : i < n
    · rw [hF' i hi.le, hF' (i + 1) hi]
      exact hmono i hi
    · have h1 : min i n = n := Nat.min_eq_right (not_lt.1 hi)
      have h2 : min (i + 1) n = n := Nat.min_eq_right (by omega)
      show F (min i n) ≤ F (min (i + 1) n)
      rw [h1, h2]
  have hP := P03.joint_flag_complete p.1 p'.1 p.2 p'.2 F' n hmono'
    (by rw [hF' 0 (Nat.zero_le n)]; exact h0) (by rw [hF' n le_rfl]; exact hn)
  rw [markedFlag_equivalent_iff_exists]
  have hiff : (∀ i ≤ n, (F' i).comap p.1 = (F' i).comap p'.1 ∧ (F' i).map p.2 = (F' i).map p'.2) ↔
      (∀ i ≤ n, (F i).comap p.1 = (F i).comap p'.1 ∧ (F i).map p.2 = (F i).map p'.2) :=
    forall_congr' fun i => forall_congr' fun hi => by rw [hF' i hi]
  rw [← hiff, hP]
  refine exists_congr fun E => and_congr Iff.rfl (and_congr Iff.rfl ?_)
  exact forall_congr' fun i => forall_congr' fun hi => by rw [hF' i hi]

end MarkedFlag

/-! ### Theorem 256 for the causal flag of Definition 247 -/

section CausalTable
variable {Ω : Type u} {n : ℕ} {E : Fin n → Type v}
  [∀ j, AddCommGroup (E j)] [∀ j, Module ℝ (E j)]

/-- Two linear maps out of `ℝ^Ω` are equal if they agree on the indicators of the labels. -/
theorem linearMap_eq_of_single [Fintype Ω] [DecidableEq Ω] {M : Type w} [AddCommGroup M]
    [Module ℝ M] (f g : (Ω → ℝ) →ₗ[ℝ] M)
    (h : ∀ ω, f (Pi.single ω (1 : ℝ)) = g (Pi.single ω (1 : ℝ))) : f = g := by
  refine LinearMap.pi_ext fun ω x => ?_
  have : (Pi.single ω x : Ω → ℝ) = x • (Pi.single ω (1 : ℝ) : Ω → ℝ) := by
    funext j
    by_cases hj : j = ω
    · subst hj
      simp
    · simp [Pi.single_apply, hj]
  rw [this, map_smul, map_smul, h ω]

/-- The column of the label `ω` of the table of states is the state `X_n(ω)`. -/
theorem Representation.table_single [Fintype Ω] [DecidableEq Ω] (X : Representation Ω E)
    (ω : Ω) : X.table (Pi.single ω (1 : ℝ)) = X.fullState ω := by
  simp [Representation.table, Pi.single_apply]

/-- Theorem 256 for the causal flag of Definition 247. For the tables of states `V = X.table`,
`V' = X'.table` of two representations of labeled texts and joint linear readers `R`, `R'` of the
states of the whole sequence, the pairs `(V, R)` and `(V', R')` are carried to each other by one
invertible linear map `C` of the sequences with a block lower-triangular matrix (Theorem 246),
`C X_n(ω) = X'_n(ω)` for every text and `R' C = R`, if and only if the preimages `V⁻¹ F_k` of the
causal flag agree, the images `R F_k` agree, and `R X_n(ω) = R' X'_n(ω)` for every text. The causal
flag is an increasing flag from `0` to the whole space (`causalFlag_zero`, `causalFlag_last`,
`causalFlag_mono`) and its invertible stabilizer is the group of the block lower-triangular maps
(`isBlockLowerTriangular_iff_map_causalFlag`); so this is the criterion of Theorem 256 for this flag,
obtained from the equivalence in `markedFlag_equivalent_iff`. -/
theorem causal_table_reader_complete [Fintype Ω] [∀ j, FiniteDimensional ℝ (E j)]
    {Y : Type w} [AddCommGroup Y] [Module ℝ Y] (X X' : Representation Ω E)
    (R R' : ((j : Fin n) → E j) →ₗ[ℝ] Y) :
    (∃ C : ((j : Fin n) → E j) ≃ₗ[ℝ] ((j : Fin n) → E j), IsBlockLowerTriangular C.toLinearMap ∧
        (∀ ω, C (X.fullState ω) = X'.fullState ω) ∧ ∀ w, R' (C w) = R w) ↔
      (∀ k ≤ n, (causalFlag E k).comap X.table = (causalFlag E k).comap X'.table ∧
          (causalFlag E k).map R = (causalFlag E k).map R') ∧
        ∀ ω, R (X.fullState ω) = R' (X'.fullState ω) := by
  classical
  have hmono : ∀ i < n, causalFlag E i ≤ causalFlag E (i + 1) :=
    fun i _ => causalFlag_mono E (Nat.le_succ i)
  have hiff := markedFlag_equivalent_iff (U := Ω → ℝ) (W := (j : Fin n) → E j) (Y := Y) n
    (causalFlag E) hmono (causalFlag_zero E) (causalFlag_last E) (X.table, R) (X'.table, R')
  have hcomp : R.comp X.table = R'.comp X'.table ↔
      ∀ ω, R (X.fullState ω) = R' (X'.fullState ω) := by
    constructor
    · intro h ω
      have := congrArg (fun f => f (Pi.single ω (1 : ℝ))) h
      simpa [Representation.table_single] using this
    · intro h
      refine linearMap_eq_of_single _ _ fun ω => ?_
      simpa [Representation.table_single] using h ω
  have hcomp' : (X.table, R).2.comp (X.table, R).1 = (X'.table, R').2.comp (X'.table, R').1 ↔
      ∀ ω, R (X.fullState ω) = R' (X'.fullState ω) := hcomp
  rw [← hcomp', ← hiff]
  constructor
  · rintro ⟨C, hC, hal, hR⟩
    refine Exists.intro C (And.intro ((isBlockLowerTriangular_iff_map_causalFlag E C).1 hC)
      (And.intro ?_ ?_))
    · refine linearMap_eq_of_single _ _ fun ω => ?_
      show X'.table (Pi.single ω (1 : ℝ)) = C (X.table (Pi.single ω (1 : ℝ)))
      rw [Representation.table_single, Representation.table_single, hal]
    · refine LinearMap.ext fun w => ?_
      show R' w = R (C.symm w)
      rw [← hR (C.symm w), LinearEquiv.apply_symm_apply]
  · intro h
    obtain ⟨C, hC, h1, h2⟩ : ∃ C : ((j : Fin n) → E j) ≃ₗ[ℝ] ((j : Fin n) → E j),
        (∀ k ≤ n, (causalFlag E k).map C.toLinearMap = causalFlag E k) ∧
          X'.table = C.toLinearMap.comp X.table ∧ R' = R.comp C.symm.toLinearMap := h
    refine ⟨C, (isBlockLowerTriangular_iff_map_causalFlag E C).2 hC, fun ω => ?_, fun w => ?_⟩
    · have := congrArg (fun f => f (Pi.single ω (1 : ℝ))) h1
      simpa [Representation.table_single] using this.symm
    · have := congrArg (fun f => f (C w)) h2
      simpa using this

end CausalTable

end

end LTIntRelease.LTInt.Ch3
