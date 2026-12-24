/- Helper lemmas of Section 3.4 (Chapter 3), Theorem 269 (the group of causal shifts and its complete
invariant) and Theorem 273 (necessity of preserving the reading interface). -/
import LTIntRelease.Chapter03.Section04.Definitions
import LTIntRelease.Chapter04.Revised.Shear

namespace LTIntRelease.LTInt.Ch3
set_option linter.unusedSectionVars false
open Matrix
noncomputable section
universe u v w

section Shifts
variable {n : ℕ} [NeZero n] {E : Type v} [AddCommGroup E] [Module ℝ E] {k r : ℕ}
  (v : E → (Fin r → ℝ))

/-- The positions before `k` are not moved by the maps `g_B`. -/
theorem shiftMap_apply_of_lt (B : ShiftCoefficients n E k r) (x : Fin n → E) {j : Fin n}
    (hj : j.val < k) : shiftMap v B x j = x j := by
  have : ¬ k ≤ j.val := not_le.2 hj
  simp [shiftMap, shiftCorrection, this]

theorem shiftMap_apply_of_le (B : ShiftCoefficients n E k r) (x : Fin n → E) {i : Fin n}
    (h : k ≤ i.val) :
    shiftMap v B x i =
      x i + ∑ j, B ⟨i, h⟩ j (v (x j.1) - v (x 0)) := by
  simp [shiftMap, shiftCorrection, h]

/-- The correction depends only on the reference positions, which the maps `g_C` do not move. -/
theorem shiftCorrection_shiftMap (B C : ShiftCoefficients n E k r) (x : Fin n → E) :
    shiftCorrection v B (shiftMap v C x) = shiftCorrection v B x := by
  funext i
  unfold shiftCorrection
  by_cases h : k ≤ i.val
  · simp only [h, dif_pos]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hj : j.1.val < k := j.2.2
    have h0 : (0 : Fin n).val < k := by
      have := j.2.1
      simp only [Fin.val_zero]
      omega
    rw [shiftMap_apply_of_lt v C x hj, shiftMap_apply_of_lt v C x h0]
  · simp [h]

theorem shiftCorrection_add (B C : ShiftCoefficients n E k r) (x : Fin n → E) :
    shiftCorrection v (B + C) x = shiftCorrection v B x + shiftCorrection v C x := by
  funext i
  unfold shiftCorrection
  by_cases h : k ≤ i.val
  · simp [h, Finset.sum_add_distrib]
  · simp [h]

theorem shiftCorrection_zero (x : Fin n → E) : shiftCorrection v (0 : ShiftCoefficients n E k r) x = 0 := by
  funext i
  unfold shiftCorrection
  by_cases h : k ≤ i.val <;> simp [h]

theorem shiftMap_comp (B C : ShiftCoefficients n E k r) (x : Fin n → E) :
    shiftMap v B (shiftMap v C x) = shiftMap v (B + C) x := by
  funext i
  have h := congrFun (shiftCorrection_shiftMap v B C x) i
  have h2 := congrFun (shiftCorrection_add v B C x) i
  simp only [shiftMap, Pi.add_apply] at h h2 ⊢
  rw [h, h2]
  abel

theorem shiftMap_zero (x : Fin n → E) : shiftMap v (0 : ShiftCoefficients n E k r) x = x := by
  funext i
  simp [shiftMap, shiftCorrection_zero]

theorem shiftMap_neg_comp (B : ShiftCoefficients n E k r) (x : Fin n → E) :
    shiftMap v (-B) (shiftMap v B x) = x := by
  rw [shiftMap_comp, neg_add_cancel, shiftMap_zero]

theorem shiftMap_comp_neg (B : ShiftCoefficients n E k r) (x : Fin n → E) :
    shiftMap v B (shiftMap v (-B) x) = x := by
  rw [shiftMap_comp, add_neg_cancel, shiftMap_zero]

/-- Theorem 269, item 1. -/
theorem shiftMaps_action (D : Set (Fin n → E))
    (hD : ∀ (B : ShiftCoefficients n E k r), ∀ x ∈ D, shiftMap v B x ∈ D) :
    (∀ B : ShiftCoefficients n E k r, Set.BijOn (shiftMap v B) D D) ∧
      (∀ B C : ShiftCoefficients n E k r,
        Set.EqOn (shiftMap v B ∘ shiftMap v C) (shiftMap v (B + C)) D) ∧
      (∀ B : ShiftCoefficients n E k r,
        Set.EqOn (shiftMap v (-B) ∘ shiftMap v B) id D ∧
          Set.EqOn (shiftMap v B ∘ shiftMap v (-B)) id D) := by
  refine ⟨fun B => ⟨hD B, ?_, ?_⟩, fun B C x _ => shiftMap_comp v B C x,
    fun B => ⟨fun x _ => shiftMap_neg_comp v B x, fun x _ => shiftMap_comp_neg v B x⟩⟩
  · intro x _ y _ hxy
    have := congrArg (shiftMap v (-B)) hxy
    rwa [shiftMap_neg_comp, shiftMap_neg_comp] at this
  · intro y hy
    exact ⟨shiftMap v (-B) y, hD (-B) y hy, shiftMap_comp_neg v B y⟩

end Shifts

section Tables
open scoped Classical
variable {n : ℕ} [NeZero n] {E : Type v} [AddCommGroup E] [Module ℝ E] {k r : ℕ}
  (v : E → (Fin r → ℝ)) {Ω : Type u} [Fintype Ω]

theorem stateTable_single (X : Representation Ω (fun _ : Fin n => E)) (i : Fin n) (ω : Ω)
    (a : ℝ) : X.stateTable i (Pi.single ω a) = a • X.state i ω := by
  simp [Representation.stateTable, Fintype.linearCombination_apply, Pi.single_apply]

theorem referenceTable_single (X : Representation Ω (fun _ : Fin n => E)) (ω : Ω) (a : ℝ)
    (j : {j : Fin n // 1 ≤ j.val ∧ j.val < k}) :
    X.referenceTable (k := k) v (Pi.single ω a) j = a • (v (X.state j.1 ω) - v (X.state 0 ω)) := by
  simp [Representation.referenceTable, Fintype.linearCombination_apply, Pi.single_apply]

/-- The linear map `D_i` of the coefficients `B_{ij}`, `j = 2, …, k`. -/
def coefficientMap (B : {j : Fin n // 1 ≤ j.val ∧ j.val < k} → (Fin r → ℝ) →ₗ[ℝ] E) :
    ({j : Fin n // 1 ≤ j.val ∧ j.val < k} → Fin r → ℝ) →ₗ[ℝ] E :=
  ∑ j, (B j).comp (LinearMap.proj j)

theorem coefficientMap_apply (B : {j : Fin n // 1 ≤ j.val ∧ j.val < k} → (Fin r → ℝ) →ₗ[ℝ] E)
    (y : {j : Fin n // 1 ≤ j.val ∧ j.val < k} → Fin r → ℝ) :
    coefficientMap B y = ∑ j, B j (y j) := by
  simp [coefficientMap]

/-- Theorem 269, item 2, necessity: the action changes the table `Z_i` by `D_i H_*`. -/
theorem stateTable_of_shift (B : ShiftCoefficients n E k r)
    (X X' : Representation Ω (fun _ : Fin n => E)) (i : Fin n) (hi : k ≤ i.val)
    (h : ∀ ω, X'.state i ω = shiftMap v B (X.fullState ω) i) :
    X'.stateTable i = X.stateTable i +
      (coefficientMap (fun j => B ⟨i, hi⟩ j)).comp (X.referenceTable (k := k) v) := by
  apply LinearMap.pi_ext
  intro ω a
  rw [LinearMap.add_apply, LinearMap.comp_apply, stateTable_single, stateTable_single,
    coefficientMap_apply, h ω, shiftMap_apply_of_le v B _ hi]
  have : ∀ j : {j : Fin n // 1 ≤ j.val ∧ j.val < k},
      B ⟨i, hi⟩ j (X.referenceTable (k := k) v (Pi.single ω a) j) =
        a • B ⟨i, hi⟩ j (v (X.fullState ω j.1) - v (X.fullState ω 0)) := by
    intro j
    rw [referenceTable_single, map_smul]
    rfl
  simp only [this, ← Finset.smul_sum, smul_add]
  rfl

theorem exists_shift_of_table (X X' : Representation Ω (fun _ : Fin n => E))
    (D : ∀ i : Fin n, k ≤ i.val →
      ({j : Fin n // 1 ≤ j.val ∧ j.val < k} → Fin r → ℝ) →ₗ[ℝ] E)
    (hD : ∀ i (hi : k ≤ i.val), X'.stateTable i =
      X.stateTable i + (D i hi).comp (X.referenceTable (k := k) v)) :
    ∃ B : ShiftCoefficients n E k r, ∀ (ω : Ω) (i : Fin n), k ≤ i.val →
      X'.state i ω = shiftMap v B (X.fullState ω) i := by
  refine ⟨fun i j => (D i.1 i.2).comp (LinearMap.single ℝ (fun _ => Fin r → ℝ) j), ?_⟩
  intro ω i hi
  have h1 := congrArg (fun T => T (Pi.single ω (1 : ℝ))) (hD i hi)
  simp only [LinearMap.add_apply, LinearMap.comp_apply, stateTable_single, one_smul] at h1
  rw [h1, shiftMap_apply_of_le v _ _ hi]
  congr 1
  have hy : X.referenceTable (k := k) v (Pi.single ω (1 : ℝ)) =
      fun j => v (X.state j.1 ω) - v (X.state 0 ω) := by
    funext j
    rw [referenceTable_single, one_smul]
  rw [hy]
  conv_lhs => rw [← Finset.univ_sum_single
    (fun j : {j : Fin n // 1 ≤ j.val ∧ j.val < k} => v (X.state j.1 ω) - v (X.state 0 ω))]
  rw [map_sum]
  rfl

/-- Theorem 269, item 2. -/
theorem lateTables_iff (X X' : Representation Ω (fun _ : Fin n => E))
    (Pr : (Ω → ℝ) →ₗ[ℝ] (Ω → ℝ))
    (hPr : IsOrthogonalProjectorOnto (LinearMap.ker (X.referenceTable (k := k) v)) Pr) :
    (∃ B : ShiftCoefficients n E k r, ∀ (ω : Ω) (i : Fin n), k ≤ i.val →
        X'.state i ω = shiftMap v B (X.fullState ω) i) ↔
      ∀ i : Fin n, k ≤ i.val → (X.stateTable i).comp Pr = (X'.stateTable i).comp Pr := by
  have hrange : LinearMap.range Pr = LinearMap.ker (X.referenceTable (k := k) v) := by
    apply le_antisymm
    · rintro _ ⟨u, rfl⟩
      exact hPr.1 u
    · intro u hu
      exact ⟨u, hPr.2.1 u hu⟩
  constructor
  · rintro ⟨B, hB⟩ i hi
    have h := stateTable_of_shift v B X X' i hi (fun ω => hB ω i hi)
    rw [h, LinearMap.add_comp, LinearMap.comp_assoc]
    have h0 : (X.referenceTable (k := k) v).comp Pr = 0 := by
      apply LinearMap.ext
      intro u
      exact hPr.1 u
    rw [h0]
    simp
  · intro h
    have hk : ∀ i : Fin n, k ≤ i.val → ∃ Di : ({j : Fin n // 1 ≤ j.val ∧ j.val < k} →
        Fin r → ℝ) →ₗ[ℝ] E, X'.stateTable i =
          X.stateTable i + Di.comp (X.referenceTable (k := k) v) := by
      intro i hi
      obtain ⟨Di, hDi⟩ := (P03R.shear_orbit_iff (X.referenceTable (k := k) v) Pr hrange
        (X.stateTable i) (X'.stateTable i)).2 (h i hi).symm
      exact ⟨Di, hDi⟩
    choose D hD using hk
    exact exists_shift_of_table v X X' (fun i hi => D i hi) (fun i hi => hD i hi)

end Tables

section ReaderInterface

/-- Theorem 273, the nontransitivity on the late tables. -/
theorem readerShiftRelation_nontransitive {q d : ℕ} (hq : 2 ≤ q) (hd : 2 ≤ d)
    (rows : Set (Fin d → ℝ)) (h₁ : (Pi.single ⟨0, by omega⟩ 1 : Fin d → ℝ) ∈ rows)
    (h₂ : (Pi.single ⟨1, by omega⟩ 1 : Fin d → ℝ) ∈ rows) :
    readerShiftRelation q d rows
        (Matrix.vecMulVec (Pi.single ⟨0, by omega⟩ 1) (Pi.single ⟨0, by omega⟩ 1)) 0 ∧
      readerShiftRelation q d rows 0
        (Matrix.vecMulVec (Pi.single ⟨1, by omega⟩ 1) (Pi.single ⟨1, by omega⟩ 1)) ∧
      ¬ readerShiftRelation q d rows
        (Matrix.vecMulVec (Pi.single ⟨0, by omega⟩ 1) (Pi.single ⟨0, by omega⟩ 1))
        (Matrix.vecMulVec (Pi.single ⟨1, by omega⟩ 1) (Pi.single ⟨1, by omega⟩ 1)) := by
  refine ⟨⟨_, h₁, -(Pi.single ⟨0, by omega⟩ 1), ?_⟩, ⟨_, h₂, Pi.single ⟨1, by omega⟩ 1, ?_⟩, ?_⟩
  · ext a b
    simp [Matrix.vecMulVec_apply]
  · ext a b
    simp [Matrix.vecMulVec_apply]
  · rintro ⟨ρ, -, u, hu⟩
    have e00 := congrFun (congrFun hu ⟨0, by omega⟩) ⟨0, by omega⟩
    have e01 := congrFun (congrFun hu ⟨0, by omega⟩) ⟨1, by omega⟩
    have e11 := congrFun (congrFun hu ⟨1, by omega⟩) ⟨1, by omega⟩
    simp [Matrix.vecMulVec_apply, Pi.single_apply, Fin.ext_iff] at e00 e01 e11
    rcases e01 with h | h
    · rw [h] at e00
      simp at e00
    · rw [h] at e11
      simp at e11

end ReaderInterface

end

end LTIntRelease.LTInt.Ch3
