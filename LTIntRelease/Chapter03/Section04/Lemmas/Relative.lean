/- Helper lemmas of Section 3.4 (Chapter 3), Proposition 258: the relative system of prefix
quotients is invariant, the transitions are unique, and a pair of representations with a
non-injective transition. -/
import LTIntRelease.Chapter03.Section04.Definitions
import LTIntRelease.Chapter03.Section02.Lemmas.Transport
import LTIntRelease.Chapter03.Section02.Lemmas.Readings

namespace LTIntRelease.LTInt.Ch3
set_option linter.unusedSectionVars false
noncomputable section
universe u v w

section Invariance
variable {Ω : Type u} {n : ℕ} {E₀ E₁ : Fin n → Type v}
  [∀ j, AddCommGroup (E₀ j)] [∀ j, Module ℝ (E₀ j)]
  [∀ j, AddCommGroup (E₁ j)] [∀ j, Module ℝ (E₁ j)]
  [∀ j, FiniteDimensional ℝ (E₀ j)] [∀ j, FiniteDimensional ℝ (E₁ j)]

/-- Proposition 258, item 1: the subspaces `U_i ⊆ W_i` of the relative system are invariant under
independent admissible causal affine changes of coordinates on both boundaries. -/
theorem relativeSystem_invariant :
    (independentAffineRecodings Ω E₀ E₁).IsInvariant
      (fun p : Representation Ω E₀ × Representation Ω E₁ => fun i : Fin n =>
        (p.1.affineReadings (i.val + 1), p.1.relativeSum p.2 (i.val + 1))) := by
  rintro ⟨X₀, X₁⟩ ⟨X₀', X₁'⟩ ⟨t, hadm, hal⟩
  obtain ⟨ht0, ht1⟩ := hadm
  obtain ⟨hal0, hal1⟩ := hal
  funext i
  have h0 := (readings_eq_of_affine t.1.1 ht0 t.1.2 X₀ X₀' hal0 (i.val + 1)).1
  have h1 := (readings_eq_of_affine t.2.1 ht1 t.2.2 X₁ X₁' hal1 (i.val + 1)).1
  exact Prod.ext h0 (by
    show X₀.affineReadings (i.val + 1) ⊔ X₁.affineReadings (i.val + 1) =
      X₀'.affineReadings (i.val + 1) ⊔ X₁'.affineReadings (i.val + 1)
    rw [h0, h1])

end Invariance

section Transition
variable {Ω : Type u} {n : ℕ} {E₀ E₁ : Fin n → Type v}
  [∀ j, AddCommGroup (E₀ j)] [∀ j, Module ℝ (E₀ j)]
  [∀ j, AddCommGroup (E₁ j)] [∀ j, Module ℝ (E₁ j)]

/-- Proposition 258, item 2: the inclusions `W_i ⊆ W_j`, `U_i ⊆ U_j` induce a unique linear map
`Q_i → Q_j` with `w + U_i ↦ w + U_j`. -/
theorem relativeTransition_exists_unique (X₀ : Representation Ω E₀) (X₁ : Representation Ω E₁)
    (i j : ℕ) (hij : i ≤ j) :
    ∃ (hW : X₀.relativeSum X₁ i ≤ X₀.relativeSum X₁ j)
      (_ : X₀.affineReadings i ≤ X₀.affineReadings j),
      ∃! φ : X₀.RelativeSpace X₁ i →ₗ[ℝ] X₀.RelativeSpace X₁ j,
        ∀ w : X₀.relativeSum X₁ i,
          φ (Submodule.Quotient.mk w) = Submodule.Quotient.mk (Submodule.inclusion hW w) := by
  have hU : X₀.affineReadings i ≤ X₀.affineReadings j := (X₀.readings_mono hij).2.1
  have hV : X₁.affineReadings i ≤ X₁.affineReadings j := (X₁.readings_mono hij).2.1
  have hW : X₀.relativeSum X₁ i ≤ X₀.relativeSum X₁ j := sup_le_sup hU hV
  refine ⟨hW, hU, X₀.relativeTransition X₁ i j hW hU, fun w => rfl, ?_⟩
  intro φ' hφ'
  apply Submodule.linearMap_qext
  ext w
  exact (hφ' w).trans rfl

end Transition

section Counterexample

/-- The first representation of the counterexample of Proposition 258, item 3: three texts
`ω ∈ {0, 1, 2}`, two positions with the states `ω` and `ω²`. -/
def s04_firstRep : Representation (Fin 3) (fun _ : Fin 2 => ℝ) where
  state j ω := ((ω : ℕ) : ℝ) ^ (j.val + 1)

/-- The second representation: at both positions the state is `ω²`; it is computed from the first
one position by position (`x ↦ x²` at the position `0`, `x ↦ x` at the position `1`). -/
def s04_secondRep : Representation (Fin 3) (fun _ : Fin 2 => ℝ) where
  state _ ω := ((ω : ℕ) : ℝ) ^ 2

/-- The map of the states from the first representation to the second. -/
def s04_stateMap (j : Fin 2) (x : ℝ) : ℝ := if j.val = 0 then x ^ 2 else x

theorem s04_second_eq (j : Fin 2) (ω : Fin 3) :
    s04_secondRep.state j ω = s04_stateMap j (s04_firstRep.state j ω) := by
  fin_cases j
  · simp [s04_secondRep, s04_firstRep, s04_stateMap]
  · simp [s04_secondRep, s04_firstRep, s04_stateMap]

/-- The function `ω ↦ ω²` on the three texts. -/
def s04_sq : Fin 3 → ℝ := fun ω => ((ω : ℕ) : ℝ) ^ 2

theorem s04_sq_mem_second : s04_sq ∈ s04_secondRep.affineReadings 1 := by
  have h : s04_sq ∈ s04_secondRep.linearReadings 1 := by
    refine Submodule.subset_span ⟨LinearMap.proj (⟨⟨0, by omega⟩, by simp⟩ :
      {j : Fin 2 // j.val < 1}), ?_⟩
    funext ω
    rfl
  exact Submodule.subset_span (Or.inr h)

theorem s04_sq_mem_first : s04_sq ∈ s04_firstRep.affineReadings 2 := by
  have h : s04_sq ∈ s04_firstRep.linearReadings 2 := by
    refine Submodule.subset_span ⟨LinearMap.proj (⟨⟨1, by omega⟩, by simp⟩ :
      {j : Fin 2 // j.val < 2}), ?_⟩
    funext ω
    simp [Representation.coordinateFunction, Representation.prefixMap, s04_firstRep, s04_sq]
  exact Submodule.subset_span (Or.inr h)

theorem s04_sq_not_mem_first : s04_sq ∉ s04_firstRep.affineReadings 1 := by
  -- every affine reading of the prefix of one position has the form `ω ↦ α + β ω`
  let S : Submodule ℝ (Fin 3 → ℝ) :=
    { carrier := {f | ∃ α β : ℝ, ∀ ω, f ω = α + β * ((ω : ℕ) : ℝ)}
      zero_mem' := ⟨0, 0, fun ω => by simp⟩
      add_mem' := by
        rintro f g ⟨a, b, hf⟩ ⟨a', b', hg⟩
        exact ⟨a + a', b + b', fun ω => by simp only [Pi.add_apply, hf, hg]; ring⟩
      smul_mem' := by
        rintro c f ⟨a, b, hf⟩
        exact ⟨c * a, c * b, fun ω => by simp only [Pi.smul_apply, smul_eq_mul, hf]; ring⟩ }
  have hle : s04_firstRep.affineReadings 1 ≤ S := by
    apply Submodule.span_le.2
    rintro f (hf | hf)
    · obtain rfl : f = 1 := hf
      exact ⟨1, 0, fun ω => by simp⟩
    · have hf' : f ∈ s04_firstRep.linearReadings 1 := hf
      refine (Submodule.span_le.2 ?_ : s04_firstRep.linearReadings 1 ≤ S) hf'
      rintro g ⟨φ, rfl⟩
      refine ⟨0, φ (fun _ => 1), fun ω => ?_⟩
      have hx : s04_firstRep.prefixMap 1 ω = ((ω : ℕ) : ℝ) • (fun _ => (1 : ℝ)) := by
        funext j
        have hj : j.1 = ⟨0, by omega⟩ := Fin.ext (Nat.lt_one_iff.mp j.2)
        simp [Representation.prefixMap, s04_firstRep, hj]
      show φ (s04_firstRep.prefixMap 1 ω) = _
      rw [hx, map_smul]
      simp [mul_comm]
  intro hmem
  obtain ⟨α, β, h⟩ := hle hmem
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  simp [s04_sq] at h0 h1 h2
  nlinarith

/-- Proposition 258, item 3: a pair of representations in which the state of the second is computed
from the state of the first position by position, and a non-injective transition `Q_1 → Q_2`. -/
theorem relativeTransition_not_injective :
    ∃ (n' : ℕ) (Ω' : Type) (_ : Fintype Ω') (X₀ X₁ : Representation Ω' (fun _ : Fin n' => ℝ))
      (F : Fin n' → ℝ → ℝ), (∀ j ω, X₁.state j ω = F j (X₀.state j ω)) ∧
      ∃ i j : ℕ, 1 ≤ i ∧ i ≤ j ∧ j ≤ n' ∧
        ∃ (hW : X₀.relativeSum X₁ i ≤ X₀.relativeSum X₁ j)
          (hU : X₀.affineReadings i ≤ X₀.affineReadings j),
          ¬ Function.Injective (X₀.relativeTransition X₁ i j hW hU) := by
  refine ⟨2, Fin 3, inferInstance, s04_firstRep, s04_secondRep, s04_stateMap, s04_second_eq,
    1, 2, le_rfl, by norm_num, le_rfl, ?_⟩
  have hU : s04_firstRep.affineReadings 1 ≤ s04_firstRep.affineReadings 2 :=
    (s04_firstRep.readings_mono (by norm_num)).2.1
  have hV : s04_secondRep.affineReadings 1 ≤ s04_secondRep.affineReadings 2 :=
    (s04_secondRep.readings_mono (by norm_num)).2.1
  have hW : s04_firstRep.relativeSum s04_secondRep 1 ≤ s04_firstRep.relativeSum s04_secondRep 2 :=
    sup_le_sup hU hV
  refine ⟨hW, hU, ?_⟩
  have hbW : s04_sq ∈ s04_firstRep.relativeSum s04_secondRep 1 :=
    Submodule.mem_sup_right (s04_sq_mem_second)
  intro hinj
  have h1 : (Submodule.Quotient.mk (⟨s04_sq, hbW⟩ : s04_firstRep.relativeSum s04_secondRep 1) :
      s04_firstRep.RelativeSpace s04_secondRep 1) ≠ 0 := by
    intro h
    rw [Submodule.Quotient.mk_eq_zero] at h
    exact s04_sq_not_mem_first h
  apply h1
  apply hinj
  rw [map_zero]
  show Submodule.Quotient.mk (Submodule.inclusion hW ⟨s04_sq, hbW⟩) = 0
  rw [Submodule.Quotient.mk_eq_zero]
  exact s04_sq_mem_first

end Counterexample

end

end LTIntRelease.LTInt.Ch3
