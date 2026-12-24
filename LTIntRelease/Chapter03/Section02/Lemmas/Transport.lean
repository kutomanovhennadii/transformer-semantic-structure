/- Helper lemmas of Section 3.2 "Functional invariants" (Chapter 3): the ranges of the coefficient
tables as the spaces of readings, and the transport of Theorem 246 (sufficiency by the triangular
transport of the chapter 4 core, necessity by the causality of block lower-triangular maps). -/
import LTIntRelease.Chapter03.Section02.Lemmas.Basic
import LTIntRelease.Chapter04.Core.FlagCompletion

namespace LTIntRelease.LTInt.Ch3
set_option linter.unusedSectionVars false
noncomputable section
universe u v w

/-! ### Readings as ranges of coefficient tables -/

section Tables
variable {Ω : Type u} {n : ℕ} {E : Fin n → Type v}
  [∀ j, AddCommGroup (E j)] [∀ j, Module ℝ (E j)]

/-- The linear readings of the prefix are the range of the coefficient table of its states. -/
theorem linearReadings_eq_range (X : Representation Ω E) (i : ℕ) :
    X.linearReadings i = LinearMap.range (P03.coefficientTable (X.prefixMap i)) := by
  unfold Representation.linearReadings
  have : Set.range (X.coordinateFunction i) =
      (LinearMap.range (P03.coefficientTable (X.prefixMap i)) : Set (Ω → ℝ)) := by
    ext f
    constructor
    · rintro ⟨φ, rfl⟩
      exact ⟨φ, rfl⟩
    · rintro ⟨φ, rfl⟩
      exact ⟨φ, rfl⟩
  rw [this, Submodule.span_eq]

/-- The coefficient table of the states with the constant coordinate `0` has the range `L_i`. -/
theorem range_table_zero (X : Representation Ω E) (i : ℕ) :
    LinearMap.range (P03.coefficientTable (fun ω => ((0 : ℝ), X.prefixMap i ω))) =
      X.linearReadings i := by
  rw [linearReadings_eq_range]
  apply le_antisymm
  · rintro f ⟨φ, rfl⟩
    exact ⟨φ.comp (LinearMap.inr ℝ ℝ _), rfl⟩
  · rintro f ⟨ψ, rfl⟩
    exact ⟨ψ.comp (LinearMap.snd ℝ ℝ _), rfl⟩

/-- The coefficient table of the states with the constant coordinate `1` has the range `M_i`. -/
theorem range_table_one (X : Representation Ω E) (i : ℕ) :
    LinearMap.range (P03.coefficientTable (fun ω => ((1 : ℝ), X.prefixMap i ω))) =
      X.affineReadings i := by
  apply le_antisymm
  · rintro f ⟨φ, rfl⟩
    have he : P03.coefficientTable (fun ω => ((1 : ℝ), X.prefixMap i ω)) φ =
        φ (1, 0) • (1 : Ω → ℝ) +
          P03.coefficientTable (X.prefixMap i) (φ.comp (LinearMap.inr ℝ ℝ _)) := by
      funext ω
      change φ (1, X.prefixMap i ω) = φ (1, 0) * 1 + φ (0, X.prefixMap i ω)
      rw [mul_one, ← map_add]
      congr 1
      apply Prod.ext <;> simp
    rw [he]
    have hL : P03.coefficientTable (X.prefixMap i) (φ.comp (LinearMap.inr ℝ ℝ _)) ∈
        X.linearReadings i := by
      rw [linearReadings_eq_range]
      exact ⟨_, rfl⟩
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (Or.inl rfl)))
      (Submodule.subset_span (Or.inr hL))
  · apply Submodule.span_le.2
    rintro f (hf | hf)
    · obtain rfl : f = 1 := hf
      exact ⟨LinearMap.fst ℝ ℝ _, rfl⟩
    · have hf' : f ∈ X.linearReadings i := hf
      rw [linearReadings_eq_range] at hf'
      obtain ⟨ψ, rfl⟩ := hf'
      exact ⟨ψ.comp (LinearMap.snd ℝ ℝ _), rfl⟩

end Tables

/-! ### The transport of Theorem 246 -/

section Transport
variable {Ω : Type u} {n : ℕ} {E : Fin n → Type v}
  [∀ j, AddCommGroup (E j)] [∀ j, Module ℝ (E j)] [∀ j, FiniteDimensional ℝ (E j)]

/-- The prefix state with the constant coordinate. -/
abbrev AugState (E : Fin n → Type v) (i : ℕ) : Type v := ℝ × PrefixState E i

/-- The prefix of length `i + 1` with the constant coordinate is the prefix of length `i` with the
constant coordinate and the block of the position `i`. -/
def augSplit (E : Fin n → Type v) [∀ j, AddCommGroup (E j)] [∀ j, Module ℝ (E j)] (i : ℕ) :
    AugState E (i + 1) ≃ₗ[ℝ] AugState E i × BlockState E i :=
  ((LinearEquiv.refl ℝ ℝ).prodCongr (splitEquiv E i)).trans
    (LinearEquiv.prodAssoc ℝ ℝ (PrefixState E i) (BlockState E i)).symm

/-- The restriction of the prefix with the constant coordinate. -/
def augRestrict {i m : ℕ} (h : m ≤ i) (z : AugState E i) : AugState E m :=
  (z.1, PrefixState.restrict h z.2)

/-- The sequences of all positions are the prefix of length `n`. -/
def fullEquiv (E : Fin n → Type v) [∀ j, AddCommGroup (E j)] [∀ j, Module ℝ (E j)] :
    ((j : Fin n) → E j) ≃ₗ[ℝ] PrefixState E n where
  toFun x j := x j.1
  invFun s j := s ⟨j, j.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Sufficiency of Theorem 246: if the readings of the prefixes with the constant coordinate `ι`
(`ι = 0` for the linear case, `ι = 1` for the affine case) have equal ranges, a block lower-triangular
invertible linear map and a shift carry the state of every text of `X` to that of `X'`. -/
theorem exists_blockLowerTriangular_transport (ι : ℝ) (X X' : Representation Ω E)
    (h : ∀ i < n, LinearMap.range (P03.coefficientTable (fun ω => (ι, X.prefixMap (i + 1) ω))) =
      LinearMap.range (P03.coefficientTable (fun ω => (ι, X'.prefixMap (i + 1) ω)))) :
    ∃ (A : ((j : Fin n) → E j) ≃ₗ[ℝ] ((j : Fin n) → E j)) (b : (j : Fin n) → E j),
      IsBlockLowerTriangular A.toLinearMap ∧ ∀ ω, A (X.fullState ω) + ι • b = X'.fullState ω := by
  classical
  let x : ∀ i, Ω → AugState E i := fun i ω => (ι, X.prefixMap i ω)
  let y : ∀ i, Ω → AugState E i := fun i ω => (ι, X'.prefixMap i ω)
  have hx : ∀ i a, P03.prefixStateProjection (augSplit E i) (x (i + 1) a) = x i a :=
    fun i a => rfl
  have hy : ∀ i a, P03.prefixStateProjection (augSplit E i) (y (i + 1) a) = y i a :=
    fun i a => rfl
  have h0 : x 0 = y 0 := by
    funext ω
    refine Prod.ext rfl ?_
    funext j
    exact absurd j.2 (Nat.not_lt_zero _)
  have hr : ∀ i ≤ n, LinearMap.range (P03.coefficientTable (x i)) =
      LinearMap.range (P03.coefficientTable (y i)) := by
    intro i hi
    cases i with
    | zero => rw [h0]
    | succ i => exact h i (by omega)
  obtain ⟨C, hC0, hC, hcomp⟩ :=
    (P03.state_table_causal_complete (E := fun i => AugState E i) (B := fun i => BlockState E i)
      (O := fun _ => Ω) (augSplit E) (fun _ => id) x y hx hy h0 n).1 hr
  have hconst : ∀ i ≤ n, ∀ z : AugState E i, (C i z).1 = z.1 :=
    P03.augmented_prefix_preserves_constant (E := fun i => AugState E i)
      (fun i => P03.prefixStateProjection (augSplit E i))
      (fun i => LinearMap.fst ℝ ℝ (PrefixState E i)) (fun i => LinearMap.ext fun z => rfl) C hC0 n
      hcomp
  have hchain : ∀ k : ℕ, k ≤ n → ∀ (m : ℕ) (hmk : m ≤ k) (z : AugState E k),
      augRestrict hmk (C k z) = C m (augRestrict hmk z) := by
    intro k
    induction k with
    | zero =>
      intro _ m hm z
      have : m = 0 := by omega
      subst this
      rfl
    | succ k ih =>
      intro hk m hm z
      rcases Nat.eq_or_lt_of_le hm with rfl | hlt
      · rfl
      · have hm' : m ≤ k := Nat.lt_succ_iff.1 hlt
        have h1 := hcomp k (by omega) z
        change augRestrict (Nat.le_succ k) (C (k + 1) z) = C k (augRestrict (Nat.le_succ k) z)
          at h1
        calc augRestrict hm (C (k + 1) z)
            = augRestrict hm' (augRestrict (Nat.le_succ k) (C (k + 1) z)) := rfl
          _ = augRestrict hm' (C k (augRestrict (Nat.le_succ k) z)) := by rw [h1]
          _ = C m (augRestrict hm' (augRestrict (Nat.le_succ k) z)) :=
            ih (by omega) m hm' _
          _ = C m (augRestrict hm z) := rfl
  let G := C n
  have hG : ∀ z : AugState E n, (G z).1 = z.1 := hconst n le_rfl
  obtain ⟨Aeq, b, hAb⟩ := P03.augmented_transport_affine G hG
  have hb : (G (1, 0)).2 = b := by simpa using hAb 0
  have hA0 : ∀ s, (G (0, s)).2 = Aeq s := by
    intro s
    have : ((0 : ℝ), s) = ((1 : ℝ), s) - ((1 : ℝ), (0 : PrefixState E n)) :=
      Prod.ext (by simp) (by simp)
    rw [this, map_sub, Prod.snd_sub, hAb, hb]
    abel
  have hGι : ∀ s, (G (ι, s)).2 = Aeq s + ι • b := by
    intro s
    have : (ι, s) = ι • ((1 : ℝ), (0 : PrefixState E n)) + ((0 : ℝ), s) :=
      Prod.ext (by simp) (by simp)
    rw [this, map_add, map_smul, Prod.snd_add, Prod.smul_snd, hb, hA0]
    abel
  let A : ((j : Fin n) → E j) ≃ₗ[ℝ] ((j : Fin n) → E j) :=
    (fullEquiv E).trans (Aeq.trans (fullEquiv E).symm)
  refine ⟨A, (fullEquiv E).symm b, ?_, ?_⟩
  · apply isBlockLowerTriangular_of_causal
    intro x₁ y₁ j hxy
    have hm : j.val + 1 ≤ n := j.2
    have key : ∀ s : PrefixState E n, Aeq s ⟨j, j.2⟩ =
        (C (j.val + 1) (0, PrefixState.restrict hm s)).2 ⟨j, Nat.lt_succ_self _⟩ := by
      intro s
      rw [← hA0]
      exact congrFun (congrArg Prod.snd (hchain n le_rfl (j.val + 1) hm (0, s)))
        ⟨j, Nat.lt_succ_self _⟩
    have hres : PrefixState.restrict hm ((fullEquiv E) x₁) =
        PrefixState.restrict hm ((fullEquiv E) y₁) := by
      funext k
      exact hxy k.1 (Nat.lt_succ_iff.1 k.2)
    show Aeq ((fullEquiv E) x₁) ⟨j, j.2⟩ = Aeq ((fullEquiv E) y₁) ⟨j, j.2⟩
    rw [key, key, hres]
  · intro ω
    have h1 := hC n le_rfl ω
    have h2 : Aeq (X.prefixMap n ω) + ι • b = X'.prefixMap n ω := by
      have := congrArg Prod.snd h1
      exact (hGι _).symm.trans this
    apply (fullEquiv E).injective
    have e1 : (fullEquiv E) (A (X.fullState ω) + ι • (fullEquiv E).symm b) =
        Aeq (X.prefixMap n ω) + ι • b := by
      rw [map_add, map_smul, LinearEquiv.apply_symm_apply]
      congr 1
    rw [e1, h2]
    rfl

/-! ### Necessity: block lower-triangular recodings preserve the readings -/

theorem prefixExtension_apply (i : ℕ) (u : PrefixState E i) (k : Fin n) (hk : k.val < i) :
    prefixExtension E i u k = u ⟨k, hk⟩ := by
  simp [prefixExtension, hk]

/-- A block lower-triangular affine map `x ↦ A x + b` from `X` to `X'` gives `M_i(X') ≤ M_i(X)`, and
`L_i(X') ≤ L_i(X)` if `b = 0`, for every `i`. -/
theorem readings_le_of_affine (A : ((j : Fin n) → E j) →ₗ[ℝ] ((j : Fin n) → E j))
    (hA : IsBlockLowerTriangular A) (b : (j : Fin n) → E j) (X X' : Representation Ω E)
    (h : ∀ ω, A (X.fullState ω) + b = X'.fullState ω) (i : ℕ) :
    X'.affineReadings i ≤ X.affineReadings i ∧
      (b = 0 → X'.linearReadings i ≤ X.linearReadings i) := by
  let T : PrefixState E i →ₗ[ℝ] PrefixState E i :=
    (prefixRestriction E i).comp (A.comp (prefixExtension E i))
  have hres : ∀ x, prefixRestriction E i (A x) = T (prefixRestriction E i x) := by
    intro x
    funext j
    show A x j.1 = A (prefixExtension E i (prefixRestriction E i x)) j.1
    apply hA.apply_eq A
    intro k hk
    have hk' : k.val < i := lt_of_le_of_lt hk j.2
    rw [prefixExtension_apply i _ k hk']
    rfl
  have hcoord : ∀ φ : Module.Dual ℝ (PrefixState E i), X'.coordinateFunction i φ =
      X.coordinateFunction i (φ.comp T) + (φ (prefixRestriction E i b)) • (1 : Ω → ℝ) := by
    intro φ
    funext ω
    have hω : X'.prefixMap i ω = T (X.prefixMap i ω) + prefixRestriction E i b := by
      have e1 : X'.prefixMap i ω = prefixRestriction E i (X'.fullState ω) := rfl
      have e2 : X.prefixMap i ω = prefixRestriction E i (X.fullState ω) := rfl
      rw [e1, ← h ω, map_add, hres, ← e2]
    simp only [Representation.coordinateFunction, hω, map_add, LinearMap.comp_apply, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, mul_one, Pi.one_apply]
  constructor
  · have hLM : X'.linearReadings i ≤ X.affineReadings i := by
      apply Submodule.span_le.2
      rintro f ⟨φ, rfl⟩
      show X'.coordinateFunction i φ ∈ X.affineReadings i
      rw [hcoord φ]
      have hL : X.coordinateFunction i (φ.comp T) ∈ X.linearReadings i :=
        Submodule.subset_span ⟨φ.comp T, rfl⟩
      exact Submodule.add_mem _ (Submodule.subset_span (Or.inr hL))
        (Submodule.smul_mem _ _ (Submodule.subset_span (Or.inl rfl)))
    apply Submodule.span_le.2
    rintro f (hf | hf)
    · obtain rfl : f = 1 := hf
      exact Submodule.subset_span (Or.inl rfl)
    · exact hLM hf
  · intro hb
    subst hb
    apply Submodule.span_le.2
    rintro f ⟨φ, rfl⟩
    have hφ : X'.coordinateFunction i φ = X.coordinateFunction i (φ.comp T) := by
      rw [hcoord φ]
      simp
    rw [hφ]
    exact Submodule.subset_span ⟨_, rfl⟩

/-- Two representations related by a block lower-triangular invertible affine map have equal
affine readings (and equal linear readings if the shift is zero). -/
theorem readings_eq_of_affine (A : ((j : Fin n) → E j) ≃ₗ[ℝ] ((j : Fin n) → E j))
    (hA : IsBlockLowerTriangular A.toLinearMap) (b : (j : Fin n) → E j)
    (X X' : Representation Ω E) (h : ∀ ω, A (X.fullState ω) + b = X'.fullState ω) (i : ℕ) :
    X.affineReadings i = X'.affineReadings i ∧
      (b = 0 → X.linearReadings i = X'.linearReadings i) := by
  have h1 := readings_le_of_affine A.toLinearMap hA b X X' h i
  have h' : ∀ ω, A.symm.toLinearMap (X'.fullState ω) + (-(A.symm b)) = X.fullState ω := by
    intro ω
    have : X'.fullState ω = A (X.fullState ω) + b := (h ω).symm
    rw [this]
    simp
  have h2 := readings_le_of_affine A.symm.toLinearMap (IsBlockLowerTriangular.symm A hA)
    (-(A.symm b)) X' X h' i
  refine ⟨le_antisymm h2.1 h1.1, fun hb => le_antisymm (h2.2 (by simp [hb])) (h1.2 hb)⟩

end Transport

end

end LTIntRelease.LTInt.Ch3
