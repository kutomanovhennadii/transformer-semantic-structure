/- Helper lemmas of Section 3.4 (Chapter 3), Proposition 264 (transfer of a causal flag by an
orthogonal map): the isometry defined by a Gram matrix, the decomposition of a space along a flag, and
the construction of the orthogonal map. -/
import Mathlib
import LTIntRelease.Chapter03.Section04.Definitions
import LTIntRelease.Chapter04.Core.MarkedFlagCompletion

namespace LTIntRelease.LTInt.Ch3
set_option linter.unusedSectionVars false
noncomputable section
universe u v w
open scoped RealInnerProductSpace

section Gram
variable {U : Type u} {U' : Type v} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  [FiniteDimensional ℝ U] [NormedAddCommGroup U'] [InnerProductSpace ℝ U']
  [FiniteDimensional ℝ U']

/-- An isometric isomorphism of two Euclidean spaces of the same finite dimension. -/
def isoOfFinrank (h : Module.finrank ℝ U = Module.finrank ℝ U') : U ≃ₗᵢ[ℝ] U' :=
  ((stdOrthonormalBasis ℝ U).reindex (finCongr h)).repr.trans (stdOrthonormalBasis ℝ U').repr.symm

/-- An isometry of a subspace into a Euclidean space of the same dimension extends to an isometric
isomorphism of the whole space. -/
theorem exists_isometry_extension (h : Module.finrank ℝ U = Module.finrank ℝ U')
    (S : Submodule ℝ U) (φ : S →ₗᵢ[ℝ] U') : ∃ R : U ≃ₗᵢ[ℝ] U', ∀ s : S, R s = φ s := by
  let I := isoOfFinrank h
  let ψ : S →ₗᵢ[ℝ] U := I.symm.toLinearIsometry.comp φ
  let R0 : U →ₗᵢ[ℝ] U' := I.toLinearIsometry.comp ψ.extend
  refine ⟨R0.toLinearIsometryEquiv h, fun s => ?_⟩
  have : R0 s = φ s := by
    simp [R0, ψ, LinearIsometry.extend_apply]
  simpa using this

/-- Two families with the same Gram matrix in Euclidean spaces of the same dimension are carried into
each other by an isometric isomorphism. -/
theorem gram_isometry {ι : Type w} (h : Module.finrank ℝ U = Module.finrank ℝ U')
    (x : ι → U) (x' : ι → U') (hg : ∀ a b, ⟪x a, x b⟫ = ⟪x' a, x' b⟫) :
    ∃ R : U ≃ₗᵢ[ℝ] U', ∀ a, R (x a) = x' a := by
  classical
  let T : (ι →₀ ℝ) →ₗ[ℝ] U := Finsupp.linearCombination ℝ x
  let T' : (ι →₀ ℝ) →ₗ[ℝ] U' := Finsupp.linearCombination ℝ x'
  have hinner : ∀ c d, ⟪T c, T d⟫ = ⟪T' c, T' d⟫ := by
    intro c d
    simp only [T, T', Finsupp.linearCombination_apply, Finsupp.sum, sum_inner, inner_sum,
      real_inner_smul_left, real_inner_smul_right, hg]
  have hnorm : ∀ c, ‖T c‖ = ‖T' c‖ := by
    intro c
    rw [norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner, hinner]
  have hker : LinearMap.ker T = LinearMap.ker T' := by
    ext c
    rw [LinearMap.mem_ker, LinearMap.mem_ker, ← norm_eq_zero, hnorm c, norm_eq_zero]
  let cc : LinearMap.range T ≃ₗ[ℝ] LinearMap.range T' :=
    T.quotKerEquivRange.symm.trans ((Submodule.quotEquivOfEq _ _ hker).trans T'.quotKerEquivRange)
  have hcc : ∀ c, cc ⟨T c, ⟨c, rfl⟩⟩ = ⟨T' c, ⟨c, rfl⟩⟩ := by
    intro c
    simp [cc, LinearMap.quotKerEquivRange_symm_apply_image]
    rfl
  let φ : LinearMap.range T →ₗᵢ[ℝ] U' :=
    { toLinearMap := (LinearMap.range T').subtype ∘ₗ cc.toLinearMap
      norm_map' := by
        intro s
        obtain ⟨c, hc⟩ := s.2
        have hs : s = ⟨T c, ⟨c, rfl⟩⟩ := Subtype.ext hc.symm
        rw [hs]
        show ‖((cc ⟨T c, ⟨c, rfl⟩⟩ : LinearMap.range T') : U')‖ = ‖T c‖
        rw [hcc c]
        exact (hnorm c).symm }
  obtain ⟨R, hR⟩ := exists_isometry_extension h (LinearMap.range T) φ
  refine ⟨R, fun a => ?_⟩
  have hxa : x a = T (Finsupp.single a 1) := by simp [T]
  have hxa' : x' a = T' (Finsupp.single a 1) := by simp [T']
  have h1 := hR ⟨x a, ⟨Finsupp.single a 1, hxa.symm⟩⟩
  have h2 : φ ⟨x a, ⟨Finsupp.single a 1, hxa.symm⟩⟩ = x' a := by
    have := hcc (Finsupp.single a 1)
    show ((cc ⟨x a, ⟨Finsupp.single a 1, hxa.symm⟩⟩ : LinearMap.range T') : U') = x' a
    have e : (⟨x a, ⟨Finsupp.single a 1, hxa.symm⟩⟩ : LinearMap.range T) =
        ⟨T (Finsupp.single a 1), ⟨Finsupp.single a 1, rfl⟩⟩ := Subtype.ext hxa
    rw [e, this]
    exact hxa'.symm
  rw [← h2]
  exact h1

end Gram

section Flags
variable {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

theorem flag_mono {n : ℕ} (F : ℕ → Submodule ℝ V) (hFm : ∀ i < n, F i ≤ F (i + 1)) :
    ∀ i j, i ≤ j → j ≤ n → F i ≤ F j := by
  intro i j hij
  induction j, hij using Nat.le_induction with
  | base => intro _; exact le_rfl
  | succ j hij ih => intro hj; exact (ih (by omega)).trans (hFm j (by omega))

theorem proj_congr {K L : Submodule ℝ V} (h : K = L) (x : V) :
    (K.orthogonalProjection x : V) = (L.orthogonalProjection x : V) := by
  subst h; rfl

theorem orthogonalProjection_split {K L : Submodule ℝ V} (h : K ≤ L) (x : V) :
    (L.orthogonalProjection x : V) =
      (K.orthogonalProjection x : V) + ((Kᗮ ⊓ L).orthogonalProjection x : V) := by
  apply Submodule.eq_orthogonalProjection_of_mem_of_inner_eq_zero
  · exact Submodule.add_mem _ (h (K.orthogonalProjection x).2) ((Kᗮ ⊓ L).orthogonalProjection x).2.2
  · intro w hw
    have hsup : K ⊔ Kᗮ ⊓ L = L := Submodule.sup_orthogonal_inf_of_completeSpace h
    rw [← hsup] at hw
    obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 hw
    have h1 : ⟪x - K.orthogonalProjection x, y⟫ = 0 := Submodule.orthogonalProjection_inner_eq_zero x y hy
    have h2 : ⟪x - (Kᗮ ⊓ L).orthogonalProjection x, z⟫ = 0 :=
      Submodule.orthogonalProjection_inner_eq_zero x z hz
    have h3 : ⟪((Kᗮ ⊓ L).orthogonalProjection x : V), y⟫ = 0 := by
      rw [real_inner_comm]
      exact (Submodule.mem_orthogonal _ _).1 ((Kᗮ ⊓ L).orthogonalProjection x).2.1 y hy
    have h4 : ⟪(K.orthogonalProjection x : V), z⟫ = 0 :=
      (Submodule.mem_orthogonal _ _).1 hz.1 _ (K.orthogonalProjection x).2
    rw [inner_sub_left] at h1 h2
    simp only [inner_sub_left, inner_add_left, inner_add_right]
    linarith

theorem gradedProjection_mem [FiniteDimensional ℝ V] (F : ℕ → Submodule ℝ V) (i : ℕ) (x : V) :
    gradedProjection F i x ∈ gradedPiece F i :=
  ((gradedPiece F i).orthogonalProjection x).2

theorem gradedPiece_succ (F : ℕ → Submodule ℝ V) (k : ℕ) :
    gradedPiece F (k + 1) = (F k)ᗮ ⊓ F (k + 1) := by
  simp [gradedPiece, inf_comm]

theorem graded_sum {n : ℕ} (F : ℕ → Submodule ℝ V) (hF0 : F 0 = ⊥)
    (hFm : ∀ i < n, F i ≤ F (i + 1)) (x : V) :
    ∀ k ≤ n, ((F k).orthogonalProjection x : V) = ∑ i ∈ Finset.Icc 1 k, gradedProjection F i x := by
  intro k
  induction k with
  | zero =>
    intro _
    simp only [Finset.Icc_eq_empty_of_lt Nat.zero_lt_one, Finset.sum_empty]
    apply Submodule.eq_orthogonalProjection_of_mem_of_inner_eq_zero
    · rw [hF0]; exact Submodule.zero_mem _
    · intro w hw
      rw [hF0, Submodule.mem_bot] at hw
      simp [hw]
  | succ k ih =>
    intro hk
    rw [Finset.sum_Icc_succ_top (by omega), ← ih (by omega)]
    have hle : F k ≤ F (k + 1) := hFm k (by omega)
    rw [orthogonalProjection_split hle x]
    congr 1
    exact (proj_congr (gradedPiece_succ F k) x).symm

end Flags

end

end LTIntRelease.LTInt.Ch3
