/- Helper lemmas of Section 3.4 (Chapter 3), Proposition 264 (transfer of a causal flag by an
orthogonal map): the proof of the equivalence. -/
import Mathlib
import LTIntRelease.Chapter03.Section04.Definitions
import LTIntRelease.Chapter03.Section04.Lemmas.Orthogonal

namespace LTIntRelease.LTInt.Ch3
set_option linter.unusedSectionVars false
noncomputable section
universe u v w
open scoped RealInnerProductSpace

section FlagTransfer
variable {V : Type u} {V' : Type v} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [NormedAddCommGroup V'] [InnerProductSpace ℝ V'] [FiniteDimensional ℝ V']

theorem graded_orth {n : ℕ} (F : ℕ → Submodule ℝ V) (hFm : ∀ i < n, F i ≤ F (i + 1)) {i j : ℕ}
    (hij : i < j) (hj : j ≤ n) {x y : V} (hx : x ∈ gradedPiece F i)
    (hy : y ∈ gradedPiece F j) : ⟪x, y⟫ = 0 := by
  have hx' : x ∈ F (j - 1) := flag_mono F hFm i (j - 1) (by omega) (by omega) hx.1
  exact (Submodule.mem_orthogonal _ _).1 hy.2 x hx'

theorem inner_graded_sum {n : ℕ} (F : ℕ → Submodule ℝ V) (hFm : ∀ i < n, F i ≤ F (i + 1))
    (a b : ℕ → V) (ha : ∀ i ∈ Finset.Icc 1 n, a i ∈ gradedPiece F i)
    (hb : ∀ i ∈ Finset.Icc 1 n, b i ∈ gradedPiece F i) :
    ⟪∑ i ∈ Finset.Icc 1 n, a i, ∑ j ∈ Finset.Icc 1 n, b j⟫ =
      ∑ i ∈ Finset.Icc 1 n, ⟪a i, b i⟫ := by
  rw [sum_inner]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [inner_sum, Finset.sum_eq_single i]
  · intro j hj hji
    rcases lt_or_gt_of_ne hji with h | h
    · rw [real_inner_comm]
      exact graded_orth F hFm h (Finset.mem_Icc.1 hi).2 (hb j hj) (ha i hi)
    · exact graded_orth F hFm h (Finset.mem_Icc.1 hj).2 (ha i hi) (hb j hj)
  · intro h
    exact absurd hi h

theorem graded_total {n : ℕ} (F : ℕ → Submodule ℝ V) (hF0 : F 0 = ⊥) (hFn : F n = ⊤)
    (hFm : ∀ i < n, F i ≤ F (i + 1)) (x : V) :
    x = ∑ i ∈ Finset.Icc 1 n, gradedProjection F i x := by
  rw [← graded_sum F hF0 hFm x n le_rfl]
  symm
  apply Submodule.eq_orthogonalProjection_of_mem_of_inner_eq_zero
  · rw [hFn]; exact Submodule.mem_top
  · intro w _
    simp

theorem inner_total {n : ℕ} (F : ℕ → Submodule ℝ V) (hF0 : F 0 = ⊥) (hFn : F n = ⊤)
    (hFm : ∀ i < n, F i ≤ F (i + 1)) (x y : V) :
    ⟪x, y⟫ = ∑ i ∈ Finset.Icc 1 n, ⟪gradedProjection F i x, gradedProjection F i y⟫ := by
  have h := inner_graded_sum F hFm (fun i => gradedProjection F i x)
    (fun i => gradedProjection F i y) (fun i _ => gradedProjection_mem F i x)
    (fun i _ => gradedProjection_mem F i y)
  rw [← graded_total F hF0 hFn hFm x, ← graded_total F hF0 hFn hFm y] at h
  exact h

theorem finrank_flag {n : ℕ} (F : ℕ → Submodule ℝ V) (hF0 : F 0 = ⊥)
    (hFm : ∀ i < n, F i ≤ F (i + 1)) :
    ∀ k ≤ n, Module.finrank ℝ (F k) = ∑ j ∈ Finset.Icc 1 k, Module.finrank ℝ (gradedPiece F j) := by
  intro k
  induction k with
  | zero =>
    intro _
    rw [hF0]
    simp
  | succ k ih =>
    intro hk
    rw [Finset.sum_Icc_succ_top (by omega), ← ih (by omega)]
    have hle : F k ≤ F (k + 1) := hFm k (by omega)
    have hsup : F k ⊔ (F k)ᗮ ⊓ F (k + 1) = F (k + 1) :=
      Submodule.sup_orthogonal_inf_of_completeSpace hle
    have hdisj : F k ⊓ ((F k)ᗮ ⊓ F (k + 1)) = ⊥ := by
      apply eq_bot_iff.2
      intro x hx
      have : x ∈ F k ⊓ (F k)ᗮ := ⟨hx.1, hx.2.1⟩
      rwa [Submodule.inf_orthogonal_eq_bot] at this
    have h := Submodule.finrank_sup_add_finrank_inf_eq (F k) ((F k)ᗮ ⊓ F (k + 1))
    rw [hsup, hdisj, finrank_bot] at h
    rw [gradedPiece_succ]
    omega

/-- Necessity: an orthogonal map carries the graded pieces of one flag onto those of the other. -/
theorem gradedPiece_map {n : ℕ} (Q : V ≃ₗᵢ[ℝ] V') (F : ℕ → Submodule ℝ V)
    (F' : ℕ → Submodule ℝ V')
    (hQ : ∀ i ≤ n, (F i).map Q.toLinearEquiv.toLinearMap = F' i) {i : ℕ} (hi1 : 1 ≤ i)
    (hi : i ≤ n) :
    (gradedPiece F i).map Q.toLinearEquiv.toLinearMap = gradedPiece F' i := by
  ext y'
  constructor
  · rintro ⟨y, ⟨hy1, hy2⟩, rfl⟩
    refine ⟨?_, ?_⟩
    · rw [← hQ i hi]
      exact ⟨y, hy1, rfl⟩
    · refine (Submodule.mem_orthogonal _ _).2 ?_
      intro w' hw'
      rw [← hQ (i - 1) (by omega)] at hw'
      obtain ⟨w, hw, rfl⟩ := hw'
      have h0 := (Submodule.mem_orthogonal _ _).1 hy2 w hw
      show ⟪Q w, Q y⟫ = 0
      rw [Q.inner_map_map]
      exact h0
  · intro hy'
    have hmem : y' ∈ (F i).map Q.toLinearEquiv.toLinearMap := by rw [hQ i hi]; exact hy'.1
    obtain ⟨y0, hy0, e⟩ := hmem
    have hy0' : Q y0 = y' := e
    refine ⟨y0, ⟨hy0, ?_⟩, e⟩
    refine (Submodule.mem_orthogonal _ _).2 ?_
    intro w hw
    have hw' : Q w ∈ F' (i - 1) := by
      rw [← hQ (i - 1) (by omega)]
      exact ⟨w, hw, rfl⟩
    have h0 := (Submodule.mem_orthogonal _ _).1 hy'.2 (Q w) hw'
    rw [← hy0', Q.inner_map_map] at h0
    exact h0

theorem gradedProjection_map {n : ℕ} (Q : V ≃ₗᵢ[ℝ] V') (F : ℕ → Submodule ℝ V)
    (F' : ℕ → Submodule ℝ V')
    (hQ : ∀ i ≤ n, (F i).map Q.toLinearEquiv.toLinearMap = F' i) {i : ℕ} (hi1 : 1 ≤ i)
    (hi : i ≤ n) (x : V) : gradedProjection F' i (Q x) = Q (gradedProjection F i x) := by
  have hmap := gradedPiece_map Q F F' hQ hi1 hi
  unfold gradedProjection
  apply Submodule.eq_orthogonalProjection_of_mem_of_inner_eq_zero
  · rw [← hmap]
    exact ⟨_, ((gradedPiece F i).orthogonalProjection x).2, rfl⟩
  · intro w hw
    rw [← hmap] at hw
    obtain ⟨w0, hw0, rfl⟩ := hw
    show ⟪Q x - Q ((gradedPiece F i).orthogonalProjection x : V), Q w0⟫ = 0
    rw [← map_sub, Q.inner_map_map]
    exact Submodule.orthogonalProjection_inner_eq_zero x w0 hw0

/-- Proposition 264, necessity. -/
theorem flag_transfer_necessary {ι : Type w} {n : ℕ} (Q : V ≃ₗᵢ[ℝ] V')
    (F : ℕ → Submodule ℝ V) (F' : ℕ → Submodule ℝ V')
    (hQ : ∀ i ≤ n, (F i).map Q.toLinearEquiv.toLinearMap = F' i) (v : ι → V) (v' : ι → V')
    (hv : ∀ a, Q (v a) = v' a) :
    (∀ i, 1 ≤ i → i ≤ n →
      Module.finrank ℝ (gradedPiece F i) = Module.finrank ℝ (gradedPiece F' i)) ∧
    ∀ i, 1 ≤ i → i ≤ n →
      (Matrix.of fun a b => @inner ℝ V _ (gradedProjection F i (v a)) (gradedProjection F i (v b))) =
        Matrix.of fun a b =>
          @inner ℝ V' _ (gradedProjection F' i (v' a)) (gradedProjection F' i (v' b)) := by
  refine ⟨fun i h1 h2 => ?_, fun i h1 h2 => ?_⟩
  · have hmap := gradedPiece_map Q F F' hQ h1 h2
    have := LinearEquiv.finrank_map_eq Q.toLinearEquiv (gradedPiece F i)
    rw [hmap] at this
    exact this.symm
  · ext a b
    simp only [Matrix.of_apply]
    rw [← hv a, ← hv b, gradedProjection_map Q F F' hQ h1 h2, gradedProjection_map Q F F' hQ h1 h2,
      Q.inner_map_map]

/-- Proposition 264, sufficiency. -/
theorem flag_transfer_sufficient {ι : Type w} (hdim : Module.finrank ℝ V = Module.finrank ℝ V')
    (n : ℕ) (F : ℕ → Submodule ℝ V) (hF0 : F 0 = ⊥) (hFn : F n = ⊤)
    (hFm : ∀ i < n, F i ≤ F (i + 1)) (F' : ℕ → Submodule ℝ V') (hF0' : F' 0 = ⊥)
    (hFn' : F' n = ⊤) (hFm' : ∀ i < n, F' i ≤ F' (i + 1)) (v : ι → V) (v' : ι → V')
    (hd : ∀ i, 1 ≤ i → i ≤ n →
      Module.finrank ℝ (gradedPiece F i) = Module.finrank ℝ (gradedPiece F' i))
    (hg : ∀ i, 1 ≤ i → i ≤ n → ∀ a b,
      ⟪gradedProjection F i (v a), gradedProjection F i (v b)⟫ =
        ⟪gradedProjection F' i (v' a), gradedProjection F' i (v' b)⟫) :
    ∃ Q : V ≃ₗᵢ[ℝ] V', (∀ i ≤ n, (F i).map Q.toLinearEquiv.toLinearMap = F' i) ∧
      ∀ a, Q (v a) = v' a := by
  classical
  have hR : ∀ i : ℕ, ∃ Ri : gradedPiece F i →ₗ[ℝ] gradedPiece F' i, 1 ≤ i → i ≤ n →
      (∀ y z, ⟪(Ri y : V'), (Ri z : V')⟫ = ⟪(y : V), (z : V)⟫) ∧
      ∀ a, (Ri ⟨gradedProjection F i (v a), gradedProjection_mem F i _⟩ : V') =
        gradedProjection F' i (v' a) := by
    intro i
    by_cases hi : 1 ≤ i ∧ i ≤ n
    · obtain ⟨R, hR⟩ := gram_isometry (hd i hi.1 hi.2)
        (fun a => (⟨gradedProjection F i (v a), gradedProjection_mem F i _⟩ : gradedPiece F i))
        (fun a => (⟨gradedProjection F' i (v' a), gradedProjection_mem F' i _⟩ : gradedPiece F' i))
        (fun a b => hg i hi.1 hi.2 a b)
      refine ⟨R.toLinearEquiv.toLinearMap, fun _ _ => ⟨fun y z => R.inner_map_map y z, fun a => ?_⟩⟩
      exact congrArg Subtype.val (hR a)
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ hi⟩
  choose Rl hRl using hR
  let P : ∀ i, V →ₗ[ℝ] V' := fun i =>
    (gradedPiece F' i).subtype ∘ₗ Rl i ∘ₗ ((gradedPiece F i).orthogonalProjection).toLinearMap
  let Q0 : V →ₗ[ℝ] V' := ∑ i ∈ Finset.Icc 1 n, P i
  have hQ0 : ∀ x, Q0 x =
      ∑ i ∈ Finset.Icc 1 n, (Rl i ((gradedPiece F i).orthogonalProjection x) : V') := by
    intro x
    simp [Q0, P]
  have hinner : ∀ x y, ⟪Q0 x, Q0 y⟫ = ⟪x, y⟫ := by
    intro x y
    rw [hQ0, hQ0, inner_graded_sum F' hFm'
      (fun i => (Rl i ((gradedPiece F i).orthogonalProjection x) : V'))
      (fun i => (Rl i ((gradedPiece F i).orthogonalProjection y) : V'))
      (fun i _ => (Rl i _).2) (fun i _ => (Rl i _).2), inner_total F hF0 hFn hFm x y]
    refine Finset.sum_congr rfl fun i hi => ?_
    exact (hRl i (Finset.mem_Icc.1 hi).1 (Finset.mem_Icc.1 hi).2).1 _ _
  let Q1 : V →ₗᵢ[ℝ] V' :=
    { toLinearMap := Q0
      norm_map' := fun x => by
        rw [norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner, hinner] }
  let Q : V ≃ₗᵢ[ℝ] V' := Q1.toLinearIsometryEquiv hdim
  have hQapp : ∀ x, Q x = Q0 x := fun x => rfl
  -- the image of a vector of the flag stays in the flag
  have hproj_zero : ∀ i ≤ n, ∀ x ∈ F i, ∀ j, i < j → j ≤ n →
      (gradedPiece F j).orthogonalProjection x = 0 := by
    intro i hi x hx j hij hj
    rw [Submodule.orthogonalProjection_eq_zero_iff, Submodule.mem_orthogonal]
    intro u hu
    have hx' : x ∈ F (j - 1) := flag_mono F hFm i (j - 1) (by omega) (by omega) hx
    rw [real_inner_comm]
    exact (Submodule.mem_orthogonal _ _).1 hu.2 x hx'
  have hle : ∀ i ≤ n, ∀ x ∈ F i, Q x ∈ F' i := by
    intro i hi x hx
    rw [hQapp, hQ0]
    refine Submodule.sum_mem _ fun j hj => ?_
    have hj' := Finset.mem_Icc.1 hj
    by_cases hji : j ≤ i
    · exact flag_mono F' hFm' j i hji hi ((Rl j _).2.1)
    · rw [hproj_zero i hi x hx j (by omega) hj'.2, map_zero]
      exact Submodule.zero_mem _
  refine ⟨Q, fun i hi => ?_, fun a => ?_⟩
  · apply Submodule.eq_of_le_of_finrank_eq
    · rintro _ ⟨x, hx, rfl⟩
      exact hle i hi x hx
    · rw [LinearEquiv.finrank_map_eq, finrank_flag F hF0 hFm i hi, finrank_flag F' hF0' hFm' i hi]
      exact Finset.sum_congr rfl fun j hj =>
        hd j (Finset.mem_Icc.1 hj).1 ((Finset.mem_Icc.1 hj).2.trans hi)
  · rw [hQapp, hQ0]
    conv_rhs => rw [graded_total F' hF0' hFn' hFm' (v' a)]
    exact Finset.sum_congr rfl fun i hi =>
      (hRl i (Finset.mem_Icc.1 hi).1 (Finset.mem_Icc.1 hi).2).2 a

/-- Proposition 264. -/
theorem orthogonal_flag_transfer_iff {ι : Type w} (hdim : Module.finrank ℝ V = Module.finrank ℝ V')
    (n : ℕ) (F : ℕ → Submodule ℝ V) (hF0 : F 0 = ⊥) (hFn : F n = ⊤)
    (hFm : ∀ i < n, F i ≤ F (i + 1)) (F' : ℕ → Submodule ℝ V') (hF0' : F' 0 = ⊥)
    (hFn' : F' n = ⊤) (hFm' : ∀ i < n, F' i ≤ F' (i + 1)) (v : ι → V) (v' : ι → V') :
    (∃ Q : V ≃ₗᵢ[ℝ] V', (∀ i ≤ n, (F i).map Q.toLinearEquiv.toLinearMap = F' i) ∧
        ∀ a, Q (v a) = v' a) ↔
      ((∀ i, 1 ≤ i → i ≤ n →
        Module.finrank ℝ (gradedPiece F i) = Module.finrank ℝ (gradedPiece F' i)) ∧
      ∀ i, 1 ≤ i → i ≤ n →
        (Matrix.of fun a b => @inner ℝ V _ (gradedProjection F i (v a)) (gradedProjection F i (v b))) =
          Matrix.of fun a b =>
            @inner ℝ V' _ (gradedProjection F' i (v' a)) (gradedProjection F' i (v' b))) := by
  constructor
  · rintro ⟨Q, hQ, hv⟩
    exact flag_transfer_necessary Q F F' hQ v v' hv
  · rintro ⟨hd, hg⟩
    refine flag_transfer_sufficient hdim n F hF0 hFn hFm F' hF0' hFn' hFm' v v' hd
      (fun i h1 h2 a b => ?_)
    have := congrFun (congrFun (hg i h1 h2) a) b
    simpa using this

end FlagTransfer

end

end LTIntRelease.LTInt.Ch3
