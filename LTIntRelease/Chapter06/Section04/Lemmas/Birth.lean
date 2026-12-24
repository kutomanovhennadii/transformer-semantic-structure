/- Auxiliary lemmas for Propositions 612 and 615: singular values and approximations of smaller rank, the
partial inverse of a table, and the singular values of a table after a small change. They are not
statements of the paper. -/
import LTIntRelease.Chapter05.Section06.Lemmas.StrongSingular
import LTIntRelease.Chapter06.Section04.Definitions
import Mathlib.Analysis.InnerProductSpace.Adjoint

namespace LTIntRelease.LTInt.Ch6
open scoped InnerProductSpace Topology
open Finset Filter Asymptotics
noncomputable section

section Spaces
variable {F G : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]

/-! ### Projectors -/

theorem projOn_mem (U : Submodule ℝ F) (x : F) : projOn U x ∈ U := (U.orthogonalProjection x).2

theorem projOn_of_mem {U : Submodule ℝ F} {x : F} (h : x ∈ U) : projOn U x = x :=
  Submodule.orthogonalProjection_eq_self_iff.2 h

theorem projOn_sub (U : Submodule ℝ F) (x : F) : x - projOn U x ∈ Uᗮ :=
  U.sub_orthogonalProjection_mem_orthogonal x

theorem projOn_orth {U : Submodule ℝ F} {x : F} (h : x ∈ Uᗮ) : projOn U x = 0 := by
  show ((U.orthogonalProjection x : U) : F) = 0
  rw [Submodule.orthogonalProjection_mem_subspace_orthogonalComplement_eq_zero h]
  rfl

/-- Pythagoras' theorem for a vector of a subspace and a vector of its complement. -/
theorem norm_sq_add_orth {U : Submodule ℝ F} {p q : F} (hp : p ∈ U) (hq : q ∈ Uᗮ) :
    ‖p + q‖ ^ 2 = ‖p‖ ^ 2 + ‖q‖ ^ 2 := by
  rw [norm_add_sq_real, Submodule.inner_right_of_mem_orthogonal hp hq]
  ring

theorem projOn_norm_sq (U : Submodule ℝ F) (x : F) :
    ‖x‖ ^ 2 = ‖projOn U x‖ ^ 2 + ‖x - projOn U x‖ ^ 2 := by
  rw [← norm_sq_add_orth (projOn_mem U x) (projOn_sub U x), add_sub_cancel]

theorem projOn_sub_norm_le (U : Submodule ℝ F) (x : F) : ‖x - projOn U x‖ ≤ ‖x‖ := by
  refine Ch5.strong_le_of_sq_le (norm_nonneg _) ?_
  have h1 := projOn_norm_sq U x
  have h2 := sq_nonneg ‖projOn U x‖
  linarith

theorem projOn_inner (U : Submodule ℝ F) {y : F} (hy : y ∈ U) (x : F) : ⟪y, projOn U x⟫_ℝ = ⟪y, x⟫_ℝ := by
  have h1 := Submodule.inner_right_of_mem_orthogonal hy (projOn_sub U x)
  rw [inner_sub_right] at h1
  linarith

theorem projOn_symm (U : Submodule ℝ F) (x y : F) : ⟪projOn U x, y⟫_ℝ = ⟪x, projOn U y⟫_ℝ := by
  rw [← projOn_inner U (projOn_mem U x) y, real_inner_comm, projOn_inner U (projOn_mem U y) x,
    real_inner_comm]

theorem normalBlock_apply (H B : F →L[ℝ] G) (x : F) : normalBlock H B x =
    B (x - projOn (rowSpace H) x) - projOn (colSpace H) (B (x - projOn (rowSpace H) x)) := rfl

theorem normalBlock_add (H B B' : F →L[ℝ] G) :
    normalBlock H (B + B') = normalBlock H B + normalBlock H B' := by
  ext x
  simp only [normalBlock_apply, ContinuousLinearMap.add_apply, map_add]
  abel

theorem normalBlock_row (H B : F →L[ℝ] G) {x : F} (hx : x ∈ rowSpace H) : normalBlock H B x = 0 := by
  rw [normalBlock_apply, projOn_of_mem hx, sub_self, map_zero, map_zero, sub_zero]

theorem normalBlock_orth (H B : F →L[ℝ] G) (x : F) : normalBlock H B x ∈ (colSpace H)ᗮ :=
  projOn_sub _ _

/-- A table vanishes on the complement of its row space. -/
theorem apply_of_orth (H : F →L[ℝ] G) {x : F} (hx : x ∈ (rowSpace H)ᗮ) : H x = 0 := by
  have h1 : x ∈ (LinearMap.ker (H : F →ₗ[ℝ] G))ᗮᗮ := hx
  rw [Submodule.orthogonal_orthogonal] at h1
  exact LinearMap.mem_ker.1 h1

theorem finrank_rowSpace (H : F →L[ℝ] G) :
    Module.finrank ℝ (rowSpace H) = Module.finrank ℝ (colSpace H) := by
  have h1 := Submodule.finrank_add_finrank_orthogonal (LinearMap.ker (H : F →ₗ[ℝ] G))
  have h2 := LinearMap.finrank_range_add_finrank_ker (H : F →ₗ[ℝ] G)
  show Module.finrank ℝ (LinearMap.ker (H : F →ₗ[ℝ] G))ᗮ =
    Module.finrank ℝ (LinearMap.range (H : F →ₗ[ℝ] G))
  omega

/-- The partial inverse of a table. -/
theorem exists_partial_inverse (H : F →L[ℝ] G) : ∃ P : G →L[ℝ] F,
    (∀ y, H (P y) = projOn (colSpace H) y) ∧ (∀ x, P (H x) = projOn (rowSpace H) x) ∧
      (∀ y, P y ∈ rowSpace H) ∧ ∀ y ∈ (colSpace H)ᗮ, P y = 0 := by
  obtain ⟨g, hg⟩ := LinearMap.exists_rightInverse_of_surjective (H : F →ₗ[ℝ] G).rangeRestrict
    (LinearMap.range_rangeRestrict _)
  have hg' : ∀ y : colSpace H, H (g y) = y := fun y =>
    congrArg Subtype.val (LinearMap.congr_fun hg y)
  have hker : ∀ x, H (projOn (rowSpace H) x) = H x := by
    intro x
    have h1 := apply_of_orth H (projOn_sub (rowSpace H) x)
    rw [map_sub, sub_eq_zero] at h1
    exact h1.symm
  obtain ⟨P, hP⟩ : ∃ P : G →L[ℝ] F, ∀ y, P y = projOn (rowSpace H) (g ((colSpace H).orthogonalProjection y)) :=
    ⟨LinearMap.toContinuousLinearMap ((projOn (rowSpace H) : F →ₗ[ℝ] F) ∘ₗ g ∘ₗ
      ((colSpace H).orthogonalProjection : G →ₗ[ℝ] colSpace H)), fun y => rfl⟩
  refine ⟨P, fun y => ?_, fun x => ?_, fun y => ?_, fun y hy => ?_⟩
  · rw [hP, hker, hg']
    rfl
  · have h1 : H (g ((colSpace H).orthogonalProjection (H x))) = H x := by
      rw [hg']
      exact projOn_of_mem (LinearMap.mem_range_self (H : F →ₗ[ℝ] G) x)
    have h2 : g ((colSpace H).orthogonalProjection (H x)) - x ∈ (rowSpace H)ᗮ := by
      refine Submodule.le_orthogonal_orthogonal _ (LinearMap.mem_ker.2 ?_)
      show H (_ - x) = 0
      rw [map_sub, h1, sub_self]
    have h3 := projOn_orth h2
    rw [map_sub, sub_eq_zero] at h3
    rw [hP, h3]
  · rw [hP]
    exact projOn_mem _ _
  · rw [hP, Submodule.orthogonalProjection_mem_subspace_orthogonalComplement_eq_zero hy, map_zero,
      map_zero]

end Spaces

/-! ### Singular values and approximations of smaller rank -/

section Singular
variable {F G : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G]

/-- The linear combinations of a finite family. -/
def comb {j : ℕ} (v : Fin j → F) : (Fin j → ℝ) →ₗ[ℝ] F where
  toFun c := ∑ i, c i • v i
  map_add' c c' := by simp only [Pi.add_apply, add_smul, sum_add_distrib]
  map_smul' a c := by simp only [Pi.smul_apply, smul_eq_mul, mul_smul, smul_sum, RingHom.id_apply]

theorem comb_eq_zero {j : ℕ} {v : Fin j → F} (hv : Orthonormal ℝ v) {c : Fin j → ℝ}
    (h : comb v c = 0) : c = 0 :=
  funext fun i => Fintype.linearIndependent_iff.1 hv.linearIndependent c h i

/-- An operator of rank less than the dimension of its domain has a nonzero vector in the kernel. -/
theorem exists_kernel_vector [FiniteDimensional ℝ G] {M : Type*} [AddCommGroup M] [Module ℝ M]
    [FiniteDimensional ℝ M] (B : M →ₗ[ℝ] G)
    (h : Module.finrank ℝ (LinearMap.range B) < Module.finrank ℝ M) : ∃ x, x ≠ 0 ∧ B x = 0 := by
  obtain ⟨x, hx, h0⟩ := (Submodule.ne_bot_iff _).1
    (LinearMap.ker_ne_bot_of_finrank_lt (f := B.rangeRestrict) h)
  exact ⟨x, h0, congrArg Subtype.val (LinearMap.mem_ker.1 hx)⟩

theorem finrank_range_comp_le [FiniteDimensional ℝ G] {M N : Type*} [AddCommGroup M] [Module ℝ M]
    [AddCommGroup N] [Module ℝ N] (B : N →ₗ[ℝ] G) (L : M →ₗ[ℝ] N) :
    Module.finrank ℝ (LinearMap.range (B ∘ₗ L)) ≤ Module.finrank ℝ (LinearMap.range B) :=
  Submodule.finrank_mono (LinearMap.range_comp_le_range L B)

variable {A : F →ₗ[ℝ] G} {n : ℕ} (S : Ch5.SingularSystem A n)

theorem sv_nonneg (k : ℕ) : 0 ≤ S.sv k := by
  unfold Ch5.SingularSystem.sv
  split_ifs
  · exact S.σ_nonneg _
  · exact le_rfl

theorem le_of_sv_pos {k : ℕ} (h : 0 < S.sv k) : 1 ≤ k ∧ k ≤ n := by
  by_contra h1
  have h2 : S.sv k = 0 := dif_neg h1
  exact h.ne' h2

/-- The first `k` right singular vectors. -/
def firstRight {k : ℕ} (hkn : k ≤ n) (i : Fin k) : F := S.v (Fin.castLE hkn i)

theorem firstRight_orthonormal {k : ℕ} (hkn : k ≤ n) : Orthonormal ℝ (firstRight S hkn) :=
  S.v.orthonormal.comp _ (Fin.castLE_injective hkn)

theorem comb_firstRight_mem {k : ℕ} (hkn : k ≤ n) (c : Fin k → ℝ) :
    comb (firstRight S hkn) c ∈ S.rightSpan k := by
  show ∑ i, c i • firstRight S hkn i ∈ S.rightSpan k
  refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
  exact ⟨Fin.castLE hkn i, i.2, rfl⟩

/-- The singular value is at most the distance to an operator of smaller rank. -/
theorem sv_le_of_rank [FiniteDimensional ℝ G] (B : F →ₗ[ℝ] G) {k : ℕ}
    (hB : Module.finrank ℝ (LinearMap.range B) < k) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ f, ‖A f - B f‖ ≤ c * ‖f‖) : S.sv k ≤ c := by
  by_contra hcon
  have hpos : 0 < S.sv k := hc.trans_lt (not_le.1 hcon)
  have hkn := (le_of_sv_pos S hpos).2
  obtain ⟨x, hx, h0⟩ := exists_kernel_vector (B ∘ₗ comb (firstRight S hkn))
    ((finrank_range_comp_le _ _).trans_lt (by rw [Module.finrank_fin_fun]; exact hB))
  have hf : comb (firstRight S hkn) x ≠ 0 := fun h1 => hx (comb_eq_zero (firstRight_orthonormal S hkn) h1)
  have h1 := S.strong_lower_rightSpan hpos (comb_firstRight_mem S hkn x)
  have h2 := h (comb (firstRight S hkn) x)
  have h3 : B (comb (firstRight S hkn) x) = 0 := h0
  rw [h3, sub_zero] at h2
  exact hcon (le_of_mul_le_mul_right (h1.trans h2) (norm_pos_iff.2 hf))

/-- The singular value is attained as the distance to an operator of smaller rank. -/
theorem exists_best [FiniteDimensional ℝ G] {k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    ∃ B : F →ₗ[ℝ] G, Module.finrank ℝ (LinearMap.range B) < k ∧
      ∀ f, ‖A f - B f‖ ≤ S.sv k * ‖f‖ := by
  have hkn' : k - 1 ≤ n := by omega
  obtain ⟨C, hC⟩ : ∃ C : F →ₗ[ℝ] (Fin (k - 1) → ℝ), ∀ f i, C f i = ⟪firstRight S hkn' i, f⟫_ℝ :=
    ⟨LinearMap.pi fun i => (innerSL ℝ (firstRight S hkn' i)).toLinearMap, fun f i => rfl⟩
  refine ⟨(A ∘ₗ comb (firstRight S hkn')) ∘ₗ C, ?_, fun f => ?_⟩
  · refine ((finrank_range_comp_le _ _).trans (LinearMap.finrank_range_le _)).trans_lt ?_
    rw [Module.finrank_fin_fun]
    omega
  · have hsv : S.sv k = S.σ ⟨k - 1, by omega⟩ := dif_pos ⟨hk, hkn⟩
    have hin : ∀ i : Fin n, ⟪S.v i, f - comb (firstRight S hkn') (C f)⟫_ℝ =
        if i.val < k - 1 then 0 else ⟪S.v i, f⟫_ℝ := by
      intro i
      have h1 : ⟪S.v i, comb (firstRight S hkn') (C f)⟫_ℝ =
          ∑ m : Fin (k - 1), C f m * ⟪S.v i, S.v (Fin.castLE hkn' m)⟫_ℝ := by
        show ⟪S.v i, ∑ m, C f m • firstRight S hkn' m⟫_ℝ = _
        rw [inner_sum]
        exact sum_congr rfl fun m _ => real_inner_smul_right _ _ _
      rw [inner_sub_right, h1]
      by_cases h : i.val < k - 1
      · rw [if_pos h, sum_eq_single_of_mem (⟨i.val, h⟩ : Fin (k - 1)) (mem_univ _)]
        · have h2 : Fin.castLE hkn' (⟨i.val, h⟩ : Fin (k - 1)) = i := Fin.ext rfl
          rw [hC, firstRight, h2, real_inner_self_eq_norm_sq, S.v.orthonormal.1 i]
          ring
        · intro m _ hm
          have h2 : i ≠ Fin.castLE hkn' m := fun e => hm (Fin.ext (congrArg Fin.val e).symm)
          rw [S.v.orthonormal.2 h2, mul_zero]
      · rw [if_neg h, sum_eq_zero, sub_zero]
        intro m _
        have h2 : i ≠ Fin.castLE hkn' m := by
          intro e
          have h3 : i.val = m.val := congrArg Fin.val e
          exact h (h3 ▸ m.2)
        rw [S.v.orthonormal.2 h2, mul_zero]
    show ‖A f - A (comb (firstRight S hkn') (C f))‖ ≤ _
    rw [← map_sub]
    refine Ch5.strong_le_of_sq_le (mul_nonneg (sv_nonneg S k) (norm_nonneg _)) ?_
    rw [S.strong_norm_sq_apply, mul_pow, ← S.v.sum_sq_norm_inner f, mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [hin, Real.norm_eq_abs, sq_abs]
    by_cases h : i.val < k - 1
    · rw [if_pos h]
      have h1 := mul_nonneg (sq_nonneg (S.sv k)) (sq_nonneg ⟪S.v i, f⟫_ℝ)
      linarith
    · rw [if_neg h]
      refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (S.σ_nonneg i) ?_ 2) (sq_nonneg _)
      rw [hsv]
      exact S.σ_anti (by show k - 1 ≤ i.val; omega)

/-- Weyl's inequality for the singular values. -/
theorem sv_le_add [FiniteDimensional ℝ G] {A' : F →ₗ[ℝ] G} (S' : Ch5.SingularSystem A' n) (k : ℕ)
    {c : ℝ} (hc : 0 ≤ c) (h : ∀ f, ‖A f - A' f‖ ≤ c * ‖f‖) : S.sv k ≤ S'.sv k + c := by
  by_cases hk : 1 ≤ k ∧ k ≤ n
  · obtain ⟨B, hB, hB'⟩ := exists_best S' hk.1 hk.2
    refine sv_le_of_rank S B hB (add_nonneg (sv_nonneg S' k) hc) fun f => ?_
    have h1 : A f - B f = (A f - A' f) + (A' f - B f) := by abel
    rw [h1]
    refine (norm_add_le _ _).trans ?_
    have h2 := h f
    have h3 := hB' f
    linarith
  · have h1 : S.sv k = 0 := dif_neg hk
    rw [h1]
    exact add_nonneg (sv_nonneg S' k) hc

/-- The singular values decrease. -/
theorem sv_anti {j r : ℕ} (hj : 1 ≤ j) (hjr : j ≤ r) (hr : 0 < S.sv r) : S.sv r ≤ S.sv j := by
  have hrn := le_of_sv_pos S hr
  have h1 : S.sv j = S.σ ⟨j - 1, by omega⟩ := dif_pos ⟨hj, hjr.trans hrn.2⟩
  rw [h1]
  exact S.strong_sv_le hr (by show j - 1 < r; omega)

end Singular

/-! ### The singular values of a table after a small change -/

section Birth
variable {F G : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
  {ι : Type*} {l : Filter ι} {δ : ι → ℝ}

theorem eventually_mul_le (hδ : Tendsto δ l (𝓝 0)) (K : ℝ) {a : ℝ} (ha : 0 < a) :
    ∀ᶠ i in l, δ i * K ≤ a := by
  have h1 := hδ.mul_const K
  rw [zero_mul] at h1
  exact (h1.eventually (Iio_mem_nhds ha)).mono fun i hi => (Set.mem_Iio.1 hi).le

/-- The remainder of the change of a table. -/
theorem eventually_remainder (hpos : ∀ᶠ i in l, 0 < δ i) {H B : F →L[ℝ] G} {T : ι → F →L[ℝ] G}
    (hT : (fun i => T i - H - δ i • B) =o[l] δ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l, ∀ x, ‖T i x - H x - δ i • B x‖ ≤ ε * δ i * ‖x‖ := by
  filter_upwards [isLittleO_iff.1 hT hε, hpos] with i h1 h2 x
  rw [Real.norm_eq_abs, abs_of_pos h2] at h1
  exact ((T i - H - δ i • B).le_opNorm x).trans (mul_le_mul_of_nonneg_right h1 (norm_nonneg _))

/-- The vectors on which the changed table is bounded from below: the row space of `H` and the first `j`
right singular vectors of the normal block. -/
theorem test_space (H B : F →L[ℝ] G) {n j : ℕ}
    (SN : Ch5.SingularSystem (normalBlock H B : F →ₗ[ℝ] G) n) (hs : 0 < SN.sv j) :
    ∃ L : (rowSpace H × (Fin j → ℝ)) →ₗ[ℝ] F, Function.Injective L ∧ ∀ m, ∃ e ∈ rowSpace H,
      ∃ y ∈ (rowSpace H)ᗮ, L m = e + y ∧ SN.sv j * ‖y‖ ≤ ‖normalBlock H B y‖ := by
  have hjn := (le_of_sv_pos SN hs).2
  have h1 : ∀ i : Fin j, firstRight SN hjn i ∈ (rowSpace H)ᗮ := by
    intro i x hx
    have h2 := SN.strong_norm_sq_apply x
    have h3 : (normalBlock H B : F →ₗ[ℝ] G) x = 0 := normalBlock_row H B hx
    rw [h3, norm_zero, zero_pow two_ne_zero] at h2
    have h4 := (sum_eq_zero_iff_of_nonneg fun i _ =>
      mul_nonneg (sq_nonneg (SN.σ i)) (sq_nonneg ⟪SN.v i, x⟫_ℝ)).1 h2.symm (Fin.castLE hjn i) (mem_univ _)
    have h5 : 0 < SN.σ (Fin.castLE hjn i) := hs.trans_le (SN.strong_sv_le hs i.2)
    have h6 := (mul_eq_zero.1 h4).resolve_left (pow_pos h5 2).ne'
    rw [real_inner_comm]
    exact pow_eq_zero_iff two_ne_zero |>.1 h6
  have h2 : ∀ c, comb (firstRight SN hjn) c ∈ (rowSpace H)ᗮ := by
    intro c
    show ∑ i, c i • firstRight SN hjn i ∈ (rowSpace H)ᗮ
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (h1 i)
  refine ⟨(rowSpace H).subtype.coprod (comb (firstRight SN hjn)), ?_, fun m =>
    ⟨m.1, m.1.2, _, h2 m.2, rfl, SN.strong_lower_rightSpan hs (comb_firstRight_mem SN hjn m.2)⟩⟩
  refine (injective_iff_map_eq_zero _).2 fun m hm => ?_
  have h3 : (m.1 : F) + comb (firstRight SN hjn) m.2 = 0 := hm
  have h4 := norm_sq_add_orth m.1.2 (h2 m.2)
  rw [h3, norm_zero, zero_pow two_ne_zero] at h4
  have h5 := sq_nonneg ‖(m.1 : F)‖
  have h6 := sq_nonneg ‖comb (firstRight SN hjn) m.2‖
  have h7 : (m.1 : F) = 0 := norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (by linarith))
  have h8 : comb (firstRight SN hjn) m.2 = 0 :=
    norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (by linarith))
  exact Prod.ext (Subtype.ext h7) (comb_eq_zero (firstRight_orthonormal SN hjn) h8)

/-- The estimate from above: an approximation of the changed table of rank at most `k + j - 1`. -/
theorem birth_upper (hδ : Tendsto δ l (𝓝 0)) (hpos : ∀ᶠ i in l, 0 < δ i) (H B : F →L[ℝ] G)
    {T : ι → F →L[ℝ] G} (hT : (fun i => T i - H - δ i • B) =o[l] δ) {n j : ℕ}
    (S : ∀ i, Ch5.SingularSystem (T i : F →ₗ[ℝ] G) n)
    (SN : Ch5.SingularSystem (normalBlock H B : F →ₗ[ℝ] G) n) (hs : 0 < SN.sv j) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l, (S i).sv (Module.finrank ℝ (colSpace H) + j) ≤ δ i * (SN.sv j + ε) := by
  obtain ⟨P, -, hP2, -, -⟩ := exists_partial_inverse H
  obtain ⟨hj, hjn⟩ := le_of_sv_pos SN hs
  obtain ⟨N₁, hN₁, hN₁'⟩ := exists_best SN hj hjn
  obtain ⟨X, hX⟩ : ∃ X : G →L[ℝ] G, ∀ y, X y = B (P y) - projOn (colSpace H) (B (P y)) :=
    ⟨(ContinuousLinearMap.id ℝ G - projOn (colSpace H)).comp (B.comp P), fun y => rfl⟩
  obtain ⟨D, hD⟩ : ∃ D : F →L[ℝ] G, ∀ x, D x = X (projOn (colSpace H) (B x)) :=
    ⟨X.comp ((projOn (colSpace H)).comp B), fun x => rfl⟩
  filter_upwards [hpos, eventually_remainder hpos hT (half_pos hε), eventually_mul_le hδ ‖D‖ (half_pos hε)]
    with i h0 h1 h2
  obtain ⟨A, hA⟩ : ∃ A : F →ₗ[ℝ] G, ∀ x, A x = (H x + δ i • projOn (colSpace H) (B x)) +
      δ i • X (H x + δ i • projOn (colSpace H) (B x)) + δ i • N₁ x :=
    ⟨((ContinuousLinearMap.id ℝ G + δ i • X).comp (H + δ i • (projOn (colSpace H)).comp B) :
      F →ₗ[ℝ] G) + δ i • N₁, fun x => rfl⟩
  refine sv_le_of_rank (S i) A ?_ (mul_nonneg h0.le (add_nonneg hs.le hε.le)) fun x => ?_
  · have h3 : LinearMap.range A ≤ (colSpace H).map ((ContinuousLinearMap.id ℝ G + δ i • X : G →L[ℝ] G) :
        G →ₗ[ℝ] G) ⊔ LinearMap.range N₁ := by
      rintro _ ⟨x, rfl⟩
      rw [hA]
      refine Submodule.add_mem_sup ?_ (Submodule.smul_mem _ _ (LinearMap.mem_range_self N₁ x))
      exact ⟨H x + δ i • projOn (colSpace H) (B x), Submodule.add_mem _
        (LinearMap.mem_range_self (H : F →ₗ[ℝ] G) x) (Submodule.smul_mem _ _ (projOn_mem _ _)), rfl⟩
    have h4 := (Submodule.finrank_mono h3).trans (Submodule.finrank_add_le_finrank_add_finrank _ _)
    have h5 := Submodule.finrank_map_le ((ContinuousLinearMap.id ℝ G + δ i • X : G →L[ℝ] G) :
      G →ₗ[ℝ] G) (colSpace H)
    omega
  · have h3 : B x = B (projOn (rowSpace H) x) + B (x - projOn (rowSpace H) x) := by
      rw [← map_add, add_sub_cancel]
    have h4 : X (H x) = B (projOn (rowSpace H) x) - projOn (colSpace H) (B (projOn (rowSpace H) x)) := by
      rw [hX, hP2]
    have h5 : T i x - A x = (T i x - H x - δ i • B x) + δ i • (normalBlock H B x - N₁ x) -
        (δ i * δ i) • D x := by
      rw [hA, hD, normalBlock_apply, map_add X, map_smul X, h4]
      generalize X (projOn (colSpace H) (B x)) = u
      have e : projOn (colSpace H) (B x) = projOn (colSpace H) (B (projOn (rowSpace H) x)) +
          projOn (colSpace H) (B (x - projOn (rowSpace H) x)) :=
        (congrArg (projOn (colSpace H)) h3).trans (map_add _ _ _)
      rw [e, h3]
      module
    have h6 : ‖δ i • (normalBlock H B x - N₁ x)‖ ≤ δ i * (SN.sv j * ‖x‖) := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos h0]
      exact mul_le_mul_of_nonneg_left (hN₁' x) h0.le
    have h7 : ‖(δ i * δ i) • D x‖ ≤ δ i * (ε / 2 * ‖x‖) := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (mul_pos h0 h0), mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ h0.le
      calc δ i * ‖D x‖ ≤ δ i * (‖D‖ * ‖x‖) := mul_le_mul_of_nonneg_left (D.le_opNorm x) h0.le
        _ = δ i * ‖D‖ * ‖x‖ := by ring
        _ ≤ ε / 2 * ‖x‖ := mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
    show ‖T i x - A x‖ ≤ _
    rw [h5]
    refine (norm_sub_le _ _).trans ?_
    have h8 := norm_add_le (T i x - H x - δ i • B x) (δ i • (normalBlock H B x - N₁ x))
    have h9 := h1 x
    have h10 : δ i * (SN.sv j + ε) * ‖x‖ =
        ε / 2 * δ i * ‖x‖ + δ i * (SN.sv j * ‖x‖) + δ i * (ε / 2 * ‖x‖) := by ring
    linarith

/-- The value of the table `H + δ (P_L B P_E + N)` on a test vector. -/
theorem block_lower {H B : F →L[ℝ] G} {P : G →L[ℝ] F} (hP2 : ∀ x, P (H x) = projOn (rowSpace H) x)
    {s d : ℝ} (hs : 0 ≤ s) (hd : 0 ≤ d) (hsmall : d * ((s + ‖B‖) * (‖P‖ + 1)) ≤ 1) {e y : F}
    (he : e ∈ rowSpace H) (hy : y ∈ (rowSpace H)ᗮ) (hN : s * ‖y‖ ≤ ‖normalBlock H B y‖) :
    d * s * ‖e + y‖ ≤ ‖H (e + y) + d • projOn (colSpace H) (B (projOn (rowSpace H) (e + y))) +
      d • normalBlock H B (e + y)‖ := by
  have h1 : H (e + y) = H e := by rw [map_add, apply_of_orth H hy, add_zero]
  have h2 : projOn (rowSpace H) (e + y) = e := by rw [map_add, projOn_of_mem he, projOn_orth hy, add_zero]
  have h3 : normalBlock H B (e + y) = normalBlock H B y := by rw [map_add, normalBlock_row H B he, zero_add]
  rw [h1, h2, h3]
  have hp : H e + d • projOn (colSpace H) (B e) ∈ colSpace H :=
    Submodule.add_mem _ (LinearMap.mem_range_self (H : F →ₗ[ℝ] G) e)
      (Submodule.smul_mem _ _ (projOn_mem _ _))
  have hq : d • normalBlock H B y ∈ (colSpace H)ᗮ := Submodule.smul_mem _ _ (normalBlock_orth H B y)
  have hp0 : 0 < ‖P‖ + 1 := by positivity
  have h4 : ‖e‖ ≤ (‖P‖ + 1) * ‖H e‖ := by
    have h5 := P.le_opNorm (H e)
    rw [hP2, projOn_of_mem he] at h5
    have h6 := norm_nonneg (H e)
    linarith
  have h5 : ‖projOn (colSpace H) (B e)‖ ≤ ‖B‖ * ‖e‖ := by
    refine (Ch5.strong_le_of_sq_le (norm_nonneg _) ?_).trans (B.le_opNorm e)
    have h6 := projOn_norm_sq (colSpace H) (B e)
    have h7 := sq_nonneg ‖B e - projOn (colSpace H) (B e)‖
    linarith
  have h6 : d * s * ‖e‖ ≤ ‖H e + d • projOn (colSpace H) (B e)‖ := by
    have h7 : ‖H e‖ ≤ ‖H e + d • projOn (colSpace H) (B e)‖ + d * (‖B‖ * ‖e‖) := by
      have h8 := norm_sub_le (H e + d • projOn (colSpace H) (B e)) (d • projOn (colSpace H) (B e))
      rw [add_sub_cancel_right, norm_smul, Real.norm_eq_abs, abs_of_nonneg hd] at h8
      have h9 := mul_le_mul_of_nonneg_left h5 hd
      linarith
    have h8 := mul_le_mul_of_nonneg_right hsmall (norm_nonneg e)
    have h9 : (‖P‖ + 1) * (d * s * ‖e‖ + d * (‖B‖ * ‖e‖)) ≤ (‖P‖ + 1) * ‖H e‖ := by
      calc _ = d * ((s + ‖B‖) * (‖P‖ + 1)) * ‖e‖ := by ring
        _ ≤ 1 * ‖e‖ := h8
        _ ≤ _ := by rw [one_mul]; exact h4
    have h10 := le_of_mul_le_mul_left h9 hp0
    linarith
  have h7 : d * s * ‖y‖ ≤ ‖d • normalBlock H B y‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hd, mul_assoc]
    exact mul_le_mul_of_nonneg_left hN hd
  refine Ch5.strong_le_of_sq_le (norm_nonneg _) ?_
  rw [norm_sq_add_orth hp hq, mul_pow, norm_sq_add_orth he hy, mul_add, ← mul_pow, ← mul_pow]
  have hds := mul_nonneg hd hs
  exact add_le_add (pow_le_pow_left₀ (mul_nonneg hds (norm_nonneg _)) h6 2)
    (pow_le_pow_left₀ (mul_nonneg hds (norm_nonneg _)) h7 2)

/-- The estimate from below, by two transformations close to the identity. -/
theorem birth_lower (hδ : Tendsto δ l (𝓝 0)) (hpos : ∀ᶠ i in l, 0 < δ i) (H B : F →L[ℝ] G)
    {T : ι → F →L[ℝ] G} (hT : (fun i => T i - H - δ i • B) =o[l] δ) {n j : ℕ}
    (S : ∀ i, Ch5.SingularSystem (T i : F →ₗ[ℝ] G) n)
    (SN : Ch5.SingularSystem (normalBlock H B : F →ₗ[ℝ] G) n) (hs : 0 < SN.sv j) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l, δ i * (SN.sv j - ε) ≤ (S i).sv (Module.finrank ℝ (colSpace H) + j) := by
  obtain ⟨P, hP1, hP2, -, -⟩ := exists_partial_inverse H
  obtain ⟨hj, hjn⟩ := le_of_sv_pos SN hs
  obtain ⟨L, hL, hL'⟩ := test_space H B SN hs
  have hdim : Module.finrank ℝ (rowSpace H × (Fin j → ℝ)) = Module.finrank ℝ (colSpace H) + j := by
    rw [Module.finrank_prod, Module.finrank_fin_fun, finrank_rowSpace]
  have hkn : Module.finrank ℝ (colSpace H) + j ≤ n := by
    have h1 := LinearMap.finrank_le_finrank_of_injective hL
    have h2 := Module.finrank_eq_card_basis SN.v.toBasis
    rw [Fintype.card_fin] at h2
    omega
  obtain ⟨X, hX⟩ : ∃ X : G →L[ℝ] G, ∀ y, X y = B (P y) - projOn (colSpace H) (B (P y)) :=
    ⟨(ContinuousLinearMap.id ℝ G - projOn (colSpace H)).comp (B.comp P), fun y => rfl⟩
  obtain ⟨K, hK⟩ : ∃ K : F →L[ℝ] F, ∀ x, K x = P (B (x - projOn (rowSpace H) x)) :=
    ⟨P.comp (B.comp (ContinuousLinearMap.id ℝ F - projOn (rowSpace H))), fun x => rfl⟩
  obtain ⟨D, hD⟩ : ∃ D : F →L[ℝ] G, ∀ x, D x =
      X (projOn (colSpace H) (B (x - projOn (rowSpace H) x))) - X (B x) - B (K x) :=
    ⟨X.comp ((projOn (colSpace H)).comp (B.comp (ContinuousLinearMap.id ℝ F - projOn (rowSpace H)))) -
      X.comp B - B.comp K, fun x => rfl⟩
  obtain ⟨D', hD'⟩ : ∃ D' : F →L[ℝ] G, ∀ x, D' x = X (B (K x)) := ⟨X.comp (B.comp K), fun x => rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = ‖X‖ + ‖K‖ + ‖X‖ * ‖K‖ := ⟨_, rfl⟩
  have hq0 : 0 ≤ q := by rw [hq]; positivity
  have hs0 := hs.le
  filter_upwards [hpos, eventually_remainder hpos hT (half_pos hε),
    eventually_mul_le hδ 1 one_pos, eventually_mul_le hδ ((SN.sv j + ‖B‖) * (‖P‖ + 1)) one_pos,
    eventually_mul_le hδ (q * (SN.sv j + 1 + ε / 2) + ‖D‖ + ‖D'‖) (half_pos hε),
    birth_upper hδ hpos H B hT S SN hs one_pos] with i h0 h1 h2 h3 h4 h5
  obtain ⟨A, hA, hA'⟩ := exists_best (S i) (by omega : 1 ≤ Module.finrank ℝ (colSpace H) + j) hkn
  obtain ⟨m, hm, hm0⟩ := exists_kernel_vector
    (A ∘ₗ ((ContinuousLinearMap.id ℝ F - δ i • K : F →L[ℝ] F) : F →ₗ[ℝ] F) ∘ₗ L)
    ((finrank_range_comp_le _ _).trans_lt (by rw [hdim]; exact hA))
  have hx0 : 0 < ‖L m‖ := norm_pos_iff.2 fun h => hm (hL (h.trans (map_zero L).symm))
  obtain ⟨e, he, y, hy, hey, hN⟩ := hL' m
  have hb := block_lower hP2 hs0 h0.le h3 he hy hN
  rw [← hey] at hb
  obtain ⟨x, hx⟩ : ∃ x, x = L m := ⟨_, rfl⟩
  have hm1 : A (x - δ i • K x) = 0 := by rw [hx]; exact hm0
  rw [← hx] at hb hx0
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = (S i).sv (Module.finrank ℝ (colSpace H) + j) := ⟨_, rfl⟩
  have hσ0 : 0 ≤ σ := by rw [hσ]; exact sv_nonneg _ _
  rw [← hσ] at h5 hA' ⊢
  -- the transformed table on the test vector
  obtain ⟨z, hz⟩ : ∃ z, z = x - δ i • K x := ⟨_, rfl⟩
  have hident : T i z - δ i • X (T i z) =
      (H x + δ i • projOn (colSpace H) (B (projOn (rowSpace H) x)) + δ i • normalBlock H B x) +
        (δ i * δ i) • D x + (δ i * δ i * δ i) • D' x +
        ((T i z - H z - δ i • B z) - δ i • X (T i z - H z - δ i • B z)) := by
    have e1 : H (K x) = projOn (colSpace H) (B (x - projOn (rowSpace H) x)) := by rw [hK, hP1]
    have e2 : X (H x) = B (projOn (rowSpace H) x) - projOn (colSpace H) (B (projOn (rowSpace H) x)) := by
      rw [hX, hP2]
    have e3 : B x = B (projOn (rowSpace H) x) + B (x - projOn (rowSpace H) x) := by
      rw [← map_add, add_sub_cancel]
    have e4 : H z = H x - δ i • projOn (colSpace H) (B (x - projOn (rowSpace H) x)) := by
      rw [hz, map_sub, map_smul, e1]
    have e5 : B z = B x - δ i • B (K x) := by rw [hz, map_sub, map_smul]
    have e6 : X (H z) = X (H x) - δ i • X (projOn (colSpace H) (B (x - projOn (rowSpace H) x))) := by
      rw [e4, map_sub, map_smul]
    have e7 : X (B z) = X (B x) - δ i • X (B (K x)) := by rw [e5, map_sub, map_smul]
    have e8 : X (T i z - H z - δ i • B z) = X (T i z) - X (H z) - δ i • X (B z) := by
      rw [map_sub, map_sub, map_smul]
    rw [e8, e6, e7, e4, e5, e2, hD, hD', normalBlock_apply]
    obtain ⟨a, ha⟩ : ∃ a, a = B (projOn (rowSpace H) x) := ⟨_, rfl⟩
    obtain ⟨b, hb⟩ : ∃ b, b = B (x - projOn (rowSpace H) x) := ⟨_, rfl⟩
    obtain ⟨u, hu⟩ : ∃ u, u = X (B x) := ⟨_, rfl⟩
    rw [← hu, e3, ← ha, ← hb]
    module
  have hz1 : ‖z‖ ≤ (1 + δ i * ‖K‖) * ‖x‖ := by
    have h6 := norm_sub_le x (δ i • K x)
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos h0, ← hz] at h6
    have h7 := mul_le_mul_of_nonneg_left (K.le_opNorm x) h0.le
    linarith
  have hU : ∀ w : G, ‖w - δ i • X w‖ ≤ (1 + δ i * ‖X‖) * ‖w‖ := by
    intro w
    have h6 := norm_sub_le w (δ i • X w)
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos h0] at h6
    have h7 := mul_le_mul_of_nonneg_left (X.le_opNorm w) h0.le
    linarith
  have hTz : ‖T i z‖ ≤ σ * ‖z‖ := by
    have h6 := hA' z
    rw [hz, hm1, sub_zero, ← hz] at h6
    exact h6
  have hRz := h1 z
  have hX0 : 0 ≤ 1 + δ i * ‖X‖ := by positivity
  -- the comparison
  have h6 : δ i * SN.sv j * ‖x‖ ≤ (1 + δ i * ‖X‖) * (σ * ‖z‖) + (δ i * δ i) * (‖D‖ * ‖x‖) +
      (δ i * δ i * δ i) * (‖D'‖ * ‖x‖) + (1 + δ i * ‖X‖) * (ε / 2 * δ i * ‖z‖) := by
    refine hb.trans ?_
    have h7 : H x + δ i • projOn (colSpace H) (B (projOn (rowSpace H) x)) + δ i • normalBlock H B x =
        (T i z - δ i • X (T i z)) - (δ i * δ i) • D x - (δ i * δ i * δ i) • D' x -
          ((T i z - H z - δ i • B z) - δ i • X (T i z - H z - δ i • B z)) := by
      rw [hident]
      abel
    rw [h7]
    have h8 := (hU (T i z)).trans (mul_le_mul_of_nonneg_left hTz hX0)
    have h9 := (hU (T i z - H z - δ i • B z)).trans (mul_le_mul_of_nonneg_left hRz hX0)
    have h10 : ‖(δ i * δ i) • D x‖ ≤ δ i * δ i * (‖D‖ * ‖x‖) := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (mul_pos h0 h0)]
      exact mul_le_mul_of_nonneg_left (D.le_opNorm x) (mul_pos h0 h0).le
    have h11 : ‖(δ i * δ i * δ i) • D' x‖ ≤ δ i * δ i * δ i * (‖D'‖ * ‖x‖) := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (mul_pos (mul_pos h0 h0) h0)]
      exact mul_le_mul_of_nonneg_left (D'.le_opNorm x) (mul_pos (mul_pos h0 h0) h0).le
    refine (norm_sub_le _ _).trans (add_le_add ?_ h9)
    refine (norm_sub_le _ _).trans (add_le_add ?_ h11)
    exact (norm_sub_le _ _).trans (add_le_add h8 h10)
  have h7 : (1 + δ i * ‖X‖) * (1 + δ i * ‖K‖) ≤ 1 + δ i * q := by
    have h8 : δ i * δ i * (‖X‖ * ‖K‖) ≤ δ i * (‖X‖ * ‖K‖) := by
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      rw [mul_one] at h2
      exact mul_le_of_le_one_right h0.le h2
    rw [hq]
    linarith
  have h8 : (1 + δ i * ‖X‖) * (σ * ‖z‖) + (1 + δ i * ‖X‖) * (ε / 2 * δ i * ‖z‖) ≤
      (1 + δ i * q) * (σ + ε / 2 * δ i) * ‖x‖ := by
    have h9 : 0 ≤ σ + ε / 2 * δ i := by positivity
    calc _ = (1 + δ i * ‖X‖) * (σ + ε / 2 * δ i) * ‖z‖ := by ring
      _ ≤ (1 + δ i * ‖X‖) * (σ + ε / 2 * δ i) * ((1 + δ i * ‖K‖) * ‖x‖) :=
          mul_le_mul_of_nonneg_left hz1 (mul_nonneg hX0 h9)
      _ = (1 + δ i * ‖X‖) * (1 + δ i * ‖K‖) * ((σ + ε / 2 * δ i) * ‖x‖) := by ring
      _ ≤ (1 + δ i * q) * ((σ + ε / 2 * δ i) * ‖x‖) :=
          mul_le_mul_of_nonneg_right h7 (mul_nonneg h9 (norm_nonneg _))
      _ = _ := by ring
  have h9 : δ i * SN.sv j ≤ (1 + δ i * q) * (σ + ε / 2 * δ i) + δ i * δ i * ‖D‖ +
      δ i * δ i * δ i * ‖D'‖ := by
    refine le_of_mul_le_mul_right ?_ hx0
    linarith
  have h10 : δ i * q * (σ + ε / 2 * δ i) ≤ δ i * q * (δ i * (SN.sv j + 1 + ε / 2)) := by
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg h0.le hq0)
    linarith
  have h11 : δ i * δ i * δ i * ‖D'‖ ≤ δ i * δ i * ‖D'‖ := by
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    rw [mul_one] at h2
    exact mul_le_of_le_one_right (mul_pos h0 h0).le h2
  have h12 := mul_le_mul_of_nonneg_left h4 h0.le
  linarith

/-- The singular values of the changed table with numbers greater than the rank. -/
theorem birth (hδ : Tendsto δ l (𝓝 0)) (hpos : ∀ᶠ i in l, 0 < δ i) (H B : F →L[ℝ] G)
    {T : ι → F →L[ℝ] G} (hT : (fun i => T i - H - δ i • B) =o[l] δ) {n j : ℕ}
    (S : ∀ i, Ch5.SingularSystem (T i : F →ₗ[ℝ] G) n)
    (SN : Ch5.SingularSystem (normalBlock H B : F →ₗ[ℝ] G) n) (hs : 0 < SN.sv j) :
    (fun i => (S i).sv (Module.finrank ℝ (colSpace H) + j) - δ i * SN.sv j) =o[l] δ := by
  refine isLittleO_iff.2 fun ε hε => ?_
  filter_upwards [hpos, birth_upper hδ hpos H B hT S SN hs hε, birth_lower hδ hpos H B hT S SN hs hε]
    with i h0 h1 h2
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos h0, abs_le]
  constructor <;> linarith

/-- The distance from a required subspace to the row space of the changed table. -/
theorem row_space_approximation [CompleteSpace F] [CompleteSpace G] (hδ : Tendsto δ l (𝓝 0))
    (hpos : ∀ᶠ i in l, 0 < δ i) (H B B' : F →L[ℝ] G) {T : ι → F →L[ℝ] G}
    (hT : (fun i => T i - H - δ i • (B + B')) =o[l] δ) {K₀ : Submodule ℝ F}
    (hK : ∀ v ∈ K₀, v - projOn (rowSpace H) v ∈ rowSpace (normalBlock H B)) {s b : ℝ} (hs : 0 < s)
    (hN : ∀ x ∈ rowSpace (normalBlock H B), s * ‖x‖ ≤ ‖normalBlock H B x‖)
    (hb : ‖normalBlock H B'‖ ≤ b) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l, ∀ v ∈ K₀, ‖v‖ = 1 → Metric.infDist v (rowSpace (T i) : Set F) ≤ b / s + ε := by
  obtain ⟨P, -, hP2, -, -⟩ := exists_partial_inverse H
  obtain ⟨P', hP1', hP2', hP3', hP4'⟩ := exists_partial_inverse (normalBlock H B)
  have hP'norm : ‖P'‖ ≤ 1 / s := by
    refine P'.opNorm_le_bound (by positivity) fun y => ?_
    rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hs, mul_comm]
    refine (hN _ (hP3' y)).trans ?_
    rw [hP1']
    refine Ch5.strong_le_of_sq_le (norm_nonneg _) ?_
    have h1 := projOn_norm_sq (colSpace (normalBlock H B)) y
    have h2 := sq_nonneg ‖y - projOn (colSpace (normalBlock H B)) y‖
    linarith
  obtain ⟨M, hM⟩ : ∃ M, M = ‖P‖ * (1 + ‖B + B'‖ * (1 / s)) := ⟨_, rfl⟩
  have hM0 : 0 ≤ M := by rw [hM]; positivity
  have hs1 : 0 < 1 / s := by positivity
  filter_upwards [hpos, eventually_remainder hpos hT (div_pos hε (by positivity : 0 < 2 * (1 / s + M))),
    eventually_mul_le hδ 1 one_pos, eventually_mul_le hδ (‖B + B'‖ * M) (half_pos hε)]
    with i h0 h1 h2 h3 v hv hv1
  obtain ⟨u, hu⟩ : ∃ u, u = ContinuousLinearMap.adjoint P' (v - projOn (rowSpace H) v) := ⟨_, rfl⟩
  obtain ⟨p, hp⟩ : ∃ p, p = ContinuousLinearMap.adjoint P
    (v - ContinuousLinearMap.adjoint (B + B') u) := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = (δ i)⁻¹ • u + p := ⟨_, rfl⟩
  have hun : ‖u‖ ≤ 1 / s := by
    rw [hu]
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    rw [LinearIsometryEquiv.norm_map]
    have h4 := (projOn_sub_norm_le (rowSpace H) v).trans hv1.le
    calc _ ≤ 1 / s * 1 := mul_le_mul hP'norm h4 (norm_nonneg _) hs1.le
      _ = _ := mul_one _
  have hpn : ‖p‖ ≤ M := by
    rw [hp, hM]
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    rw [LinearIsometryEquiv.norm_map]
    refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans ?_) (norm_nonneg _)
    rw [hv1]
    have h4 := (ContinuousLinearMap.adjoint (B + B')).le_opNorm u
    rw [LinearIsometryEquiv.norm_map] at h4
    have h5 := mul_le_mul_of_nonneg_left hun (norm_nonneg (B + B'))
    linarith
  have hw : ContinuousLinearMap.adjoint (T i) q ∈ rowSpace (T i) := by
    intro x hx
    rw [ContinuousLinearMap.adjoint_inner_right]
    have h4 : T i x = 0 := LinearMap.mem_ker.1 hx
    rw [h4, inner_zero_left]
  have huorth : ∀ g ∈ colSpace H, ⟪u, g⟫_ℝ = 0 := by
    intro g hg
    have h4 : P' g = 0 := by
      refine hP4' g ?_
      rintro _ ⟨x, rfl⟩
      exact Submodule.inner_left_of_mem_orthogonal hg (normalBlock_orth H B x)
    rw [hu, ContinuousLinearMap.adjoint_inner_left, h4, inner_zero_right]
  have hdiff : ContinuousLinearMap.adjoint (T i) q - v =
      ContinuousLinearMap.adjoint (normalBlock H B') u + δ i • ContinuousLinearMap.adjoint (B + B') p +
        ContinuousLinearMap.adjoint (T i - H - δ i • (B + B')) q := by
    refine ext_inner_right ℝ fun x => ?_
    simp only [inner_add_left, inner_sub_left, real_inner_smul_left,
      ContinuousLinearMap.adjoint_inner_left]
    have e1 : ⟪q, T i x⟫_ℝ = ⟪q, H x⟫_ℝ + δ i * ⟪q, (B + B') x⟫_ℝ + ⟪q, (T i - H - δ i • (B + B')) x⟫_ℝ := by
      rw [← real_inner_smul_right, ← inner_add_right, ← inner_add_right]
      congr 1
      show T i x = H x + δ i • (B + B') x + (T i x - H x - δ i • (B + B') x)
      abel
    have e2 : ⟪u, H x⟫_ℝ = 0 := huorth _ (LinearMap.mem_range_self (H : F →ₗ[ℝ] G) x)
    have e3 : ⟪p, H x⟫_ℝ = ⟪v, projOn (rowSpace H) x⟫_ℝ - ⟪u, (B + B') (projOn (rowSpace H) x)⟫_ℝ := by
      rw [hp, ContinuousLinearMap.adjoint_inner_left, hP2, inner_sub_left,
        ContinuousLinearMap.adjoint_inner_left]
    have e4 : ⟪q, H x⟫_ℝ = ⟪p, H x⟫_ℝ := by
      rw [hq, inner_add_left, real_inner_smul_left, e2, mul_zero, zero_add]
    have e5 : δ i * ⟪q, (B + B') x⟫_ℝ = ⟪u, (B + B') x⟫_ℝ + δ i * ⟪p, (B + B') x⟫_ℝ := by
      rw [hq, inner_add_left, real_inner_smul_left, mul_add, ← mul_assoc, mul_inv_cancel₀ h0.ne', one_mul]
    have e6 : ⟪u, (B + B') x⟫_ℝ - ⟪u, (B + B') (projOn (rowSpace H) x)⟫_ℝ =
        ⟪u, normalBlock H B x⟫_ℝ + ⟪u, normalBlock H B' x⟫_ℝ := by
      rw [← inner_add_right, ← inner_sub_right, ← map_sub,
        ← ContinuousLinearMap.add_apply (normalBlock H B), ← normalBlock_add, normalBlock_apply,
        inner_sub_right _ _ (projOn _ _), huorth _ (projOn_mem _ _), sub_zero]
    have e7 : ⟪u, normalBlock H B x⟫_ℝ = ⟪v, x⟫_ℝ - ⟪v, projOn (rowSpace H) x⟫_ℝ := by
      rw [hu, ContinuousLinearMap.adjoint_inner_left, hP2', projOn_inner _ (hK v hv), inner_sub_left,
        projOn_symm]
    rw [e1, e4, e3, e5]
    linarith
  refine (Metric.infDist_le_dist_of_mem hw).trans ?_
  rw [dist_comm, dist_eq_norm, hdiff]
  have h4 : ‖ContinuousLinearMap.adjoint (normalBlock H B') u‖ ≤ b / s := by
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    rw [LinearIsometryEquiv.norm_map]
    calc _ ≤ b * (1 / s) := mul_le_mul hb hun (norm_nonneg _) ((norm_nonneg _).trans hb)
      _ = b / s := by ring
  have h5 : ‖δ i • ContinuousLinearMap.adjoint (B + B') p‖ ≤ ε / 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos h0]
    refine (mul_le_mul_of_nonneg_left ?_ h0.le).trans h3
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    rw [LinearIsometryEquiv.norm_map]
    exact mul_le_mul_of_nonneg_left hpn (norm_nonneg _)
  have h6 : ‖ContinuousLinearMap.adjoint (T i - H - δ i • (B + B')) q‖ ≤ ε / 2 := by
    have h7 : ‖T i - H - δ i • (B + B')‖ ≤ ε / (2 * (1 / s + M)) * δ i :=
      ContinuousLinearMap.opNorm_le_bound _ (by positivity) h1
    have h8 : ‖q‖ ≤ (δ i)⁻¹ * (1 / s) + M := by
      rw [hq]
      refine (norm_add_le _ _).trans (add_le_add ?_ hpn)
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 h0)]
      exact mul_le_mul_of_nonneg_left hun (inv_pos.2 h0).le
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    rw [LinearIsometryEquiv.norm_map]
    refine (mul_le_mul h7 h8 (norm_nonneg _) (by positivity)).trans ?_
    have h9 : δ i * ((δ i)⁻¹ * (1 / s) + M) ≤ 1 / s + M := by
      rw [mul_add, ← mul_assoc, mul_inv_cancel₀ h0.ne', one_mul]
      have h10 := mul_le_mul_of_nonneg_right h2 hM0
      linarith
    calc _ = ε / (2 * (1 / s + M)) * (δ i * ((δ i)⁻¹ * (1 / s) + M)) := by ring
      _ ≤ ε / (2 * (1 / s + M)) * (1 / s + M) := mul_le_mul_of_nonneg_left h9 (by positivity)
      _ = ε / 2 := by
          have h10 : 1 / s + M ≠ 0 := by positivity
          generalize 1 / s + M = a at h10 ⊢
          field_simp
          ring
  refine (norm_add_le _ _).trans ?_
  have h7 := norm_add_le (ContinuousLinearMap.adjoint (normalBlock H B') u)
    (δ i • ContinuousLinearMap.adjoint (B + B') p)
  linarith

end Birth

end
end LTIntRelease.LTInt.Ch6
