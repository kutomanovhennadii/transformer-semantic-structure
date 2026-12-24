/- Auxiliary lemmas for Proposition 630: the rank of a table read through an interface of bounded width, and the
control of the logits by the excess of the natural risk. They are not statements of the paper. -/
import LTIntRelease.Chapter05.Section06.Lemmas.StrongHilbertSchmidt
import LTIntRelease.Chapter05.Section06.Lemmas.Curvature
import LTIntRelease.Chapter05.Section07.Lemmas
import LTIntRelease.Chapter06.Section04.Lemmas.Birth
import LTIntRelease.Chapter06.Section06.Definitions

namespace LTIntRelease.LTInt.Ch6
open scoped InnerProductSpace
open Finset
noncomputable section
universe u

/-! ### Centering and the logits -/

theorem center_sq_le {ι : Type*} [Fintype ι] (g : ι → ℝ) :
    ∑ i, (g i - (∑ j, g j) / Fintype.card ι) ^ 2 ≤ ∑ i, g i ^ 2 := by
  rcases isEmpty_or_nonempty ι with h | h
  · simp
  obtain ⟨c, hc⟩ : ∃ c, c = (∑ j, g j) / Fintype.card ι := ⟨_, rfl⟩
  have hN : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos
  have h1 : ∑ j, g j = Fintype.card ι * c := by rw [hc, mul_div_cancel₀ _ hN.ne']
  rw [← hc]
  have h2 : ∑ i, (g i - c) ^ 2 = ∑ i, g i ^ 2 - Fintype.card ι * c ^ 2 := by
    have e : ∀ i, (g i - c) ^ 2 = g i ^ 2 - 2 * c * g i + c ^ 2 := fun i => by ring
    simp only [e, sum_add_distrib, sum_sub_distrib]
    rw [← mul_sum, h1, sum_const, card_univ, nsmul_eq_mul]
    ring
  rw [h2]
  have := mul_nonneg hN.le (sq_nonneg c)
  linarith

theorem log_sub_log_le {a b c : ℝ} (hc : 0 < c) (ha : c ≤ a) (hb : c ≤ b) :
    Real.log a - Real.log b ≤ |a - b| / c := by
  have ha0 := hc.trans_le ha
  have hb0 := hc.trans_le hb
  rw [← Real.log_div ha0.ne' hb0.ne']
  refine (Real.log_le_sub_one_of_pos (div_pos ha0 hb0)).trans ?_
  have h1 : a / b - 1 = (a - b) / b := by rw [sub_div, div_self hb0.ne']
  rw [h1]
  exact (div_le_div_of_nonneg_right (le_abs_self _) hb0.le).trans
    (div_le_div_of_nonneg_left (abs_nonneg _) hc hb)

/-- A small divergence from a positive law controls the centered logits. -/
theorem row_error {Word : Type*} [Fintype Word] [Nonempty Word] (p l : Word → ℝ) (h1 : ∑ v, p v = 1)
    {pm : ℝ} (hpm : 0 < pm) (hp : ∀ v, pm ≤ p v) (hL : P04.finiteKL p (Ch5.softmax l) < pm ^ 2 / 8) :
    ∑ v, (Ch5.centeredLog p v - (l v - (∑ k, l k) / Fintype.card Word)) ^ 2 ≤
      8 / pm ^ 2 * P04.finiteKL p (Ch5.softmax l) := by
  have hp0 : ∀ v, 0 < p v := fun v => hpm.trans_le (hp v)
  have h2 := Ch5.sq_sum_le_two_kl p (Ch5.softmax l) (fun v => (hp0 v).le) (Ch5.natcanc_softmax_pos l) h1
    (Ch5.natcanc_sum_softmax l)
  have hq : ∀ v, pm / 2 ≤ Ch5.softmax l v := by
    intro v
    have h3 : (Ch5.softmax l v - p v) ^ 2 ≤ ∑ w, (Ch5.softmax l w - p w) ^ 2 :=
      single_le_sum (f := fun w => (Ch5.softmax l w - p w) ^ 2) (fun w _ => sq_nonneg _) (mem_univ v)
    have h4 : (Ch5.softmax l v - p v) ^ 2 < (pm / 2) ^ 2 := by
      have e : (pm / 2) ^ 2 = 2 * (pm ^ 2 / 8) := by ring
      rw [e]
      linarith
    have h5 := (abs_lt_of_sq_lt_sq' h4 (by positivity)).1
    have h6 := hp v
    linarith
  obtain ⟨g, hg⟩ : ∃ g : Word → ℝ, ∀ v, g v = Real.log (p v) - Real.log (Ch5.softmax l v) := ⟨_, fun _ => rfl⟩
  have hN : (Fintype.card Word : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have h3 : ∀ v, Ch5.centeredLog p v - (l v - (∑ k, l k) / Fintype.card Word) =
      g v - (∑ k, g k) / Fintype.card Word := by
    intro v
    simp only [hg, Ch5.natcanc_log_softmax, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul]
    unfold Ch5.centeredLog
    rw [sub_div, sub_div, mul_div_cancel_left₀ _ hN]
    ring
  have h4 : ∀ v, g v ^ 2 ≤ 4 / pm ^ 2 * (Ch5.softmax l v - p v) ^ 2 := by
    intro v
    have hv : pm / 2 ≤ p v := by linarith [hp v]
    have k1 := log_sub_log_le (half_pos hpm) hv (hq v)
    have k2 := log_sub_log_le (half_pos hpm) (hq v) hv
    rw [abs_sub_comm] at k1
    have k3 : |g v| ≤ |Ch5.softmax l v - p v| / (pm / 2) := by
      rw [hg]
      exact abs_le.2 ⟨by linarith, k1⟩
    have k4 := pow_le_pow_left₀ (abs_nonneg _) k3 2
    rw [sq_abs, div_pow, sq_abs] at k4
    refine k4.trans (le_of_eq ?_)
    have : pm ≠ 0 := hpm.ne'
    field_simp
    ring
  rw [sum_congr rfl fun v _ => by rw [h3 v]]
  refine (center_sq_le g).trans ((sum_le_sum fun v _ => h4 v).trans ?_)
  rw [← mul_sum]
  have h5 : 0 ≤ 4 / pm ^ 2 := by positivity
  refine (mul_le_mul_of_nonneg_left h2 h5).trans (le_of_eq ?_)
  ring

/-! ### Tables as operators -/

section Tables
variable {J X : Type*} [Fintype J] [Fintype X]

theorem matOp_apply (M : Matrix J X ℝ) (z : EuclideanSpace ℝ X) (j : J) :
    matOp M z j = ∑ x, M j x * z x := rfl

theorem matOp_single [DecidableEq X] (M : Matrix J X ℝ) (x : X) (j : J) :
    matOp M (EuclideanSpace.single x 1) j = M j x := by
  rw [matOp_apply]
  simp only [EuclideanSpace.single_apply, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, if_true]

theorem matOp_sub (M M' : Matrix J X ℝ) (z : EuclideanSpace ℝ X) :
    matOp (M - M') z = matOp M z - matOp M' z := by
  ext j
  show ∑ x, (M j x - M' j x) * z x = ∑ x, M j x * z x - ∑ x, M' j x * z x
  rw [← sum_sub_distrib]
  exact sum_congr rfl fun x _ => sub_mul _ _ _

theorem hsNorm_matOp_sq (M : Matrix J X ℝ) :
    Ch5.hsNorm (matOp M : EuclideanSpace ℝ X →ₗ[ℝ] EuclideanSpace ℝ J) ^ 2 = ∑ j, ∑ x, M j x ^ 2 := by
  classical
  rw [Ch5.strong_hs_sq_basis _ (EuclideanSpace.basisFun X ℝ), sum_comm]
  refine sum_congr rfl fun x _ => ?_
  show ‖matOp M (EuclideanSpace.basisFun X ℝ x)‖ ^ 2 = _
  rw [EuclideanSpace.basisFun_apply, Ch5.euc_norm_sq]
  exact sum_congr rfl fun j _ => by rw [matOp_single]

end Tables

/-! ### The table read through an interface -/

section Interface
variable {F M G : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup M] [InnerProductSpace ℝ M] [FiniteDimensional ℝ M]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]

theorem projOn_norm_le (U : Submodule ℝ F) (x : F) : ‖projOn U x‖ ≤ ‖x‖ := by
  refine Ch5.strong_le_of_sq_le (norm_nonneg _) ?_
  have h1 := projOn_norm_sq U x
  have h2 := sq_nonneg ‖x - projOn U x‖
  linarith

theorem apply_projOn_row (T : F →L[ℝ] G) (x : F) : T (projOn (rowSpace T) x) = T x := by
  have h1 := apply_of_orth T (projOn_sub (rowSpace T) x)
  rw [map_sub, sub_eq_zero] at h1
  exact h1.symm

/-- The singular value with a number up to the rank is positive. -/
theorem sv_pos {Ts : F →L[ℝ] G} {n : ℕ} (S : Ch5.SingularSystem (Ts : F →ₗ[ℝ] G) n) {k : ℕ} (hk : 1 ≤ k)
    (hr : k ≤ Module.finrank ℝ (colSpace Ts)) : k ≤ n ∧ 0 < S.sv k := by
  have hn : Module.finrank ℝ F = n := by
    have h2 := Module.finrank_eq_card_basis S.v.toBasis
    rwa [Fintype.card_fin] at h2
  have hle : Module.finrank ℝ (LinearMap.range (Ts : F →ₗ[ℝ] G)) ≤ Module.finrank ℝ F :=
    LinearMap.finrank_range_le _
  have hr' : k ≤ Module.finrank ℝ (LinearMap.range (Ts : F →ₗ[ℝ] G)) := hr
  have hkn : k ≤ n := by omega
  refine ⟨hkn, lt_of_le_of_ne (sv_nonneg S k) fun h0 => ?_⟩
  obtain ⟨B, hB, hB'⟩ := exists_best S hk hkn
  have hTB : (Ts : F →ₗ[ℝ] G) = B := LinearMap.ext fun f => by
    have h1 := hB' f
    rw [← h0, zero_mul] at h1
    exact sub_eq_zero.1 (norm_le_zero_iff.1 h1)
  rw [hTB] at hr'
  omega

/-- The tail of the singular values beyond a width smaller than the rank is positive. -/
theorem tail_pos {Ts : F →L[ℝ] G} {n : ℕ} (S : Ch5.SingularSystem (Ts : F →ₗ[ℝ] G) n) {m : ℕ}
    (hm : m < Module.finrank ℝ (colSpace Ts)) :
    0 < ∑ i ∈ univ.filter (fun i : Fin n => m ≤ i.val), S.σ i ^ 2 := by
  obtain ⟨hmn, h1⟩ := sv_pos S (k := m + 1) (by omega) hm
  have hsv : S.sv (m + 1) = S.σ ⟨m, by omega⟩ := dif_pos ⟨by omega, hmn⟩
  rw [hsv] at h1
  exact (pow_pos h1 2).trans_le (single_le_sum (f := fun i => S.σ i ^ 2) (fun i _ => sq_nonneg _)
    (mem_filter.2 ⟨mem_univ _, le_rfl⟩))

/-- A lower bound on an orthonormal family with as many vectors as the rank is a lower bound on the row
space. -/
theorem lower_on_row (T : F →L[ℝ] G) {r : ℕ} {v : Fin r → F} (hv : Orthonormal ℝ v) {κ : ℝ} (hκ : 0 < κ)
    (hlow : ∀ c, κ * ‖comb v c‖ ≤ ‖T (comb v c)‖) (hr : Module.finrank ℝ (colSpace T) ≤ r) :
    Module.finrank ℝ (colSpace T) = r ∧ ∀ z, κ * ‖projOn (rowSpace T) z‖ ≤ ‖T z‖ := by
  obtain ⟨L, hL⟩ : ∃ L : (Fin r → ℝ) →ₗ[ℝ] rowSpace T, ∀ c, (L c : F) = projOn (rowSpace T) (comb v c) :=
    ⟨((rowSpace T).orthogonalProjection : F →ₗ[ℝ] rowSpace T) ∘ₗ comb v, fun _ => rfl⟩
  have hLinj : Function.Injective L := by
    refine (injective_iff_map_eq_zero _).2 fun c hc => ?_
    have h1 : projOn (rowSpace T) (comb v c) = 0 := by
      rw [← hL, hc]
      rfl
    have h2 := hlow c
    rw [← apply_projOn_row T, h1, map_zero, norm_zero] at h2
    have h3 : ‖comb v c‖ ≤ 0 := not_lt.1 fun h4 => absurd h2 (not_le.2 (mul_pos hκ h4))
    exact comb_eq_zero hv (norm_le_zero_iff.1 h3)
  have h1 := LinearMap.finrank_le_finrank_of_injective hLinj
  rw [Module.finrank_fin_fun, finrank_rowSpace] at h1
  have hdim : Module.finrank ℝ (Fin r → ℝ) = Module.finrank ℝ (rowSpace T) := by
    rw [Module.finrank_fin_fun, finrank_rowSpace]
    omega
  refine ⟨le_antisymm hr h1, fun z => ?_⟩
  obtain ⟨c, hc⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).1 hLinj
    ⟨projOn (rowSpace T) z, projOn_mem _ z⟩
  have hc' : projOn (rowSpace T) z = projOn (rowSpace T) (comb v c) := by rw [← hL, hc]
  have hTz : T z = T (comb v c) := by rw [← apply_projOn_row T z, hc', apply_projOn_row]
  rw [hTz, hc']
  exact (mul_le_mul_of_nonneg_left (projOn_norm_le _ _) hκ.le).trans (hlow c)

/-- The lower bound of a table on its row space by the last positive singular value. -/
theorem lower_by_rank {Ts : F →L[ℝ] G} {n : ℕ} (S : Ch5.SingularSystem (Ts : F →ₗ[ℝ] G) n)
    (hpos : 0 < S.sv (Module.finrank ℝ (colSpace Ts))) (z : F) :
    S.sv (Module.finrank ℝ (colSpace Ts)) * ‖projOn (rowSpace Ts) z‖ ≤ ‖Ts z‖ :=
  (lower_on_row Ts (firstRight_orthonormal S (le_of_sv_pos S hpos).2) hpos
    (fun c => S.strong_lower_rightSpan hpos (comb_firstRight_mem S _ c)) le_rfl).2 z

/-- The rank of a table read through a space `M` is at most the dimension of `M`. -/
theorem rank_through (H : F →L[ℝ] M) (R : M →L[ℝ] G) {T : F →L[ℝ] G} (hT : ∀ x, T x = R (H x)) :
    Module.finrank ℝ (LinearMap.range (T : F →ₗ[ℝ] G)) ≤ Module.finrank ℝ M := by
  have h1 : (T : F →ₗ[ℝ] G) = (R : M →ₗ[ℝ] G) ∘ₗ (H : F →ₗ[ℝ] M) := LinearMap.ext hT
  rw [h1]
  exact (finrank_range_comp_le _ _).trans (LinearMap.finrank_range_le _)

section Exact
variable {H : F →L[ℝ] M} {R : M →L[ℝ] G} {Ts : F →L[ℝ] G} (hT : ∀ x, R (H x) = Ts x)
include hT

theorem ker_le_of_read : LinearMap.ker (H : F →ₗ[ℝ] M) ≤ LinearMap.ker (Ts : F →ₗ[ℝ] G) := by
  intro x hx
  have h1 : H x = 0 := LinearMap.mem_ker.1 hx
  refine LinearMap.mem_ker.2 ?_
  show Ts x = 0
  rw [← hT, h1, map_zero]

theorem row_le_of_read : rowSpace Ts ≤ rowSpace H := Submodule.orthogonal_le (ker_le_of_read hT)

/-- The rank of the part of the representation outside the required rows. -/
theorem rank_remainder : Module.finrank ℝ
      (colSpace (H.comp (ContinuousLinearMap.id ℝ F - projOn (rowSpace Ts)))) +
    Module.finrank ℝ (colSpace Ts) = Module.finrank ℝ (colSpace H) := by
  obtain ⟨K, hK⟩ : ∃ K, K = LinearMap.ker (Ts : F →ₗ[ℝ] G) := ⟨_, rfl⟩
  have hle : LinearMap.ker (H : F →ₗ[ℝ] M) ≤ K := hK ▸ ker_le_of_read hT
  have h0 : colSpace (H.comp (ContinuousLinearMap.id ℝ F - projOn (rowSpace Ts))) =
      LinearMap.range ((H : F →ₗ[ℝ] M) ∘ₗ K.subtype) := by
    refine le_antisymm ?_ ?_
    · rintro _ ⟨x, rfl⟩
      refine ⟨⟨x - projOn (rowSpace Ts) x, ?_⟩, rfl⟩
      rw [hK]
      exact LinearMap.mem_ker.2 (apply_of_orth Ts (projOn_sub _ x))
    · rintro _ ⟨z, rfl⟩
      refine ⟨z, ?_⟩
      have h1 : (z : F) ∈ (rowSpace Ts)ᗮ :=
        Submodule.le_orthogonal_orthogonal _ (hK ▸ z.2 : (z : F) ∈ LinearMap.ker (Ts : F →ₗ[ℝ] G))
      show H ((z : F) - projOn (rowSpace Ts) z) = H z
      rw [projOn_orth h1, sub_zero]
  have h1 := LinearMap.finrank_range_add_finrank_ker ((H : F →ₗ[ℝ] M) ∘ₗ K.subtype)
  have h2 : Module.finrank ℝ (LinearMap.ker ((H : F →ₗ[ℝ] M) ∘ₗ K.subtype)) =
      Module.finrank ℝ (LinearMap.ker (H : F →ₗ[ℝ] M)) := (Submodule.comapSubtypeEquivOfLe hle).finrank_eq
  have h3 := LinearMap.finrank_range_add_finrank_ker (H : F →ₗ[ℝ] M)
  have h4 := LinearMap.finrank_range_add_finrank_ker (Ts : F →ₗ[ℝ] G)
  rw [h0]
  show Module.finrank ℝ (LinearMap.range ((H : F →ₗ[ℝ] M) ∘ₗ K.subtype)) +
    Module.finrank ℝ (LinearMap.range (Ts : F →ₗ[ℝ] G)) =
      Module.finrank ℝ (LinearMap.range (H : F →ₗ[ℝ] M))
  rw [← hK] at h4
  omega

theorem ker_eq_of_read (hk : Module.finrank ℝ (colSpace H) = Module.finrank ℝ (colSpace Ts)) :
    LinearMap.ker (H : F →ₗ[ℝ] M) = LinearMap.ker (Ts : F →ₗ[ℝ] G) := by
  refine Submodule.eq_of_le_of_finrank_eq (ker_le_of_read hT) ?_
  have h3 := LinearMap.finrank_range_add_finrank_ker (H : F →ₗ[ℝ] M)
  have h4 := LinearMap.finrank_range_add_finrank_ker (Ts : F →ₗ[ℝ] G)
  have h5 : Module.finrank ℝ (LinearMap.range (H : F →ₗ[ℝ] M)) =
    Module.finrank ℝ (LinearMap.range (Ts : F →ₗ[ℝ] G)) := hk
  omega

/-- The images of independent subspaces of the required rows are independent, and the projector onto one of
them along the others is transferred by the table. -/
theorem roles_transferred {ι : Type*} {Si : ι → Submodule ℝ F} (hS : iSupIndep Si)
    (hsum : ⨆ i, Si i = rowSpace Ts) :
    iSupIndep (fun i => (Si i).map (H : F →ₗ[ℝ] M)) ∧
      ∀ (i : ι) (P : F →ₗ[ℝ] F) (Q : M →ₗ[ℝ] M), (∀ s ∈ Si i, P s = s) →
        (∀ j, j ≠ i → ∀ s ∈ Si j, P s = 0) → (∀ y ∈ (Si i).map (H : F →ₗ[ℝ] M), Q y = y) →
        (∀ j, j ≠ i → ∀ y ∈ (Si j).map (H : F →ₗ[ℝ] M), Q y = 0) →
        ∀ s ∈ rowSpace Ts, Q (H s) = H (P s) := by
  obtain ⟨V, -, hV, -, -⟩ := exists_partial_inverse H
  have hinv : ∀ s ∈ rowSpace Ts, V (H s) = s := fun s hs => by
    rw [hV, projOn_of_mem (row_le_of_read hT hs)]
  have hle : ∀ i, Si i ≤ rowSpace Ts := fun i => hsum ▸ le_iSup Si i
  refine ⟨fun i => Submodule.disjoint_def.2 ?_, fun i P Q h1 h2 h3 h4 s hs => ?_⟩
  · rintro _ ⟨s, hs, rfl⟩ hy
    simp only [← Submodule.map_iSup] at hy
    obtain ⟨s', hs', he⟩ := hy
    have hs'' : s' ∈ rowSpace Ts :=
      (iSup_le fun j => iSup_le fun _ => hle j : ⨆ j, ⨆ (_ : j ≠ i), Si j ≤ rowSpace Ts) hs'
    have h5 : s' = s := by
      rw [← hinv s' hs'', ← hinv s (hle i hs)]
      exact congrArg V he
    have h6 := Submodule.disjoint_def.1 (hS i) s hs (h5 ▸ hs')
    rw [h6]
    exact map_zero _
  · rw [← hsum] at hs
    refine Submodule.iSup_induction Si (motive := fun s => Q (H s) = H (P s)) hs (fun j x hx => ?_) ?_
      fun x y hx hy => ?_
    · by_cases hj : j = i
      · subst hj
        show Q (H x) = H (P x)
        rw [h1 x hx]
        exact h3 _ ⟨x, hx, rfl⟩
      · show Q (H x) = H (P x)
        rw [h2 j hj x hx, map_zero]
        exact h4 j hj _ ⟨x, hx, rfl⟩
    · show Q (H 0) = H (P 0)
      rw [map_zero, map_zero, map_zero, map_zero]
    · have hx' : Q (H x) = H (P x) := hx
      have hy' : Q (H y) = H (P y) := hy
      show Q (H (x + y)) = H (P (x + y))
      rw [map_add, map_add, map_add, map_add, hx', hy']

end Exact

theorem hs_le_of_pointwise {G' : Type*} [NormedAddCommGroup G'] [InnerProductSpace ℝ G']
    [FiniteDimensional ℝ G'] (U : F →ₗ[ℝ] G) (V : F →ₗ[ℝ] G') {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ x, ‖U x‖ ≤ c * ‖V x‖) : Ch5.hsNorm U ≤ c * Ch5.hsNorm V := by
  refine Ch5.strong_le_of_sq_le (mul_nonneg hc (Ch5.strong_hs_nonneg V)) ?_
  rw [mul_pow, Ch5.strong_hs_sq_basis U (stdOrthonormalBasis ℝ F),
    Ch5.strong_hs_sq_basis V (stdOrthonormalBasis ℝ F), mul_sum]
  refine sum_le_sum fun k _ => ?_
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (h _) 2

section Approximate
variable {H : F →L[ℝ] M} {R : M →L[ℝ] G} {Ts : F →L[ℝ] G} {n : ℕ}
  (S : Ch5.SingularSystem (Ts : F →ₗ[ℝ] G) n) {ε : ℝ} (hdiff : ∀ x, ‖R (H x) - Ts x‖ ≤ ε * ‖x‖)
  (hlt : ε < S.sv (Module.finrank ℝ (colSpace Ts)))
  (hk : Module.finrank ℝ (colSpace H) ≤ Module.finrank ℝ (colSpace Ts))
include hdiff hlt hk

/-- At a small error and at a width equal to the rank, the reader is bounded from below on the image of the
representation. -/
theorem reader_lower (hε : 0 ≤ ε) (z : F) :
    (S.sv (Module.finrank ℝ (colSpace Ts)) - ε) * ‖H z‖ ≤ ‖H‖ * ‖R (H z)‖ := by
  obtain ⟨r, hr⟩ : ∃ r, r = Module.finrank ℝ (colSpace Ts) := ⟨_, rfl⟩
  rw [← hr] at hlt hk ⊢
  have hpos : 0 < S.sv r := hε.trans_lt hlt
  have hrn := (le_of_sv_pos S hpos).2
  have hσ : 0 < S.sv r - ε := sub_pos.2 hlt
  obtain ⟨T, hT⟩ : ∃ T : F →L[ℝ] G, ∀ x, T x = R (H x) := ⟨R.comp H, fun _ => rfl⟩
  have hker := ker_le_of_read (H := H) (R := R) (Ts := T) fun x => (hT x).symm
  have hlow : ∀ c, (S.sv r - ε) * ‖comb (firstRight S hrn) c‖ ≤ ‖T (comb (firstRight S hrn) c)‖ := by
    intro c
    have h1 := S.strong_lower_rightSpan hpos (comb_firstRight_mem S hrn c)
    have h2 := hdiff (comb (firstRight S hrn) c)
    rw [← hT] at h2
    have h3 := norm_sub_norm_le (Ts (comb (firstRight S hrn) c)) (T (comb (firstRight S hrn) c))
    rw [norm_sub_rev] at h3
    have h4 : S.sv r * ‖comb (firstRight S hrn) c‖ ≤ ‖Ts (comb (firstRight S hrn) c)‖ := h1
    linarith
  have d1 := LinearMap.finrank_range_add_finrank_ker (H : F →ₗ[ℝ] M)
  have d2 := LinearMap.finrank_range_add_finrank_ker (T : F →ₗ[ℝ] G)
  have d3 := Submodule.finrank_mono hker
  have d4 : Module.finrank ℝ (LinearMap.range (H : F →ₗ[ℝ] M)) ≤ r := hk
  obtain ⟨h1, h2⟩ := lower_on_row T (firstRight_orthonormal S hrn) hσ hlow
    (show Module.finrank ℝ (LinearMap.range (T : F →ₗ[ℝ] G)) ≤ r by omega)
  have d5 : Module.finrank ℝ (LinearMap.range (T : F →ₗ[ℝ] G)) = r := h1
  have hkereq : LinearMap.ker (H : F →ₗ[ℝ] M) = LinearMap.ker (T : F →ₗ[ℝ] G) :=
    Submodule.eq_of_le_of_finrank_eq hker (by omega)
  have hHz : H z = H (projOn (rowSpace T) z) := by
    have h3 : z - projOn (rowSpace T) z ∈ LinearMap.ker (H : F →ₗ[ℝ] M) := by
      rw [hkereq]
      exact LinearMap.mem_ker.2 (apply_of_orth T (projOn_sub _ z))
    have h4 : H (z - projOn (rowSpace T) z) = 0 := LinearMap.mem_ker.1 h3
    rwa [map_sub, sub_eq_zero] at h4
  rw [← hT, hHz]
  calc (S.sv r - ε) * ‖H (projOn (rowSpace T) z)‖
      ≤ (S.sv r - ε) * (‖H‖ * ‖projOn (rowSpace T) z‖) := mul_le_mul_of_nonneg_left (H.le_opNorm _) hσ.le
    _ = ‖H‖ * ((S.sv r - ε) * ‖projOn (rowSpace T) z‖) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (h2 z) (norm_nonneg _)

/-- The part of the representation outside the required rows is small. -/
theorem remainder_small {D : F →L[ℝ] G} (hD : ∀ x, D x = R (H x) - Ts x)
    (hεD : ε = Ch5.hsNorm (D : F →ₗ[ℝ] G)) :
    Ch5.hsNorm (H.comp (ContinuousLinearMap.id ℝ F - projOn (rowSpace Ts)) : F →ₗ[ℝ] M) ≤
      ‖H‖ * ε / (S.sv (Module.finrank ℝ (colSpace Ts)) - ε) := by
  have hε : 0 ≤ ε := hεD ▸ Ch5.strong_hs_nonneg _
  have hσ : 0 < S.sv (Module.finrank ℝ (colSpace Ts)) - ε := sub_pos.2 hlt
  obtain ⟨P, hP⟩ : ∃ P : F →ₗ[ℝ] F, ∀ x, P x = x - projOn (rowSpace Ts) x :=
    ⟨((ContinuousLinearMap.id ℝ F - projOn (rowSpace Ts) : F →L[ℝ] F) : F →ₗ[ℝ] F), fun _ => rfl⟩
  have hPo : Ch5.IsOrthProjector P := by
    refine ⟨fun x y => ?_, LinearMap.ext fun x => ?_⟩
    · rw [hP, hP, inner_sub_left, inner_sub_right, projOn_symm]
    · show P (P x) = P x
      rw [hP (P x), hP x, projOn_orth (projOn_sub _ x), sub_zero]
  have h1 : ∀ x, ‖(H.comp (ContinuousLinearMap.id ℝ F - projOn (rowSpace Ts)) : F →ₗ[ℝ] M) x‖ ≤
      ‖H‖ / (S.sv (Module.finrank ℝ (colSpace Ts)) - ε) * ‖((D : F →ₗ[ℝ] G) ∘ₗ P) x‖ := by
    intro x
    have h2 := reader_lower S hdiff hlt hk hε (x - projOn (rowSpace Ts) x)
    have h3 : ((D : F →ₗ[ℝ] G) ∘ₗ P) x = R (H (x - projOn (rowSpace Ts) x)) := by
      show D (P x) = _
      rw [hP, hD, apply_of_orth Ts (projOn_sub _ x), sub_zero]
    rw [h3, div_mul_eq_mul_div, le_div_iff₀ hσ, mul_comm]
    exact h2
  refine (hs_le_of_pointwise _ _ (div_nonneg (norm_nonneg _) hσ.le) h1).trans ?_
  rw [mul_div_right_comm]
  refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (norm_nonneg _) hσ.le)
  rw [hεD]
  exact Ch5.strong_hs_comp_proj_le _ hPo

end Approximate
end Interface

/-! ### The tables of Definition 629 -/

namespace AffineInterface
variable {X C Word : Type u} [Fintype X] [Fintype C] [Fintype Word] {m : ℕ}
  (I : AffineInterface X C Word m)

theorem centeredLogits_eq (q : C × Word) (x : X) : I.centeredLogits q x =
    (I.b q.1 q.2 - (∑ k, I.b q.1 k) / Fintype.card Word) + ∑ i, I.reader q i * I.a x i := by
  have e : ∑ i, (∑ k, I.O q.1 k i) / Fintype.card Word * I.a x i =
      (∑ k, ∑ i, I.O q.1 k i * I.a x i) / Fintype.card Word := by
    rw [sum_comm, sum_div]
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_mul]
    ring
  show (I.b q.1 q.2 + ∑ i, I.O q.1 q.2 i * I.a x i) -
      (∑ k, (I.b q.1 k + ∑ i, I.O q.1 k i * I.a x i)) / Fintype.card Word =
    (I.b q.1 q.2 - (∑ k, I.b q.1 k) / Fintype.card Word) +
      ∑ i, (I.O q.1 q.2 i - (∑ k, I.O q.1 k i) / Fintype.card Word) * I.a x i
  simp only [sub_mul, sum_sub_distrib, sum_add_distrib]
  rw [e, add_div]
  ring

/-- `T = O H`. -/
theorem T_eq (q : C × Word) (x : X) : I.T q x = ∑ i, I.reader q i * I.H i x := by
  haveI : Nonempty X := ⟨x⟩
  have hN : (Fintype.card X : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have e : ∑ i, I.reader q i * ((∑ y, I.a y i) / Fintype.card X) =
      (∑ y, ∑ i, I.reader q i * I.a y i) / Fintype.card X := by
    rw [sum_comm, sum_div]
    refine sum_congr rfl fun i _ => ?_
    rw [← mul_sum]
    ring
  show I.centeredLogits q x - (∑ y, I.centeredLogits q y) / Fintype.card X =
    ∑ i, I.reader q i * (I.a x i - (∑ y, I.a y i) / Fintype.card X)
  simp only [centeredLogits_eq, mul_sub, sum_sub_distrib, sum_add_distrib, sum_const, card_univ,
    nsmul_eq_mul]
  simp only [sum_sub_distrib] at e ⊢
  rw [e, add_div, ← mul_sub, mul_div_cancel_left₀ _ hN]
  ring

theorem matOp_T (z : EuclideanSpace ℝ X) : matOp I.T z = matOp I.reader (matOp I.H z) := by
  ext q
  show ∑ x, I.T q x * z x = ∑ i, I.reader q i * ∑ x, I.H i x * z x
  simp only [T_eq, sum_mul, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun x _ => mul_assoc _ _ _

/-- The excess of the risk controls the distance between the tables. -/
theorem table_error [Nonempty Word] {wm pm : ℝ} (hw : 0 < wm) (hpm : 0 < pm) (hwm : ∀ x c, wm ≤ I.w x c)
    (hp : ∀ x c k, pm ≤ I.p x c k) (hL : I.excessRisk < wm * pm ^ 2 / 8) :
    wm * pm ^ 2 / 8 * ∑ q, ∑ x, (I.Tstar - I.T) q x ^ 2 ≤ I.excessRisk := by
  obtain ⟨kl, hkl⟩ : ∃ kl : X → C → ℝ, ∀ x c, kl x c = P04.finiteKL (I.p x c) (Ch5.softmax (I.logits x c)) :=
    ⟨_, fun _ _ => rfl⟩
  have hkl0 : ∀ x c, 0 ≤ kl x c := by
    intro x c
    rw [hkl]
    have h := Ch5.sq_sum_le_two_kl (I.p x c) (Ch5.softmax (I.logits x c)) (fun k => (I.p_pos x c k).le)
      (Ch5.natcanc_softmax_pos _) (I.p_sum x c) (Ch5.natcanc_sum_softmax _)
    have h2 : 0 ≤ ∑ k, (Ch5.softmax (I.logits x c) k - I.p x c k) ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
    linarith
  have hR : I.excessRisk = ∑ x, ∑ c, I.w x c * kl x c :=
    sum_congr rfl fun x _ => sum_congr rfl fun c _ => by rw [hkl]
  have hsum : wm * ∑ x, ∑ c, kl x c ≤ I.excessRisk := by
    rw [hR, mul_sum]
    refine sum_le_sum fun x _ => ?_
    rw [mul_sum]
    exact sum_le_sum fun c _ => mul_le_mul_of_nonneg_right (hwm x c) (hkl0 x c)
  have hone : ∀ x c, kl x c < pm ^ 2 / 8 := by
    intro x c
    have h1 : kl x c ≤ ∑ x, ∑ c, kl x c :=
      (single_le_sum (f := fun c => kl x c) (fun c _ => hkl0 x c) (mem_univ c)).trans
        (single_le_sum (f := fun x => ∑ c, kl x c) (fun x _ => sum_nonneg fun c _ => hkl0 x c) (mem_univ x))
    have h2 := mul_le_mul_of_nonneg_left h1 hw.le
    refine lt_of_mul_lt_mul_left ?_ hw.le
    calc wm * kl x c ≤ I.excessRisk := h2.trans hsum
      _ < wm * pm ^ 2 / 8 := hL
      _ = wm * (pm ^ 2 / 8) := by ring
  have hrow : ∀ x c, ∑ k, (I.targetLogits (c, k) x - I.centeredLogits (c, k) x) ^ 2 ≤
      8 / pm ^ 2 * kl x c := by
    intro x c
    rw [hkl]
    exact row_error (I.p x c) (I.logits x c) (I.p_sum x c) hpm (hp x c) (by rw [← hkl]; exact hone x c)
  have hcol : ∀ q, ∑ x, (I.Tstar - I.T) q x ^ 2 ≤
      ∑ x, (I.targetLogits q x - I.centeredLogits q x) ^ 2 := by
    intro q
    refine le_trans (le_of_eq (sum_congr rfl fun x _ => ?_))
      (center_sq_le fun x => I.targetLogits q x - I.centeredLogits q x)
    congr 1
    show (I.targetLogits q x - (∑ y, I.targetLogits q y) / Fintype.card X) -
      (I.centeredLogits q x - (∑ y, I.centeredLogits q y) / Fintype.card X) = _
    rw [sum_sub_distrib, sub_div]
    ring
  have htot : ∑ q, ∑ x, (I.Tstar - I.T) q x ^ 2 ≤ 8 / pm ^ 2 * ∑ x, ∑ c, kl x c := by
    refine (sum_le_sum fun q _ => hcol q).trans ?_
    rw [sum_comm, mul_sum]
    refine sum_le_sum fun x _ => ?_
    rw [Fintype.sum_prod_type, mul_sum]
    exact sum_le_sum fun c _ => hrow x c
  have h1 := mul_le_mul_of_nonneg_left htot (by positivity : 0 ≤ wm * pm ^ 2 / 8)
  have h2 : wm * pm ^ 2 / 8 * (8 / pm ^ 2 * ∑ x, ∑ c, kl x c) = wm * ∑ x, ∑ c, kl x c := by
    have : pm ≠ 0 := hpm.ne'
    field_simp
    ring
  linarith

/-- Two prefixes have the same row of the target table exactly when they have the same target signature. -/
theorem Tstar_col (x y : X) :
    (∀ q, I.Tstar q x = I.Tstar q y) ↔ ∀ q, I.targetLogits q x = I.targetLogits q y :=
  forall_congr' fun q => sub_left_inj

theorem H_col (x y : X) : (∀ i, I.H i x = I.H i y) ↔ I.a x = I.a y :=
  (forall_congr' fun i => sub_left_inj).trans funext_iff.symm

end AffineInterface

/-- The difference of two columns of a table. -/
theorem matOp_columns {J X : Type*} [Fintype J] [Fintype X] [DecidableEq X] (M : Matrix J X ℝ) (x y : X) :
    EuclideanSpace.single x (1 : ℝ) - EuclideanSpace.single y 1 ∈
      LinearMap.ker (matOp M : EuclideanSpace ℝ X →ₗ[ℝ] EuclideanSpace ℝ J) ↔ ∀ j, M j x = M j y := by
  have h1 : ∀ j, matOp M (EuclideanSpace.single x (1 : ℝ) - EuclideanSpace.single y 1) j = M j x - M j y := by
    intro j
    rw [map_sub]
    show matOp M (EuclideanSpace.single x (1 : ℝ)) j - matOp M (EuclideanSpace.single y (1 : ℝ)) j = _
    rw [matOp_single, matOp_single]
  constructor
  · intro h j
    have h2 : matOp M (EuclideanSpace.single x (1 : ℝ) - EuclideanSpace.single y 1) = 0 :=
      LinearMap.mem_ker.1 h
    have h3 := h1 j
    rw [h2] at h3
    exact (sub_eq_zero.1 h3.symm)
  · intro h
    refine LinearMap.mem_ker.2 ?_
    show matOp M (EuclideanSpace.single x (1 : ℝ) - EuclideanSpace.single y 1) = 0
    ext j
    rw [h1, h j, sub_self]
    rfl

end
end LTIntRelease.LTInt.Ch6
