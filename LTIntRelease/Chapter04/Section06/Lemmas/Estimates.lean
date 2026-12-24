/- Auxiliary lemmas for the proof of Theorem 426, items 4 to 9 (Section 4.6). They are not
statements of the paper; the statement is in `Section06.lean`. -/
import LTIntRelease.Chapter04.Section06.Lemmas.Tangent
import LTIntRelease.Chapter04.Section06.Lemmas.Removal

namespace LTIntRelease.LTInt.Ch4
noncomputable section
open scoped Topology
open Filter

/-! ### The operation acting columnwise -/

section Columns
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {S So : Type*} [NormedAddCommGroup S]
  [NormedSpace ℝ S] [NormedAddCommGroup So] [NormedSpace ℝ So]

theorem colMap_hasFDerivAt (γ : S → So) (X : ι → S) (hγ : ∀ l, DifferentiableAt ℝ γ (X l)) :
    HasFDerivAt (colMap γ)
      (ContinuousLinearMap.pi fun l => (fderiv ℝ γ (X l)).comp (ContinuousLinearMap.proj l)) X :=
  hasFDerivAt_pi.2 fun l => (hγ l).hasFDerivAt.comp X (hasFDerivAt_apply l X)

theorem colMap_fderiv (γ : S → So) (X : ι → S) (hγ : ∀ l, DifferentiableAt ℝ γ (X l))
    (A : ι → S) (l : ι) : fderiv ℝ (colMap γ) X A l = fderiv ℝ γ (X l) (A l) := by
  rw [(colMap_hasFDerivAt γ X hγ).fderiv]
  rfl

theorem contDiffAt_colMap (γ : S → So) (X : ι → S) (hγ : ∀ l, ContDiffAt ℝ 2 γ (X l)) :
    ContDiffAt ℝ 2 (colMap γ) X :=
  contDiffAt_pi.2 fun l => (hγ l).comp X (contDiff_apply ℝ S l).contDiffAt

theorem colMap_d2 (γ : S → So) (X : ι → S) (hγ : ∀ l, ContDiffAt ℝ 2 γ (X l)) (A B : ι → S)
    (l : ι) : d2 (colMap γ) X A B l = d2 γ (X l) (A l) (B l) := by
  have hdiff : ∀ᶠ Y in 𝓝 X, ∀ l, DifferentiableAt ℝ γ (Y l) := by
    rw [eventually_all]
    intro l
    have h1 : ∀ᶠ z in 𝓝 (X l), DifferentiableAt ℝ γ z :=
      ((hγ l).eventually (by simp)).mono fun z hz => hz.differentiableAt (by norm_num)
    exact (continuous_apply l).continuousAt.tendsto.eventually h1
  have hEq : (fun Y : ι → S => fderiv ℝ (colMap γ) Y A) =ᶠ[𝓝 X]
      fun Y l => fderiv ℝ γ (Y l) (A l) := by
    filter_upwards [hdiff] with Y hY
    funext l
    exact colMap_fderiv γ Y hY A l
  have hl : ∀ l, HasFDerivAt (fun Y : ι → S => fderiv ℝ γ (Y l) (A l))
      ((fderiv ℝ (fun z => fderiv ℝ γ z (A l)) (X l)).comp (ContinuousLinearMap.proj l)) X :=
    fun l => by
      have h1 : DifferentiableAt ℝ (fun z => fderiv ℝ γ z (A l)) (X l) :=
        (((hγ l).fderiv_right (m := 1) (by norm_num)).differentiableAt le_rfl).clm_apply
          (differentiableAt_const (A l))
      exact h1.hasFDerivAt.comp X (hasFDerivAt_apply (𝕜 := ℝ) l X)
  unfold d2
  rw [hEq.fderiv_eq, (hasFDerivAt_pi.2 hl).fderiv]
  rfl

end Columns

/-! ### The weighted `L²` norm -/

section Norms
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {So : Type*} [NormedAddCommGroup So]

/-- The weighted `ℓ²` norm of a family of reals. -/
def wl2 (w u : ι → ℝ) : ℝ := Real.sqrt (∑ l, w l * u l ^ 2)

theorem l2norm_zero (w : ι → ℝ) : l2norm w (0 : ι → So) = 0 := by simp [l2norm]

theorem wl2_mono (w u v : ι → ℝ) (hu : ∀ l, 0 ≤ u l) (huv : ∀ l, u l ≤ v l)
    (hw : ∀ l, 0 ≤ w l) : wl2 w u ≤ wl2 w v :=
  Real.sqrt_le_sqrt (Finset.sum_le_sum fun l _ =>
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hu l) (huv l) 2) (hw l))

theorem wl2_smul (w u : ι → ℝ) (c : ℝ) (hc : 0 ≤ c) :
    wl2 w (fun l => c * u l) = c * wl2 w u := by
  unfold wl2
  have : ∑ l, w l * (c * u l) ^ 2 = c ^ 2 * ∑ l, w l * u l ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by ring
  rw [this, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]

theorem wl2_add_le (w u v : ι → ℝ) (hw : ∀ l, 0 ≤ w l) :
    wl2 w (fun l => u l + v l) ≤ wl2 w u + wl2 w v := by
  have hA : 0 ≤ ∑ l, w l * u l ^ 2 := Finset.sum_nonneg fun l _ => mul_nonneg (hw l) (sq_nonneg _)
  have hB : 0 ≤ ∑ l, w l * v l ^ 2 := Finset.sum_nonneg fun l _ => mul_nonneg (hw l) (sq_nonneg _)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun l => Real.sqrt (w l) * u l)
    (fun l => Real.sqrt (w l) * v l)
  have e1 : ∀ l, Real.sqrt (w l) * u l * (Real.sqrt (w l) * v l) = w l * (u l * v l) := fun l => by
    rw [show Real.sqrt (w l) * u l * (Real.sqrt (w l) * v l) =
      Real.sqrt (w l) * Real.sqrt (w l) * (u l * v l) by ring, Real.mul_self_sqrt (hw l)]
  have e2 : ∀ (z : ι → ℝ) l, (Real.sqrt (w l) * z l) ^ 2 = w l * z l ^ 2 := fun z l => by
    rw [mul_pow, Real.sq_sqrt (hw l)]
  simp only [e1, e2] at hcs
  have hcross : ∑ l, w l * (u l * v l) ≤ wl2 w u * wl2 w v := by
    have h1 := Real.abs_le_sqrt hcs
    rw [Real.sqrt_mul hA] at h1
    exact (le_abs_self _).trans h1
  have hAA : wl2 w u ^ 2 = ∑ l, w l * u l ^ 2 := Real.sq_sqrt hA
  have hBB : wl2 w v ^ 2 = ∑ l, w l * v l ^ 2 := Real.sq_sqrt hB
  unfold wl2 at *
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  have : ∑ l, w l * (u l + v l) ^ 2 =
      ∑ l, w l * u l ^ 2 + 2 * ∑ l, w l * (u l * v l) + ∑ l, w l * v l ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun l _ => by ring
  rw [this]
  nlinarith [hAA, hBB, hcross]

theorem l2norm_le_sub_add (w : ι → ℝ) (hw : ∀ l, 0 ≤ w l) (a b : ι → So) :
    l2norm w a ≤ l2norm w (b - a) + l2norm w b := by
  refine (wl2_mono w _ (fun l => ‖(b - a) l‖ + ‖b l‖) (fun l => norm_nonneg _) (fun l => ?_) hw).trans
    (wl2_add_le w _ _ hw)
  calc ‖a l‖ = ‖b l - (b l - a l)‖ := by rw [sub_sub_cancel]
    _ ≤ ‖b l‖ + ‖b l - a l‖ := norm_sub_le _ _
    _ = ‖(b - a) l‖ + ‖b l‖ := by rw [Pi.sub_apply, add_comm]

end Norms

/-! ### Item 4 and item 5 -/

section Items45
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {S Sa So : Type*} [NormedAddCommGroup S]
  [NormedSpace ℝ S] [NormedAddCommGroup Sa] [NormedSpace ℝ Sa] [NormedAddCommGroup So]
  [NormedSpace ℝ So]

/-- Item 4 of Theorem 426. -/
theorem estimate_columns (Pr : ProjectorPair ι) (γ : S → So) (Q : (ι → So) →L[ℝ] (ι → So))
    (X W : ι → S) (w : ι → ℝ) (M₂ K₁ : ℝ) (hM : 0 ≤ M₂) (hK : 0 ≤ K₁)
    (hγ : ∀ l, ContDiffAt ℝ 2 γ (X l)) (hd2 : ∀ l a b, ‖d2 γ (X l) a b‖ ≤ M₂ * ‖a‖ * ‖b‖)
    (hd1 : ∀ l a, ‖fderiv ℝ γ (X l) a‖ ≤ K₁ * ‖a‖) (hQ : ∀ Y, l2norm w (Q Y) ≤ l2norm w Y)
    (hw : ∀ l, 0 ≤ w l) :
    l2norm w (Q (d2 (colMap γ) X W (tableMul X Pr.PV) +
          fderiv ℝ (colMap γ) X (tableMul W Pr.PV) -
          d2 (colMap γ) X (tableMul X Pr.PU) (tableMul X Pr.PV))) ≤
        M₂ * (⨆ l, ‖tableMul X Pr.PV l‖) * l2norm w (W - tableMul X Pr.PU) +
          K₁ * l2norm w (tableMul (W - tableMul X Pr.PU) Pr.PV) := by
  have hdiff : ∀ l, DifferentiableAt ℝ γ (X l) := fun l => (hγ l).differentiableAt (by norm_num)
  have hZuV : tableMul (tableMul X Pr.PU) Pr.PV = 0 := by
    rw [tableMul_mul, Pr.mul_zero, tableMul_zero]
  have hEV : tableMul (W - tableMul X Pr.PU) Pr.PV = tableMul W Pr.PV := by
    rw [tableMul_sub_left, hZuV, sub_zero]
  refine (hQ _).trans ?_
  have h2 : ∀ l a, d2 γ (X l) a (tableMul X Pr.PV l) =
      fderiv ℝ (fderiv ℝ γ) (X l) (tableMul X Pr.PV l) a := fun l a =>
    d2_eq γ _ a _ (((hγ l).fderiv_right (m := 1) (by norm_num)).differentiableAt le_rfl)
  have hcol : ∀ l, (d2 (colMap γ) X W (tableMul X Pr.PV) +
          fderiv ℝ (colMap γ) X (tableMul W Pr.PV) -
          d2 (colMap γ) X (tableMul X Pr.PU) (tableMul X Pr.PV)) l =
      d2 γ (X l) ((W - tableMul X Pr.PU) l) (tableMul X Pr.PV l) +
        fderiv ℝ γ (X l) (tableMul (W - tableMul X Pr.PU) Pr.PV l) := by
    intro l
    simp only [Pi.add_apply, Pi.sub_apply, colMap_d2 γ X hγ, colMap_fderiv γ X hdiff, hEV]
    rw [h2, h2, h2]
    simp only [Pi.sub_apply, map_sub]
    abel
  set S' := ⨆ l, ‖tableMul X Pr.PV l‖ with hS'
  have hS : ∀ l, ‖tableMul X Pr.PV l‖ ≤ S' := fun l =>
    le_ciSup (f := fun l => ‖tableMul X Pr.PV l‖) (Set.finite_range _).bddAbove l
  have hpt : ∀ l, ‖(d2 (colMap γ) X W (tableMul X Pr.PV) +
          fderiv ℝ (colMap γ) X (tableMul W Pr.PV) -
          d2 (colMap γ) X (tableMul X Pr.PU) (tableMul X Pr.PV)) l‖ ≤
      M₂ * S' * ‖(W - tableMul X Pr.PU) l‖ +
        K₁ * ‖tableMul (W - tableMul X Pr.PU) Pr.PV l‖ := by
    intro l
    rw [hcol l]
    have h3 := mul_le_mul_of_nonneg_left (hS l) (mul_nonneg hM (norm_nonneg ((W - tableMul X Pr.PU) l)))
    calc _ ≤ ‖d2 γ (X l) ((W - tableMul X Pr.PU) l) (tableMul X Pr.PV l)‖ +
          ‖fderiv ℝ γ (X l) (tableMul (W - tableMul X Pr.PU) Pr.PV l)‖ := norm_add_le _ _
      _ ≤ M₂ * ‖(W - tableMul X Pr.PU) l‖ * ‖tableMul X Pr.PV l‖ +
          K₁ * ‖tableMul (W - tableMul X Pr.PU) Pr.PV l‖ := add_le_add (hd2 _ _ _) (hd1 _ _)
      _ ≤ M₂ * S' * ‖(W - tableMul X Pr.PU) l‖ +
          K₁ * ‖tableMul (W - tableMul X Pr.PU) Pr.PV l‖ := by nlinarith
  have hS0 : 0 ≤ S' := Real.iSup_nonneg fun l => norm_nonneg _
  calc _ = wl2 w (fun l => ‖(d2 (colMap γ) X W (tableMul X Pr.PV) +
          fderiv ℝ (colMap γ) X (tableMul W Pr.PV) -
          d2 (colMap γ) X (tableMul X Pr.PU) (tableMul X Pr.PV)) l‖) := rfl
    _ ≤ wl2 w (fun l => M₂ * S' * ‖(W - tableMul X Pr.PU) l‖ +
        K₁ * ‖tableMul (W - tableMul X Pr.PU) Pr.PV l‖) :=
        wl2_mono w _ _ (fun l => norm_nonneg _) hpt hw
    _ ≤ wl2 w (fun l => M₂ * S' * ‖(W - tableMul X Pr.PU) l‖) +
        wl2 w (fun l => K₁ * ‖tableMul (W - tableMul X Pr.PU) Pr.PV l‖) :=
        wl2_add_le w _ _ hw
    _ = M₂ * S' * l2norm w (W - tableMul X Pr.PU) +
        K₁ * l2norm w (tableMul (W - tableMul X Pr.PU) Pr.PV) := by
        rw [wl2_smul w _ _ (mul_nonneg hM hS0), wl2_smul w _ _ hK]
        rfl

theorem ne_of_bound (w : ι → ℝ) (hw : ∀ l, 0 ≤ w l) (Q : (ι → So) →L[ℝ] (ι → So))
    (Hl He : ι → So) (b : ℝ) (h1 : l2norm w (Q (He - Hl)) ≤ b) (h2 : b < l2norm w (Q Hl)) :
    Q He ≠ 0 := by
  intro h0
  have h := l2norm_le_sub_add w hw (Q Hl) (Q He)
  rw [← map_sub Q He Hl, h0, l2norm_zero, add_zero] at h
  linarith

/-- Item 5 of Theorem 426. -/
theorem early_ne_columns (Pr : ProjectorPair ι) (γ : S → So) (Q : (ι → So) →L[ℝ] (ι → So))
    (F : (ι → Sa) → (ι → S)) (Xa : ι → Sa) (w : ι → ℝ) (M₂ K₁ : ℝ) (hM : 0 ≤ M₂) (hK : 0 ≤ K₁)
    (hF : ContDiffAt ℝ 1 F Xa) (hγ : ∀ l, ContDiffAt ℝ 2 γ (F Xa l))
    (hd2 : ∀ l a b, ‖d2 γ (F Xa l) a b‖ ≤ M₂ * ‖a‖ * ‖b‖)
    (hd1 : ∀ l a, ‖fderiv ℝ γ (F Xa l) a‖ ≤ K₁ * ‖a‖) (hQ : ∀ Y, l2norm w (Q Y) ≤ l2norm w Y)
    (hw : ∀ l, 0 ≤ w l)
    (hstrict : M₂ * (⨆ l, ‖tableMul (F Xa) Pr.PV l‖) *
            l2norm w (transportedDirection F Xa Pr.PU - tableMul (F Xa) Pr.PU) +
          K₁ * l2norm w (tableMul (transportedDirection F Xa Pr.PU - tableMul (F Xa) Pr.PU) Pr.PV) <
        l2norm w (Q (d2 (colMap γ) (F Xa) (tableMul (F Xa) Pr.PU) (tableMul (F Xa) Pr.PV)))) :
    ∃ δ > 0, ∀ t s : ℝ, 0 < t → t < δ → 0 < s → s < δ →
      Q (earlyMixed (colMap γ) F Xa Pr.PU Pr.PV t s) ≠ 0 := by
  have hg := contDiffAt_colMap γ (F Xa) hγ
  have hest := estimate_columns Pr γ Q (F Xa) (transportedDirection F Xa Pr.PU) w M₂ K₁ hM hK hγ
    hd2 hd1 hQ hw
  have hne := ne_of_bound w hw Q _ _ _ hest hstrict
  exact eventually_ne_of_limit (fun t s => earlyMixed (colMap γ) F Xa Pr.PU Pr.PV t s) _
    (early_limit Pr.PU Pr.PV (colMap γ) F Xa hg hF) Q hne

end Items45

/-! ### Items 6 and 7: the chain of operations -/

theorem rec_bound (a d e : ℕ → ℝ) (ha : ∀ n, 0 ≤ a n) (h0 : e 0 ≤ 0)
    (hstep : ∀ n, e (n + 1) ≤ a n * e n + d n) (n : ℕ) :
    e n ≤ ∑ j ∈ Finset.range n, (∏ i ∈ Finset.Ico (j + 1) n, a i) * d j := by
  induction n with
  | zero => simpa using h0
  | succ n ih =>
    have hsum : ∑ j ∈ Finset.range n, (∏ i ∈ Finset.Ico (j + 1) (n + 1), a i) * d j =
        a n * ∑ j ∈ Finset.range n, (∏ i ∈ Finset.Ico (j + 1) n, a i) * d j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Finset.prod_Ico_succ_top (Nat.succ_le_of_lt (Finset.mem_range.1 hj))]
      ring
    rw [Finset.sum_range_succ, hsum, Finset.Ico_self, Finset.prod_empty, one_mul]
    exact (hstep n).trans (by nlinarith [mul_le_mul_of_nonneg_left ih (ha n)])

section Chain
variable {ι : Type*} [Fintype ι] [DecidableEq ι] (Sc : ℕ → Type*)
  [∀ j, NormedAddCommGroup (Sc j)] [∀ j, NormedSpace ℝ (Sc j)]

/-- Item 6 of Theorem 426. -/
theorem defect_step (G : ∀ j, (ι → Sc j) → (ι → Sc (j + 1))) (X W : ∀ j, ι → Sc j)
    (P : Matrix ι ι ℝ) (hW : ∀ j, W (j + 1) = fderiv ℝ (G j) (X j) (W j)) (j : ℕ) :
    W (j + 1) - tableMul (X (j + 1)) P =
      fderiv ℝ (G j) (X j) (W j - tableMul (X j) P) +
        (fderiv ℝ (G j) (X j) (tableMul (X j) P) - tableMul (X (j + 1)) P) := by
  rw [hW j, map_sub]
  abel

/-- Item 7 of Theorem 426. -/
theorem defect_bound (G : ∀ j, (ι → Sc j) → (ι → Sc (j + 1))) (X W : ∀ j, ι → Sc j)
    (P : Matrix ι ι ℝ) (hW0 : W 0 = tableMul (X 0) P)
    (hW : ∀ j, W (j + 1) = fderiv ℝ (G j) (X j) (W j)) (n : ℕ) :
    ‖W n - tableMul (X n) P‖ ≤ ∑ j ∈ Finset.range n,
      (∏ i ∈ Finset.Ico (j + 1) n, ‖fderiv ℝ (G i) (X i)‖) *
        ‖fderiv ℝ (G j) (X j) (tableMul (X j) P) - tableMul (X (j + 1)) P‖ := by
  refine rec_bound (fun i => ‖fderiv ℝ (G i) (X i)‖)
    (fun j => ‖fderiv ℝ (G j) (X j) (tableMul (X j) P) - tableMul (X (j + 1)) P‖)
    (fun n => ‖W n - tableMul (X n) P‖) (fun i => norm_nonneg _) (by simp [hW0]) (fun n => ?_) n
  beta_reduce
  rw [defect_step Sc G X W P hW n]
  exact (norm_add_le _ _).trans (add_le_add_right (ContinuousLinearMap.le_opNorm _ _) _)

end Chain

/-! ### Items 8 and 9 -/

section Affine
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {S So : Type*} [NormedAddCommGroup S]
  [NormedSpace ℝ S] [NormedAddCommGroup So] [NormedSpace ℝ So]

theorem colCLM_tableMul (a : S →L[ℝ] So) (X : ι → S) (P : Matrix ι ι ℝ) :
    colCLM a (tableMul X P) = tableMul (colCLM a X) P := by
  funext j
  simp [colCLM, tableMul, map_sum]

theorem tableMul_orth_zero (R : RemovalData ι) (s : ι → So)
    (hs : ∀ φ : So →L[ℝ] ℝ, (fun l => φ (s l)) ∈ R.D₀) : tableMul s R.P = 0 := by
  funext j
  show tableMul s R.P j = 0
  refine NormedSpace.eq_zero_of_forall_dual_eq_zero (𝕜 := ℝ) ?_
  intro φ
  have := congrFun (vecMul_eq_zero_of_orth (R.orth _ (hs φ))) j
  simpa [tableMul, map_sum, Matrix.vecMul, dotProduct, mul_comm] using this

/-- Item 8 of Theorem 426. -/
theorem affine_defect (R : RemovalData ι) (a : S →L[ℝ] So) (s : ι → So)
    (hs : ∀ φ : So →L[ℝ] ℝ, (fun l => φ (s l)) ∈ R.D₀) (X : ι → S) :
    fderiv ℝ (fun Y : ι → S => colCLM a Y + s) X (tableMul X R.P) -
      tableMul (colCLM a X + s) R.P = 0 := by
  have h : HasFDerivAt (fun Y : ι → S => colCLM a Y + s) (colCLM a) X :=
    (colCLM a).hasFDerivAt.add_const s
  rw [h.fderiv, colCLM_tableMul, tableMul_add_left, tableMul_orth_zero R s hs, add_zero, sub_self]

/-- Item 9 of Theorem 426. -/
theorem bypass_defect (P : Matrix ι ι ℝ) (f : (ι → S) → (ι → S)) (X : ι → S)
    (hf : DifferentiableAt ℝ f X) :
    fderiv ℝ (fun Y => Y + f Y) X (tableMul X P) - tableMul (X + f X) P =
      fderiv ℝ f X (tableMul X P) - tableMul (f X) P := by
  have h : HasFDerivAt (fun Y : ι → S => Y + f Y)
      (ContinuousLinearMap.id ℝ (ι → S) + fderiv ℝ f X) X :=
    (hasFDerivAt_id X).add hf.hasFDerivAt
  rw [h.fderiv]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.id_apply, tableMul_add_left]
  abel

end Affine

end

end LTIntRelease.LTInt.Ch4
