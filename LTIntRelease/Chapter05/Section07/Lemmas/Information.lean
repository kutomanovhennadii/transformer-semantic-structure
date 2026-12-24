/- Helper lemmas of Theorem 521: the closeness of the two
metrics through the risk and the Gaussian bound of the relative entropy. -/
import Mathlib
import LTIntRelease.Chapter05.Core.MetricCoordination
import LTIntRelease.Chapter05.Section06.Operators
import LTIntRelease.Chapter05.Section06.Lemmas
import LTIntRelease.Chapter05.Section07.Lemmas
import LTIntRelease.Chapter05.Section07.Lemmas.Metrics

namespace LTIntRelease.LTInt.Ch5
open Finset P04 Support MeasureTheory InformationTheory
open scoped InnerProductSpace Topology
noncomputable section

/-! ### Sums of squares of entries -/

section Sums
variable {l m n : Type*} [Fintype l] [Fintype m] [Fintype n]

theorem sqSum_nonneg (M : Matrix m n ℝ) : 0 ≤ sqSum M :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem sqSum_transpose (M : Matrix m n ℝ) : sqSum M.transpose = sqSum M := Finset.sum_comm

theorem sqSum_mul_le (M : Matrix l m ℝ) (N : Matrix m n ℝ) : sqSum (M * N) ≤ sqSum M * sqSum N := by
  unfold sqSum
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.sum_comm (f := fun a b => N a b ^ 2), Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [Matrix.mul_apply]
  exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _

theorem sqSum_add_le (M N : Matrix m n ℝ) : sqSum (M + N) ≤ 2 * sqSum M + 2 * sqSum N := by
  unfold sqSum
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  rw [Matrix.add_apply]
  nlinarith [sq_nonneg (M i j - N i j)]

theorem sqSum_continuousOn {Θ : Type*} [TopologicalSpace Θ] {K : Set Θ} {F : Θ → Matrix m n ℝ}
    (h : ∀ i j, ContinuousOn (fun θ => F θ i j) K) : ContinuousOn (fun θ => sqSum (F θ)) K :=
  continuousOn_finset_sum _ fun i _ => continuousOn_finset_sum _ fun j _ => (h i j).pow 2

theorem norm_symVec_sub_sq_le {r : ℕ} (M N : Matrix (Fin r) (Fin r) ℝ) :
    ‖symVec M - symVec N‖ ^ 2 ≤ sqSum (M - N) := by
  classical
  obtain ⟨D, hD⟩ : ∃ D, D = M - N := ⟨_, rfl⟩
  have e : symVec M - symVec N = symVec D := by
    rw [hD]
    unfold symVec
    rw [symCoords_sub]
    rfl
  rw [e, ← hD, PiLp.norm_sq_eq_of_L2]
  let h : Fin r × Fin r → ℝ := fun q => (D q.1 q.2 ^ 2 + D q.2 q.1 ^ 2) / 2
  have h0 : ∀ q, 0 ≤ h q := fun q => by positivity
  have h1 : ∀ σ : Sym2 (Fin r), ‖symVec D σ‖ ^ 2 ≤ h (Quot.out σ) := by
    intro σ
    have h2 : symVec D σ = (D (Quot.out σ).1 (Quot.out σ).2 + D (Quot.out σ).2 (Quot.out σ).1) / 2 := by
      show symCoords D σ = _
      conv_lhs => rw [← Quot.out_eq σ]
      rfl
    rw [h2, Real.norm_eq_abs, sq_abs]
    simp only [h]
    nlinarith [sq_nonneg (D (Quot.out σ).1 (Quot.out σ).2 - D (Quot.out σ).2 (Quot.out σ).1)]
  have hinj : Function.Injective (fun σ : Sym2 (Fin r) => Quot.out σ) := fun a b hab => by
    rw [← Quot.out_eq a, ← Quot.out_eq b]
    exact congrArg _ hab
  calc ∑ σ, ‖symVec D σ‖ ^ 2 ≤ ∑ σ : Sym2 (Fin r), h (Quot.out σ) := Finset.sum_le_sum fun σ _ => h1 σ
    _ = ∑ q ∈ Finset.univ.image (fun σ : Sym2 (Fin r) => Quot.out σ), h q :=
        (Finset.sum_image fun a _ b _ hab => hinj hab).symm
    _ ≤ ∑ q, h q := Finset.sum_le_univ_sum_of_nonneg h0
    _ = sqSum D := by
        have h3 : ∑ i, ∑ j, D j i ^ 2 = sqSum D := Finset.sum_comm
        rw [Fintype.sum_prod_type]
        simp only [h, ← Finset.sum_div, Finset.sum_add_distrib]
        rw [h3]
        unfold sqSum
        ring

end Sums

/-! ### Item 1 of Theorem 521 -/

/-- Bessel's inequality for the coefficients of a function in the weighted space. -/
theorem weighted_bessel {Ξ : Type*} [Fintype Ξ] {r : ℕ} (w : Ξ → ℝ) (hw : ∀ ξ, 0 ≤ w ξ)
    (f : Fin r → Ξ → ℝ) (hf : ∀ i j, ∑ ξ, w ξ * (f i ξ * f j ξ) = if i = j then 1 else 0) (D : Ξ → ℝ) :
    ∑ i, (∑ ξ, w ξ * (f i ξ * D ξ)) ^ 2 ≤ ∑ ξ, w ξ * D ξ ^ 2 := by
  obtain ⟨c, hc⟩ : ∃ c : Fin r → ℝ, c = fun i => ∑ ξ, w ξ * (f i ξ * D ξ) := ⟨_, rfl⟩
  have h0 : 0 ≤ ∑ ξ, w ξ * (D ξ - ∑ i, c i * f i ξ) ^ 2 :=
    Finset.sum_nonneg fun ξ _ => mul_nonneg (hw ξ) (sq_nonneg _)
  have h1 : ∑ ξ, w ξ * (D ξ * ∑ i, c i * f i ξ) = ∑ i, c i ^ 2 := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    have : c i = ∑ ξ, w ξ * (f i ξ * D ξ) := by rw [hc]
    rw [sq]
    nth_rewrite 3 [this]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun ξ _ => by ring
  have h2 : ∑ ξ, w ξ * (∑ i, c i * f i ξ) ^ 2 = ∑ i, c i ^ 2 := by
    have e : ∀ ξ, w ξ * (∑ i, c i * f i ξ) ^ 2 =
        ∑ i, ∑ j, c i * c j * (w ξ * (f i ξ * f j ξ)) := by
      intro ξ
      rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [Finset.sum_congr rfl fun ξ _ => e ξ, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm, Finset.sum_eq_single i]
    · rw [← Finset.mul_sum, hf, if_pos rfl]
      ring
    · intro j _ hj
      rw [← Finset.mul_sum, hf, if_neg (Ne.symm hj), mul_zero]
    · intro h
      exact absurd (Finset.mem_univ i) h
  have h3 : ∑ ξ, w ξ * (D ξ - ∑ i, c i * f i ξ) ^ 2 = ∑ ξ, w ξ * D ξ ^ 2 -
      2 * ∑ ξ, w ξ * (D ξ * ∑ i, c i * f i ξ) + ∑ ξ, w ξ * (∑ i, c i * f i ξ) ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun ξ _ => by ring
  rw [h3, h1, h2] at h0
  have h4 : ∑ i, (∑ ξ, w ξ * (f i ξ * D ξ)) ^ 2 = ∑ i, c i ^ 2 := by rw [hc]
  linarith

theorem abs_log_sub_le {x y B : ℝ} (hx : 0 < x) (hy : 0 < y) (hBx : x⁻¹ ≤ B) (hBy : y⁻¹ ≤ B) :
    (Real.log x - Real.log y) ^ 2 ≤ B ^ 2 * (x - y) ^ 2 := by
  have hB : 0 ≤ B := (inv_pos.2 hx).le.trans hBx
  have key : ∀ {a b : ℝ}, 0 < a → 0 < b → b⁻¹ ≤ B → Real.log a - Real.log b ≤ B * |a - b| := by
    intro a b ha hb hb'
    have h1 := Real.log_le_sub_one_of_pos (div_pos ha hb)
    rw [Real.log_div ha.ne' hb.ne'] at h1
    have h2 : a / b - 1 = b⁻¹ * (a - b) := by field_simp
    calc Real.log a - Real.log b ≤ b⁻¹ * (a - b) := by rw [← h2]; exact h1
      _ ≤ b⁻¹ * |a - b| := mul_le_mul_of_nonneg_left (le_abs_self _) (inv_pos.2 hb).le
      _ ≤ B * |a - b| := mul_le_mul_of_nonneg_right hb' (abs_nonneg _)
  have h3 : |Real.log x - Real.log y| ≤ B * |x - y| := by
    refine abs_le.2 ⟨?_, key hx hy hBy⟩
    have := key hy hx hBx
    rw [abs_sub_comm] at this
    linarith
  have h4 := pow_le_pow_left₀ (abs_nonneg _) h3 2
  rwa [sq_abs, mul_pow, sq_abs] at h4

namespace MetricModel
variable {Ξ A Θ : Type*} [Fintype Ξ] [Fintype A] [DecidableEq A] [Nonempty A] [TopologicalSpace Θ]
  {d r : ℕ} (M : MetricModel Ξ A Θ d r)

omit [DecidableEq A] [Nonempty A] in
theorem z_cont (ξ : Ξ) (k : Fin d) : Continuous fun θ => M.z θ ξ k := by
  refine (M.x_cont ξ k).div (Real.continuous_sqrt.comp (continuous_const.add
    ((continuous_finset_sum _ fun j _ => (M.x_cont ξ j).pow 2).div_const _))) fun θ => ?_
  refine (Real.sqrt_pos.2 (add_pos_of_pos_of_nonneg M.ε_pos ?_)).ne'
  exact div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _)

omit [DecidableEq A] [Nonempty A] in
theorem logits_cont (ξ : Ξ) (a : A) : Continuous fun θ => M.logits θ ξ a :=
  continuous_finset_sum _ fun k _ =>
    (((continuous_apply k).comp ((continuous_apply a).comp (continuous_snd.comp M.b_cont))).mul
      ((continuous_apply k).comp (continuous_fst.comp M.b_cont))).mul (M.z_cont ξ k)

omit [DecidableEq A] in
theorem q_cont (ξ : Ξ) (a : A) : Continuous fun θ => softmax (M.logits θ ξ) a :=
  (Real.continuous_exp.comp (M.logits_cont ξ a)).div
    (continuous_finset_sum _ fun b _ => Real.continuous_exp.comp (M.logits_cont ξ b))
    fun θ => (Finset.sum_pos (fun b _ => Real.exp_pos _) Finset.univ_nonempty).ne'

omit [DecidableEq A] in
theorem R_cont : Continuous M.R := by
  unfold MetricModel.R finiteKL
  refine continuous_finset_sum _ fun ξ _ => continuous_const.mul (continuous_finset_sum _ fun a _ => ?_)
  refine (M.q_cont ξ a).mul (continuous_klFun.comp (continuous_const.div (M.q_cont ξ a) fun θ => ?_))
  exact (natcanc_softmax_pos _ _).ne'

omit [DecidableEq A] in
theorem kl_nonneg (θ : Θ) (ξ : Ξ) : 0 ≤ finiteKL (M.p ξ) (softmax (M.logits θ ξ)) :=
  Finset.sum_nonneg fun a _ => mul_nonneg (natcanc_softmax_pos _ _).le
    (klFun_nonneg (div_nonneg (M.p_pos ξ a).le (natcanc_softmax_pos _ _).le))

omit [DecidableEq A] in
theorem R_nonneg (θ : Θ) : 0 ≤ M.R θ :=
  Finset.sum_nonneg fun ξ _ => mul_nonneg (M.train.pos ξ).le (M.kl_nonneg θ ξ)

/-- The entries of `W J - T` are the coefficients of the centered difference of the logarithms. -/
theorem defect_entry (θ : Θ) (a : A) (i : Fin r) : (M.W θ * M.J θ - M.T) a i =
    ∑ ξ, M.law.mass ξ * (M.f i ξ *
      (centeredLog (softmax (M.logits θ ξ)) a - centeredLog (M.p ξ) a)) := by
  have hW : ∀ ξ, ∑ k, M.W θ a k * M.z θ ξ k = centeredLog (softmax (M.logits θ ξ)) a := by
    intro ξ
    have hc : (Fintype.card A : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
    have h1 : centeredLog (softmax (M.logits θ ξ)) a =
        M.logits θ ξ a - (∑ b, M.logits θ ξ b) / Fintype.card A := by
      unfold centeredLog
      simp only [natcanc_log_softmax, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul]
      rw [sub_div, mul_div_cancel_left₀ _ hc]
      ring
    have h2 : ∀ k, M.W θ a k = (M.b θ).2 a k * (M.b θ).1 k -
        (∑ v, (M.b θ).2 v k * (M.b θ).1 k) / Fintype.card A := by
      intro k
      show readMatrix (centerMat A) (M.b θ) a k = _
      rw [readMatrix_entry]
      simp only [centerMat, Matrix.of_apply, sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq, Finset.mem_univ, if_true]
      rw [← Finset.mul_sum, ← Finset.sum_mul]
      ring
    rw [h1]
    unfold MetricModel.logits
    simp only [h2, sub_mul, Finset.sum_sub_distrib]
    congr 1
    rw [Finset.sum_comm, Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ => ?_
    exact (div_mul_eq_mul_div _ _ _).trans
      (congrArg (fun y : ℝ => y / (Fintype.card A : ℝ)) (Finset.sum_mul _ _ _))
  rw [Matrix.sub_apply, Matrix.mul_apply]
  have h3 : ∑ k, M.W θ a k * M.J θ k i =
      ∑ ξ, M.law.mass ξ * (M.f i ξ * centeredLog (softmax (M.logits θ ξ)) a) := by
    simp only [MetricModel.J, Matrix.of_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ξ _ => ?_
    rw [← hW ξ, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [h3]
  simp only [MetricModel.T, Matrix.of_apply, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun ξ _ => by ring

omit [DecidableEq A] in
/-- Centering does not increase the sum of the squares. -/
theorem centered_sq_le (u v : A → ℝ) :
    ∑ a, (centeredLog u a - centeredLog v a) ^ 2 ≤ ∑ a, (Real.log (u a) - Real.log (v a)) ^ 2 := by
  obtain ⟨y, hy⟩ : ∃ y : A → ℝ, y = fun a => Real.log (u a) - Real.log (v a) := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m, m = (∑ a, y a) / Fintype.card A := ⟨_, rfl⟩
  have hc : (Fintype.card A : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have h1 : ∀ a, centeredLog u a - centeredLog v a = y a - m := by
    intro a
    rw [hm, hy]
    unfold centeredLog
    rw [Finset.sum_sub_distrib, sub_div]
    ring
  have h2 : ∑ a, y a = Fintype.card A * m := by rw [hm, mul_div_cancel₀ _ hc]
  have h3 : ∑ a, (y a - m) ^ 2 = ∑ a, y a ^ 2 - Fintype.card A * m ^ 2 := by
    have e : ∀ a, (y a - m) ^ 2 = y a ^ 2 - 2 * m * y a + m ^ 2 := fun a => by ring
    rw [Finset.sum_congr rfl fun a _ => e a, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, h2, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring
  rw [Finset.sum_congr rfl fun a _ => by rw [h1 a], h3]
  have h4 : ∑ a, (Real.log (u a) - Real.log (v a)) ^ 2 = ∑ a, y a ^ 2 := by rw [hy]
  rw [h4]
  have h5 : 0 ≤ (Fintype.card A : ℝ) * m ^ 2 := mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
  linarith

/-- The defect of the prediction through the risk. -/
theorem defect_le (θ : Θ) (B : ℝ) (hp : ∀ ξ a, (M.p ξ a)⁻¹ ≤ B)
    (hq : ∀ ξ a, (softmax (M.logits θ ξ) a)⁻¹ ≤ B) :
    sqSum (M.W θ * M.J θ - M.T) ≤ 2 * B ^ 2 / M.ω * M.R θ := by
  obtain ⟨D, hD⟩ : ∃ D : A → Ξ → ℝ, D = fun a ξ =>
      centeredLog (softmax (M.logits θ ξ)) a - centeredLog (M.p ξ) a := ⟨_, rfl⟩
  have h1 : sqSum (M.W θ * M.J θ - M.T) ≤ ∑ ξ, M.law.mass ξ * ∑ a, D a ξ ^ 2 := by
    calc sqSum (M.W θ * M.J θ - M.T) = ∑ a, ∑ i, (∑ ξ, M.law.mass ξ * (M.f i ξ * D a ξ)) ^ 2 := by
          unfold sqSum
          simp only [M.defect_entry, hD]
      _ ≤ ∑ a, ∑ ξ, M.law.mass ξ * D a ξ ^ 2 := Finset.sum_le_sum fun a _ =>
          weighted_bessel M.law.mass (fun ξ => (M.law.pos ξ).le) M.f M.f_orth (D a)
      _ = _ := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun ξ _ => (Finset.mul_sum _ _ _).symm
  have h2 : ∀ ξ, ∑ a, D a ξ ^ 2 ≤ 2 * B ^ 2 * finiteKL (M.p ξ) (softmax (M.logits θ ξ)) := by
    intro ξ
    have h3 := centered_sq_le (softmax (M.logits θ ξ)) (M.p ξ)
    have h4 : ∑ a, (Real.log (softmax (M.logits θ ξ) a) - Real.log (M.p ξ a)) ^ 2 ≤
        B ^ 2 * ∑ a, (softmax (M.logits θ ξ) a - M.p ξ a) ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun a _ =>
        abs_log_sub_le (natcanc_softmax_pos _ _) (M.p_pos ξ a) (hq ξ a) (hp ξ a)
    have h5 := sq_sum_le_two_kl (M.p ξ) (softmax (M.logits θ ξ)) (fun a => (M.p_pos ξ a).le)
      (natcanc_softmax_pos _) (M.p_sum ξ) (natcanc_sum_softmax _)
    have h6 := mul_le_mul_of_nonneg_left h5 (sq_nonneg B)
    rw [hD]
    linarith
  have h7 : ∑ ξ, M.law.mass ξ * finiteKL (M.p ξ) (softmax (M.logits θ ξ)) ≤ M.R θ / M.ω := by
    rw [le_div_iff₀ M.ω_pos, Finset.sum_mul]
    refine Finset.sum_le_sum fun ξ _ => ?_
    have := mul_le_mul_of_nonneg_right (M.dom ξ) (M.kl_nonneg θ ξ)
    linarith
  calc sqSum (M.W θ * M.J θ - M.T) ≤ ∑ ξ, M.law.mass ξ * ∑ a, D a ξ ^ 2 := h1
    _ ≤ ∑ ξ, M.law.mass ξ * (2 * B ^ 2 * finiteKL (M.p ξ) (softmax (M.logits θ ξ))) :=
        Finset.sum_le_sum fun ξ _ => mul_le_mul_of_nonneg_left (h2 ξ) (M.law.pos ξ).le
    _ = 2 * B ^ 2 * ∑ ξ, M.law.mass ξ * finiteKL (M.p ξ) (softmax (M.logits θ ξ)) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun ξ _ => by ring
    _ ≤ 2 * B ^ 2 * (M.R θ / M.ω) := mul_le_mul_of_nonneg_left h7 (by positivity)
    _ = _ := by ring

/-- The left inverse `W⁺ = (Wᵀ W)⁻¹ Wᵀ` of the reading matrix. -/
def Winv (θ : Θ) : Matrix (Fin d) A ℝ := ((M.W θ).transpose * M.W θ)⁻¹ * (M.W θ).transpose

omit [Nonempty A] in
theorem Winv_contOn {K : Set Θ} (hK : ∀ θ ∈ K, Function.Injective (M.W θ).mulVec) (k : Fin d) (a : A) :
    ContinuousOn (fun θ => M.Winv θ k a) K := by
  have hX : EntriesSmooth 0 (gramOpen (d := d) (centerMat A))
      (fun b => ((readMatrix (centerMat A) b).transpose * readMatrix (centerMat A) b)⁻¹) :=
    fun i k => contDiffOn_inv_entries _ (gram_entries_smooth (centerMat A) 0) (fun b hb => hb) i k
  have hW : EntriesSmooth 0 (gramOpen (d := d) (centerMat A)) (fun b => readMatrix (centerMat A) b) :=
    EntriesSmooth.of_contDiff (contDiff_readMatrix (centerMat A) 0)
  exact ((hX.mul hW.transpose) k a).continuousOn.comp M.b_cont.continuousOn
    fun θ hθ => gram_det_ne _ (hK θ hθ)

omit [DecidableEq A] [Nonempty A] in
theorem J_cont (k : Fin d) (i : Fin r) : Continuous fun θ => M.J θ k i :=
  continuous_finset_sum _ fun ξ _ => continuous_const.mul (continuous_const.mul (M.z_cont ξ k))

omit [Nonempty A] in
theorem GB_eq (θ : Θ) (h : Function.Injective (M.W θ).mulVec) :
    M.GB θ = (M.Winv θ * M.T).transpose * (M.Winv θ * M.T) := metricB_closed h

/-- Theorem 521, item 1. -/
theorem metrics_close {K : Set Θ} (hKc : IsCompact K)
    (hK : ∀ θ ∈ K, Function.Injective (M.W θ).mulVec) :
    ∃ K0 : ℝ, 0 < K0 ∧ ∀ θ ∈ K, sqSum (M.GA θ - M.GB θ) ≤ K0 * M.R θ := by
  have hL := sqSum_continuousOn (F := M.Winv) (M.Winv_contOn hK)
  have hJ := sqSum_continuousOn (K := K) (F := M.J) fun k i => (M.J_cont k i).continuousOn
  have hq : ContinuousOn (fun θ => ∑ ξ, ∑ a, (softmax (M.logits θ ξ) a)⁻¹) K :=
    (continuous_finset_sum _ fun ξ _ => continuous_finset_sum _ fun a _ =>
      (M.q_cont ξ a).inv₀ fun θ => (natcanc_softmax_pos _ _).ne').continuousOn
  obtain ⟨BL, hBL⟩ := hKc.exists_bound_of_continuousOn hL
  obtain ⟨BJ, hBJ⟩ := hKc.exists_bound_of_continuousOn hJ
  obtain ⟨Bq, hBq⟩ := hKc.exists_bound_of_continuousOn hq
  obtain ⟨Bp, hBp⟩ : ∃ Bp, Bp = ∑ ξ, ∑ a, (M.p ξ a)⁻¹ := ⟨_, rfl⟩
  have hBp0 : 0 ≤ Bp := hBp ▸ Finset.sum_nonneg fun ξ _ => Finset.sum_nonneg fun a _ =>
    (inv_pos.2 (M.p_pos ξ a)).le
  have single : ∀ F : Ξ → A → ℝ, (∀ ξ a, 0 ≤ F ξ a) → ∀ ξ a, F ξ a ≤ ∑ ξ, ∑ a, F ξ a := by
    intro F hF ξ a
    exact (Finset.single_le_sum (f := fun a => F ξ a) (fun a _ => hF ξ a) (Finset.mem_univ a)).trans
      (Finset.single_le_sum (f := fun ξ => ∑ a, F ξ a)
        (fun ξ _ => Finset.sum_nonneg fun a _ => hF ξ a) (Finset.mem_univ ξ))
  obtain ⟨B, hB⟩ : ∃ B, B = Bp + |Bq| := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, c = 2 * |BL| * (|BJ| + |BL| * sqSum M.T) * (2 * B ^ 2 / M.ω) := ⟨_, rfl⟩
  have hT0 := sqSum_nonneg M.T
  have hω := M.ω_pos
  have hc0 : 0 ≤ c := by rw [hc]; positivity
  refine ⟨c + 1, by linarith, fun θ hθ => ?_⟩
  have h1 := M.defect_le θ B
    (fun ξ a => (single (fun ξ a => (M.p ξ a)⁻¹) (fun ξ a => (inv_pos.2 (M.p_pos ξ a)).le) ξ a).trans
      (by rw [hB, hBp]; exact le_add_of_nonneg_right (abs_nonneg _)))
    (fun ξ a => (single (fun ξ a => (softmax (M.logits θ ξ) a)⁻¹)
      (fun ξ a => (inv_pos.2 (natcanc_softmax_pos _ _)).le) ξ a).trans
      (((le_abs_self _).trans (hBq θ hθ)).trans ((le_abs_self _).trans
        (by rw [hB]; exact le_add_of_nonneg_left hBp0))))
  have hLb : sqSum (M.Winv θ) ≤ |BL| := ((le_abs_self _).trans (hBL θ hθ)).trans (le_abs_self _)
  have hJb : sqSum (M.J θ) ≤ |BJ| := ((le_abs_self _).trans (hBJ θ hθ)).trans (le_abs_self _)
  obtain ⟨Y, hY⟩ : ∃ Y, Y = M.Winv θ * M.T := ⟨_, rfl⟩
  have hE : M.J θ - Y = M.Winv θ * (M.W θ * M.J θ - M.T) := by
    rw [Matrix.mul_sub, hY, show M.Winv θ * (M.W θ * M.J θ) = M.J θ from ls_exact (hK θ hθ)]
  have hG : M.GA θ - M.GB θ = (M.J θ - Y).transpose * M.J θ + Y.transpose * (M.J θ - Y) := by
    rw [M.GB_eq θ (hK θ hθ), ← hY]
    unfold MetricModel.GA metricA
    rw [Matrix.transpose_sub, Matrix.sub_mul, Matrix.mul_sub]
    abel
  have hYb : sqSum Y ≤ |BL| * sqSum M.T := by
    rw [hY]
    exact (sqSum_mul_le _ _).trans (mul_le_mul_of_nonneg_right hLb hT0)
  have hEb : sqSum (M.J θ - Y) ≤ |BL| * (2 * B ^ 2 / M.ω * M.R θ) := by
    rw [hE]
    exact (sqSum_mul_le _ _).trans (mul_le_mul hLb h1 (sqSum_nonneg _) (abs_nonneg _))
  have h2 : sqSum (M.GA θ - M.GB θ) ≤ 2 * sqSum (M.J θ - Y) * (sqSum (M.J θ) + sqSum Y) := by
    rw [hG]
    refine (sqSum_add_le _ _).trans ?_
    have h3 := sqSum_mul_le (M.J θ - Y).transpose (M.J θ)
    have h4 := sqSum_mul_le Y.transpose (M.J θ - Y)
    rw [sqSum_transpose] at h3 h4
    linarith
  have h5 : 2 * sqSum (M.J θ - Y) * (sqSum (M.J θ) + sqSum Y) ≤
      2 * (|BL| * (2 * B ^ 2 / M.ω * M.R θ)) * (|BJ| + |BL| * sqSum M.T) :=
    mul_le_mul (by linarith) (add_le_add hJb hYb) (add_nonneg (sqSum_nonneg _) (sqSum_nonneg _))
      (by linarith [(sqSum_nonneg (M.J θ - Y)).trans hEb])
  calc sqSum (M.GA θ - M.GB θ) ≤ _ := h2.trans h5
    _ = c * M.R θ := by rw [hc]; ring
    _ ≤ (c + 1) * M.R θ := mul_le_mul_of_nonneg_right (by linarith) (M.R_nonneg θ)

omit [Nonempty A] in
theorem symVec_GA_cont : Continuous fun θ => symVec (M.GA θ) := by
  refine (PiLp.continuous_equiv_symm 2 _).comp (continuous_pi fun σ => ?_)
  induction σ using Sym2.ind with
  | h i k =>
    have h : ∀ i k, Continuous fun θ => M.GA θ i k := fun i k => by
      simp only [MetricModel.GA, metricA, Matrix.mul_apply, Matrix.transpose_apply]
      exact continuous_finset_sum _ fun a _ => (M.J_cont a i).mul (M.J_cont a k)
    exact ((h i k).add (h k i)).div_const 2

omit [Nonempty A] in
theorem symVec_GB_contOn {K : Set Θ} (hK : ∀ θ ∈ K, Function.Injective (M.W θ).mulVec) :
    ContinuousOn (fun θ => symVec (M.GB θ)) K := by
  refine (PiLp.continuous_equiv_symm 2 _).comp_continuousOn (continuousOn_pi.2 fun σ => ?_)
  induction σ using Sym2.ind with
  | h i k =>
    have h1 : ∀ i k, ContinuousOn (fun θ => (M.Winv θ * M.T) i k) K := fun i k => by
      simp only [Matrix.mul_apply]
      exact continuousOn_finset_sum _ fun a _ => (M.Winv_contOn hK i a).mul continuousOn_const
    have h2 : ∀ i k, ContinuousOn (fun θ => M.GB θ i k) K := fun i k => by
      refine ContinuousOn.congr (f := fun θ => ∑ a, (M.Winv θ * M.T) a i * (M.Winv θ * M.T) a k)
        (continuousOn_finset_sum _ fun a _ => (h1 a i).mul (h1 a k)) fun θ hθ => ?_
      show M.GB θ i k = _
      rw [M.GB_eq θ (hK θ hθ), Matrix.mul_apply]
      rfl
    exact ((h2 i k).add (h2 k i)).div_const 2

end MetricModel

/-! ### The Gaussian bound of the relative entropy -/

section Gauss
variable {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [MeasurableSpace S] [BorelSpace S]

/-- A probability law with a positive continuous density as a tilted Lebesgue measure. -/
theorem density_eq_tilted {g : S → ℝ} (hg0 : ∀ y, 0 < g y) (hg1 : ∫ y, g y = 1) :
    (volume.withDensity fun y => ENNReal.ofReal (g y)) =
      (volume : Measure S).tilted fun y => Real.log (g y) := by
  unfold Measure.tilted
  congr 1
  funext y
  simp only [Real.exp_log (hg0 _), hg1, div_one]

theorem density_integrable {g : S → ℝ} (hg1 : ∫ y, g y = 1) : Integrable g volume := by
  by_contra h
  rw [integral_undef h] at hg1
  exact zero_ne_one hg1

theorem density_probability {g : S → ℝ} (hg0 : ∀ y, 0 < g y) (hg1 : ∫ y, g y = 1) :
    IsProbabilityMeasure (volume.withDensity fun y : S => ENNReal.ofReal (g y)) := by
  rw [density_eq_tilted hg0 hg1]
  haveI : NeZero (volume : Measure S) := inferInstance
  refine isProbabilityMeasure_tilted ?_
  simp only [Real.exp_log (hg0 _)]
  exact density_integrable hg1

/-- The bound of the relative entropy with respect to `P_X ⊗ ν` through the mean squared distance. -/
theorem gaussian_kl_bound {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {X Y : Ω → S} (hX : AEMeasurable X P) (hY : AEMeasurable Y P) {B : ℝ}
    (hXB : ∀ᵐ ω ∂P, ‖X ω‖ ≤ B) (hYB : ∀ᵐ ω ∂P, ‖Y ω‖ ≤ B) {g : S → ℝ} (hg : Continuous g)
    (hg0 : ∀ y, 0 < g y) (hg1 : ∫ y, g y = 1) {M0 : ℝ} (hM0 : ∀ y, g y ≤ M0) {v : ℝ} (hv : 0 < v)
    (hfin : metricInfo P X Y (volume.withDensity fun y => ENNReal.ofReal (g y)) ≠ ⊤) :
    -((Module.finrank ℝ S : ℝ) / 2) * Real.log (2 * Real.pi * v) - (∫ ω, ‖X ω - Y ω‖ ^ 2 ∂P) / (2 * v) -
      Real.log M0 ≤ (metricInfo P X Y (volume.withDensity fun y => ENNReal.ofReal (g y))).toReal := by
  obtain ⟨ν, hν⟩ : ∃ ν : Measure S, ν = volume.withDensity fun y => ENNReal.ofReal (g y) := ⟨_, rfl⟩
  haveI : IsProbabilityMeasure ν := hν ▸ density_probability hg0 hg1
  haveI : IsProbabilityMeasure (P.map X) := isProbabilityMeasure_map hX
  have hXY : AEMeasurable (fun ω => (X ω, Y ω)) P := hX.prodMk hY
  haveI : IsProbabilityMeasure (P.map fun ω => (X ω, Y ω)) := isProbabilityMeasure_map hXY
  rw [← hν] at hfin ⊢
  unfold metricInfo at hfin ⊢
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = P.map fun ω => (X ω, Y ω) := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m, m = (P.map X).prod ν := ⟨_, rfl⟩
  haveI : IsProbabilityMeasure ρ := hρ ▸ inferInstance
  haveI : IsProbabilityMeasure m := hm ▸ inferInstance
  rw [← hρ, ← hm] at hfin ⊢
  obtain ⟨hac, hint⟩ := klDiv_ne_top_iff.1 hfin
  let b : ℝ := 1 / (2 * v)
  have hb : 0 < b := by positivity
  let f : S × S → ℝ := fun q => -b * ‖q.2 - q.1‖ ^ 2 - Real.log (g q.2)
  have hlog : Continuous fun y => Real.log (g y) := hg.log fun y => (hg0 y).ne'
  have hf : Continuous f := (continuous_const.mul ((continuous_snd.sub continuous_fst).norm.pow 2)).sub
    (hlog.comp continuous_snd)
  -- the integral of `exp f` with respect to the reference law
  have hgauss : ∀ x : S, ∫ y, Real.exp (-b * ‖y - x‖ ^ 2) = (Real.pi / b) ^ (Module.finrank ℝ S / 2 : ℝ) :=
    fun x => (integral_sub_right_eq_self (fun y : S => Real.exp (-b * ‖y‖ ^ 2)) x).trans
      (GaussianFourier.integral_rexp_neg_mul_sq_norm hb)
  have hG0 : 0 < (Real.pi / b) ^ (Module.finrank ℝ S / 2 : ℝ) := Real.rpow_pos_of_pos (by positivity) _
  have hgaussI : ∀ x : S, Integrable (fun y => Real.exp (-b * ‖y - x‖ ^ 2)) volume := by
    intro x
    by_contra h
    have := hgauss x
    rw [integral_undef h] at this
    exact hG0.ne this
  have hmeas : Measurable fun y => ENNReal.ofReal (g y) := hg.measurable.ennreal_ofReal
  have hlt : ∀ᵐ y ∂(volume : Measure S), ENNReal.ofReal (g y) < ⊤ :=
    Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have hsec : ∀ x y : S, (ENNReal.ofReal (g y)).toReal • Real.exp (f (x, y)) =
      Real.exp (-b * ‖y - x‖ ^ 2) := by
    intro x y
    show _ • Real.exp (-b * ‖y - x‖ ^ 2 - Real.log (g y)) = _
    rw [ENNReal.toReal_ofReal (hg0 y).le, smul_eq_mul, Real.exp_sub, Real.exp_log (hg0 y),
      mul_div_cancel₀ _ (hg0 y).ne']
  have hsecI : ∀ x, Integrable (fun y => Real.exp (f (x, y))) ν := by
    intro x
    rw [hν, integrable_withDensity_iff_integrable_smul' hmeas hlt]
    simp only [hsec]
    exact hgaussI x
  have hsecV : ∀ x, ∫ y, Real.exp (f (x, y)) ∂ν = (Real.pi / b) ^ (Module.finrank ℝ S / 2 : ℝ) := by
    intro x
    rw [hν, integral_withDensity_eq_integral_toReal_smul hmeas hlt]
    simp only [hsec]
    exact hgauss x
  have hexpI : Integrable (fun q => Real.exp (f q)) m := by
    have hsm : AEStronglyMeasurable (fun q => Real.exp (f q)) ((P.map X).prod ν) :=
      (Real.continuous_exp.comp hf).aestronglyMeasurable
    rw [hm]
    refine (integrable_prod_iff hsm).2 ⟨Filter.Eventually.of_forall hsecI, ?_⟩
    simp only [Real.norm_eq_abs, Real.abs_exp, hsecV]
    exact integrable_const _
  have hexpV : ∫ q, Real.exp (f q) ∂m = (Real.pi / b) ^ (Module.finrank ℝ S / 2 : ℝ) := by
    have h1 := hexpI
    rw [hm] at h1 ⊢
    rw [integral_prod _ h1]
    simp [hsecV]
  -- the function `f` is bounded on the support of the joint law
  obtain ⟨Bf, hBf⟩ := ((isCompact_closedBall (0 : S) B).prod
    (isCompact_closedBall (0 : S) B)).exists_bound_of_continuousOn hf.continuousOn
  have hfb : ∀ᵐ ω ∂P, ‖f (X ω, Y ω)‖ ≤ Bf := by
    filter_upwards [hXB, hYB] with ω h1 h2
    exact hBf _ ⟨mem_closedBall_zero_iff.2 h1, mem_closedBall_zero_iff.2 h2⟩
  have hfP : Integrable (fun ω => f (X ω, Y ω)) P :=
    (integrable_const Bf).mono' (hf.measurable.comp_aemeasurable hXY).aestronglyMeasurable hfb
  have hfρ : Integrable f ρ := by
    rw [hρ]
    exact (integrable_map_measure hf.aestronglyMeasurable hXY).2 hfP
  have h1 := integral_llr_tilted_right hac hfρ hexpI hint
  haveI : IsProbabilityMeasure (m.tilted f) := isProbabilityMeasure_tilted hexpI
  have h2 := integral_llr_add_sub_measure_univ_nonneg (hac.trans (absolutelyContinuous_tilted hexpI))
    (integrable_llr_tilted_right hac hfρ hint hexpI)
  simp only [measureReal_univ_eq_one, add_sub_cancel_right] at h2
  rw [h1, hexpV, Real.log_rpow (by positivity)] at h2
  have h3 : (klDiv ρ m).toReal = ∫ q, llr ρ m q ∂ρ :=
    toReal_klDiv_of_measure_eq hac (by rw [measure_univ, measure_univ])
  have h4 : ∫ q, f q ∂ρ = ∫ ω, f (X ω, Y ω) ∂P := by
    rw [hρ]
    exact integral_map hXY hf.aestronglyMeasurable
  have hdI : Integrable (fun ω => ‖X ω - Y ω‖ ^ 2) P := by
    refine (integrable_const ((B + B) ^ 2)).mono' ((hX.sub hY).norm.pow_const 2).aestronglyMeasurable ?_
    filter_upwards [hXB, hYB] with ω h1 h2
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans (add_le_add h1 h2)) 2
  have h5 : -((∫ ω, ‖X ω - Y ω‖ ^ 2 ∂P) / (2 * v)) - Real.log M0 ≤ ∫ ω, f (X ω, Y ω) ∂P := by
    have h6 : ∫ ω, (-b * ‖X ω - Y ω‖ ^ 2 - Real.log M0) ∂P =
        -((∫ ω, ‖X ω - Y ω‖ ^ 2 ∂P) / (2 * v)) - Real.log M0 := by
      rw [integral_sub (hdI.const_mul _) (integrable_const _), integral_const_mul]
      simp [b]
      ring
    rw [← h6]
    refine integral_mono ((hdI.const_mul _).sub (integrable_const _)) hfP fun ω => ?_
    show -b * ‖X ω - Y ω‖ ^ 2 - Real.log M0 ≤ -b * ‖Y ω - X ω‖ ^ 2 - Real.log (g (Y ω))
    rw [norm_sub_rev (X ω)]
    exact sub_le_sub_left (Real.log_le_log (hg0 _) (hM0 _)) _
  have h7 : Real.pi / b = 2 * Real.pi * v := by
    simp only [b]
    field_simp
    ring
  rw [h7] at h2
  rw [h3]
  rw [h4] at h2
  linarith

/-- If the two variables coincide almost surely, the relative entropy is infinite. -/
theorem metricInfo_top [Nontrivial S] {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {X Y : Ω → S} (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    (h : ∀ᵐ ω ∂P, X ω = Y ω) (ν : Measure S) [IsProbabilityMeasure ν] (hν : ν ≪ volume) :
    metricInfo P X Y ν = ⊤ := by
  refine klDiv_of_not_ac fun hac => ?_
  have hD : MeasurableSet (Set.diagonal S) := isClosed_diagonal.measurableSet
  have h1 : ((P.map X).prod ν) (Set.diagonal S) = 0 := by
    rw [Measure.prod_apply hD]
    refine (lintegral_congr fun x => ?_).trans lintegral_zero
    have e : Prod.mk x ⁻¹' Set.diagonal S = {x} := by
      ext y
      simp [eq_comm]
    rw [e]
    exact hν (measure_singleton x)
  have h2 := hac h1
  rw [Measure.map_apply_of_aemeasurable (hX.prodMk hY) hD] at h2
  have h3 : P ((fun ω => (X ω, Y ω)) ⁻¹' Set.diagonal S) = 1 := by
    rw [prob_compl_eq_zero_iff₀ ((hX.prodMk hY).nullMeasurable hD) |>.symm]
    exact h
  rw [h2] at h3
  exact zero_ne_one h3

/-- The relative entropy with respect to a law with a positive density through the differential entropy. -/
theorem kl_density_le {μ : Measure S} [IsProbabilityMeasure μ] {g : S → ℝ} (hg : Continuous g)
    (hg0 : ∀ y, 0 < g y) (hg1 : ∫ y, g y = 1) {Bg : ℝ} (hb : ∀ᵐ y ∂μ, |Real.log (g y)| ≤ Bg)
    (hac : μ ≪ volume) (hint : Integrable (llr μ volume) μ) :
    klDiv μ (volume.withDensity fun y => ENNReal.ofReal (g y)) ≠ ⊤ ∧
      (klDiv μ (volume.withDensity fun y => ENNReal.ofReal (g y))).toReal ≤ -diffEntropy μ + Bg := by
  have hlog : Continuous fun y => Real.log (g y) := hg.log fun y => (hg0 y).ne'
  have hfI : Integrable (fun y => Real.log (g y)) μ :=
    (integrable_const Bg).mono' hlog.aestronglyMeasurable hb
  have hexp : Integrable (fun y => Real.exp (Real.log (g y))) (volume : Measure S) := by
    simp only [Real.exp_log (hg0 _)]
    exact density_integrable hg1
  haveI := density_probability hg0 hg1
  rw [density_eq_tilted hg0 hg1] at *
  have h1 := hac.trans (absolutelyContinuous_tilted hexp)
  refine ⟨klDiv_ne_top_iff.2 ⟨h1, integrable_llr_tilted_right hac hfI hint hexp⟩, ?_⟩
  rw [toReal_klDiv_of_measure_eq h1 (by rw [measure_univ, measure_univ]),
    integral_llr_tilted_right hac hfI hexp hint]
  simp only [Real.exp_log (hg0 _), hg1, Real.log_one, add_zero]
  have h2 : diffEntropy μ = -∫ y, llr μ volume y ∂μ := by
    unfold diffEntropy
    rw [integral_neg]
    rfl
  have h3 : -Bg ≤ ∫ y, Real.log (g y) ∂μ := by
    have h4 : ∫ _y, -Bg ∂μ ≤ ∫ y, Real.log (g y) ∂μ :=
      integral_mono_ae (integrable_const _) hfI (hb.mono fun y hy => (abs_le.1 hy).1)
    simpa using h4
  rw [h2]
  linarith

end Gauss

/-- Measurability of a function continuous on a set that contains the variable almost surely. -/
theorem aemeasurable_of_contOn {Ω Θ S : Type*} [MeasurableSpace Ω] [TopologicalSpace Θ]
    [MeasurableSpace Θ] [OpensMeasurableSpace Θ] [TopologicalSpace S] [MeasurableSpace S] [BorelSpace S]
    {P : Measure Ω} {θ : Ω → Θ} (hθ : AEMeasurable θ P) {K : Set Θ} (hKm : MeasurableSet K)
    (hK : ∀ᵐ ω ∂P, θ ω ∈ K) {F : Θ → S} (hF : ContinuousOn F K) : AEMeasurable (fun ω => F (θ ω)) P := by
  have h1 : AEMeasurable F ((P.map θ).restrict K) := hF.aemeasurable hKm
  have h2 : (P.map θ).restrict K = P.map θ :=
    Measure.restrict_eq_self_of_ae_mem ((ae_map_iff hθ hKm).2 hK)
  rw [h2] at h1
  exact h1.comp_aemeasurable hθ

end
end LTIntRelease.LTInt.Ch5
