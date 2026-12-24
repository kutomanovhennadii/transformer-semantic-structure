/- Auxiliary lemmas for the proof of Proposition 654 of Section 6.8 of the paper: the projection onto the full
space `U`, comparisons of the responses to two records and to two residuals. They are not statements of the
paper. -/
import LTIntRelease.Chapter06.Section08.Lemmas.Price
import LTIntRelease.Chapter06.Section07.Lemmas.Transport

namespace LTIntRelease.LTInt.Ch6
open Finset
noncomputable section
universe u v w

namespace Contrasts
variable {X C S₀ : Type u} [Fintype X] [Fintype C] [Fintype S₀] (D : Contrasts X C S₀)

/-- For `H = U` the projection onto `H` is `P_U`. -/
theorem proj_full {M : Type*} [AddCommGroup M] [Module ℝ M] {r : ℕ} (H : SemanticSpace D.μ D.S r)
    (hF : H.Full) (g : X → M) (x : X) : H.proj g x = D.PU g x := by
  classical
  rw [D.proj_kernel H, D.PU_eq]
  refine sum_congr rfl fun y _ => ?_
  have h1 : ∑ j, H.h j x * (D.μ y * H.h j y) = D.kU x y := by
    have h2 : ∑ j, H.h j x * (D.μ y * H.h j y) = D.μ y * H.kernel x y := by
      unfold SemanticSpace.kernel
      rw [mul_sum]
      exact sum_congr rfl fun j _ => by ring
    rw [h2, price_kernel_full D.μ_pos D.μ_sum H hF]
    unfold kU aC
    by_cases h : D.S x = D.S y
    · rw [if_pos h, if_pos h.symm]
      show _ = (valueMass D.μ D.S (D.S x))⁻¹ * D.μ y - D.μ y
      ring
    · rw [if_neg h, if_neg fun h' => h h'.symm]
      ring
  rw [h1]

/-- For `H = U` the projection `Q_H` is `Q`. -/
theorem HQ_full {M : Type*} [AddCommGroup M] [Module ℝ M] {r : ℕ} (H : SemanticSpace D.μ D.S r)
    (hF : H.Full) (T : X → C → M) : H.Q D.ν T = D.Q T := by
  funext x c
  rw [HQ_PC, Q_PC]
  exact congrArg (fun h : C → M => D.PC h c) (funext fun c => D.proj_full H hF _ x)

section Norms
variable {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem tnorm_Q_le_U (Z : X → C → E) : D.tnorm (D.Q Z) ≤ D.tnorm (D.project .U Z) := by
  have h1 : D.Q Z = D.project .C (D.project .U Z) := by
    funext x c
    exact D.Q_PC Z x c
  rw [h1]
  exact D.tnorm_projectC_le _

/-- The norm of a mean response is at most the root mean square of the norms. -/
theorem cnorm_mean_sq_le (f : X → C → E) :
    D.cnorm (fun c => D.mean fun y => f y c) ^ 2 ≤ ∑ y, D.μ y * D.cnorm (f y) ^ 2 := by
  simp only [cnorm_sq, mul_sum]
  rw [sum_comm]
  refine sum_le_sum fun c _ => ?_
  have h1 := weighted_sum_sq_le univ D.μ (fun y _ => (D.μ_pos y).le) fun y => f y c
  rw [D.μ_sum, one_mul] at h1
  have h2 := mul_le_mul_of_nonneg_left h1 (D.ν_pos c).le
  rw [mul_sum] at h2
  refine h2.trans (le_of_eq (sum_congr rfl fun y _ => ?_))
  ring

/-- The variance over the classes through the differences of independent pairs of rows. -/
theorem tnorm_U_pair (h : S₀ → C → E) : 2 * D.tnorm (D.project .U fun x => h (D.S x)) ^ 2 =
    ∑ x, ∑ x', D.μ x * D.μ x' * D.cnorm (fun c => h (D.S x) c - h (D.S x') c) ^ 2 := by
  have h1 : ∀ x c, D.project .U (fun x => h (D.S x)) x c =
      h (D.S x) c - D.mean fun y => h (D.S y) c := by
    intro x c
    show D.PU (fun y => h (D.S y) c) x = _
    rw [PU, D.classMean_class (fun s => h s c)]
  have h2 : ∀ c, ∑ x, ∑ x', D.μ x * D.μ x' * ‖h (D.S x) c - h (D.S x') c‖ ^ 2 =
      2 * ∑ x, D.μ x * ‖D.project .U (fun x => h (D.S x)) x c‖ ^ 2 := by
    intro c
    obtain ⟨m, hm⟩ : ∃ m, m = D.mean fun y => h (D.S y) c := ⟨_, rfl⟩
    have h3 : ∑ x, D.μ x • (h (D.S x) c - m) = 0 := by
      simp only [smul_sub, sum_sub_distrib]
      rw [← sum_smul, D.μ_sum, one_smul, hm]
      exact sub_self _
    have h4 := joint_gap_pair_mu D.μ_sum (fun x => h (D.S x) c - m) h3
    simp only [sub_sub_sub_cancel_right] at h4
    rw [h4]
    congr 1
    refine sum_congr rfl fun x _ => ?_
    rw [h1, hm]
  have h5 : ∑ x, ∑ x', D.μ x * D.μ x' * D.cnorm (fun c => h (D.S x) c - h (D.S x') c) ^ 2 =
      ∑ c, D.ν c * ∑ x, ∑ x', D.μ x * D.μ x' * ‖h (D.S x) c - h (D.S x') c‖ ^ 2 := by
    simp only [cnorm_sq, mul_sum]
    refine Eq.trans (sum_congr rfl fun x _ => sum_comm) (sum_comm.trans ?_)
    exact sum_congr rfl fun c _ => sum_congr rfl fun x _ => sum_congr rfl fun x' _ => by ring
  rw [h5, sum_congr rfl fun c _ => by rw [h2 c], tnorm_sq, sum_comm, mul_sum]
  refine sum_congr rfl fun c _ => ?_
  rw [mul_left_comm]
  refine congrArg (fun r => 2 * r) ?_
  rw [mul_sum]
  exact sum_congr rfl fun x _ => by ring

end Norms
end Contrasts

section Ports
variable {X : Type u} [Fintype X] {C : Type u} [Fintype C] {I : Type u} [Fintype I]
  {K : I → Type v} [∀ i, NormedAddCommGroup (K i)] [∀ i, InnerProductSpace ℝ (K i)]
  {W : Type w} [NormedAddCommGroup W] [InnerProductSpace ℝ W] (T : PortPrice X C I K W)
  [Fintype T.Label] (hS : Function.Surjective T.S) (hn : 2 ≤ Fintype.card T.Label) (hF : T.H.Full)

include hF in
/-- For `H = U` the record of the own class is the natural record. -/
theorem ports_records (x : X) : T.recordOf hS hn (some (T.S x)) = T.records x :=
  funext fun i => ((T.contrasts hS hn).proj_full T.H hF (T.Z i) x).symm

include hF in
theorem ports_record_natural (t : Option T.Label) (i : I) :
    T.recordOf hS hn t i = 0 ∨ ∃ x, T.recordOf hS hn t i = T.J i x := by
  cases t with
  | none => exact Or.inl rfl
  | some s =>
    obtain ⟨x, rfl⟩ := hS s
    exact Or.inr ⟨x, congrFun (ports_records T hS hn hF x) i⟩

include hF in
theorem ports_natural : (T.contrasts hS hn).natural (T.response hS hn T.G) = T.Y := by
  funext x c
  show T.G (T.recordOf hS hn (some (T.S x))) (T.residuals x) c = T.G (T.records x) (T.residuals x) c
  rw [ports_records T hS hn hF]

include hF in
/-- `ρ_Y(t) ≤ α B`. -/
theorem ports_rho_le (hT : T.Independent) (t : Option T.Label) :
    (T.contrasts hS hn).rho (T.response hS hn T.G) t ≤ T.H.α * T.B := by
  have h1 := price_fixed_record T hT (T.recordOf hS hn t) (ports_record_natural T hS hn hF t)
  have h2 : T.H.Q T.ν (T.response hS hn T.G t) =
      (T.contrasts hS hn).Q (T.response hS hn T.G t) := (T.contrasts hS hn).HQ_full T.H hF _
  show tableNorm T.μ T.ν ((T.contrasts hS hn).Q (T.response hS hn T.G t)) ≤ _
  rw [← h2]
  exact h1

include hF in
/-- `ρ̂_Y ≤ α √(n - 1) B`. -/
theorem ports_rhoHat_le (hT : T.Independent) : (T.contrasts hS hn).rhoHat (T.response hS hn T.G) ≤
    T.H.α * Real.sqrt (Fintype.card T.Label - 1) * T.B := by
  obtain ⟨D, hD⟩ : ∃ D, D = T.contrasts hS hn := ⟨_, rfl⟩
  have h0 := ports_rho_le T hS hn hF hT
  rw [← hD] at h0 ⊢
  have hα := (alpha_lt_one T.H).1
  have hB := price_B_nonneg T
  have hcard : (0 : ℝ) ≤ Fintype.card T.Label - 1 := by
    have h1 : ((2 : ℕ) : ℝ) ≤ Fintype.card T.Label := Nat.cast_le.2 hn
    push_cast at h1
    linarith
  have hsum : ∑ s, (1 - D.mass s) = Fintype.card T.Label - 1 := by
    rw [sum_sub_distrib, D.mass_sum, sum_const, card_univ, nsmul_eq_mul, mul_one]
  refine price_le_of_sq_le (mul_nonneg (mul_nonneg hα (Real.sqrt_nonneg _)) hB) ?_
  unfold Contrasts.rhoHat
  rw [Real.sq_sqrt (sum_nonneg fun s _ => mul_nonneg (sub_nonneg.2 (D.mass_le_one s)) (sq_nonneg _))]
  calc ∑ s, (1 - D.mass s) * D.rho (T.response hS hn T.G) (some s) ^ 2
      ≤ ∑ s, (1 - D.mass s) * (T.H.α * T.B) ^ 2 := sum_le_sum fun s _ =>
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (D.rho_nonneg _ _) (h0 (some s)) 2)
          (sub_nonneg.2 (D.mass_le_one s))
    _ = (T.H.α * Real.sqrt (Fintype.card T.Label - 1) * T.B) ^ 2 := by
        rw [← sum_mul, hsum, mul_pow, mul_pow, mul_pow, Real.sq_sqrt hcard]
        ring

include hF in
/-- `‖Q Y - Q 𝒱̃_Y‖ ≤ 2 B`: the comparison of a recipient with an independent recipient for the same record. -/
theorem ports_value_error (hT : T.Independent) :
    (T.contrasts hS hn).tnorm ((T.contrasts hS hn).Q ((T.contrasts hS hn).natural (T.response hS hn T.G)) -
      (T.contrasts hS hn).Q ((T.contrasts hS hn).valueTable (T.response hS hn T.G))) ≤ 2 * T.B := by
  classical
  obtain ⟨V, hV⟩ : ∃ V, V = T.response hS hn T.G := ⟨_, rfl⟩
  have hrow : ∀ x y, V (some (T.S x)) y = T.G (T.records x) (T.residuals y) := fun x y => by
    rw [hV]
    show T.G (T.recordOf hS hn (some (T.S x))) (T.residuals y) = _
    rw [ports_records T hS hn hF]
  rw [← hV]
  obtain ⟨D, hD⟩ : ∃ D, D = T.contrasts hS hn := ⟨_, rfl⟩
  have hB := price_B_nonneg T
  have h1 : (T.contrasts hS hn).Q ((T.contrasts hS hn).natural V) -
      (T.contrasts hS hn).Q ((T.contrasts hS hn).valueTable V) =
      (T.contrasts hS hn).Q ((T.contrasts hS hn).natural V - (T.contrasts hS hn).valueTable V) :=
    ((T.contrasts hS hn).project_sub .Q _ _).symm
  rw [h1]
  refine ((T.contrasts hS hn).tnorm_Q_le _).trans (price_le_of_sq_le (by linarith) ?_)
  rw [(T.contrasts hS hn).tnorm_sq_rows]
  have h2 : ∀ x, (T.contrasts hS hn).cnorm
      (((T.contrasts hS hn).natural V - (T.contrasts hS hn).valueTable V) x) ^ 2 ≤
      ∑ y, T.μ y * T.ctxNorm (T.G (T.records x) (T.residuals x) - T.G (T.records x) (T.residuals y)) ^ 2 := by
    intro x
    have h3 : ((T.contrasts hS hn).natural V - (T.contrasts hS hn).valueTable V) x =
        fun c => (T.contrasts hS hn).mean fun y =>
          (T.G (T.records x) (T.residuals x) - T.G (T.records x) (T.residuals y)) c := by
      funext c
      have h4 := (T.contrasts hS hn).mean_sub (fun _ => T.G (T.records x) (T.residuals x) c)
        fun y => T.G (T.records x) (T.residuals y) c
      rw [(T.contrasts hS hn).mean_const] at h4
      refine Eq.trans ?_ h4.symm
      show V (some (T.S x)) x c - (T.contrasts hS hn).mean (fun y => V (some (T.S x)) y c) = _
      simp only [hrow]
    rw [h3]
    exact (T.contrasts hS hn).cnorm_mean_sq_le fun y =>
      T.G (T.records x) (T.residuals x) - T.G (T.records x) (T.residuals y)
  have h5 := price_pair_sq T.μ (fun x => (T.μ_pos x).le) T.μ_sum T.LR T.LR_nonneg T.R
    (price_R_center T.toPortState)
    (fun x y => T.ctxNorm (T.G (T.records x) (T.residuals x) - T.G (T.records x) (T.residuals y)))
    (fun x y => Real.sqrt_nonneg _) fun x y =>
      price_residual_telescope T (T.records x) (T.residuals x) (T.residuals y) fun s =>
        price_mix_res T hT (T.records x) (fun i => Or.inr ⟨x, rfl⟩) (T.residuals x) (T.residuals y)
          (fun i => ⟨x, rfl⟩) (fun i => ⟨y, rfl⟩) s
  have h6 : ∑ x, T.μ x * (T.contrasts hS hn).cnorm
      (((T.contrasts hS hn).natural V - (T.contrasts hS hn).valueTable V) x) ^ 2 ≤ 2 * T.B ^ 2 := by
    refine le_trans (sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h2 x) (T.μ_pos x).le) ?_
    refine le_trans (le_of_eq ?_) h5
    refine sum_congr rfl fun x _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun y _ => (mul_assoc _ _ _).symm
  refine le_trans h6 ?_
  nlinarith [sq_nonneg T.B]

include hF in
/-- `a_Y^val ≤ b`: the comparison of the responses to two records for common recipients. -/
theorem ports_value_size (hT : T.Independent) :
    (T.contrasts hS hn).valueSize (T.response hS hn T.G) ≤ T.b := by
  classical
  obtain ⟨V, hV⟩ : ∃ V, V = T.response hS hn T.G := ⟨_, rfl⟩
  have hrow : ∀ x y, V (some (T.S x)) y = T.G (T.records x) (T.residuals y) := fun x y => by
    rw [hV]
    show T.G (T.recordOf hS hn (some (T.S x))) (T.residuals y) = _
    rw [ports_records T hS hn hF]
  rw [← hV]
  have hb0 : 0 ≤ T.b := sum_nonneg fun i _ => mul_nonneg (T.LJ_nonneg i) (Real.sqrt_nonneg _)
  refine ((T.contrasts hS hn).tnorm_Q_le_U _).trans (price_le_of_sq_le hb0 ?_)
  have h1 := (T.contrasts hS hn).tnorm_U_pair fun s => (T.contrasts hS hn).valueResponse V (some s)
  have h2 : ∀ x x', (T.contrasts hS hn).cnorm (fun c => (T.contrasts hS hn).valueResponse V (some (T.S x)) c -
      (T.contrasts hS hn).valueResponse V (some (T.S x')) c) ≤ ∑ i, T.LJ i * ‖T.J i x - T.J i x'‖ := by
    intro x x'
    have hK0 : 0 ≤ ∑ i, T.LJ i * ‖T.J i x - T.J i x'‖ :=
      sum_nonneg fun i _ => mul_nonneg (T.LJ_nonneg i) (norm_nonneg _)
    refine price_le_of_sq_le hK0 ?_
    have h3 : (fun c => (T.contrasts hS hn).valueResponse V (some (T.S x)) c -
        (T.contrasts hS hn).valueResponse V (some (T.S x')) c) =
        fun c => (T.contrasts hS hn).mean fun y =>
          (T.G (T.records x) (T.residuals y) - T.G (T.records x') (T.residuals y)) c := by
      funext c
      refine Eq.trans ?_ ((T.contrasts hS hn).mean_sub (fun y => T.G (T.records x) (T.residuals y) c)
        fun y => T.G (T.records x') (T.residuals y) c).symm
      show (T.contrasts hS hn).mean (fun y => V (some (T.S x)) y c) -
        (T.contrasts hS hn).mean (fun y => V (some (T.S x')) y c) = _
      simp only [hrow]
    rw [h3]
    refine ((T.contrasts hS hn).cnorm_mean_sq_le fun y =>
      T.G (T.records x) (T.residuals y) - T.G (T.records x') (T.residuals y)).trans ?_
    calc ∑ y, T.μ y * T.ctxNorm (T.G (T.records x) (T.residuals y) - T.G (T.records x') (T.residuals y)) ^ 2
        ≤ ∑ y, T.μ y * (∑ i, T.LJ i * ‖T.J i x - T.J i x'‖) ^ 2 := by
          refine sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.sqrt_nonneg _) ?_ 2)
            (T.μ_pos y).le
          exact price_record_telescope T (T.residuals y) (T.records x) (T.records x') fun s =>
            price_mix_rec T hT (T.residuals y) (fun i => ⟨y, rfl⟩) (T.records x) (T.records x')
              (fun i => Or.inr ⟨x, rfl⟩) (fun i => Or.inr ⟨x', rfl⟩) s
      _ = _ := by rw [← sum_mul, T.μ_sum, one_mul]
  have h4 := price_pair_sq T.μ (fun x => (T.μ_pos x).le) T.μ_sum T.LJ T.LJ_nonneg T.J
    (fun i => joint_gap_center_proj T.H (T.Z i))
    (fun x x' => (T.contrasts hS hn).cnorm (fun c => (T.contrasts hS hn).valueResponse V (some (T.S x)) c -
      (T.contrasts hS hn).valueResponse V (some (T.S x')) c)) (fun x y => Real.sqrt_nonneg _) h2
  have h5 : 2 * (T.contrasts hS hn).tnorm ((T.contrasts hS hn).project .U
      ((T.contrasts hS hn).valueTable V)) ^ 2 ≤ 2 * T.b ^ 2 := h1.trans_le h4
  linarith

end Ports
end
end LTIntRelease.LTInt.Ch6
