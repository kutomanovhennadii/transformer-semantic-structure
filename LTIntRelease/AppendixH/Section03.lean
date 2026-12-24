/- Section H.3 (Conditional quantitative estimate): Propositions 849, 850. -/
import LTIntRelease.AppendixH.Section03.Lemmas

namespace LTIntRelease.LTInt.AppH
open Finset Ch6
noncomputable section
universe u v w

/-! ### Proposition 849. Differences of normalized reads through moments -/

/-- Proposition 849 (Differences of normalized reads through moments). `ks`, `vs` are the unchanged suffix keys and
values; the norm of a tensor is the norm of its multilinear form, the smallest one for which the contraction with
`q^{⊗ j}` is bounded by the product of norms. -/
theorem differences_of_normalized_reads {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {n p : ℕ} (hn : 0 < n) {k k' : Fin n → K} {v v' : Fin n → E}
    (ks : Fin p → K) (vs : Fin p → E) {Q₀ K₀ V Vall : ℝ} (hQ₀ : 0 ≤ Q₀) (hk : ∀ i, ‖k i‖ ≤ K₀)
    (hk' : ∀ i, ‖k' i‖ ≤ K₀) (hv : ∀ i, ‖v i‖ ≤ V) (hv' : ∀ i, ‖v' i‖ ≤ V)
    (hall : (∀ i, ‖v i‖ ≤ Vall) ∧ (∀ i, ‖v' i‖ ≤ Vall) ∧ ∀ i, ‖vs i‖ ≤ Vall) {q : K} (hq : ‖q‖ ≤ Q₀) (m : ℕ) :
    |cacheD (cacheMeasure k) q / n - cacheD (cacheMeasure k') q / n| ≤ scalarBound k k' Q₀ (Q₀ * K₀) m ∧
    ‖(n : ℝ)⁻¹ • cacheN (valueMeasure k v) q - (n : ℝ)⁻¹ • cacheN (valueMeasure k' v') q‖ ≤
      vectorBound k k' v v' Q₀ V (Q₀ * K₀) m ∧
    ‖cacheAnswer (cacheD (cacheMeasure k) q) (cacheD (cacheMeasure ks) q) (cacheN (valueMeasure k v) q)
        (cacheN (valueMeasure ks vs) q) -
      cacheAnswer (cacheD (cacheMeasure k') q) (cacheD (cacheMeasure ks) q) (cacheN (valueMeasure k' v') q)
        (cacheN (valueMeasure ks vs) q)‖ ≤
      Real.exp (Q₀ * K₀) * (vectorBound k k' v v' Q₀ V (Q₀ * K₀) m + Vall * scalarBound k k' Q₀ (Q₀ * K₀) m) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hU : |cacheD (cacheMeasure k) q / n - cacheD (cacheMeasure k') q / n| ≤ scalarBound k k' Q₀ (Q₀ * K₀) m := by
    have h1 := numerator_difference (E := ℝ) hn (v := fun _ => 1) (v' := fun _ => 1) (V := 1) hQ₀ hk hk'
      (fun _ => (norm_one (α := ℝ)).le) (fun _ => (norm_one (α := ℝ)).le) hq m
    unfold vectorBound at h1
    simp only [vectorMoment_one, mul_one] at h1
    rw [div_eq_inv_mul, div_eq_inv_mul]
    exact h1
  have hW := numerator_difference hn hQ₀ hk hk' hv hv' hq m
  refine ⟨hU, hW, ?_⟩
  have hDs : 0 ≤ cacheD (cacheMeasure ks) q := by
    rw [cacheD_eq]
    exact sum_nonneg fun i _ => (Real.exp_pos _).le
  have hD : ∀ (l : Fin n → K), 0 < cacheD (cacheMeasure l) q := fun l => by
    rw [cacheD_eq]
    exact sum_pos (fun i _ => Real.exp_pos _) ⟨⟨0, hn⟩, mem_univ _⟩
  have hd : Real.exp (-(Q₀ * K₀)) ≤ (cacheD (cacheMeasure k) q + cacheD (cacheMeasure ks) q) / n := by
    rw [le_div_iff₀ hn']
    have h1 : ∑ _i : Fin n, Real.exp (-(Q₀ * K₀)) ≤ cacheD (cacheMeasure k) q := by
      rw [cacheD_eq]
      refine sum_le_sum fun i _ => Real.exp_le_exp.2 ?_
      exact neg_le_of_abs_le ((abs_real_inner_le_norm _ _).trans (mul_le_mul hq (hk i) (norm_nonneg _) hQ₀))
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm] at h1
    linarith
  have hans : ∀ (l : Fin n → K) (x : Fin n → E),
      ((cacheD (cacheMeasure l) q + cacheD (cacheMeasure ks) q) / n) •
        cacheAnswer (cacheD (cacheMeasure l) q) (cacheD (cacheMeasure ks) q) (cacheN (valueMeasure l x) q)
          (cacheN (valueMeasure ks vs) q) =
      (n : ℝ)⁻¹ • (cacheN (valueMeasure l x) q + cacheN (valueMeasure ks vs) q) := by
    intro l x
    have h1 : cacheD (cacheMeasure l) q + cacheD (cacheMeasure ks) q ≠ 0 := (add_pos_of_pos_of_nonneg (hD l) hDs).ne'
    unfold cacheAnswer
    rw [smul_smul, div_mul_eq_mul_div, mul_inv_cancel₀ h1, one_div]
  refine P06.normalized_difference_bound _ _ _ _ _ _ _ _ _ _ hd (hans k v) (hans k' v') ?_ ?_ ?_
  · rw [← sub_div, add_sub_add_right_eq_sub, sub_div]
    exact hU
  · rw [← smul_sub, add_sub_add_right_eq_sub, smul_sub]
    exact hW
  · have hpos : 0 < cacheD (cacheMeasure k') q + cacheD (cacheMeasure ks) q := add_pos_of_pos_of_nonneg (hD k') hDs
    unfold cacheAnswer
    rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hpos, inv_mul_le_iff₀ hpos, cacheN_eq, cacheN_eq, cacheD_eq,
      cacheD_eq, add_mul, sum_mul, sum_mul]
    have hterm : ∀ {l : ℕ} (κ : Fin l → K) (x : Fin l → E), (∀ i, ‖x i‖ ≤ Vall) →
        ‖∑ i, Real.exp (inner (𝕜 := ℝ) q (κ i)) • x i‖ ≤ ∑ i, Real.exp (inner (𝕜 := ℝ) q (κ i)) * Vall := by
      intro l κ x hx
      refine norm_sum_le_of_le _ fun i _ => ?_
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul_of_nonneg_left (hx i) (Real.exp_pos _).le
    exact (norm_add_le _ _).trans (add_le_add (hterm k' v' hall.2.1) (hterm ks vs hall.2.2))

/-! ### Proposition 850. Transfer of the estimate to the contrast -/

/-- Proposition 850 (Transfer of the estimate to the contrast). `R x` is the removed cache of all layers on the input
`x`, `F c` the answer in the context `c`. The answer after a change of the cache of the layer `l` in a mixed state `z`
is `rest l c z (O l (read l c z ·))`, where `read` is the normalized read of the layer with the inputs of the state
`z`, `O l` is the output block and `rest` is the rest of the graph. `loc l c` is the local estimate of the preceding
proposition, uniform over the suffix queries, and `lam l c` the Lipschitz constant of the rest of the graph on the
mixed states. The cost is `C_c(z, z') = ∑_l loc_l ‖O_l‖ λ_l`. -/
theorem transfer_of_the_estimate_to_the_contrast {X C S₀ : Type u} [Fintype X] [Fintype C] [Fintype S₀]
    (D : Contrasts X C S₀) {r : ℕ} (H : SemanticSpace D.μ D.S r) {L : ℕ} {𝒦 : Fin L → Type w}
    [∀ l, NormedAddCommGroup (𝒦 l)] {G B : Fin L → Type w} [∀ l, NormedAddCommGroup (G l)]
    [∀ l, NormedSpace ℝ (G l)] [∀ l, NormedAddCommGroup (B l)] [∀ l, NormedSpace ℝ (B l)] {E : Type v}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (R : X → ∀ l, 𝒦 l) (F : C → (∀ l, 𝒦 l) → E)
    (read : ∀ l : Fin L, C → (∀ l, 𝒦 l) → 𝒦 l → G l) (O : ∀ l, G l →L[ℝ] B l)
    (rest : ∀ l : Fin L, C → (∀ l, 𝒦 l) → B l → E) (loc : ∀ l : Fin L, C → 𝒦 l → 𝒦 l → ℝ) (lam : Fin L → C → ℝ)
    (hlam : ∀ l c, 0 ≤ lam l c)
    (hF : ∀ (l : Fin L) c x y (a : 𝒦 l), F c (Function.update (hybrid (R x) (R y) l) l a) =
      rest l c (hybrid (R x) (R y) l) (O l (read l c (hybrid (R x) (R y) l) a)))
    (hloc : ∀ (l : Fin L) c x y, ‖read l c (hybrid (R x) (R y) l) (R x l) -
      read l c (hybrid (R x) (R y) l) (R y l)‖ ≤ loc l c (R x l) (R y l))
    (hlip : ∀ (l : Fin L) c x y (b b' : B l), ‖rest l c (hybrid (R x) (R y) l) b -
      rest l c (hybrid (R x) (R y) l) b'‖ ≤ lam l c * ‖b - b'‖) :
    let cost : C → (∀ l, 𝒦 l) → (∀ l, 𝒦 l) → ℝ := fun c z z' => ∑ l, loc l c (z l) (z' l) * ‖O l‖ * lam l c
    let Ym : X → C → E := fun x c => F c (R x)
    D.tnorm (H.Q D.ν Ym) ^ 2 ≤ 1 / 2 * meanSquareDistance D R cost ∧
    ∀ (Y T : X → C → E) (E₀ ε : ℝ), D.tnorm (Y - T) ≤ E₀ → 0 < D.tnorm (H.Q D.ν Y) →
      D.tnorm (H.Q D.ν T) - E₀ - Real.sqrt (1 / 2 * meanSquareDistance D R cost) - ε ≤
        tableInner D.μ D.ν ((D.tnorm (H.Q D.ν Y))⁻¹ • H.Q D.ν Y) (H.Q D.ν (Y - Ym)) - ε ∧
      (0 < D.tnorm (H.Q D.ν T) - E₀ - Real.sqrt (1 / 2 * meanSquareDistance D R cost) - ε →
        ε < tableInner D.μ D.ν ((D.tnorm (H.Q D.ν Y))⁻¹ • H.Q D.ν Y) (H.Q D.ν (Y - Ym))) := by
  intro cost Ym
  have h1 : ∀ c x y, ‖F c (R x) - F c (R y)‖ ≤ cost c (R x) (R y) := by
    intro c x y
    refine telescoping (F c) (R x) (R y) (fun l => loc l c (R x l) (R y l) * ‖O l‖ * lam l c) fun l => ?_
    rw [hF, hF]
    refine (hlip l c x y _ _).trans ?_
    rw [mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (hlam l c)
    rw [← map_sub]
    refine ((O l).le_opNorm _).trans ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (hloc l c x y) (norm_nonneg _)
  have h2 : D.tnorm (H.Q D.ν Ym) ^ 2 ≤ 1 / 2 * meanSquareDistance D R cost := by
    refine (contrast_le_pairs D H Ym).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    refine sum_le_sum fun c _ => mul_le_mul_of_nonneg_left ?_ (D.ν_pos c).le
    refine sum_le_sum fun s _ => sum_le_sum fun t _ => ?_
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (D.mass_pos s).le (D.mass_pos t).le)
    exact pow_le_pow_left₀ (norm_nonneg _) (class_mean_distance D (g := F c) (h1 c) s t) 2
  refine ⟨h2, fun Y T E₀ ε hE ha => ?_⟩
  have h3 : D.tnorm (H.Q D.ν Ym) ≤ Real.sqrt (1 / 2 * meanSquareDistance D R cost) := Real.le_sqrt_of_sq_le h2
  have h4 : D.tnorm (H.Q D.ν T) ≤ D.tnorm (H.Q D.ν Y) + E₀ := by
    have h5 := D.tnorm_triangle (H.Q D.ν T) (H.Q D.ν Y)
    rw [← HQ_sub] at h5
    have h6 := (D.tnorm_HQ_le H (T - Y)).trans (D.tnorm_Q_le (T - Y))
    rw [D.tnorm_sub_comm T Y] at h6
    linarith
  have h5 := D.direction_ge ha (H.Q D.ν Ym)
  rw [← HQ_sub] at h5
  exact ⟨by linarith, fun h => by linarith⟩

end
end LTIntRelease.LTInt.AppH
