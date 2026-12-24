/- Section G.1 (A Finite Causal Profile and Training of All Weights): Lemma 815, Lemma 816, Proposition 817. -/
import LTIntRelease.AppendixG.Section01.Lemmas

namespace LTIntRelease.LTInt.AppG
open Finset MeasureTheory P05
open LTIntRelease.Literature.ModernCausal.AnchorSimulation (siluValue scaledSiLU)
noncomputable section

/-! ### Lemma 815. Writing on a finite set -/

/-- Lemma 815 (Writing on a finite set). The nodes are `N` distinct vectors `x i` with a common nonzero anchor
coordinate `a`, and `ρ i > 0` are the normalizing factors, so that the block reads `(ρ i)⁻¹ • x i`. A local block of
width `M ≥ N` with two linear forms `G j`, `V j`, the activation `SiLU` and an output matrix `W` writes an arbitrary
table `Y`. -/
theorem writing_on_a_finite_set {d N M : ℕ} (hNM : N ≤ M) {O : Type*} (x : Fin N → Fin d → ℝ)
    (hx : Function.Injective x) (a : Fin d) {α : ℝ} (hα : α ≠ 0) (ha : ∀ i, x i a = α) (ρ : Fin N → ℝ)
    (hρ : ∀ i, 0 < ρ i) (Y : Fin N → O → ℝ) :
    ∃ (G V : Fin M → Fin d → ℝ) (W : O → Fin M → ℝ), ∀ i o,
      ∑ j, W o j * (siluValue (dotProduct (G j) ((ρ i)⁻¹ • x i)) * dotProduct (V j) ((ρ i)⁻¹ • x i)) = Y i o := by
  obtain ⟨G, V, W, h⟩ := writing_square x hx a hα ha ρ hρ Y
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hNM
  refine ⟨Fin.addCases G fun _ => 0, Fin.addCases V fun _ => 0, fun o => Fin.addCases (W o) fun _ => 0,
    fun i o => ?_⟩
  rw [Fin.sum_univ_add]
  simp only [Fin.addCases_left, Fin.addCases_right, zero_mul, sum_const_zero, add_zero]
  exact h i o

/-! ### Lemma 816. Rank on natural prefixes -/

/-- Lemma 816 (Rank on natural prefixes). For `m = N + 1` distinct prefixes of one type, whose nodes are the vectors
`x i` of Lemma 815, and `m - 1 = N` coordinates of values, the block has weights for which the affine rank of the
written values equals `m - 1`. -/
theorem rank_on_natural_prefixes {d N M : ℕ} (hNM : N + 1 ≤ M) (x : Fin (N + 1) → Fin d → ℝ)
    (hx : Function.Injective x) (a : Fin d) {α : ℝ} (hα : α ≠ 0) (ha : ∀ i, x i a = α) (ρ : Fin (N + 1) → ℝ)
    (hρ : ∀ i, 0 < ρ i) {s : ℝ} (hs : s ≠ 0) :
    ∃ (G V : Fin M → Fin d → ℝ) (W : Fin N → Fin M → ℝ) (z : Fin (N + 1) → Fin N → ℝ),
      (∀ i o, z i o = ∑ j, W o j *
        (siluValue (dotProduct (G j) ((ρ i)⁻¹ • x i)) * dotProduct (V j) ((ρ i)⁻¹ • x i))) ∧
      (∀ o : Fin N, z o.castSucc = s • (Pi.single o 1 : Fin N → ℝ)) ∧ z (Fin.last N) = 0 ∧
      Module.finrank ℝ (vectorSpan ℝ (Set.range z)) = N := by
  obtain ⟨z, hz⟩ : ∃ z : Fin (N + 1) → Fin N → ℝ, z = fun i =>
      Fin.lastCases (motive := fun _ => Fin N → ℝ) 0 (fun o => s • (Pi.single o 1 : Fin N → ℝ)) i := ⟨_, rfl⟩
  have h1 : ∀ o : Fin N, z o.castSucc = s • (Pi.single o 1 : Fin N → ℝ) := fun o => by rw [hz]; exact Fin.lastCases_castSucc _
  have h2 : z (Fin.last N) = 0 := by rw [hz]; exact Fin.lastCases_last
  obtain ⟨G, V, W, h⟩ := writing_on_a_finite_set hNM x hx a hα ha ρ hρ z
  refine ⟨G, V, W, z, fun i o => (h i o).symm, h1, h2, ?_⟩
  have h3 : ∀ o : Fin N, (Pi.single o (1 : ℝ) : Fin N → ℝ) ∈ vectorSpan ℝ (Set.range z) := by
    intro o
    have h4 := vsub_mem_vectorSpan ℝ (Set.mem_range_self (f := z) o.castSucc) (Set.mem_range_self (f := z) (Fin.last N))
    rw [h1, h2, vsub_eq_sub, sub_zero] at h4
    have h5 := (vectorSpan ℝ (Set.range z)).smul_mem s⁻¹ h4
    rwa [smul_smul, inv_mul_cancel₀ hs, one_smul] at h5
  have h4 : vectorSpan ℝ (Set.range z) = ⊤ := by
    refine Submodule.eq_top_iff'.2 fun y => ?_
    have h5 : y = ∑ o, y o • (Pi.single o (1 : ℝ) : Fin N → ℝ) := by
      funext i
      rw [Finset.sum_apply]
      simp [Pi.single_apply]
    rw [h5]
    exact Submodule.sum_mem _ fun o _ => Submodule.smul_mem _ _ (h3 o)
  rw [h4, finrank_top, Module.finrank_fin_fun]

/-! ### Proposition 817. What a nontrivial minor gives -/

/-- Proposition 817 (What a nontrivial minor gives). `M k`, `k ∈ κ`, are finitely many matrices whose entries are
real-analytic functions of the parameters on a connected open region `U`; for the affine rank of Lemma 816 these are
the differences of the rows of values, for the map `u ↦ E[u Z_A]` on `H` its matrix in a basis of `H`. If for each `k`
a witness in `U` with a nonzero minor of order `r k` is exhibited, then for almost all parameters of `U` all ranks are
at least `r k` at once, and a rank that cannot exceed `r k` on `U` equals `r k`. -/
theorem nontrivial_minor {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (vol : Measure E) [vol.IsAddHaarMeasure] {U : Set E} (hU : IsOpen U)
    (hconn : IsPreconnected U) {κ : Type*} [Finite κ] {I J : κ → Type*} [∀ k, Fintype (I k)] [∀ k, Fintype (J k)]
    (M : ∀ k, E → Matrix (I k) (J k) ℝ) (hM : ∀ k i j, AnalyticOnNhd ℝ (fun θ => M k θ i j) U) (r : κ → ℕ)
    (hw : ∀ k, ∃ θ ∈ U, ∃ (f : Fin (r k) → I k) (g : Fin (r k) → J k), ((M k θ).submatrix f g).det ≠ 0) :
    ∀ᵐ θ ∂vol, θ ∈ U → ∀ k, r k ≤ (M k θ).rank ∧
      ((∀ θ' ∈ U, (M k θ').rank ≤ r k) → (M k θ).rank = r k) := by
  have h1 : ∀ k, ∀ᵐ θ ∂vol, θ ∈ U → r k ≤ (M k θ).rank := by
    intro k
    obtain ⟨θ₀, hθ₀, f, g, hne⟩ := hw k
    have han : AnalyticOnNhd ℝ (fun θ => ((M k θ).submatrix f g).det) U := by
      intro θ hθ
      simp only [Matrix.det_apply', Matrix.submatrix_apply]
      exact Finset.analyticAt_sum _ fun σ _ =>
        analyticAt_const.mul (Finset.analyticAt_prod _ fun i _ => hM k _ _ θ hθ)
    have h2 := pattern_analytic_minor_null vol U hU hconn _ han θ₀ hθ₀ hne
    rw [ae_iff]
    refine measure_mono_null ?_ h2
    intro θ hθ
    have hθ' : ¬(θ ∈ U → r k ≤ (M k θ).rank) := hθ
    rw [Classical.not_imp] at hθ'
    refine ⟨hθ'.1, ?_⟩
    refine Classical.byContradiction fun hn => hθ'.2 ?_
    exact rank_ge_of_minor (M k θ) f g hn
  filter_upwards [ae_all_iff.2 h1] with θ hθ hθU k
  exact ⟨hθ k hθU, fun h => le_antisymm (h θ hθU) (hθ k hθU)⟩

end
end LTIntRelease.LTInt.AppG
