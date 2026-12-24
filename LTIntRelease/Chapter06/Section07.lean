/- Chapter 6, Section 6.7 of the paper: "What Can Be Estimated before the Substitution". The statements in the
order of the paper; the definitions are in `Section07/Definitions.lean`, the auxiliary lemmas in
`Section07/Lemmas`.

The nonaffinity `ω_D(G)` is an infimum over the affine maps `A_c` and the functions `b` with finite Lipschitz
constants; the statements with `ω_D(G)` assume that it is finite, that is, that such maps exist
(`(D.affineBudgets Ω G).Nonempty`). -/
import LTIntRelease.Chapter06.Section06
import LTIntRelease.Chapter06.Section07.Lemmas.Directions

namespace LTIntRelease.LTInt.Ch6
open Finset
open scoped TensorProduct
noncomputable section
universe u v w

section Statements
variable {X C S₀ : Type u} [Fintype X] [Fintype C] [Fintype S₀] (D : Contrasts X C S₀)
  {𝒵 : Type w} [NormedAddCommGroup 𝒵] [InnerProductSpace ℝ 𝒵] (Z : X → 𝒵)
  {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Theorem 639 (Repeated recognition after deletion).

`Ω` is the region `D` of Definition 637, `D.deletedRecognition H Z G` is `ρ_H⁻`. The convexity of the region
is not needed. In item 3 the affine map is `A_c(z) = a_c + T_c z`. -/
theorem recognition_after_deletion {r : ℕ} (H : SemanticSpace D.μ D.S r) (G : C → 𝒵 → E) :
    (∀ Ω : Set 𝒵, (∀ x, D.mean Z + D.residualOutside H Z x ∈ Ω) → (D.affineBudgets Ω G).Nonempty →
      D.deletedRecognition H Z G ≤ D.nonaffinity Ω G * D.lawDifference 1 (D.residualOutside H Z)) ∧
    (D.IndependentOfClass (D.residualOutside H Z) → ∀ G' : C → 𝒵 → E, D.deletedRecognition H Z G' = 0) ∧
    (∀ (a : C → E) (T : C → 𝒵 →ₗ[ℝ] E) (b : 𝒵 → E), (∀ c z, G c z = a c + T c z + b z) →
      D.deletedRecognition H Z G = 0) := by
  refine ⟨fun Ω hΩ hG => D.HQ_le_nonaffinity H (D.residualOutside_coef H Z) hΩ hG, fun hR G' => ?_,
    fun a T b hG => ?_⟩
  · unfold Contrasts.deletedRecognition
    rw [D.HQ_of_Q H (D.Q_of_independent hR fun c w => G' c (D.mean Z + w)), D.tnorm_zero]
  · unfold Contrasts.deletedRecognition
    have h1 : (fun x c => G c (D.mean Z + D.residualOutside H Z x)) = fun x c =>
        a c + T c (D.mean Z) + T c (D.residualOutside H Z x) + b (D.mean Z + D.residualOutside H Z x) := by
      funext x c
      rw [hG, map_add, ← add_assoc (a c)]
    rw [h1, D.HQ_affine H (D.residualOutside_coef H Z) (fun c => a c + T c (D.mean Z)) T
      fun x => b (D.mean Z + D.residualOutside H Z x), D.tnorm_zero]

/-- Lemma 640 (Nonaffinity under a bounded second derivative).

`G₁` and `G₂` are the first and the second derivatives of the continuation on the convex region `Ω`; the
nonaffinity is finite. -/
theorem nonaffinity_le_curvature {Ω : Set 𝒵} (hΩ : Convex ℝ Ω) {G : C → 𝒵 → E} {G₁ : C → 𝒵 → 𝒵 →L[ℝ] E}
    {G₂ : C → 𝒵 → 𝒵 →L[ℝ] 𝒵 →L[ℝ] E} (h₁ : ∀ c, ∀ z ∈ Ω, HasFDerivWithinAt (G c) (G₁ c z) Ω z)
    (h₂ : ∀ c, ∀ z ∈ Ω, HasFDerivWithinAt (G₁ c) (G₂ c z) Ω z) (hz : D.mean Z ∈ Ω) {rD : ℝ} {K : C → ℝ}
    (hr : ∀ z ∈ Ω, ‖z - D.mean Z‖ ≤ rD) (hK : ∀ c, ∀ z ∈ Ω, ‖G₂ c z‖ ≤ K c) :
    (D.affineBudgets Ω G).Nonempty ∧ D.nonaffinity Ω G ≤ rD * D.cnorm K := by
  have hr0 : 0 ≤ rD := (norm_nonneg _).trans (hr _ hz)
  have h1 : D.cnorm (fun c => rD * K c) ∈ D.affineBudgets Ω G :=
    ⟨fun _ => 0, fun c => (G₁ c (D.mean Z) : 𝒵 →ₗ[ℝ] E), fun _ => 0, fun c => rD * K c,
      fun c => tangent_lipOn hΩ (h₁ c) (h₂ c) hz hr (hK c), rfl⟩
  exact ⟨⟨_, h1⟩, (csInf_le (D.budgets_bddBelow Ω G) h1).trans_eq (D.cnorm_mul hr0 K)⟩

/-- Proposition 641 (Uniform estimate for all values).

`t` runs over all classes and over the deletion `none`. -/
theorem uniform_estimate [CompleteSpace E] {G : C → 𝒵 → E} {Ω : Set 𝒵} (ho : IsOpen Ω) (hc : Convex ℝ Ω)
    (hZ : ∀ t x, D.substituted Z t x ∈ Ω) (hG : ∀ c, ContDiffOn ℝ 2 (G c) Ω) {K : C → ℝ}
    (hK : ∀ c, ∀ z ∈ Ω, ∀ v, ‖fderiv ℝ (fderiv ℝ (G c)) z v v‖ ≤ K c * ‖v‖ ^ 2) (t : Option S₀) :
    D.rho (D.response G Z) t ≤
      1 / 2 * D.cnorm K * Real.sqrt (∑ x, D.μ x * ‖D.residual Z x‖ ^ 4) := by
  obtain ⟨p, hp⟩ : ∃ p, p = D.mean Z + D.record Z t := ⟨_, rfl⟩
  have hs : ∀ x, D.substituted Z t x = p + D.residual Z x := fun x => by
    rw [hp]
    rfl
  have hpΩ : p ∈ Ω := by
    have h1 : ∑ x, D.μ x • D.substituted Z t x = p := by
      have h2 := D.mean_residual Z
      simp only [hs, smul_add, sum_add_distrib]
      rw [← sum_smul, D.μ_sum, one_smul]
      exact (congrArg (p + ·) h2).trans (add_zero p)
    rw [← h1]
    exact hc.sum_mem (fun x _ => (D.μ_pos x).le) D.μ_sum fun x _ => hZ t x
  have hseg : ∀ x, ∀ τ ∈ Set.Icc (0 : ℝ) 1, p + τ • D.residual Z x ∈ Ω := fun x τ hτ =>
    hc.add_smul_mem hpΩ (by rw [← hs]; exact hZ t x) hτ
  obtain ⟨r, hr⟩ : ∃ r : X → C → E, r = fun x c => G c (p + D.residual Z x) - G c p -
      fderiv ℝ (G c) p (D.residual Z x) := ⟨_, rfl⟩
  have h1 : D.response G Z t = fun x c =>
      (G c p + (fderiv ℝ (G c) p : 𝒵 →ₗ[ℝ] E) (D.residual Z x) + (0 : E)) + r x c := by
    funext x c
    show G c (D.substituted Z t x) = _
    rw [hs, hr]
    show _ = G c p + fderiv ℝ (G c) p (D.residual Z x) + 0 +
      (G c (p + D.residual Z x) - G c p - fderiv ℝ (G c) p (D.residual Z x))
    abel
  have h2 := D.tnorm_le_product (T := r) (m := fun x => ‖D.residual Z x‖ ^ 2) (k := fun c => 1 / 2 * K c)
    fun x c => by
      rw [hr]
      refine (second_remainder ho (hG c) (hseg x) fun τ hτ => hK c _ (hseg x τ hτ) _).trans (le_of_eq ?_)
      ring
  have e : ∀ x, (‖D.residual Z x‖ ^ 2) ^ 2 = ‖D.residual Z x‖ ^ 4 := fun x => by ring
  simp only [e] at h2
  rw [D.cnorm_mul (by norm_num)] at h2
  unfold Contrasts.rho
  rw [h1, D.Q_add, D.Q_affine (D.classMean_residual Z) (fun c => G c p)
    (fun c => (fderiv ℝ (G c) p : 𝒵 →ₗ[ℝ] E)) fun _ => 0, zero_add]
  exact (D.tnorm_Q_le r).trans h2

/-- Proposition 642 (Which moments are preserved).

The derivatives are continuous on an open set `Ω` that contains the segments, `K c` bounds the norm of the
third derivative on the segments, `D²G_c(z₀)[Δ₂]` is `onTensor (D²G_c(z₀)) Δ₂`. -/
theorem preserved_moments [CompleteSpace E] {r : ℕ} (H : SemanticSpace D.μ D.S r) {G : C → 𝒵 → E}
    {Ω : Set 𝒵} (ho : IsOpen Ω) (hG : ∀ c, ContDiffOn ℝ 3 (G c) Ω)
    (hseg : ∀ x, ∀ τ ∈ Set.Icc (0 : ℝ) 1, D.mean Z + τ • D.residualOutside H Z x ∈ Ω) {K : C → ℝ}
    (hK : ∀ c x, ∀ τ ∈ Set.Icc (0 : ℝ) 1,
      ∀ a b e, ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (G c))) (D.mean Z + τ • D.residualOutside H Z x) a b e‖ ≤
        K c * ‖a‖ * ‖b‖ * ‖e‖) :
    ∃ r₃ : X → C → E, (∀ x c, ‖r₃ x c‖ ≤ K c * ‖D.residualOutside H Z x‖ ^ 3 / 6) ∧
      ∀ x c, H.Q D.ν (fun x c => G c (D.mean Z + D.residualOutside H Z x)) x c =
        (1 / 2 : ℝ) • D.PC (fun c => onTensor (fderiv ℝ (fderiv ℝ (G c)) (D.mean Z))
          (H.proj (fun y => D.residualOutside H Z y ⊗ₜ[ℝ] D.residualOutside H Z y) x)) c +
        H.Q D.ν r₃ x c := by
  obtain ⟨R, hR⟩ : ∃ R, R = D.residualOutside H Z := ⟨_, rfl⟩
  have hR0 : ∀ j, ∑ y, (D.μ y * H.h j y) • R y = 0 := hR ▸ D.residualOutside_coef H Z
  rw [← hR] at hseg hK ⊢
  obtain ⟨z, hz⟩ : ∃ z, z = D.mean Z := ⟨_, rfl⟩
  rw [← hz] at hseg hK ⊢
  obtain ⟨B, hB⟩ : ∃ B : C → 𝒵 →L[ℝ] 𝒵 →L[ℝ] E, B = fun c => fderiv ℝ (fderiv ℝ (G c)) z := ⟨_, rfl⟩
  obtain ⟨r₃, hr⟩ : ∃ r₃ : X → C → E, r₃ = fun x c => G c (z + R x) - G c z - fderiv ℝ (G c) z (R x) -
      (1 / 2 : ℝ) • B c (R x) (R x) := ⟨_, rfl⟩
  refine ⟨r₃, fun x c => ?_, fun x c => ?_⟩
  · rw [hr, hB]
    exact third_remainder ho (hG c) (hseg x) (hK c x)
  · have h1 : (fun x c => G c (z + R x)) = fun x c =>
        (G c z + (fderiv ℝ (G c) z : 𝒵 →ₗ[ℝ] E) (R x) + (0 : E)) +
          ((1 / 2 : ℝ) • onTensor (B c) (R x ⊗ₜ[ℝ] R x) + r₃ x c) := by
      funext x c
      rw [hr]
      show _ = G c z + fderiv ℝ (G c) z (R x) + 0 + ((1 / 2 : ℝ) • B c (R x) (R x) +
        (G c (z + R x) - G c z - fderiv ℝ (G c) z (R x) - (1 / 2 : ℝ) • B c (R x) (R x)))
      abel
    have h2 : H.Q D.ν (fun x c => (1 / 2 : ℝ) • onTensor (B c) (R x ⊗ₜ[ℝ] R x)) x c =
        (1 / 2 : ℝ) • D.PC (fun c => onTensor (B c) (H.proj (fun y => R y ⊗ₜ[ℝ] R y) x)) c := by
      rw [D.HQ_PC H, ← D.PC_smul]
      refine congrArg (fun f => D.PC f c) (funext fun c => ?_)
      exact D.proj_map H ((1 / 2 : ℝ) • onTensor (B c)) (fun y => R y ⊗ₜ[ℝ] R y) x
    have h3 := D.HQ_affine H hR0 (fun c => G c z) (fun c => (fderiv ℝ (G c) z : 𝒵 →ₗ[ℝ] E)) fun _ => (0 : E)
    rw [h1, D.HQ_add H (fun x c => G c z + (fderiv ℝ (G c) z : 𝒵 →ₗ[ℝ] E) (R x) + (0 : E))
      (fun x c => (1 / 2 : ℝ) • onTensor (B c) (R x ⊗ₜ[ℝ] R x) + r₃ x c), h3,
      D.HQ_add H (fun x c => (1 / 2 : ℝ) • onTensor (B c) (R x ⊗ₜ[ℝ] R x)) r₃, h2, hB]
    exact zero_add _

/-- Theorem 643 (When no continuation distinguishes the classes).

For `H = U` the state after the deletion is `z₀ + R(x)`, so that `ρ_U⁻` is the repeated recognition `ρ(∅)` of
Definition 617. The projection of the powers of orders zero and one vanishes by the definition of the
residual. `H` in item 3 is the span of the functions `h_j`. -/
theorem no_continuation_distinguishes [Nontrivial C] [Nontrivial E] :
    ((∀ G : C → 𝒵 → E, D.rho (D.response G Z) none = 0) ↔ D.IndependentOfClass (D.residual Z)) ∧
    (∀ m : ℕ, (∀ G : C → 𝒵 → E, (∀ c, G c ∈ polynomialMaps 𝒵 E m) → D.rho (D.response G Z) none = 0) ↔
      ∀ k, 2 ≤ k → k ≤ m → D.PU (tensorPower (D.residual Z) k) = 0) ∧
    (∀ (r : ℕ) (H : SemanticSpace D.μ D.S r), (∀ G : C → 𝒵 → E, D.deletedRecognition H Z G = 0) ↔
      ∀ u ∈ Submodule.span ℝ (Set.range H.h), D.signedLaw u (D.residualOutside H Z) = 0) := by
  obtain ⟨e, he⟩ := exists_ne (0 : E)
  have hρ : ∀ G : C → 𝒵 → E, D.rho (D.response G Z) none =
      D.tnorm (D.Q fun x c => G c (D.mean Z + D.residual Z x)) := fun G => by
    refine congrArg (fun T => D.tnorm (D.Q T)) (funext fun x => funext fun c => ?_)
    show G c (D.substituted Z none x) = _
    rw [D.substituted_none]
  refine ⟨⟨fun h => ?_, fun h G => ?_⟩, fun m => ⟨fun h k _ hk => ?_, fun h G hG => ?_⟩,
    fun r H => ⟨fun h u hu => ?_, fun h G => ?_⟩⟩
  · exact D.independent_of_tests inferInstance he fun G => (hρ G).symm.trans (h G)
  · rw [hρ, D.Q_of_independent h fun c w => G c (D.mean Z + w), D.tnorm_zero]
  · exact D.powers_of_tests inferInstance he (fun G hG => (hρ G).symm.trans (h G hG)) hk
  · have h1 : ∀ k ≤ m, D.PU (tensorPower (D.residual Z) k) = 0 := fun k hk => by
      rcases lt_or_le k 2 with h2 | h2
      · exact funext fun x => D.tensorPower_low (D.classMean_residual Z) h2 x
      · exact h k h2 hk
    have h2 : D.Q (fun x c => G c (D.mean Z + D.residual Z x)) = 0 := by
      funext x c
      rw [D.Q_PC]
      have h3 : (fun c => D.PU (fun y => G c (D.mean Z + D.residual Z y)) x) = fun _ => 0 := funext fun c =>
        D.polynomial_annihilated h1 (polynomial_shift (hG c) (D.mean Z)) x
      exact (congrArg (fun f => D.PC f c) h3).trans (D.PC_zero c)
    rw [hρ, h2, D.tnorm_zero]
  · exact D.signedLaw_span H (D.signedLaw_of_tests H inferInstance he h) hu
  · unfold Contrasts.deletedRecognition
    rw [D.HQ_of_signedLaw H (fun j => h _ (Submodule.subset_span ⟨j, rfl⟩)) fun c w => G c (D.mean Z + w),
      D.tnorm_zero]

/-- Proposition 644 (Estimate by directions).

`d_i` is `signedCost (D.signedLaw (H.h i) R_H)`. In item 2 the space `H` has dimension one. In item 3 the space
`H = U` has dimension one, which means that there are two classes. -/
theorem estimate_by_directions :
    (∀ (r : ℕ) (H : SemanticSpace D.μ D.S r) (G : C → 𝒵 → E) (Ω : Set 𝒵),
      (∀ x, D.mean Z + D.residualOutside H Z x ∈ Ω) → (D.affineBudgets Ω G).Nonempty →
      D.deletedRecognition H Z G ≤ D.nonaffinity Ω G *
        Real.sqrt (∑ i, signedCost (D.signedLaw (H.h i) (D.residualOutside H Z)) ^ 2)) ∧
    (∀ (H : SemanticSpace D.μ D.S 1) (Ω : Set 𝒵), (∀ x, D.mean Z + D.residualOutside H Z x ∈ Ω) →
      Nontrivial C → Nontrivial E → ∀ w : ℝ, 0 ≤ w →
      IsGreatest {ρ | ∃ G : C → 𝒵 → E, (∀ c, ∃ L, LipOn Ω (G c) L) ∧ D.nonaffinity Ω G ≤ w ∧
        ρ = D.deletedRecognition H Z G} (w * signedCost (D.signedLaw (H.h 0) (D.residualOutside H Z)))) ∧
    (∀ H : SemanticSpace D.μ D.S 1, H.Full →
      signedCost (D.signedLaw (H.h 0) (D.residualOutside H Z)) =
        D.lawDifference 1 (D.residualOutside H Z)) := by
  refine ⟨fun r H G Ω hΩ hG => D.HQ_le_directions H (D.residualOutside_coef H Z) hΩ hG,
    fun H Ω hΩ hC hE w hw => ⟨?_, ?_⟩, fun H hH => D.direction_full H hH _⟩
  · obtain ⟨G, h1, h2, h3⟩ := D.direction_attained (E := E) H (D.residualOutside H Z) (D.mean Z) Ω hC hE hw
    exact ⟨G, h1, h2, h3.symm⟩
  · rintro _ ⟨G, h1, h2, rfl⟩
    choose L hL using h1
    have h3 := D.HQ_le_directions H (D.residualOutside_coef H Z) hΩ ⟨_, D.budgets_of_lipschitz hL⟩
    have h0 : ∑ d, D.signedLaw (H.h 0) (D.residualOutside H Z) d = 0 :=
      (D.signedLaw_sum _ _).trans (H.centered 0)
    rw [Fin.sum_univ_one, Real.sqrt_sq (signedCost_nonneg h0)] at h3
    exact h3.trans (mul_le_mul_of_nonneg_right h2 (signedCost_nonneg h0))

/-- Corollary 645 (Shift of the reference point).

`Ω` is the region `D_t`; `t` is a class or the deletion `none`. -/
theorem shifted_reference_point (G : C → 𝒵 → E) (t : Option S₀) {Ω : Set 𝒵}
    (hΩ : ∀ x, D.mean Z + D.record Z t + D.residual Z x ∈ Ω) (hG : (D.affineBudgets Ω G).Nonempty) :
    D.rho (D.response G Z) t ≤ D.nonaffinity Ω G * D.lawDifference 1 (D.residual Z) :=
  D.Q_le_nonaffinity (D.classMean_residual Z) hΩ hG

/-- Lemma 647 (Common affine approximation).

`A_c(z) = a_c + T_c (z - z₀)`; the natural error `ε` is `‖natural table - target‖`. -/
theorem common_affine_approximation (G : C → 𝒵 → E) (f : S₀ → C → E) (a : C → E) (T : C → 𝒵 →ₗ[ℝ] E)
    {N M : ℝ} (hN : D.tnorm (fun x c => G c (Z x) - (a c + T c (Z x - D.mean Z))) ≤ N)
    (hM : D.pairNorm (fun x y c => G c (D.mixedState Z x y) -
      (a c + T c (D.mixedState Z x y - D.mean Z))) ≤ M) :
    D.individualError G Z f ≤ D.tnorm (D.natural (D.response G Z) - D.target f) + N + M := by
  rw [D.natural_error_eq]
  have h1 := D.pairNorm_add_le
    (fun x y c => G c (D.mixedState Z x y) - (a c + T c (D.mixedState Z x y - D.mean Z)))
    fun x y c => a c + T c (D.mixedState Z x y - D.mean Z) - f (D.S y) c
  simp only [sub_add_sub_cancel] at h1
  rw [D.affine_mixed_eq Z a T f] at h1
  have h2 := D.tnorm_sub_le (fun x c => G c (Z x) - f (D.S x) c)
    fun x c => G c (Z x) - (a c + T c (Z x - D.mean Z))
  have h3 : ((fun x c => G c (Z x) - f (D.S x) c) - fun x c => G c (Z x) - (a c + T c (Z x - D.mean Z))) =
      fun x c => a c + T c (Z x - D.mean Z) - f (D.S x) c := by
    funext x c
    show G c (Z x) - f (D.S x) c - (G c (Z x) - (a c + T c (Z x - D.mean Z))) = _
    abel
  rw [h3] at h2
  have h4 : D.individualError G Z f = D.pairNorm fun x y c => G c (D.mixedState Z x y) - f (D.S y) c := rfl
  rw [h4]
  linarith

/-- Lemma 648 (Tangent approximation).

Item 1: the state consists of the blocks `V i`; `K i j c` bounds the block `(i, j)` of the second derivative on
the segments from `z₀` to the natural and to the mixed states; `D.tangentBound Z K` is `B₀`. The two bounds are
the bounds `N` and `M` of Lemma 647 for `A_c(z) = G_c(z₀) + DG_c(z₀)(z - z₀)`. Item 2: `composed F k` is the
composition of the first `k` operators, `firstBound l k = L_k`, `secondBound l h k = K_k`. -/
theorem tangent_approximation {X C S₀ : Type u} [Fintype X] [Fintype C] [Fintype S₀] (D : Contrasts X C S₀) :
    (∀ {ι : Type u} [Fintype ι] [DecidableEq ι] {V : ι → Type w} [∀ i, NormedAddCommGroup (V i)]
      [∀ i, InnerProductSpace ℝ (V i)] {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [CompleteSpace E] (Z : X → PiLp 2 V) (G : C → PiLp 2 V → E) (Ω : Set (PiLp 2 V))
      (K : ι → ι → C → ℝ), IsOpen Ω → (∀ c, ContDiffOn ℝ 2 (G c) Ω) → (∀ i j c, 0 ≤ K i j c) →
      (∀ z ∈ Set.range Z ∪ Set.range (fun q : X × X => D.mixedState Z q.1 q.2), ∀ τ ∈ Set.Icc (0 : ℝ) 1,
        D.mean Z + τ • (z - D.mean Z) ∈ Ω ∧ ∀ c i j (a : V i) (b : V j),
          ‖fderiv ℝ (fderiv ℝ (G c)) (D.mean Z + τ • (z - D.mean Z)) (blockEmbed i a) (blockEmbed j b)‖ ≤
            K i j c * ‖a‖ * ‖b‖) →
      D.tnorm (fun x c => G c (Z x) - (G c (D.mean Z) + fderiv ℝ (G c) (D.mean Z) (Z x - D.mean Z))) ≤
          D.tangentBound Z K ∧
        D.pairNorm (fun x y c => G c (D.mixedState Z x y) -
            (G c (D.mean Z) + fderiv ℝ (G c) (D.mean Z) (D.mixedState Z x y - D.mean Z))) ≤
          2 * D.tangentBound Z K) ∧
    (∀ {𝒴 : ℕ → Type w} [∀ k, NormedAddCommGroup (𝒴 k)] [∀ k, NormedSpace ℝ (𝒴 k)]
      (F : ∀ k, 𝒴 k → 𝒴 (k + 1)) (l h : ℕ → ℝ) (Ω : Set (𝒴 0)), IsOpen Ω →
      (∀ k, ∀ z ∈ Ω, ContDiffAt ℝ 2 (F k) (composed F k z)) →
      (∀ k, ∀ z ∈ Ω, ‖fderiv ℝ (F k) (composed F k z)‖ ≤ l k) →
      (∀ k, ∀ z ∈ Ω, ‖fderiv ℝ (fderiv ℝ (F k)) (composed F k z)‖ ≤ h k) →
      ∀ k, ∀ z ∈ Ω, ‖fderiv ℝ (composed F k) z‖ ≤ firstBound l k ∧
        ‖fderiv ℝ (fderiv ℝ (composed F k)) z‖ ≤ secondBound l h k) := by
  refine ⟨?_, fun F l h Ω hΩ hF hl hh => composed_bounds hΩ hF hl hh⟩
  intro ι _ _ V _ _ E _ _ _ Z G Ω K hΩ hG hK hseg
  refine ⟨D.natural_le_tangentBound Z hK fun x c => ?_, D.mixed_le_tangentBound Z hK fun x y c => ?_⟩
  · have h1 := hseg (Z x) (Or.inl ⟨x, rfl⟩)
    exact Contrasts.tangent_remainder hΩ (hG c) (fun τ hτ => (h1 τ hτ).1) fun τ hτ i j a b => (h1 τ hτ).2 c i j a b
  · have h1 := hseg (D.mixedState Z x y) (Or.inr ⟨(x, y), rfl⟩)
    exact Contrasts.tangent_remainder hΩ (hG c) (fun τ hτ => (h1 τ hτ).1) fun τ hτ i j a b => (h1 τ hτ).2 c i j a b

/-- Theorem 649 (Substitution for an individual recipient).

`A_c(z) = a_c + T_c (z - z₀)`, `ε` is the natural error, `D.recordRegion Z` is the union of the regions
`z₀ + j(s) + conv supp P`, `L(h) = ‖Lip(h_c)‖_ν`. Item 1 is written as three inequalities, each with its
premises. In item 5 the second derivative is continuous on an open set that contains the segments. -/
theorem individual_substitution [CompleteSpace E] (G : C → 𝒵 → E) (f : S₀ → C → E) :
    ((∀ L : C → ℝ, (∀ c, LipOn (D.recordRegion Z) (G c) (L c)) → D.individualError G Z f ≤
        D.tnorm (D.natural (D.response G Z) - D.target f) + D.cnorm L * D.lawDifference 2 (D.residual Z)) ∧
      ∀ (a : C → E) (T : C → 𝒵 →ₗ[ℝ] E) (N : ℝ),
        D.tnorm (fun x c => G c (Z x) - (a c + T c (Z x - D.mean Z))) ≤ N →
        (∀ L : C → ℝ, (∀ c, LipOn (D.recordRegion Z) (fun z => G c z - (a c + T c (z - D.mean Z))) (L c)) →
          D.individualError G Z f ≤ D.tnorm (D.natural (D.response G Z) - D.target f) +
            (2 * N + D.cnorm L * D.lawDifference 2 (D.residual Z))) ∧
        ∀ M : ℝ, D.pairNorm (fun x y c => G c (D.mixedState Z x y) -
            (a c + T c (D.mixedState Z x y - D.mean Z))) ≤ M →
          D.individualError G Z f ≤ D.tnorm (D.natural (D.response G Z) - D.target f) + (N + M)) ∧
    (D.IndependentOfClass (D.residual Z) →
      D.individualError G Z f = D.tnorm (D.natural (D.response G Z) - D.target f)) ∧
    ((∀ B : ℝ, D.individualError G Z f ≤ B →
        (∀ s t, s ≠ t → B < Real.sqrt (D.mass s * D.mass t / (D.mass s + D.mass t)) *
          D.cnorm fun c => f s c - f t c) → Function.Injective fun s => D.record Z (some s)) ∧
      ∀ d : ℝ, 0 < d → (∀ s t, s ≠ t → d ≤ D.cnorm fun c => f s c - f t c) →
        D.individualError G Z f < d * Real.sqrt ((⨅ s, D.mass s) / 2) →
        Function.Injective fun s => D.record Z (some s)) ∧
    (∀ (S' : Type u) [Subsingleton S'] (j : S' → 𝒵), Function.Injective j) ∧
    (∀ (Ω : Set 𝒵) (KJ : C → ℝ), IsOpen Ω → (∀ c, ContDiffOn ℝ 2 (G c) Ω) →
      (∀ x s, ∀ τ ∈ Set.Icc (0 : ℝ) 1, D.mean Z + D.residual Z x + τ • D.record Z (some s) ∈ Ω) →
      (∀ c x s, ∀ τ ∈ Set.Icc (0 : ℝ) 1,
        ‖fderiv ℝ (fderiv ℝ (G c)) (D.mean Z + D.residual Z x + τ • D.record Z (some s))
          (D.record Z (some s)) (D.record Z (some s))‖ ≤ KJ c * ‖D.record Z (some s)‖ ^ 2) →
      D.rho (D.response G Z) none ≤ D.individualError G Z f +
        1 / 2 * D.cnorm KJ * ∑ x, D.μ x * ‖D.record Z (some (D.S x))‖ ^ 2) := by
  have hmem : ∀ s x, D.mean Z + D.record Z (some s) + D.residual Z x ∈ D.recordRegion Z := fun s x =>
    Set.mem_iUnion.2 ⟨s, _, subset_convexHull ℝ _ ⟨x, rfl⟩, rfl⟩
  have hlip : ∀ (h : C → 𝒵 → E) (L : C → ℝ), (∀ c, LipOn (D.recordRegion Z) (h c) (L c)) → ∀ c s x y,
      ‖h c (D.mean Z + D.record Z (some s) + D.residual Z x) -
        h c (D.mean Z + D.record Z (some s) + D.residual Z y)‖ ≤
          L c * ‖D.residual Z x - D.residual Z y‖ := fun h L hL c s x y => by
    have h1 := (hL c).2 _ (hmem s x) _ (hmem s y)
    rwa [add_sub_add_left_eq_sub] at h1
  have hinj : ∀ B : ℝ, D.individualError G Z f ≤ B →
      (∀ s t, s ≠ t → B < Real.sqrt (D.mass s * D.mass t / (D.mass s + D.mass t)) *
        D.cnorm fun c => f s c - f t c) → Function.Injective fun s => D.record Z (some s) := by
    intro B hB h s t hst
    refine Classical.byContradiction fun hne => ?_
    have h1 := D.same_record_bound Z G f hne hst
    exact absurd (h s t hne) (not_lt.2 (h1.trans hB))
  refine ⟨⟨fun L hL => ?_, fun a T N hN => ⟨fun L hL => ?_, fun M hM => ?_⟩⟩, fun hR => ?_,
    ⟨hinj, fun d hd hdf hE => ?_⟩, fun S' _ j s t _ => Subsingleton.elim s t,
    fun Ω KJ hΩ hG hseg hK => D.deletion_le Z f hΩ hG hseg hK⟩
  · rw [D.natural_error_eq]
    exact D.mixed_le_transport Z f (hlip G L hL)
  · have h1 := D.mixed_le_transport Z (fun _ _ => (0 : E)) (hlip _ L hL)
    simp only [sub_zero] at h1
    have h2 := common_affine_approximation D Z G f a T hN h1
    linarith
  · have h2 := common_affine_approximation D Z G f a T hN hM
    linarith
  · rw [D.natural_error_eq]
    refine (pow_left_inj₀ (D.pairNorm_nonneg _) (D.tnorm_nonneg _) two_ne_zero).1 ?_
    rw [D.natural_sq Z G f]
    refine (D.mixed_sq Z G f).trans (sum_congr rfl fun s _ => congrArg _ ?_)
    have h1 := D.classMean_of_independent hR (D.rowCost Z G f s) s
    rw [D.classMean_eq] at h1
    exact h1.symm
  · refine hinj _ le_rfl fun s t hne => hE.trans_le ?_
    have hs := D.mass_pos s
    have ht := D.mass_pos t
    have hm : ∀ s, ⨅ s, D.mass s ≤ D.mass s := fun s => ciInf_le (Set.finite_range D.mass).bddBelow s
    have h1 : (⨅ s, D.mass s) / 2 ≤ D.mass s * D.mass t / (D.mass s + D.mass t) := by
      rw [le_div_iff₀ (add_pos hs ht)]
      have h2 := mul_le_mul_of_nonneg_right (hm s) ht.le
      have h3 := mul_le_mul_of_nonneg_right (hm t) hs.le
      linarith
    rw [mul_comm d]
    exact mul_le_mul (Real.sqrt_le_sqrt h1) (hdf s t hne) hd.le (Real.sqrt_nonneg _)

end Statements

end
end LTIntRelease.LTInt.Ch6
