/- Auxiliary lemmas for Section 6.7 of the paper: Taylor remainders of the continuation along a segment, the
tangent approximation, polynomial maps and the derivatives of a composition. They are not statements of the
paper. -/
import LTIntRelease.Chapter06.Section07.Lemmas.Transport
import LTIntRelease.Chapter06.Core.SharpTaylor
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.MeanValue

namespace LTIntRelease.LTInt.Ch6
open Finset
open scoped TensorProduct
noncomputable section
universe u v w

/-! ### Remainders -/

section Remainders
variable {𝒵 : Type*} [NormedAddCommGroup 𝒵] [NormedSpace ℝ 𝒵] {W : Type*} [NormedAddCommGroup W]
  [NormedSpace ℝ W]

theorem along {F : 𝒵 → W} {z v : 𝒵} {τ : ℝ} (h : DifferentiableAt ℝ F (z + τ • v)) :
    HasDerivAt (fun τ : ℝ => F (z + τ • v)) (fderiv ℝ F (z + τ • v) v) τ := by
  have h1 : HasDerivAt (fun τ : ℝ => z + τ • v) v τ := by
    simpa using ((hasDerivAt_id τ).smul_const v).const_add z
  exact h.hasFDerivAt.comp_hasDerivAt τ h1

theorem along_apply {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {F : 𝒵 → V →L[ℝ] W} {z v : 𝒵}
    {τ : ℝ} (h : DifferentiableAt ℝ F (z + τ • v)) (e : V) :
    HasDerivAt (fun τ : ℝ => F (z + τ • v) e) (fderiv ℝ F (z + τ • v) v e) τ := by
  have h1 := along h
  have h2 := (ContinuousLinearMap.apply ℝ W e).hasFDerivAt.comp_hasDerivAt τ h1
  exact h2

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The remainder of second order along a segment. -/
theorem second_remainder {g : 𝒵 → E} {Ω : Set 𝒵} (hΩ : IsOpen Ω) (hg : ContDiffOn ℝ 2 g Ω) {z v : 𝒵}
    {K : ℝ} (hseg : ∀ τ ∈ Set.Icc (0 : ℝ) 1, z + τ • v ∈ Ω)
    (hK : ∀ τ ∈ Set.Icc (0 : ℝ) 1, ‖fderiv ℝ (fderiv ℝ g) (z + τ • v) v v‖ ≤ K) :
    ‖g (z + v) - g z - fderiv ℝ g z v‖ ≤ K / 2 := by
  have hat : ∀ τ ∈ Set.Icc (0 : ℝ) 1, ContDiffAt ℝ 2 g (z + τ • v) := fun τ hτ =>
    hg.contDiffAt (hΩ.mem_nhds (hseg τ hτ))
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 := P05.sharp_second_remainder (fun τ : ℝ => g (z + τ • v)) (fun τ => fderiv ℝ g (z + τ • v) v)
    (fun τ => fderiv ℝ (fderiv ℝ g) (z + τ • v) v v) K 1 ((norm_nonneg _).trans (hK 0 h0)) zero_le_one
    (fun τ hτ => along ((hat τ hτ).differentiableAt (by norm_num)))
    (fun τ hτ => along_apply (((hat τ hτ).fderiv_right (m := 1) (by norm_num)).differentiableAt le_rfl) v) hK
  simp only [one_smul, zero_smul, add_zero, one_pow, mul_one] at h1
  exact h1

/-- The remainder of third order along a segment. The bound `K` on the norm of the third derivative is written
on its values. -/
theorem third_remainder {g : 𝒵 → E} {Ω : Set 𝒵} (hΩ : IsOpen Ω) (hg : ContDiffOn ℝ 3 g Ω) {z v : 𝒵}
    {K : ℝ} (hseg : ∀ τ ∈ Set.Icc (0 : ℝ) 1, z + τ • v ∈ Ω)
    (hK : ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ a b e, ‖fderiv ℝ (fderiv ℝ (fderiv ℝ g)) (z + τ • v) a b e‖ ≤
      K * ‖a‖ * ‖b‖ * ‖e‖) :
    ‖g (z + v) - g z - fderiv ℝ g z v - (1 / 2 : ℝ) • fderiv ℝ (fderiv ℝ g) z v v‖ ≤ K * ‖v‖ ^ 3 / 6 := by
  have hat : ∀ τ ∈ Set.Icc (0 : ℝ) 1, ContDiffAt ℝ 3 g (z + τ • v) := fun τ hτ =>
    hg.contDiffAt (hΩ.mem_nhds (hseg τ hτ))
  have hat1 : ∀ τ ∈ Set.Icc (0 : ℝ) 1, ContDiffAt ℝ 2 (fderiv ℝ g) (z + τ • v) := fun τ hτ =>
    (hat τ hτ).fderiv_right (m := 2) (by norm_num)
  have hat2 : ∀ τ ∈ Set.Icc (0 : ℝ) 1, ContDiffAt ℝ 1 (fderiv ℝ (fderiv ℝ g)) (z + τ • v) := fun τ hτ =>
    (hat1 τ hτ).fderiv_right (m := 1) (by norm_num)
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h3 : ∀ τ ∈ Set.Icc (0 : ℝ) 1, HasDerivAt (fun τ : ℝ => fderiv ℝ (fderiv ℝ g) (z + τ • v) v v)
      (fderiv ℝ (fderiv ℝ (fderiv ℝ g)) (z + τ • v) v v v) τ := by
    intro τ hτ
    have h4 := along_apply ((hat2 τ hτ).differentiableAt le_rfl) v
    have h5 := (ContinuousLinearMap.apply ℝ E v).hasFDerivAt.comp_hasDerivAt τ h4
    exact h5
  have hb : ∀ τ ∈ Set.Icc (0 : ℝ) 1, ‖fderiv ℝ (fderiv ℝ (fderiv ℝ g)) (z + τ • v) v v v‖ ≤ K * ‖v‖ ^ 3 := by
    intro τ hτ
    refine (hK τ hτ v v v).trans (le_of_eq ?_)
    ring
  have h1 := P05.sharp_third_remainder (fun τ : ℝ => g (z + τ • v)) (fun τ => fderiv ℝ g (z + τ • v) v)
    (fun τ => fderiv ℝ (fderiv ℝ g) (z + τ • v) v v)
    (fun τ => fderiv ℝ (fderiv ℝ (fderiv ℝ g)) (z + τ • v) v v v) (K * ‖v‖ ^ 3) 1
    ((norm_nonneg _).trans (hb 0 h0)) zero_le_one
    (fun τ hτ => along ((hat τ hτ).differentiableAt (by norm_num)))
    (fun τ hτ => along_apply ((hat1 τ hτ).differentiableAt (by norm_num)) v) h3 hb
  simp only [one_smul, zero_smul, add_zero, one_pow, mul_one] at h1
  exact h1

end Remainders

/-- The deviation from the tangent map is Lipschitz on a convex region (Lemma 640). -/
theorem tangent_lipOn {𝒵 : Type w} [NormedAddCommGroup 𝒵] [InnerProductSpace ℝ 𝒵] {E : Type v}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {Ω : Set 𝒵} (hΩ : Convex ℝ Ω) {g : 𝒵 → E}
    {g₁ : 𝒵 → 𝒵 →L[ℝ] E} {g₂ : 𝒵 → 𝒵 →L[ℝ] 𝒵 →L[ℝ] E} (h₁ : ∀ z ∈ Ω, HasFDerivWithinAt g (g₁ z) Ω z)
    (h₂ : ∀ z ∈ Ω, HasFDerivWithinAt g₁ (g₂ z) Ω z) {z₀ : 𝒵} (hz : z₀ ∈ Ω) {ρ K : ℝ}
    (hρ : ∀ z ∈ Ω, ‖z - z₀‖ ≤ ρ) (hK : ∀ z ∈ Ω, ‖g₂ z‖ ≤ K) :
    LipOn Ω (fun z => g z - (0 + (g₁ z₀ : 𝒵 →ₗ[ℝ] E) z) - 0) (ρ * K) := by
  have hK0 : 0 ≤ K := (norm_nonneg (g₂ z₀)).trans (hK z₀ hz)
  have hρ0 : 0 ≤ ρ := (norm_nonneg _).trans (hρ z₀ hz)
  have h3 : ∀ z ∈ Ω, ‖g₁ z - g₁ z₀‖ ≤ ρ * K := fun z hzΩ => by
    have h4 := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le h₂ hK hΩ hz hzΩ
    refine h4.trans ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (hρ z hzΩ) hK0
  have h5 : ∀ z ∈ Ω, HasFDerivWithinAt (fun z => g z - g₁ z₀ z) (g₁ z - g₁ z₀) Ω z := fun z hzΩ =>
    (h₁ z hzΩ).sub (g₁ z₀).hasFDerivWithinAt
  refine ⟨mul_nonneg hρ0 hK0, fun x hx y hy => ?_⟩
  have h6 := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le h5 h3 hΩ hy hx
  have e : ∀ z, g z - (0 + (g₁ z₀ : 𝒵 →ₗ[ℝ] E) z) - 0 = g z - g₁ z₀ z := fun z => by
    rw [zero_add, sub_zero]
    rfl
  show ‖(g x - (0 + (g₁ z₀ : 𝒵 →ₗ[ℝ] E) x) - 0) - (g y - (0 + (g₁ z₀ : 𝒵 →ₗ[ℝ] E) y) - 0)‖ ≤ _
  rw [e, e]
  exact h6

/-! ### Polynomial maps -/

section Polynomial
variable {𝒵 : Type w} [AddCommGroup 𝒵] [Module ℝ 𝒵] {E : Type v} [AddCommGroup E] [Module ℝ E]

/-- A shift of the argument keeps the degree. -/
theorem polynomial_shift {m : ℕ} {g : 𝒵 → E} (hg : g ∈ polynomialMaps 𝒵 E m) (a : 𝒵) :
    (fun z => g (a + z)) ∈ polynomialMaps 𝒵 E m := by
  unfold polynomialMaps at hg
  induction hg using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨k, hk, B, rfl⟩ := hg
    have h1 : (fun z => B fun _ => a + z) =
        ∑ s : Finset (Fin k), fun z => B (s.piecewise (fun _ => z) fun _ => a) := by
      funext z
      rw [Finset.sum_apply, ← B.map_add_univ]
      exact congrArg B (funext fun i => add_comm a z)
    show (fun z => B fun _ => a + z) ∈ polynomialMaps 𝒵 E m
    rw [h1]
    refine Submodule.sum_mem _ fun s _ => Submodule.subset_span ⟨s.card, ?_, B.restr s rfl a, ?_⟩
    · exact (card_le_univ s).trans (by rw [Fintype.card_fin]; exact hk)
    · funext z
      refine congrArg B (funext fun j => ?_)
      show (if j ∈ s then z else a) = if h : j ∈ s then z else a
      by_cases h : j ∈ s
      · rw [if_pos h, dif_pos h]
      · rw [if_neg h, dif_neg h]
  | zero => exact Submodule.zero_mem _
  | add g g' _ _ h h' => exact Submodule.add_mem _ h h'
  | smul t g _ h => exact Submodule.smul_mem _ t h

/-- A homogeneous map of order at most `m`. -/
theorem polynomial_monomial {m k : ℕ} (hk : k ≤ m) (B : MultilinearMap ℝ (fun _ : Fin k => 𝒵) E) :
    (fun z => B fun _ => z) ∈ polynomialMaps 𝒵 E m := Submodule.subset_span ⟨k, hk, B, rfl⟩

end Polynomial

namespace Contrasts
variable {X C S₀ : Type u} [Fintype X] [Fintype C] [Fintype S₀] (D : Contrasts X C S₀)
  {𝒵 : Type w} [NormedAddCommGroup 𝒵] [InnerProductSpace ℝ 𝒵]

/-- The projections of the powers of the residual of the orders zero and one vanish. -/
theorem tensorPower_low {R : X → 𝒵} (hR : ∀ s, D.classMean R s = 0) {k : ℕ} (hk : k < 2) (x : X) :
    D.PU (tensorPower R k) x = 0 := by
  interval_cases k
  · have h1 : tensorPower R 0 = fun _ => PiTensorProduct.tprod ℝ fun _ : Fin 0 => (0 : 𝒵) := by
      funext y
      exact congrArg (PiTensorProduct.tprod ℝ) (funext fun i => i.elim0)
    rw [h1]
    exact D.PU_const _ x
  · obtain ⟨L, hL⟩ : ∃ L : 𝒵 →ₗ[ℝ] PiTensorProduct ℝ (fun _ : Fin 1 => 𝒵),
        ∀ z, L z = PiTensorProduct.tprod ℝ fun _ => z :=
      ⟨(MultilinearMap.ofSubsingleton ℝ 𝒵 (PiTensorProduct ℝ fun _ : Fin 1 => 𝒵) (0 : Fin 1)).symm
        (PiTensorProduct.tprod ℝ), fun _ => rfl⟩
    have h1 : tensorPower R 1 = fun y => L (R y) := funext fun y => (hL (R y)).symm
    rw [h1, D.PU_map L R, D.PU_of_class_zero hR, map_zero]

/-- If the projections of the powers up to the order `m` vanish, then `P_U` annihilates every polynomial map of
the residual of degree at most `m`. -/
theorem polynomial_annihilated {E : Type v} [AddCommGroup E] [Module ℝ E] {R : X → 𝒵} {m : ℕ}
    (h : ∀ k ≤ m, D.PU (tensorPower R k) = 0) {g : 𝒵 → E} (hg : g ∈ polynomialMaps 𝒵 E m) (x : X) :
    D.PU (fun y => g (R y)) x = 0 := by
  unfold polynomialMaps at hg
  induction hg using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨k, hk, B, rfl⟩ := hg
    have h1 : (fun y => B fun _ => R y) = fun y => PiTensorProduct.lift B (tensorPower R k y) :=
      funext fun y => (PiTensorProduct.lift.tprod (φ := B) fun _ => R y).symm
    show D.PU (fun y => B fun _ => R y) x = 0
    rw [h1, D.PU_map (PiTensorProduct.lift B) (tensorPower R k), h k hk]
    exact map_zero _
  | zero => exact D.PU_const 0 x
  | add g g' _ _ h h' =>
    have h1 := D.PU_add (fun y => g (R y)) (fun y => g' (R y)) x
    rw [h, h', add_zero] at h1
    exact h1
  | smul t g _ h =>
    have h1 := D.PU_map (LinearMap.lsmul ℝ E t) (fun y => g (R y)) x
    rw [h, map_zero] at h1
    exact h1

end Contrasts

/-! ### Blocks of the state -/

section Blocks
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {V : ι → Type*} [∀ i, NormedAddCommGroup (V i)]
  [∀ i, InnerProductSpace ℝ (V i)]

theorem sum_blockEmbed (v : PiLp 2 V) : v = ∑ i, blockEmbed i (v i) := by
  refine PiLp.ext fun k => ?_
  show v k = groupCoord k (∑ i, blockEmbed i (v i))
  rw [map_sum, Finset.sum_eq_single k]
  · show v k = Pi.single (f := V) k (v k) k
    rw [Pi.single_eq_same]
  · intro i _ hi
    show Pi.single (f := V) i (v i) k = 0
    exact Pi.single_eq_of_ne hi.symm _
  · exact fun h => absurd (mem_univ k) h

/-- A bilinear form bounded on the blocks. -/
theorem block_form_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (B : PiLp 2 V →L[ℝ] PiLp 2 V →L[ℝ] E) {K : ι → ι → ℝ}
    (hB : ∀ i j (a : V i) (b : V j), ‖B (blockEmbed i a) (blockEmbed j b)‖ ≤ K i j * ‖a‖ * ‖b‖)
    (v : PiLp 2 V) : ‖B v v‖ ≤ ∑ i, ∑ j, K i j * (‖v i‖ * ‖v j‖) := by
  have h1 : B v v = ∑ i, ∑ j, B (blockEmbed i (v i)) (blockEmbed j (v j)) := by
    calc B v v = B (∑ i, blockEmbed i (v i)) (∑ j, blockEmbed j (v j)) := by rw [← sum_blockEmbed v]
      _ = _ := by
        have h2 : ∀ w, B (∑ i, blockEmbed i (v i)) w = ∑ i, B (blockEmbed i (v i)) w := fun w => by
          rw [map_sum, ContinuousLinearMap.sum_apply]
        rw [h2]
        exact sum_congr rfl fun i _ => map_sum _ _ _
  rw [h1]
  refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => (norm_sum_le _ _).trans (sum_le_sum fun j _ => ?_))
  rw [← mul_assoc]
  exact hB i j _ _

end Blocks

/-! ### The derivatives of a composition -/

section Composition
variable {𝒴 : ℕ → Type w} [∀ k, NormedAddCommGroup (𝒴 k)] [∀ k, NormedSpace ℝ (𝒴 k)]

theorem composed_contDiffAt {F : ∀ k, 𝒴 k → 𝒴 (k + 1)} {z : 𝒴 0}
    (hF : ∀ k, ContDiffAt ℝ 2 (F k) (composed F k z)) : ∀ k, ContDiffAt ℝ 2 (composed F k) z
  | 0 => contDiffAt_id
  | k + 1 => (hF k).comp z (composed_contDiffAt hF k)

/-- The chain rule for the first and second derivatives gives the recurrent bounds. -/
theorem composed_bounds {F : ∀ k, 𝒴 k → 𝒴 (k + 1)} {l h : ℕ → ℝ} {Ω : Set (𝒴 0)} (hΩ : IsOpen Ω)
    (hF : ∀ k, ∀ z ∈ Ω, ContDiffAt ℝ 2 (F k) (composed F k z))
    (hl : ∀ k, ∀ z ∈ Ω, ‖fderiv ℝ (F k) (composed F k z)‖ ≤ l k)
    (hh : ∀ k, ∀ z ∈ Ω, ‖fderiv ℝ (fderiv ℝ (F k)) (composed F k z)‖ ≤ h k) :
    ∀ k, ∀ z ∈ Ω, ‖fderiv ℝ (composed F k) z‖ ≤ firstBound l k ∧
      ‖fderiv ℝ (fderiv ℝ (composed F k)) z‖ ≤ secondBound l h k := by
  intro k
  induction k with
  | zero =>
    intro z _
    have h1 : fderiv ℝ (composed F 0) = fun _ => ContinuousLinearMap.id ℝ (𝒴 0) := funext fun z => fderiv_id
    refine ⟨?_, ?_⟩
    · rw [h1]
      exact ContinuousLinearMap.norm_id_le
    · have h2 : fderiv ℝ (fun _ : 𝒴 0 => ContinuousLinearMap.id ℝ (𝒴 0)) z = 0 := fderiv_const_apply _
      rw [h1, h2]
      exact (norm_zero (E := 𝒴 0 →L[ℝ] 𝒴 0 →L[ℝ] 𝒴 0)).le
  | succ k ih =>
    intro z hz
    obtain ⟨ih1, ih2⟩ := ih z hz
    have hl0 : 0 ≤ l k := (norm_nonneg _).trans (hl k z hz)
    have hh0 : 0 ≤ h k := (norm_nonneg (fderiv ℝ (fderiv ℝ (F k)) (composed F k z))).trans (hh k z hz)
    have hL0 : 0 ≤ firstBound l k := (norm_nonneg _).trans ih1
    have hc : ∀ y ∈ Ω, ContDiffAt ℝ 2 (composed F k) y := fun y hy =>
      composed_contDiffAt (fun k => hF k y hy) k
    have hchain : ∀ y ∈ Ω, fderiv ℝ (composed F (k + 1)) y =
        (fderiv ℝ (F k) (composed F k y)).comp (fderiv ℝ (composed F k) y) := fun y hy =>
      fderiv_comp y ((hF k y hy).differentiableAt (by norm_num)) ((hc y hy).differentiableAt (by norm_num))
    refine ⟨?_, ?_⟩
    · rw [hchain z hz]
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul (hl k z hz) ih1 (norm_nonneg _) hl0)
    · have hev : fderiv ℝ (composed F (k + 1)) =ᶠ[nhds z]
          fun y => (fderiv ℝ (F k) (composed F k y)).comp (fderiv ℝ (composed F k) y) :=
        Filter.eventually_of_mem (hΩ.mem_nhds hz) hchain
      have hd1 : HasFDerivAt (fun y => fderiv ℝ (F k) (composed F k y))
          ((fderiv ℝ (fderiv ℝ (F k)) (composed F k z)).comp (fderiv ℝ (composed F k) z)) z :=
        ((((hF k z hz).fderiv_right (m := 1) (by norm_num)).differentiableAt le_rfl).hasFDerivAt).comp z
          ((hc z hz).differentiableAt (by norm_num)).hasFDerivAt
      have hd2 : HasFDerivAt (fderiv ℝ (composed F k)) (fderiv ℝ (fderiv ℝ (composed F k)) z) z :=
        (((hc z hz).fderiv_right (m := 1) (by norm_num)).differentiableAt le_rfl).hasFDerivAt
      have hd := hd1.clm_comp hd2
      rw [hev.fderiv_eq, hd.fderiv]
      have hS0 : 0 ≤ secondBound l h k :=
        (norm_nonneg (fderiv ℝ (fderiv ℝ (composed F k)) z)).trans ih2
      refine ContinuousLinearMap.opNorm_le_bound _
        (add_nonneg (mul_nonneg hh0 (sq_nonneg _)) (mul_nonneg hl0 hS0)) fun v => ?_
      have hv := norm_nonneg v
      show ‖(fderiv ℝ (F k) (composed F k z)).comp (fderiv ℝ (fderiv ℝ (composed F k)) z v) +
        (fderiv ℝ (fderiv ℝ (F k)) (composed F k z) (fderiv ℝ (composed F k) z v)).comp
          (fderiv ℝ (composed F k) z)‖ ≤ (h k * firstBound l k ^ 2 + l k * secondBound l h k) * ‖v‖
      have h1 : ‖(fderiv ℝ (F k) (composed F k z)).comp (fderiv ℝ (fderiv ℝ (composed F k)) z v)‖ ≤
          l k * (secondBound l h k * ‖v‖) :=
        (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul (hl k z hz)
          (((fderiv ℝ (fderiv ℝ (composed F k)) z).le_opNorm v).trans (mul_le_mul_of_nonneg_right ih2 hv))
          (norm_nonneg _) hl0)
      have h2 : ‖fderiv ℝ (fderiv ℝ (F k)) (composed F k z) (fderiv ℝ (composed F k) z v)‖ ≤
          h k * (firstBound l k * ‖v‖) :=
        ((fderiv ℝ (fderiv ℝ (F k)) (composed F k z)).le_opNorm _).trans (mul_le_mul (hh k z hz)
          (((fderiv ℝ (composed F k) z).le_opNorm v).trans (mul_le_mul_of_nonneg_right ih1 hv))
          (norm_nonneg _) hh0)
      have h3 : ‖(fderiv ℝ (fderiv ℝ (F k)) (composed F k z) (fderiv ℝ (composed F k) z v)).comp
          (fderiv ℝ (composed F k) z)‖ ≤ h k * (firstBound l k * ‖v‖) * firstBound l k :=
        (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul h2 ih1 (norm_nonneg _)
          (mul_nonneg hh0 (mul_nonneg hL0 hv)))
      refine (norm_add_le _ _).trans ?_
      have h4 : (h k * firstBound l k ^ 2 + l k * secondBound l h k) * ‖v‖ =
          l k * (secondBound l h k * ‖v‖) + h k * (firstBound l k * ‖v‖) * firstBound l k := by ring
      rw [h4]
      exact add_le_add h1 h3

end Composition
end
end LTIntRelease.LTInt.Ch6
