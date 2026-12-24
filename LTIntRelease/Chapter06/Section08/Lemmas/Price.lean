/- Auxiliary lemmas for the proofs of Theorem 652, Lemma 655, Theorem 661 and Corollary 662 of
Section 6.8 of the paper. They are not statements of the paper;
the statements are in `Section08.lean`. -/
import LTIntRelease.Chapter06.Section08.Lemmas.Joint

namespace LTIntRelease.LTInt.Ch6
open Finset
noncomputable section
universe u v w z
section Statements
variable {X : Type u} [Fintype X] {C : Type u} [Fintype C] {I : Type u} [Fintype I]
  {K : I → Type v} [∀ i, NormedAddCommGroup (K i)] [∀ i, InnerProductSpace ℝ (K i)]
  {W : Type w} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

/-! ### Theorem 652. Price of the residual path -/

/-- The value of a sum of elements of `PiLp` at a coordinate. -/
theorem price_pilp_sum_apply {ι κ : Type*} {β : ι → Type*} [∀ i, SeminormedAddCommGroup (β i)]
    (s : Finset κ) (f : κ → PiLp 2 β) (i : ι) : (∑ y ∈ s, f y) i = ∑ y ∈ s, f y i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [sum_insert ha, sum_insert ha, PiLp.add_apply, ih]

/-- The response norm is the norm of an isometric embedding. -/
theorem price_ctxNorm_eq (T : PortState X C I K W) (ι : (C → W) →ₗ[ℝ] PiLp 2 (fun _ : C => W))
    (hι : ∀ f, ‖ι f‖ ^ 2 = ∑ c, T.ν c * ‖f c‖ ^ 2) (f : C → W) : T.ctxNorm f = ‖ι f‖ := by
  unfold PortState.ctxNorm
  rw [← hι f, Real.sqrt_sq (norm_nonneg _)]

/-- The squared response norm. -/
theorem price_ctxNorm_sq (T : PortState X C I K W) (f : C → W) :
    T.ctxNorm f ^ 2 = ∑ c, T.ν c * ‖f c‖ ^ 2 :=
  Real.sq_sqrt (sum_nonneg fun c _ => mul_nonneg (T.ν_pos c).le (sq_nonneg _))

/-- The response norm satisfies the triangle inequality for differences. -/
theorem price_ctxNorm_triangle (T : PortState X C I K W) (f g h : C → W) :
    T.ctxNorm (f - h) ≤ T.ctxNorm (f - g) + T.ctxNorm (g - h) := by
  obtain ⟨ι, hι⟩ := joint_gap_lift T.ν (fun c => (T.ν_pos c).le) (W := W)
  rw [price_ctxNorm_eq T ι hι (f - h), price_ctxNorm_eq T ι hι (f - g),
    price_ctxNorm_eq T ι hι (g - h), map_sub, map_sub, map_sub]
  have := norm_add_le (ι f - ι g) (ι g - ι h)
  rwa [sub_add_sub_cancel] at this

/-- The response norm of zero. -/
theorem price_ctxNorm_zero (T : PortState X C I K W) : T.ctxNorm (0 : C → W) = 0 := by
  simp [PortState.ctxNorm]

/-- A response of norm at most zero vanishes. -/
theorem price_ctxNorm_eq_zero (T : PortState X C I K W) (g : C → W) (h : T.ctxNorm g ≤ 0) :
    g = 0 := by
  have h0 : T.ctxNorm g = 0 := le_antisymm h (Real.sqrt_nonneg _)
  have h1 : ∑ c, T.ν c * ‖g c‖ ^ 2 = 0 := by rw [← price_ctxNorm_sq, h0]; norm_num
  funext c
  have h2 := (sum_eq_zero_iff_of_nonneg (fun c _ => mul_nonneg (T.ν_pos c).le (sq_nonneg _))).1
    h1 c (mem_univ c)
  rcases mul_eq_zero.1 h2 with h3 | h3
  · exact absurd h3 (T.ν_pos c).ne'
  · exact norm_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 h3)

/-- Telescoping along a chain of replacements of one coordinate. -/
theorem price_telescope {ι : Type*} [DecidableEq ι] {α : Type*} (d : α → α → ℝ)
    (htri : ∀ p q r, d p r ≤ d p q + d q r) (mix : Finset ι → α) (w : ι → ℝ)
    (h0 : d (mix ∅) (mix ∅) ≤ 0)
    (hstep : ∀ s a, a ∉ s → d (mix s) (mix (insert a s)) ≤ w a) (s : Finset ι) :
    d (mix ∅) (mix s) ≤ ∑ i ∈ s, w i := by
  induction s using Finset.induction_on with
  | empty => simpa using h0
  | @insert a s ha ih =>
    rw [sum_insert ha]
    have h1 := htri (mix ∅) (mix s) (mix (insert a s))
    have h2 := hstep s a ha
    linarith

open Classical in
/-- Replacing the residuals one port at a time. -/
theorem price_residual_telescope (T : PortPrice X C I K W) (j u v : ∀ i, K i)
    (hreg : ∀ s : Finset I, (j, fun i => if i ∈ s then v i else u i) ∈ T.region) :
    T.ctxNorm (T.G j u - T.G j v) ≤ ∑ i, T.LR i * ‖u i - v i‖ := by
  have hstep : ∀ (s : Finset I) (a : I), a ∉ s →
      T.ctxNorm (T.G j (fun i => if i ∈ s then v i else u i) -
        T.G j (fun i => if i ∈ insert a s then v i else u i)) ≤ T.LR a * ‖u a - v a‖ := by
    intro s a ha
    have h := T.residual_bound j (fun i => if i ∈ s then v i else u i)
      (fun i => if i ∈ insert a s then v i else u i) a (hreg s) (hreg (insert a s)) (by
        intro k hk
        by_cases hks : k ∈ s
        · simp [hks]
        · simp [hks, hk])
    have e : ‖(fun i => if i ∈ s then v i else u i) a -
        (fun i => if i ∈ insert a s then v i else u i) a‖ = ‖u a - v a‖ := by
      simp [ha]
    rw [e] at h
    exact h
  have key := price_telescope (fun p q : ∀ i, K i => T.ctxNorm (T.G j p - T.G j q))
    (fun p q r => price_ctxNorm_triangle T.toPortState (T.G j p) (T.G j q) (T.G j r))
    (fun s : Finset I => fun i => if i ∈ s then v i else u i) (fun i => T.LR i * ‖u i - v i‖)
    (by simp [price_ctxNorm_zero]) hstep Finset.univ
  simpa using key

open Classical in
/-- Replacing the records one port at a time. -/
theorem price_record_telescope (T : PortPrice X C I K W) (r u v : ∀ i, K i)
    (hreg : ∀ s : Finset I, (fun i => if i ∈ s then v i else u i, r) ∈ T.region) :
    T.ctxNorm (T.G u r - T.G v r) ≤ ∑ i, T.LJ i * ‖u i - v i‖ := by
  have hstep : ∀ (s : Finset I) (a : I), a ∉ s →
      T.ctxNorm (T.G (fun i => if i ∈ s then v i else u i) r -
        T.G (fun i => if i ∈ insert a s then v i else u i) r) ≤ T.LJ a * ‖u a - v a‖ := by
    intro s a ha
    have h := T.record_bound (fun i => if i ∈ s then v i else u i)
      (fun i => if i ∈ insert a s then v i else u i) r a (hreg s) (hreg (insert a s)) (by
        intro k hk
        by_cases hks : k ∈ s
        · simp [hks]
        · simp [hks, hk])
    have e : ‖(fun i => if i ∈ s then v i else u i) a -
        (fun i => if i ∈ insert a s then v i else u i) a‖ = ‖u a - v a‖ := by
      simp [ha]
    rw [e] at h
    exact h
  have key := price_telescope (fun p q : ∀ i, K i => T.ctxNorm (T.G p r - T.G q r))
    (fun p q r' => by
      have := price_ctxNorm_triangle T.toPortState (T.G p r) (T.G q r) (T.G r' r)
      exact this)
    (fun s : Finset I => fun i => if i ∈ s then v i else u i) (fun i => T.LJ i * ‖u i - v i‖)
    (by simp [price_ctxNorm_zero]) hstep Finset.univ
  simpa using key

open Classical in
/-- Mixed states of the residual telescope lie in the region. -/
theorem price_mix_res (T : PortPrice X C I K W) (hT : T.Independent) (j : ∀ i, K i)
    (hj : ∀ i, j i = 0 ∨ ∃ x, j i = T.J i x) (u v : ∀ i, K i)
    (hu : ∀ i, ∃ x, u i = T.R i x) (hv : ∀ i, ∃ x, v i = T.R i x) (s : Finset I) :
    (j, fun i => if i ∈ s then v i else u i) ∈ T.region := by
  refine hT j _ hj fun i => ?_
  by_cases hi : i ∈ s
  · simpa [hi] using hv i
  · simpa [hi] using hu i

open Classical in
/-- Mixed states of the record telescope lie in the region. -/
theorem price_mix_rec (T : PortPrice X C I K W) (hT : T.Independent) (r : ∀ i, K i)
    (hr : ∀ i, ∃ x, r i = T.R i x) (u v : ∀ i, K i)
    (hu : ∀ i, u i = 0 ∨ ∃ x, u i = T.J i x) (hv : ∀ i, v i = 0 ∨ ∃ x, v i = T.J i x)
    (s : Finset I) :
    (fun i => if i ∈ s then v i else u i, r) ∈ T.region := by
  refine hT _ r (fun i => ?_) hr
  by_cases hi : i ∈ s
  · simpa [hi] using hv i
  · simpa [hi] using hu i

/-- The root-mean-square norm of a finite sum of functions. -/
theorem price_rowNorm_sum_le {Z : Type u} [Fintype Z] (ω : Z → ℝ) (hω : ∀ z, 0 ≤ ω z)
    {ι : Type*} (u : ι → Z → ℝ) (s : Finset ι) :
    rowNorm ω (fun z => ∑ i ∈ s, u i z) ≤ ∑ i ∈ s, rowNorm ω (u i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [rowNorm]
  | @insert a s ha ih =>
    simp only [sum_insert ha]
    exact (joint_gap_rowNorm_add_le hω (u a) (fun z => ∑ i ∈ s, u i z)).trans (by linarith)

/-- Scaling of the root-mean-square norm of a norm. -/
theorem price_rowNorm_smul {Z : Type u} [Fintype Z] (ω : Z → ℝ) {V : Type*}
    [NormedAddCommGroup V] (l : ℝ) (hl : 0 ≤ l) (J : Z → V) :
    rowNorm ω (fun z => l * ‖J z‖) = l * rowNorm ω J := by
  unfold rowNorm
  have h : ∀ z, ω z * ‖l * ‖J z‖‖ ^ 2 = l ^ 2 * (ω z * ‖J z‖ ^ 2) := by
    intro z
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hl (norm_nonneg _))]
    ring
  simp only [h, ← mul_sum]
  rw [Real.sqrt_mul (sq_nonneg l), Real.sqrt_sq hl]

/-- The norm of a real function dominated by a weighted sum of norms. -/
theorem price_rowNorm_le_sum {Z : Type u} [Fintype Z] (ω : Z → ℝ) (hω : ∀ z, 0 ≤ ω z)
    {ι : Type*} [Fintype ι] {M : ι → Type*} [∀ i, NormedAddCommGroup (M i)]
    (F : Z → ℝ) (l : ι → ℝ) (hl : ∀ i, 0 ≤ l i) (J : ∀ i, Z → M i)
    (hF : ∀ z, |F z| ≤ ∑ i, l i * ‖J i z‖) :
    rowNorm ω F ≤ ∑ i, l i * rowNorm ω (J i) := by
  have h1 : rowNorm ω F ≤ rowNorm ω (fun z => ∑ i, l i * ‖J i z‖) := by
    unfold rowNorm
    apply Real.sqrt_le_sqrt
    refine sum_le_sum fun z _ => mul_le_mul_of_nonneg_left ?_ (hω z)
    have h0 : 0 ≤ ∑ i, l i * ‖J i z‖ := sum_nonneg fun i _ => mul_nonneg (hl i) (norm_nonneg _)
    show ‖F z‖ ^ 2 ≤ ‖∑ i, l i * ‖J i z‖‖ ^ 2
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg h0]
    exact pow_le_pow_left₀ (abs_nonneg _) (hF z) 2
  refine h1.trans ?_
  have h2 := price_rowNorm_sum_le ω hω (fun i z => l i * ‖J i z‖) univ
  calc _ ≤ ∑ i, rowNorm ω (fun z => l i * ‖J i z‖) := h2
    _ = _ := sum_congr rfl fun i _ => price_rowNorm_smul ω (l i) (hl i) (J i)

/-- The table norm is the root-mean-square norm of the response norms. -/
theorem price_tableNorm_eq (T : PortState X C I K W) (Z : X → C → W) :
    tableNorm T.μ T.ν Z = rowNorm T.μ (fun x => T.ctxNorm (Z x)) := by
  unfold tableNorm rowNorm
  congr 1
  refine sum_congr rfl fun x _ => ?_
  simp only [Real.norm_eq_abs, sq_abs, price_ctxNorm_sq, mul_sum]
  exact sum_congr rfl fun c _ => by ring

/-- The coefficients of the residual of a port vanish. -/
theorem price_R_coef (T : PortState X C I K W) (i : I) (j : Fin T.r) :
    ∑ y, (T.μ y * T.H.h j y) • T.R i y = 0 := by
  have h1 : ∑ y, (T.μ y * T.H.h j y) • T.J i y = ∑ y, (T.μ y * T.H.h j y) • T.Z i y :=
    joint_gap_coef_proj T.H (T.Z i) j
  have h2 : ∑ y, (T.μ y * T.H.h j y) • T.z₀ i = 0 := by
    rw [← sum_smul, T.H.centered j, zero_smul]
  have h3 : ∀ y, T.R i y = T.Z i y - T.z₀ i - T.J i y := fun y => rfl
  simp only [h3, smul_sub, sum_sub_distrib, h1, h2, sub_zero, sub_self]

/-- The residual of a port is centered. -/
theorem price_R_center (T : PortState X C I K W) (i : I) : ∑ x, T.μ x • T.R i x = 0 := by
  have h1 : ∑ x, T.μ x • T.J i x = 0 := joint_gap_center_proj T.H (T.Z i)
  have h2 : ∑ x, T.μ x • T.z₀ i = T.z₀ i := by rw [← sum_smul, T.μ_sum, one_smul]
  have h3 : ∑ x, T.μ x • T.Z i x = T.z₀ i := rfl
  have h4 : ∀ y, T.R i y = T.Z i y - T.z₀ i - T.J i y := fun y => rfl
  simp only [h4, smul_sub, sum_sub_distrib, h1, h2, h3, sub_self, sub_zero]

/-- The bound on the projection of a response whose differences are dominated by the differences
of a centered table orthogonal to `H`. -/
theorem price_neutral_bound (T : PortState X C I K W) {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (g : X → C → W) (D : X → V)
    (hDc : ∀ j, ∑ y, (T.μ y * T.H.h j y) • D y = 0) (hD0 : ∑ x, T.μ x • D x = 0)
    (hg : ∀ x x', T.ctxNorm (g x - g x') ≤ ‖D x - D x'‖) :
    tableNorm T.μ T.ν (T.H.Q T.ν g) ≤ T.H.α * rowNorm T.μ D := by
  have hμ : ∀ x, 0 ≤ T.μ x := fun x => (T.μ_pos x).le
  have hν : ∀ c, 0 ≤ T.ν c := fun c => (T.ν_pos c).le
  obtain ⟨ι, hι⟩ := joint_gap_lift T.ν hν (W := W)
  refine (joint_gap_Q_le_proj T.H hμ T.ν T.ν_sum g).trans ?_
  rw [joint_gap_tableNorm_eq T.ν ι hι]
  simp only [joint_gap_lift_proj]
  show Real.sqrt (∑ x, T.μ x * ‖T.H.proj (fun y => ι (g y)) x‖ ^ 2) ≤ _
  have := joint_gap_proj_le T.H hμ T.μ_sum (fun y => ι (g y)) D 1 zero_le_one hDc hD0
    (fun x x' => by
      rw [← map_sub, ← price_ctxNorm_eq T ι hι, one_mul]
      exact hg x x')
  rwa [mul_one] at this

/-- A direct sum of the ports whose differences dominate the weighted sum of the port differences,
with the root-mean-square norm at most the weighted sum of the port norms. -/
theorem price_direct_sum {Y : Type u} [Fintype Y] {ι : Type u} [Fintype ι] {M : ι → Type v}
    [∀ i, NormedAddCommGroup (M i)] [∀ i, InnerProductSpace ℝ (M i)]
    (μ : Y → ℝ) (hμ : ∀ x, 0 < μ x) (l : ι → ℝ) (hl : ∀ i, 0 ≤ l i) (R : ∀ i, Y → M i) :
    ∃ D : Y → PiLp 2 M,
      (∀ x x', ∑ i, l i * ‖R i x - R i x'‖ ≤ ‖D x - D x'‖) ∧
      rowNorm μ D ≤ ∑ i, l i * rowNorm μ (R i) ∧
      (∀ a : Y → ℝ, (∀ i, ∑ y, a y • R i y = 0) → ∑ y, a y • D y = 0) := by
  classical
  set n : ι → ℝ := fun i => rowNorm μ (R i) with hn
  have hn0 : ∀ i, 0 ≤ n i := fun i => Real.sqrt_nonneg _
  have hnsq : ∀ i, n i ^ 2 = ∑ x, μ x * ‖R i x‖ ^ 2 := fun i =>
    Real.sq_sqrt (sum_nonneg fun x _ => mul_nonneg (hμ x).le (sq_nonneg _))
  have hnz : ∀ i, n i = 0 → ∀ x, R i x = 0 := by
    intro i hi x
    have h0 : ∑ x, μ x * ‖R i x‖ ^ 2 = 0 := by rw [← hnsq, hi]; norm_num
    have h1 := (sum_eq_zero_iff_of_nonneg
      (fun x _ => mul_nonneg (hμ x).le (sq_nonneg _))).1 h0 x (mem_univ x)
    rcases mul_eq_zero.1 h1 with h2 | h2
    · exact absurd h2 (hμ x).ne'
    · exact norm_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 h2)
  set B : ℝ := ∑ i, l i * n i with hB
  have hB0 : 0 ≤ B := sum_nonneg fun i _ => mul_nonneg (hl i) (hn0 i)
  set c : ι → ℝ := fun i => Real.sqrt (l i * B / n i) with hc
  have hc2 : ∀ i, c i ^ 2 = l i * B / n i := fun i =>
    Real.sq_sqrt (div_nonneg (mul_nonneg (hl i) hB0) (hn0 i))
  have hcn : ∀ i, c i ^ 2 * n i ^ 2 = l i * B * n i := by
    intro i
    by_cases h : n i = 0
    · simp [h]
    · rw [hc2, div_mul_eq_mul_div, div_eq_iff h]
      ring
  obtain ⟨D, hD⟩ : ∃ D : Y → PiLp 2 M, ∀ x i, D x i = c i • R i x :=
    ⟨fun x => (WithLp.equiv 2 (∀ i, M i)).symm (fun i => c i • R i x), fun x i => rfl⟩
  have hDnorm : ∀ x x', ‖D x - D x'‖ ^ 2 = ∑ i, c i ^ 2 * ‖R i x - R i x'‖ ^ 2 := by
    intro x x'
    rw [PiLp.norm_sq_eq_of_L2]
    refine sum_congr rfl fun i _ => ?_
    rw [PiLp.sub_apply, hD, hD, ← smul_sub, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  refine ⟨D, ?_, ?_, ?_⟩
  · intro x x'
    have hdz : ∀ i, n i = 0 → ‖R i x - R i x'‖ = 0 := fun i hi => by simp [hnz i hi]
    have hfg : ∀ i, l i * ‖R i x - R i x'‖ =
        (c i * ‖R i x - R i x'‖) * Real.sqrt (l i * n i / B) := by
      intro i
      by_cases h : n i = 0
      · simp [hdz i h]
      · have hpos : 0 < n i := lt_of_le_of_ne (hn0 i) (Ne.symm h)
        by_cases hBz : B = 0
        · have hle : l i * n i ≤ B :=
            single_le_sum (f := fun i => l i * n i) (fun i _ => mul_nonneg (hl i) (hn0 i))
              (mem_univ i)
          have hli : l i = 0 := by
            rcases mul_eq_zero.1 (le_antisymm (hBz ▸ hle) (mul_nonneg (hl i) (hn0 i))) with h1 | h1
            · exact h1
            · exact absurd h1 h
          simp [hli]
        · have hBpos : 0 < B := lt_of_le_of_ne hB0 (Ne.symm hBz)
          have e : c i * Real.sqrt (l i * n i / B) = l i := by
            rw [hc]
            show Real.sqrt (l i * B / n i) * Real.sqrt (l i * n i / B) = l i
            rw [← Real.sqrt_mul (div_nonneg (mul_nonneg (hl i) hB0) (hn0 i))]
            have e2 : l i * B / n i * (l i * n i / B) = l i ^ 2 := by
              field_simp
              ring
            rw [e2, Real.sqrt_sq (hl i)]
          calc l i * ‖R i x - R i x'‖ = (c i * Real.sqrt (l i * n i / B)) * ‖R i x - R i x'‖ := by
                rw [e]
            _ = _ := by ring
    have hg1 : ∑ i, Real.sqrt (l i * n i / B) ^ 2 ≤ 1 := by
      have e : ∀ i, Real.sqrt (l i * n i / B) ^ 2 = l i * n i / B := fun i =>
        Real.sq_sqrt (div_nonneg (mul_nonneg (hl i) (hn0 i)) hB0)
      simp only [e]
      by_cases hBz : B = 0
      · simp [hBz]
      · rw [← sum_div, ← hB, div_self hBz]
    have hCS := Finset.sum_mul_sq_le_sq_mul_sq univ (fun i => c i * ‖R i x - R i x'‖)
      (fun i => Real.sqrt (l i * n i / B))
    have hS : ∑ i, (c i * ‖R i x - R i x'‖) ^ 2 = ‖D x - D x'‖ ^ 2 := by
      rw [hDnorm]
      exact sum_congr rfl fun i _ => by ring
    have hS0 : 0 ≤ ∑ i, (c i * ‖R i x - R i x'‖) ^ 2 := sum_nonneg fun i _ => sq_nonneg _
    refine price_le_of_sq_le (norm_nonneg _) ?_
    calc (∑ i, l i * ‖R i x - R i x'‖) ^ 2
        = (∑ i, (c i * ‖R i x - R i x'‖) * Real.sqrt (l i * n i / B)) ^ 2 := by
          rw [sum_congr rfl fun i _ => hfg i]
      _ ≤ (∑ i, (c i * ‖R i x - R i x'‖) ^ 2) * ∑ i, Real.sqrt (l i * n i / B) ^ 2 := hCS
      _ ≤ (∑ i, (c i * ‖R i x - R i x'‖) ^ 2) * 1 := mul_le_mul_of_nonneg_left hg1 hS0
      _ = ‖D x - D x'‖ ^ 2 := by rw [mul_one, hS]
  · have hsum : ∑ x, μ x * ‖D x‖ ^ 2 = B ^ 2 := by
      calc ∑ x, μ x * ‖D x‖ ^ 2 = ∑ x, ∑ i, c i ^ 2 * (μ x * ‖R i x‖ ^ 2) := by
            refine sum_congr rfl fun x _ => ?_
            rw [PiLp.norm_sq_eq_of_L2, mul_sum]
            refine sum_congr rfl fun i _ => ?_
            rw [hD, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
            ring
        _ = ∑ i, c i ^ 2 * ∑ x, μ x * ‖R i x‖ ^ 2 := by
            rw [sum_comm]
            exact sum_congr rfl fun i _ => by rw [mul_sum]
        _ = ∑ i, c i ^ 2 * n i ^ 2 := by simp only [hnsq]
        _ = ∑ i, l i * B * n i := sum_congr rfl fun i _ => hcn i
        _ = B * B := by
            rw [hB, mul_sum]
            exact sum_congr rfl fun i _ => by ring
        _ = B ^ 2 := by ring
    show Real.sqrt (∑ x, μ x * ‖D x‖ ^ 2) ≤ B
    rw [hsum, Real.sqrt_sq hB0]
  · intro a ha
    refine PiLp.ext fun i => ?_
    rw [price_pilp_sum_apply]
    simp only [PiLp.smul_apply, hD]
    have e : ∑ y, a y • c i • R i y = c i • ∑ y, a y • R i y := by
      simp only [smul_sum, smul_comm (a _) (c i)]
    rw [e, ha i, smul_zero]
    rfl

/-- The sum over the pairs of rows of the squares of a quantity dominated by the differences of centered
tables. -/
theorem price_pair_sq {Y : Type u} [Fintype Y] (μ : Y → ℝ) (hμ : ∀ x, 0 ≤ μ x) (hsum : ∑ x, μ x = 1)
    {ι : Type*} [Fintype ι] {M : ι → Type*} [∀ i, NormedAddCommGroup (M i)]
    [∀ i, InnerProductSpace ℝ (M i)] (l : ι → ℝ) (hl : ∀ i, 0 ≤ l i) (J : ∀ i, Y → M i)
    (hJ : ∀ i, ∑ x, μ x • J i x = 0) (F : Y → Y → ℝ) (hF0 : ∀ x y, 0 ≤ F x y)
    (hF : ∀ x y, F x y ≤ ∑ i, l i * ‖J i x - J i y‖) :
    ∑ x, ∑ y, μ x * μ y * F x y ^ 2 ≤ 2 * (∑ i, l i * rowNorm μ (J i)) ^ 2 := by
  have hω : ∀ p : Y × Y, 0 ≤ μ p.1 * μ p.2 := fun p => mul_nonneg (hμ _) (hμ _)
  have h1 : rowNorm (fun p : Y × Y => μ p.1 * μ p.2) (fun p => F p.1 p.2) ≤
      ∑ i, l i * rowNorm (fun p : Y × Y => μ p.1 * μ p.2) (fun p => J i p.1 - J i p.2) :=
    price_rowNorm_le_sum _ hω _ l hl (fun i p => J i p.1 - J i p.2) fun p => by
      show |F p.1 p.2| ≤ _
      rw [abs_of_nonneg (hF0 _ _)]
      exact hF _ _
  have h2 : ∀ i, rowNorm (fun p : Y × Y => μ p.1 * μ p.2) (fun p => J i p.1 - J i p.2) =
      Real.sqrt 2 * rowNorm μ (J i) := by
    intro i
    unfold rowNorm
    rw [← Real.sqrt_mul zero_le_two]
    congr 1
    simp only [Fintype.sum_prod_type]
    exact joint_gap_pair_mu hsum (J i) (hJ i)
  have h3 : rowNorm (fun p : Y × Y => μ p.1 * μ p.2) (fun p => F p.1 p.2) ^ 2 =
      ∑ x, ∑ y, μ x * μ y * F x y ^ 2 := by
    unfold rowNorm
    rw [Real.sq_sqrt (sum_nonneg fun p _ => mul_nonneg (hω p) (sq_nonneg _)), Fintype.sum_prod_type]
    simp only [Real.norm_eq_abs, sq_abs]
  have h4 : ∑ i, l i * rowNorm (fun p : Y × Y => μ p.1 * μ p.2) (fun p => J i p.1 - J i p.2) =
      Real.sqrt 2 * ∑ i, l i * rowNorm μ (J i) := by
    rw [mul_sum]
    exact sum_congr rfl fun i _ => by rw [h2 i]; ring
  rw [h4] at h1
  rw [← h3]
  refine (pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2).trans (le_of_eq ?_)
  rw [mul_pow, Real.sq_sqrt zero_le_two]

open Classical in
/-- For a fixed record the projection of the response is bounded by the cost of the residual. -/
theorem price_fixed_record (T : PortPrice X C I K W) (hT : T.Independent) (j : ∀ i, K i)
    (hj : ∀ i, j i = 0 ∨ ∃ x, j i = T.J i x) :
    tableNorm T.μ T.ν (T.H.Q T.ν fun x => T.G j (T.residuals x)) ≤ T.H.α * T.B := by
  obtain ⟨D, hD1, hD2, hD3⟩ := price_direct_sum T.μ T.μ_pos T.LR T.LR_nonneg T.R
  have h1 := price_neutral_bound T.toPortState (fun x => T.G j (T.residuals x)) D
    (fun k => hD3 (fun y => T.μ y * T.H.h k y) (fun i => price_R_coef T.toPortState i k))
    (hD3 T.μ (fun i => price_R_center T.toPortState i)) fun x x' =>
      le_trans (price_residual_telescope T j (T.residuals x) (T.residuals x') fun s =>
        price_mix_res T hT j hj (T.residuals x) (T.residuals x') (fun i => ⟨x, rfl⟩)
          (fun i => ⟨x', rfl⟩) s) (hD1 x x')
  exact h1.trans (mul_le_mul_of_nonneg_left hD2 (alpha_lt_one T.H).1)

/-- The projection of a table does not exceed the table. -/
theorem price_Q_le (T : PortState X C I K W) (Z : X → C → W) :
    tableNorm T.μ T.ν (T.H.Q T.ν Z) ≤ tableNorm T.μ T.ν Z :=
  (joint_gap_Q_le_proj T.H (fun x => (T.μ_pos x).le) T.ν T.ν_sum _).trans
    (joint_gap_proj_le_self T.H (fun x => (T.μ_pos x).le) T.ν (fun c => (T.ν_pos c).le) _)

open Classical in
/-- `a ≤ b + ‖Q Y⁻‖`: the return of the records costs at most `b`. -/
theorem price_a_le (T : PortPrice X C I K W) (hT : T.Independent) :
    T.a ≤ T.b + tableNorm T.μ T.ν (T.H.Q T.ν T.Yneg) := by
  have hμ : ∀ x, 0 ≤ T.μ x := fun x => (T.μ_pos x).le
  have hν : ∀ c, 0 ≤ T.ν c := fun c => (T.ν_pos c).le
  have hb : tableNorm T.μ T.ν (T.Y - T.Yneg) ≤ T.b := by
    rw [price_tableNorm_eq T.toPortState]
    refine price_rowNorm_le_sum T.μ hμ (fun x => T.ctxNorm ((T.Y - T.Yneg) x)) T.LJ
      T.LJ_nonneg T.J ?_
    intro x
    show |T.ctxNorm (T.Y x - T.Yneg x)| ≤ _
    rw [abs_of_nonneg (show 0 ≤ T.ctxNorm (T.Y x - T.Yneg x) from Real.sqrt_nonneg _)]
    refine le_trans (price_record_telescope T (T.residuals x) (T.records x) 0 (fun s =>
      price_mix_rec T hT (T.residuals x) (fun i => ⟨x, rfl⟩) (T.records x) 0
        (fun i => Or.inr ⟨x, rfl⟩) (fun i => Or.inl rfl) s)) (le_of_eq ?_)
    refine sum_congr rfl fun i _ => ?_
    simp [PortState.records]
  have hQ : T.H.Q T.ν T.Y = T.H.Q T.ν T.Yneg + T.H.Q T.ν (T.Y - T.Yneg) := by
    rw [← joint_gap_Q_add, add_sub_cancel]
  have e : T.a = tableNorm T.μ T.ν (T.H.Q T.ν T.Y) := rfl
  rw [e, hQ]
  have h3 := joint_gap_tableNorm_add_le hμ T.ν hν (T.H.Q T.ν T.Yneg)
    (T.H.Q T.ν (T.Y - T.Yneg))
  have h4 := price_Q_le T.toPortState (T.Y - T.Yneg)
  linarith

open Classical in
/-- The first estimates of the price, which do not need the positivity of `a`. -/
theorem price_estimates (T : PortPrice X C I K W) (hT : T.Independent) :
    tableNorm T.μ T.ν (T.H.Q T.ν T.Yneg) ≤ T.H.α * T.B ∧ T.a ≤ T.b + T.H.α * T.B := by
  have h1 : tableNorm T.μ T.ν (T.H.Q T.ν T.Yneg) ≤ T.H.α * T.B :=
    price_fixed_record T hT 0 fun i => Or.inl rfl
  exact ⟨h1, (price_a_le T hT).trans (by linarith)⟩

/-- The cost of the residual is nonnegative. -/
theorem price_B_nonneg (T : PortPrice X C I K W) : 0 ≤ T.B :=
  sum_nonneg fun i _ => mul_nonneg (T.LR_nonneg i) (Real.sqrt_nonneg _)

open Classical in
/-- The price is at least `a + (1 - α) B`. -/
theorem price_cost_ge (T : PortPrice X C I K W) (hT : T.Independent) :
    T.a + (1 - T.H.α) * T.B ≤ T.cost := by
  obtain ⟨-, h2⟩ := price_estimates T hT
  unfold PortPrice.cost
  linarith

open Classical in
/-- The cost of the residual is bounded through the price. -/
theorem price_B_le (T : PortPrice X C I K W) (hT : T.Independent) :
    T.B ≤ (T.cost - T.a) / (1 - T.H.α) := by
  have hα := alpha_lt_one T.H
  have h3 := price_cost_ge T hT
  rw [le_div_iff₀ (by linarith [hα.2])]
  linarith

/-- The participation is at least `a - ‖Q Y⁻‖`. -/
theorem price_participation_neg (T : PortState X C I K W) (ha : 0 < T.a) :
    T.a - tableNorm T.μ T.ν (T.H.Q T.ν T.Yneg) ≤ T.participation := by
  have hμ : ∀ x, 0 ≤ T.μ x := fun x => (T.μ_pos x).le
  have hν : ∀ c, 0 ≤ T.ν c := fun c => (T.ν_pos c).le
  have hself : tableInner T.μ T.ν (T.H.Q T.ν T.Y) (T.H.Q T.ν T.Y) = T.a ^ 2 :=
    price_tableInner_self T.μ T.ν hμ hν _
  have hI : tableInner T.μ T.ν (T.H.Q T.ν T.Y) (T.H.Q T.ν T.Yneg) ≤
      T.a * tableNorm T.μ T.ν (T.H.Q T.ν T.Yneg) :=
    price_tableInner_le T.μ T.ν hμ hν _ _
  unfold PortState.participation
  rw [price_tableInner_smul_left, price_tableInner_sub_right, hself, ← div_eq_inv_mul,
    le_div_iff₀ ha]
  nlinarith [hI]

open Classical in
/-- The participation is at least `a - α B`. -/
theorem price_participation_ge (T : PortPrice X C I K W) (hT : T.Independent) (ha : 0 < T.a) :
    T.a - T.H.α * T.B ≤ T.participation := by
  have h1 := price_participation_neg T.toPortState ha
  have h2 := (price_estimates T hT).1
  linarith

/-! ### Corollary 653. Two independent roles -/

/-- If the weights are orthogonal to every function of a role, then every table of values determined by the role
has a zero weighted sum. -/
theorem role_sum_zero {U : Type*} (p : X → U) (a : X → ℝ) (ha : ∀ f : U → ℝ, ∑ x, a x * f (p x) = 0)
    {M : Type*} [AddCommGroup M] [Module ℝ M] (g : X → M) (hg : ∀ x y, p x = p y → g x = g y) :
    ∑ x, a x • g x = 0 := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (s := univ) (t := univ.image p) (g := p)
    (fun x _ => mem_image_of_mem p (mem_univ x)) fun x => a x • g x]
  refine sum_eq_zero fun u hu => ?_
  obtain ⟨x₀, -, rfl⟩ := mem_image.1 hu
  have h1 : ∑ x ∈ univ.filter (fun x => p x = p x₀), a x = 0 := by
    have h2 := ha fun u => if u = p x₀ then 1 else 0
    simp only [mul_ite, mul_one, mul_zero] at h2
    rw [sum_filter]
    exact h2
  calc ∑ x ∈ univ.filter (fun x => p x = p x₀), a x • g x
      = ∑ x ∈ univ.filter (fun x => p x = p x₀), a x • g x₀ :=
        sum_congr rfl fun x hx => by rw [hg x x₀ (mem_filter.1 hx).2]
    _ = 0 := by rw [← sum_smul, h1, zero_smul]

open Classical in
/-- If the neutral response with the residuals of the ports `G` only has zero coefficients along `H`, then the
projection of the neutral response is bounded by the cost of the other residuals. -/
theorem price_one_group (T : PortPrice X C I K W) (G : Finset I)
    (hreg : ∀ r : ∀ i, K i, (∀ i, r i = 0 ∨ ∃ x, r i = T.R i x) → (0, r) ∈ T.region)
    (h0 : ∀ j, ∑ x, (T.μ x * T.H.h j x) • T.G 0 (fun i => if i ∈ G then T.R i x else 0) = 0) :
    tableNorm T.μ T.ν (T.H.Q T.ν T.Yneg) ≤ ∑ i ∈ Gᶜ, T.LR i * rowNorm T.μ (T.R i) := by
  obtain ⟨Y₁, hY₁⟩ : ∃ Y₁ : X → C → W, Y₁ = fun x => T.G 0 (fun i => if i ∈ G then T.R i x else 0) :=
    ⟨_, rfl⟩
  have hproj : ∀ x, T.H.proj Y₁ x = 0 := fun x => by
    unfold SemanticSpace.proj
    refine sum_eq_zero fun j _ => ?_
    have h1 := h0 j
    rw [hY₁]
    show T.H.h j x • ∑ y, (T.μ y * T.H.h j y) • T.G 0 (fun i => if i ∈ G then T.R i y else 0) = 0
    rw [h1, smul_zero]
  have hQ1 : T.H.Q T.ν Y₁ = 0 := by
    funext x c
    unfold SemanticSpace.Q
    simp only [hproj, Pi.zero_apply, smul_zero, sum_const_zero, sub_zero]
  have hQ : T.H.Q T.ν T.Yneg = T.H.Q T.ν (T.Yneg - Y₁) := by
    have h2 := joint_gap_Q_add T.H T.ν (T.Yneg - Y₁) Y₁
    rw [sub_add_cancel, hQ1, add_zero] at h2
    exact h2
  rw [hQ]
  refine (price_Q_le T.toPortState _).trans ?_
  have hl : ∀ i, 0 ≤ if i ∈ G then 0 else T.LR i := fun i => by
    split_ifs
    · exact le_rfl
    · exact T.LR_nonneg i
  have hsum : ∀ f : I → ℝ, ∑ i, (if i ∈ G then 0 else T.LR i) * f i = ∑ i ∈ Gᶜ, T.LR i * f i := by
    intro f
    rw [← sum_add_sum_compl G, sum_eq_zero fun i hi => by rw [if_pos hi, zero_mul], zero_add]
    exact sum_congr rfl fun i hi => by rw [if_neg (mem_compl.1 hi)]
  rw [← hsum fun i => rowNorm T.μ (T.R i), price_tableNorm_eq T.toPortState]
  refine price_rowNorm_le_sum T.μ (fun x => (T.μ_pos x).le) _ (fun i => if i ∈ G then 0 else T.LR i) hl T.R
    fun x => ?_
  show |T.ctxNorm (T.Yneg x - Y₁ x)| ≤ _
  rw [abs_of_nonneg (show 0 ≤ T.ctxNorm (T.Yneg x - Y₁ x) from Real.sqrt_nonneg _), hY₁]
  refine le_trans (price_residual_telescope T 0 (T.residuals x) (fun i => if i ∈ G then T.R i x else 0)
    fun s => hreg _ fun i => ?_) (le_of_eq (sum_congr rfl fun i _ => ?_))
  · by_cases h1 : i ∈ s
    · by_cases h2 : i ∈ G
      · exact Or.inr ⟨x, by simp [h1, h2]⟩
      · exact Or.inl (by simp [h1, h2])
    · exact Or.inr ⟨x, by simp [h1, PortState.residuals]⟩
  · by_cases h2 : i ∈ G
    · simp [h2, PortState.residuals]
    · simp [h2, PortState.residuals]

open Classical in
/-- The coefficient `α` of the full space. -/
theorem price_alpha_full {Y : Type u} [Fintype Y] {μ : Y → ℝ} (hμ : ∀ x, 0 < μ x)
    (hsum : ∑ x, μ x = 1) {S₀ : Type u} {S : Y → S₀} {r : ℕ}
    (H : SemanticSpace μ S r) (hF : H.Full) (m : ℝ)
    (hm : IsLeast (valueMass μ S '' {s | ∃ x y, x ≠ y ∧ S x = s ∧ S y = s}) m) :
    H.α = Real.sqrt (1 - m) := by
  obtain ⟨⟨s0, ⟨x0, y0, hne, hx0, hy0⟩, hs0⟩, hmin⟩ := hm
  have hm0 : 0 < m := by
    rw [← hs0, ← hx0]
    exact price_valueMass_pos hμ S x0
  have hm1 : m ≤ 1 := by
    rw [← hs0]
    exact price_valueMass_le_one hμ hsum S s0
  have hker := price_kernel_full hμ hsum H hF
  have hinv : 1 ≤ m⁻¹ := by
    rw [← one_div, le_div_iff₀ hm0]
    linarith
  have hnonneg : 0 ≤ m⁻¹ - 1 := by linarith
  have hbound : ∀ p : {p : Y × Y // p.1 ≠ p.2}, H.kernel p.1.1 p.1.2 ≤ m⁻¹ - 1 := by
    rintro ⟨⟨x, y⟩, hxy⟩
    show H.kernel x y ≤ m⁻¹ - 1
    rw [hker]
    by_cases hS : S x = S y
    · rw [if_pos hS]
      have hle : m ≤ valueMass μ S (S x) := hmin ⟨S x, ⟨x, y, hxy, rfl, hS.symm⟩, rfl⟩
      have h1 := one_div_le_one_div_of_le hm0 hle
      rw [one_div, one_div] at h1
      linarith
    · rw [if_neg hS]
      have : 0 < m⁻¹ := inv_pos.2 hm0
      linarith
  have hsup : (⨆ p : {p : Y × Y // p.1 ≠ p.2}, H.kernel p.1.1 p.1.2) = m⁻¹ - 1 := by
    apply le_antisymm
    · exact Real.iSup_le hbound hnonneg
    · have hatt : H.kernel x0 y0 = m⁻¹ - 1 := by
        rw [hker, if_pos (hx0.trans hy0.symm), hx0, hs0]
      calc m⁻¹ - 1 = H.kernel x0 y0 := hatt.symm
        _ ≤ _ := le_ciSup
          (f := fun p : {p : Y × Y // p.1 ≠ p.2} => H.kernel p.1.1 p.1.2)
          (Set.finite_range _).bddAbove ⟨(x0, y0), hne⟩
  have hoff : H.offDiagonal = m⁻¹ - 1 := by
    unfold SemanticSpace.offDiagonal
    rw [hsup]
    exact max_eq_right hnonneg
  unfold SemanticSpace.α
  rw [hoff]
  congr 1
  have h1 : 1 + (m⁻¹ - 1) = m⁻¹ := by ring
  rw [h1]
  have hne0 : m ≠ 0 := hm0.ne'
  field_simp

open Classical in
/-- The coefficient `α` of the full space vanishes when the value separates the rows. -/
theorem price_alpha_inj {Y : Type u} [Fintype Y] {μ : Y → ℝ} (hμ : ∀ x, 0 < μ x)
    (hsum : ∑ x, μ x = 1) {S₀ : Type u} {S : Y → S₀} {r : ℕ}
    (H : SemanticSpace μ S r) (hF : H.Full) (hinj : ∀ x y, S x = S y → x = y) : H.α = 0 := by
  have hker := price_kernel_full hμ hsum H hF
  have hbound : ∀ p : {p : Y × Y // p.1 ≠ p.2}, H.kernel p.1.1 p.1.2 ≤ 0 := by
    rintro ⟨⟨x, y⟩, hxy⟩
    show H.kernel x y ≤ 0
    rw [hker, if_neg (fun h => hxy (hinj x y h))]
    norm_num
  have hoff : H.offDiagonal = 0 := by
    unfold SemanticSpace.offDiagonal
    exact max_eq_left (Real.iSup_le hbound le_rfl)
  unfold SemanticSpace.α
  rw [hoff]
  simp

/-! ### Lemma 655. Comparison with a natural donor -/

/-- The weighted Cauchy-Schwarz inequality for two rows. -/
theorem donor_two_row_bound (μ : X → ℝ) (hμ : ∀ x, 0 < μ x) {V : Type*} [NormedAddCommGroup V]
    (R : X → V) (x y : X) :
    ‖R x - R y‖ ≤ Real.sqrt ((μ x)⁻¹ + (μ y)⁻¹) * rowNorm μ R := by
  classical
  have hn0 : 0 ≤ rowNorm μ R := Real.sqrt_nonneg _
  by_cases hxy : x = y
  · subst hxy
    rw [sub_self, norm_zero]
    exact mul_nonneg (Real.sqrt_nonneg _) hn0
  have hp := hμ x
  have hq := hμ y
  have hsq : μ x * ‖R x‖ ^ 2 + μ y * ‖R y‖ ^ 2 ≤ rowNorm μ R ^ 2 := by
    unfold rowNorm
    rw [Real.sq_sqrt (sum_nonneg fun z _ => mul_nonneg (hμ z).le (sq_nonneg _))]
    have := sum_le_sum_of_subset_of_nonneg (f := fun z => μ z * ‖R z‖ ^ 2)
      (Finset.subset_univ ({x, y} : Finset X)) (fun z _ _ => mul_nonneg (hμ z).le (sq_nonneg _))
    rwa [sum_pair hxy] at this
  have hs0 : 0 ≤ (μ x)⁻¹ + (μ y)⁻¹ := add_nonneg (inv_pos.2 hp).le (inv_pos.2 hq).le
  have hs : (‖R x‖ + ‖R y‖) ^ 2 ≤ ((μ x)⁻¹ + (μ y)⁻¹) * (μ x * ‖R x‖ ^ 2 + μ y * ‖R y‖ ^ 2) := by
    have e : ((μ x)⁻¹ + (μ y)⁻¹) * (μ x * ‖R x‖ ^ 2 + μ y * ‖R y‖ ^ 2) - (‖R x‖ + ‖R y‖) ^ 2 =
        (μ x * ‖R x‖ - μ y * ‖R y‖) ^ 2 * ((μ x)⁻¹ * (μ y)⁻¹) := by
      field_simp
      ring
    have : 0 ≤ (μ x * ‖R x‖ - μ y * ‖R y‖) ^ 2 * ((μ x)⁻¹ * (μ y)⁻¹) :=
      mul_nonneg (sq_nonneg _) (mul_nonneg (inv_pos.2 hp).le (inv_pos.2 hq).le)
    linarith
  calc ‖R x - R y‖ ≤ ‖R x‖ + ‖R y‖ := norm_sub_le _ _
    _ ≤ Real.sqrt ((μ x)⁻¹ + (μ y)⁻¹) * rowNorm μ R := by
      refine price_le_of_sq_le (mul_nonneg (Real.sqrt_nonneg _) hn0) ?_
      rw [mul_pow, Real.sq_sqrt hs0]
      exact hs.trans (mul_le_mul_of_nonneg_left hsq hs0)

end Statements
section Exchange
variable {X : Type u} [Fintype X] {C : Type u} [Fintype C] {I : Type u} [Fintype I]
  {K : I → Type v} [∀ i, NormedAddCommGroup (K i)] [∀ i, InnerProductSpace ℝ (K i)]

/-! ### Theorem 661. Sufficient reserve for positive participation -/

/-- The orthonormality of the basis of `H` in the form used by the matrix lemmas. -/
theorem reserve_hortho {Y : Type u} [Fintype Y] {μ : Y → ℝ} {S₀ : Type u} {S : Y → S₀} {r : ℕ}
    (H : SemanticSpace μ S r) :
    ∀ i j, ∑ x, μ x * H.h i x * H.h j x = if i = j then 1 else 0 :=
  fun i j => by simpa only [mul_assoc] using H.orthonormal i j

/-- The coefficient of a function of the form `t + Σ_k a_k h_k` along `h_j`. -/
theorem reserve_coef {Y : Type u} [Fintype Y] {μ : Y → ℝ} {S₀ : Type u} {S : Y → S₀} {r : ℕ}
    (H : SemanticSpace μ S r) (f : Y → ℝ) (t : ℝ) (a : Fin r → ℝ)
    (hf : ∀ y, f y = t + ∑ k, a k * H.h k y) (j : Fin r) :
    ∑ y, (μ y * H.h j y) * f y = a j := by
  have h1 : ∀ y, (μ y * H.h j y) * f y =
      t * (μ y * H.h j y) + ∑ k, a k * (μ y * (H.h j y * H.h k y)) := by
    intro y
    rw [hf y, mul_add, mul_sum]
    refine congrArg₂ (· + ·) (by ring) (sum_congr rfl fun k _ => by ring)
  rw [sum_congr rfl fun y _ => h1 y, sum_add_distrib, ← mul_sum, H.centered j, mul_zero, zero_add,
    sum_comm]
  have h2 : ∀ k, ∑ y, a k * (μ y * (H.h j y * H.h k y)) = a k * (if j = k then 1 else 0) := by
    intro k
    rw [← mul_sum, H.orthonormal j k]
  simp only [h2]
  simp

/-- The projection of the response `T₀(c) + A_c h(x)` is `A_c h(x)`. -/
theorem reserve_Q_apply {O : Type w} [Fintype O] (T : PortState X C I K (EuclideanSpace ℝ O))
    (T₀ : C → O → ℝ) (A : C → Matrix O (Fin T.r) ℝ) (hA : ∑ c, T.ν c • A c = 0)
    (hY : ∀ x c o, T.Y x c o = T₀ c o + (A c).mulVec (fun j => T.H.h j x) o)
    (x : X) (c : C) (o : O) :
    T.H.Q T.ν T.Y x c o = (A c).mulVec (fun j => T.H.h j x) o := by
  have hproj : ∀ c o, T.H.proj T.Y x c o = (A c).mulVec (fun j => T.H.h j x) o := by
    intro c o
    have e1 : ∀ j, ∑ y, (T.μ y * T.H.h j y) * T.Y y c o = A c o j := by
      intro j
      refine reserve_coef T.H (fun y => T.Y y c o) (T₀ c o) (fun k => A c o k) (fun y => ?_) j
      show T.Y y c o = T₀ c o + ∑ k, A c o k * T.H.h k y
      rw [hY y c o]
      rfl
    unfold SemanticSpace.proj
    simp only [Finset.sum_apply, Pi.smul_apply, price_pilp_sum_apply, PiLp.smul_apply,
      smul_eq_mul, e1]
    simp only [Matrix.mulVec, dotProduct]
    exact sum_congr rfl fun j _ => mul_comm _ _
  have hz : ∑ c', T.ν c' * (A c').mulVec (fun j => T.H.h j x) o = 0 := by
    simp only [Matrix.mulVec, dotProduct, mul_sum]
    rw [sum_comm]
    refine sum_eq_zero fun k _ => ?_
    have h0 : ∑ c', T.ν c' * A c' o k = 0 := by
      simpa [Matrix.sum_apply] using congrFun (congrFun hA o) k
    calc ∑ c', T.ν c' * (A c' o k * T.H.h k x) = (∑ c', T.ν c' * A c' o k) * T.H.h k x := by
          rw [sum_mul]
          exact sum_congr rfl fun c' _ => by ring
      _ = 0 := by rw [h0, zero_mul]
  unfold SemanticSpace.Q
  simp only [PiLp.sub_apply, price_pilp_sum_apply, PiLp.smul_apply, smul_eq_mul, hproj, hz,
    sub_zero]

/-- The squared size of the projection of the preserved table is the energy of the matrix. -/
theorem reserve_a_sq {O : Type w} [Fintype O] (T : PortState X C I K (EuclideanSpace ℝ O))
    (A : C → Matrix O (Fin T.r) ℝ)
    (hQ : ∀ x c o, T.H.Q T.ν T.Y x c o = (A c).mulVec (fun j => T.H.h j x) o) :
    T.a ^ 2 = P05.resourceMatrixEnergy (assembled T.ν A) := by
  have h1 : ∀ x, ∑ c, T.ν c * ‖T.H.Q T.ν T.Y x c‖ ^ 2 =
      P05.resourceVectorSq ((assembled T.ν A).mulVec (fun j => T.H.h j x)) := by
    intro x
    unfold P05.resourceVectorSq
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun c _ => ?_
    rw [PiLp.norm_sq_eq_of_L2, mul_sum]
    refine sum_congr rfl fun o _ => ?_
    have e : (assembled T.ν A).mulVec (fun j => T.H.h j x) (c, o) =
        Real.sqrt (T.ν c) * (A c).mulVec (fun j => T.H.h j x) o := by
      simp only [assembled, Matrix.mulVec, dotProduct, mul_sum]
      exact sum_congr rfl fun j _ => by ring
    rw [e, mul_pow, Real.sq_sqrt (T.ν_pos c).le, Real.norm_eq_abs, sq_abs, hQ]
  unfold PortState.a tableNorm
  rw [Real.sq_sqrt (sum_nonneg fun x _ => sum_nonneg fun c _ =>
    mul_nonneg (mul_nonneg (T.μ_pos x).le (T.ν_pos c).le) (sq_nonneg _))]
  rw [← P05.resource_matrix_natural_energy (assembled T.ν A) T.μ (fun x j => T.H.h j x)
    (reserve_hortho T.H)]
  refine sum_congr rfl fun x _ => ?_
  rw [← h1 x, mul_sum]
  exact sum_congr rfl fun c _ => by ring

/-- The energy of the new record. -/
theorem reserve_record_energy {O : Type w} [Fintype O] (T : PortState X C I K (EuclideanSpace ℝ O))
    (A : C → Matrix O (Fin T.r) ℝ)
    (hQ : ∀ x c o, T.H.Q T.ν T.Y x c o = (A c).mulVec (fun j => T.H.h j x) o) (τ : ℝ) :
    ∑ x, T.μ x * ∑ j, (recordMatrix (assembled T.ν A) τ).mulVec (fun j => T.H.h j x) j ^ 2 =
      T.a ^ 2 + τ ^ 2 * T.r := by
  have h1 : ∑ x, T.μ x * P05.resourceVectorSq
      ((recordMatrix (assembled T.ν A) τ).mulVec (fun j => T.H.h j x)) =
        P05.resourceMatrixEnergy (recordMatrix (assembled T.ν A) τ) :=
    P05.resource_matrix_natural_energy _ T.μ (fun x j => T.H.h j x) (reserve_hortho T.H)
  have h2 : P05.resourceMatrixEnergy (recordMatrix (assembled T.ν A) τ) =
      P05.resourceMatrixEnergy (assembled T.ν A) + τ ^ 2 * (T.r : ℝ) := by
    have := P05.resource_gram_root_matrix_energy (assembled T.ν A) τ
    rw [Fintype.card_fin] at this
    exact this
  rw [reserve_a_sq T A hQ, ← h2, ← h1]
  rfl

/-- The matrices of the new record and of its reader. -/
theorem reserve_gram_facts {P : Type*} [Fintype P] {r : ℕ} (Aa : Matrix P (Fin r) ℝ) {τ : ℝ}
    (hτ : 0 < τ) :
    (recordMatrix Aa τ).PosSemidef ∧
    recordMatrix Aa τ * recordMatrix Aa τ =
      Aa.transpose * Aa + τ ^ 2 • (1 : Matrix (Fin r) (Fin r) ℝ) ∧
    Function.Injective (recordMatrix Aa τ).mulVec ∧
    (∀ v : Fin r → ℝ, ∑ p, (recordReader Aa τ).mulVec v p ^ 2 ≤ ∑ j, v j ^ 2) ∧
    recordReader Aa τ * recordMatrix Aa τ = Aa := by
  have hpsd : (recordMatrix Aa τ).PosSemidef := (P05.resource_gram_psd Aa τ).posSemidef_sqrt
  have hsymm : (recordMatrix Aa τ).transpose = recordMatrix Aa τ := by
    have := hpsd.isHermitian.eq
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at this
  have hinj : Function.Injective (recordMatrix Aa τ).mulVec :=
    P05.resource_gram_root_injective Aa τ hτ
  have hunit : IsUnit (recordMatrix Aa τ) := Matrix.mulVec_injective_iff_isUnit.1 hinj
  have hdet : IsUnit (recordMatrix Aa τ).det := (Matrix.isUnit_iff_isUnit_det _).1 hunit
  refine ⟨hpsd, ?_, hinj, ?_, ?_⟩
  · have h := P05.resource_gram_root_identity Aa τ
    unfold P05.resourceGram at h
    simp only [Matrix.conjTranspose_eq_transpose_of_trivial] at h
    have h' : (recordMatrix Aa τ).transpose * recordMatrix Aa τ =
        Aa.transpose * Aa + Matrix.diagonal (fun _ => τ ^ 2) := h
    rw [hsymm] at h'
    rw [Matrix.smul_one_eq_diagonal]
    exact h'
  · intro v
    have hv : (recordMatrix Aa τ).mulVec ((recordMatrix Aa τ)⁻¹.mulVec v) = v := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
    have hD : (recordReader Aa τ).mulVec v = Aa.mulVec ((recordMatrix Aa τ)⁻¹.mulVec v) := by
      unfold recordReader
      rw [← Matrix.mulVec_mulVec]
    have henergy := P05.resource_gram_root_energy Aa τ ((recordMatrix Aa τ)⁻¹.mulVec v)
    have henergy' : P05.resourceVectorSq v =
        P05.resourceVectorSq (Aa.mulVec ((recordMatrix Aa τ)⁻¹.mulVec v)) +
          τ ^ 2 * P05.resourceVectorSq ((recordMatrix Aa τ)⁻¹.mulVec v) := by
      have h0 : P05.resourceVectorSq ((recordMatrix Aa τ).mulVec ((recordMatrix Aa τ)⁻¹.mulVec v))
          = _ := henergy
      rwa [hv] at h0
    have h1 := mul_nonneg (sq_nonneg τ)
      (P05.resource_vector_sq_nonnegative ((recordMatrix Aa τ)⁻¹.mulVec v))
    unfold P05.resourceVectorSq at henergy' h1
    rw [hD]
    linarith
  · unfold recordReader
    rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet, Matrix.mul_one]

end Exchange
end
end LTIntRelease.LTInt.Ch6
