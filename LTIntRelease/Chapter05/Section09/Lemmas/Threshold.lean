/- Helper lemmas of Theorems 547, 548 and 550, item 1: the sensitivity of a boundary with several ports, its growth
along the parameters, and the finite time and length of the path to the threshold of the risk. -/
import LTIntRelease.Chapter05.Section09.Lemmas.Language
import LTIntRelease.Chapter05.Section09.Lemmas.Variation
import LTIntRelease.Chapter05.Section08.Lemmas.Cyclic
import LTIntRelease.Chapter05.Section07.Lemmas.Flow

namespace LTIntRelease.LTInt.Ch5
open scoped InnerProductSpace Topology
open Finset P01R P04 Filter
noncomputable section

/-! ### The sensitivity of a boundary -/

section Cut
variable {X ι : Type*} [Fintype X] [Fintype ι] {Hi : ι → Type*} [∀ i, NormedAddCommGroup (Hi i)]
  [∀ i, InnerProductSpace ℝ (Hi i)]

/-- The hypotheses of Theorem 547: `R i` bounds the root-mean-square deviation of the port `i` from its mean,
and `c i` bound the change of `g` through the ports on the natural and on the changed points. The
sensitivity of the boundary is `C_cut = ∑ c_i R_i`. -/
structure IsCut (m : FinWeight X) (χ : X → ℝ) (g : (∀ i, Hi i) → ℝ) (W : X → ∀ i, Hi i)
    (c R : ι → ℝ) : Prop where
  c_nonneg : ∀ i, 0 ≤ c i
  R_nonneg : ∀ i, 0 ≤ R i
  deviation : ∀ i, varOf m (fun x => W x i) ≤ R i ^ 2
  natural : ∀ x x', |g (W x) - g (W x')| ≤ ∑ i, c i * ‖W x i - W x' i‖
  changed : ∀ x x', |g (removed m χ W x) - g (removed m χ W x')| ≤
    ∑ i, c i * ‖removed m χ W x i - removed m χ W x' i‖

theorem removed_apply (m : FinWeight X) (χ : X → ℝ) (W : X → ∀ i, Hi i) (x : X) (i : ι) :
    removed m χ W x i = removed m χ (fun x => W x i) x := by
  unfold removed coeffOf
  rw [Pi.sub_apply, Pi.smul_apply, Finset.sum_apply]
  rfl

theorem ports_sum {m : FinWeight X} {χ : X → ℝ} (h : IsSign m χ) (g : (∀ i, Hi i) → ℝ)
    (W : X → ∀ i, Hi i) (c a : ι → ℝ) (ha : ∀ i, 0 < a i)
    (hc : ∀ x x', |g (W x) - g (W x')| ≤ ∑ i, c i * ‖W x i - W x' i‖) :
    contrastOf m χ g W ^ 2 ≤ (∑ i, c i ^ 2 / a i) *
      (∑ i, a i * (2 * varOf m (fun x => W x i) + 2 * ‖coeffOf m χ (fun x => W x i)‖ ^ 2)) / 4 := by
  refine (contrast_sq_le h (fun x => g (W x)) (fun p => ∑ i, c i * ‖W p.1 i - W p.2 i‖)
    fun p => hc p.1 p.2).trans (div_le_div_of_nonneg_right ?_ (by norm_num))
  calc ∑ p, pairWeight m χ p * (∑ i, c i * ‖W p.1 i - W p.2 i‖) ^ 2
      ≤ ∑ p, pairWeight m χ p * ((∑ i, c i ^ 2 / a i) * ∑ i, a i * ‖W p.1 i - W p.2 i‖ ^ 2) :=
        Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_left
          (weighted_cut_cauchy c (fun i => ‖W p.1 i - W p.2 i‖) a ha) (pairWeight_nonneg h p)
    _ = (∑ i, c i ^ 2 / a i) * ∑ i, a i * ∑ p, pairWeight m χ p * ‖W p.1 i - W p.2 i‖ ^ 2 := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        exact Finset.sum_congr rfl fun p _ => by ring
    _ = _ := by
        congr 1
        exact Finset.sum_congr rfl fun i _ => by rw [pair_dist h fun x => W x i]

theorem IsCut.bound {m : FinWeight X} {χ : X → ℝ} (h : IsSign m χ) {g : (∀ i, Hi i) → ℝ}
    {W : X → ∀ i, Hi i} {c R : ι → ℝ} (hC : IsCut m χ g W c R) :
    contrastOf m χ g W ^ 2 + contrastOf m χ g (removed m χ W) ^ 2 ≤ (∑ i, c i * R i) ^ 2 := by
  refine ports_limit c R hC.c_nonneg hC.R_nonneg _ fun a ha => ?_
  have h1 := ports_sum h g W c a ha hC.natural
  have h2 := ports_sum h g (removed m χ W) c a ha hC.changed
  have e : ∀ i, 2 * varOf m (fun x => removed m χ W x i) +
      2 * ‖coeffOf m χ (fun x => removed m χ W x i)‖ ^ 2 =
        2 * varOf m (fun x => W x i) - 2 * ‖coeffOf m χ (fun x => W x i)‖ ^ 2 := by
    intro i
    have e1 : (fun x => removed m χ W x i) = removed m χ fun x => W x i :=
      funext fun x => removed_apply m χ W x i
    rw [e1, varOf_removed h, coeffOf_removed h, norm_zero]
    ring
  simp only [e] at h2
  have h3 : 0 ≤ ∑ i, c i ^ 2 / a i := Finset.sum_nonneg fun i _ => div_nonneg (sq_nonneg _) (ha i).le
  have h4 : ∑ i, a i * varOf m (fun x => W x i) ≤ ∑ i, a i * R i ^ 2 :=
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hC.deviation i) (ha i).le
  have h5 : ∑ i, a i * (2 * varOf m (fun x => W x i) + 2 * ‖coeffOf m χ (fun x => W x i)‖ ^ 2) +
      ∑ i, a i * (2 * varOf m (fun x => W x i) - 2 * ‖coeffOf m χ (fun x => W x i)‖ ^ 2) =
        4 * ∑ i, a i * varOf m (fun x => W x i) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have h6 := mul_le_mul_of_nonneg_left h4 h3
  have h7 := congrArg (fun t => (∑ i, c i ^ 2 / a i) * t) h5
  simp only [mul_add] at h7
  nlinarith

end Cut

/-! ### The boundary of the language of two steps -/

namespace TwoStep

theorem isSign : IsSign (uniformWeight (Bool × Bool)) χ where
  sq s := by
    obtain ⟨u, v⟩ := s
    cases u <;> cases v <;> norm_num [χ, sgn]
  mean := by
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, uniformWeight, χ, sgn]
    norm_num

section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  (L : PredictionSetting Idx Word E) (θ : E) {S : Type*} [AddCommGroup S] [Module ℝ S]

/-- Definition 544: the second prediction is read from the complete state `W` in the context `w`. -/
def ReadsThrough (W : Bool × Bool → S) (G : Bool → S → ℝ) : Prop := ∀ s, Y₂ L θ s = G s.2 (W s.1)

/-- Averaging first over `w`, we obtain `α = E[χ g(W)]`. -/
theorem α₂_eq {W : Bool × Bool → S} {G : Bool → S → ℝ} (h : ReadsThrough L θ W G) :
    α₂ L θ = contrastOf (uniformWeight (Bool × Bool)) χ (halfDiff G) W := by
  unfold α₂ contrastOf
  rw [Fintype.sum_prod_type, Finset.sum_div]
  refine Finset.sum_congr rfl fun s _ => ?_
  have hc : ((Fintype.card (Bool × Bool) : ℕ) : ℝ) = 4 := by norm_num
  rw [Fintype.sum_bool, h, h]
  show (χ s * sgn true * G true (W s) + χ s * sgn false * G false (W s)) / 8 =
    ((Fintype.card (Bool × Bool) : ℕ) : ℝ)⁻¹ * χ s * ((G true (W s) - G false (W s)) / 2)
  rw [hc]
  simp only [sgn, if_true, Bool.false_eq_true, if_false]
  ring

end

end TwoStep

/-! ### Growth of the sensitivity along the parameters -/

section Growth

/-- The centering in the space of states is a contraction. -/
theorem sqrt_varOf_le {X H : Type*} [Fintype X] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (m : FinWeight X) (f f₀ : WL2 m H) :
    Real.sqrt (varOf m f) ≤ Real.sqrt (varOf m f₀) + ‖f - f₀‖ := by
  have hn : ∀ f : WL2 m H, Real.sqrt (varOf m f) = ‖(WL2.mk m fun x => f x - meanOf m f : WL2 m H)‖ := by
    intro f
    rw [← Real.sqrt_sq (norm_nonneg _), WL2.norm_sq_eq]
    rfl
  have hc : ∀ f : WL2 m H, ‖(WL2.mk m fun x => f x - meanOf m f : WL2 m H)‖ ≤ ‖f‖ := by
    intro f
    rw [← hn]
    refine Real.sqrt_le_iff.2 ⟨norm_nonneg _, ?_⟩
    rw [varOf_eq, WL2.norm_sq_eq]
    exact sub_le_self _ (sq_nonneg _)
  have e : (WL2.mk m fun x => f x - meanOf m f : WL2 m H) =
      (WL2.mk m fun x => f₀ x - meanOf m f₀ : WL2 m H) +
        (WL2.mk m fun x => (f - f₀) x - meanOf m (f - f₀) : WL2 m H) := by
    refine WL2.ext fun x => ?_
    have h1 : meanOf m (f - f₀) = meanOf m f - meanOf m f₀ := by
      unfold meanOf
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun x _ => smul_sub _ _ _
    show f x - meanOf m f = (f₀ x - meanOf m f₀) + ((f x - f₀ x) - meanOf m (f - f₀))
    rw [h1]
    abel
  rw [hn f, hn f₀, e]
  exact (norm_add_le _ _).trans (add_le_add le_rfl (hc _))

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Hi : ι → Type*} [∀ i, NormedAddCommGroup (Hi i)]
  [∀ i, InnerProductSpace ℝ (Hi i)]

/-- The derivative `D_{W_i} g` with respect to the port `i`. -/
def portDeriv (g : (∀ i, Hi i) → ℝ) (z : ∀ i, Hi i) (i : ι) : Hi i →L[ℝ] ℝ :=
  (fderiv ℝ g z).comp (ContinuousLinearMap.single ℝ Hi i)

/-- `L_i = sup ‖D_{W_i} g‖` over the domain. -/
def portSup (g : (∀ i, Hi i) → ℝ) (K : ∀ i, Set (Hi i)) (i : ι) : ℝ :=
  ⨆ z : Set.pi Set.univ K, ‖portDeriv g z i‖

/-- The bounds of the derivatives by ports bound the change of the reading. -/
theorem port_lipschitz (g : (∀ i, Hi i) → ℝ) {K : ∀ i, Set (Hi i)} (hK : ∀ i, Convex ℝ (K i))
    (hd : ∀ z ∈ Set.pi Set.univ K, DifferentiableAt ℝ g z) (l : ι → ℝ)
    (hl : ∀ z ∈ Set.pi Set.univ K, ∀ i, ‖portDeriv g z i‖ ≤ l i) {z z' : ∀ i, Hi i}
    (hz : z ∈ Set.pi Set.univ K) (hz' : z' ∈ Set.pi Set.univ K) :
    |g z - g z'| ≤ ∑ i, l i * ‖z i - z' i‖ := by
  have hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1, z' + t • (z - z') ∈ Set.pi Set.univ K := by
    intro t ht i _
    exact (hK i).add_smul_sub_mem (hz' i trivial) (hz i trivial) ht
  have h1 : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt (fun t : ℝ => g (z' + t • (z - z')))
      (fderiv ℝ g (z' + t • (z - z')) (z - z')) (Set.Icc 0 1) t := by
    intro t ht
    have h2 : HasDerivAt (fun t : ℝ => z' + t • (z - z')) (z - z') t := by
      simpa using ((hasDerivAt_id' t).smul_const (z - z')).const_add z'
    exact ((hd _ (hseg t ht)).hasFDerivAt.comp_hasDerivAt t h2).hasDerivWithinAt
  have h3 := norm_image_sub_le_of_norm_deriv_le_segment_01' h1 (C := ∑ i, l i * ‖z i - z' i‖) (by
    intro t ht
    have hm := hseg t (Set.Ico_subset_Icc_self ht)
    have e : z - z' = ∑ i, ContinuousLinearMap.single ℝ Hi i (z i - z' i) := by
      simpa using (Finset.univ_sum_single (z - z')).symm
    have e1 : fderiv ℝ g (z' + t • (z - z')) (z - z') =
        ∑ i, portDeriv g (z' + t • (z - z')) i (z i - z' i) :=
      (congrArg (fderiv ℝ g (z' + t • (z - z'))) e).trans (map_sum _ _ _)
    rw [e1]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    exact ((portDeriv g _ i).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (hl _ hm i) (norm_nonneg _)))
  simpa using h3

end Growth

/-! ### The path to the threshold -/

section Path
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- For a symmetric operator `0 ≤ M ≤ m I` we have `‖M g‖² ≤ m ⟨g, M g⟩`. -/
theorem metric_sq_le (M : E →L[ℝ] E) (hs : ∀ x y, ⟪M x, y⟫_ℝ = ⟪x, M y⟫_ℝ)
    (h0 : ∀ x, 0 ≤ ⟪M x, x⟫_ℝ) {m : ℝ} (hm : ∀ x, ⟪M x, x⟫_ℝ ≤ m * ‖x‖ ^ 2) (g : E) :
    ‖M g‖ ^ 2 ≤ m * ⟪M g, g⟫_ℝ := by
  obtain ⟨a, ha⟩ : ∃ a, a = ⟪M g, g⟫_ℝ := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = ‖M g‖ ^ 2 := ⟨_, rfl⟩
  have ha0 : 0 ≤ a := ha ▸ h0 g
  have hb0 : 0 ≤ b := hb ▸ sq_nonneg _
  have h1 : ∀ t : ℝ, 0 ≤ a - 2 * t * b + t ^ 2 * (m * b) := by
    intro t
    have h2 := h0 (g - t • M g)
    have h3 := hm (M g)
    have e : ⟪M (g - t • M g), g - t • M g⟫_ℝ = a - 2 * t * b + t ^ 2 * ⟪M (M g), M g⟫_ℝ := by
      rw [map_sub, map_smul, inner_sub_left, inner_sub_right, inner_sub_right, real_inner_smul_right,
        real_inner_smul_left, real_inner_smul_left, real_inner_smul_right, hs (M g) g,
        real_inner_self_eq_norm_sq, ← ha, ← hb]
      ring
    rw [e] at h2
    rw [← hb] at h3
    nlinarith [mul_le_mul_of_nonneg_left h3 (sq_nonneg t)]
  rw [← ha, ← hb]
  by_contra hc
  push_neg at hc
  have hb1 : 0 < b := by
    refine lt_of_le_of_ne hb0 fun h => ?_
    have hM : M g = 0 := by
      rw [← norm_eq_zero]
      exact pow_eq_zero_iff two_ne_zero |>.1 (hb.symm.trans h.symm)
    rw [hM, inner_zero_left] at ha
    rw [ha, ← h, mul_zero] at hc
    exact lt_irrefl _ hc
  rcases le_or_lt m 0 with hm0 | hm0
  · have h2 := h1 (a / b + 1)
    have h3 : (a / b + 1) * b = a + b := by field_simp
    have h4 : (a / b + 1) ^ 2 * (m * b) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (mul_nonpos_of_nonpos_of_nonneg hm0 hb0)
    nlinarith
  · have h2 := h1 m⁻¹
    have h3 : a - 2 * m⁻¹ * b + m⁻¹ ^ 2 * (m * b) = (m * a - b) / m := by
      field_simp
      ring
    rw [h3] at h2
    have h4 := (div_nonneg_iff.1 h2)
    rcases h4 with h4 | h4
    · linarith [h4.1]
    · linarith [h4.2]

/-- Finite time and length of the path of the flow `θ' = -M_t ∇Δ` to the threshold `D`. -/
theorem path_to_threshold {Δ : E → ℝ} {θ : ℝ → E} {M : ℝ → E →L[ℝ] E} {r lam mp δ D : ℝ}
    (hsym : ∀ t x y, ⟪M t x, y⟫_ℝ = ⟪x, M t y⟫_ℝ) (h0 : ∀ t x, 0 ≤ ⟪M t x, x⟫_ℝ)
    (hm : ∀ t x, ⟪M t x, x⟫_ℝ ≤ mp * ‖x‖ ^ 2) (hmp : 0 < mp) (hlam : 0 < lam)
    (hd : ∀ z ∈ Metric.closedBall (θ 0) r, DifferentiableAt ℝ Δ z)
    (hcont : ContinuousOn θ (Set.Ici 0))
    (hflow : ∀ t, 0 ≤ t → (∀ s ∈ Set.Icc 0 t, ‖θ s - θ 0‖ < r ∧ D < Δ (θ s)) →
      HasDerivWithinAt θ (-M t (gradient Δ (θ t))) (Set.Ici t) t ∧
      2 * lam * (Δ (θ t) - δ) ≤ ⟪M t (gradient Δ (θ t)), gradient Δ (θ t)⟫_ℝ)
    (hδ : δ < D) (hD : D < Δ (θ 0))
    (hr : Real.sqrt (2 * mp / lam) * (Real.sqrt (Δ (θ 0) - δ) - Real.sqrt (D - δ)) < r) :
    ∃ t, 0 ≤ t ∧ t ≤ Real.log ((Δ (θ 0) - δ) / (D - δ)) / (2 * lam) ∧ Δ (θ t) ≤ D ∧
      ‖θ t - θ 0‖ ≤ Real.sqrt (2 * mp / lam) * (Real.sqrt (Δ (θ 0) - δ) - Real.sqrt (D - δ)) := by
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = Real.sqrt (2 * mp / lam) := ⟨_, rfl⟩
  have hκ0 : 0 ≤ κ := by rw [hκ]; exact Real.sqrt_nonneg _
  have hκ2 : κ ^ 2 = 2 * mp / lam := by rw [hκ, Real.sq_sqrt (by positivity)]
  have hE0 : 0 < Δ (θ 0) - δ := by linarith
  have hr0 : 0 < r := by
    refine lt_of_le_of_lt (mul_nonneg (Real.sqrt_nonneg _) ?_) hr
    exact sub_nonneg.2 (Real.sqrt_le_sqrt (by linarith))
  -- the two estimates on an interval before the exit and the threshold
  have key : ∀ T, 0 < T → (∀ s ∈ Set.Ico 0 T, ‖θ s - θ 0‖ < r ∧ D < Δ (θ s)) →
      D ≤ Δ (θ T) ∧ ‖θ T - θ 0‖ ≤ κ * (Real.sqrt (Δ (θ 0) - δ) - Real.sqrt (Δ (θ T) - δ)) ∧
      Δ (θ T) - δ ≤ (Δ (θ 0) - δ) * Real.exp (-(2 * lam) * T) := by
    intro T hT hg
    have hθT : ContinuousOn θ (Set.Icc 0 T) := hcont.mono Set.Icc_subset_Ici_self
    have hball : ∀ s ∈ Set.Icc 0 T, θ s ∈ Metric.closedBall (θ 0) r := by
      have hcl : IsClosed (Set.Icc 0 T ∩ θ ⁻¹' Metric.closedBall (θ 0) r) :=
        hθT.preimage_isClosed_of_isClosed isClosed_Icc Metric.isClosed_closedBall
      have hsub : Set.Ico 0 T ⊆ Set.Icc 0 T ∩ θ ⁻¹' Metric.closedBall (θ 0) r := fun s hs =>
        ⟨Set.Ico_subset_Icc_self hs, by
          rw [Set.mem_preimage, Metric.mem_closedBall, dist_eq_norm]
          exact (hg s hs).1.le⟩
      intro s hs
      have h1 := closure_minimal hsub hcl
      rw [closure_Ico hT.ne] at h1
      exact (h1 hs).2
    have hΔ : ContinuousOn (fun s => Δ (θ s)) (Set.Icc 0 T) := fun s hs =>
      ((hd _ (hball s hs)).continuousAt.comp_continuousWithinAt (hθT s hs))
    have hge : ∀ s ∈ Set.Icc 0 T, D ≤ Δ (θ s) := by
      have hcl : IsClosed (Set.Icc 0 T ∩ (fun s => Δ (θ s)) ⁻¹' Set.Ici D) :=
        hΔ.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
      have hsub : Set.Ico 0 T ⊆ Set.Icc 0 T ∩ (fun s => Δ (θ s)) ⁻¹' Set.Ici D := fun s hs =>
        ⟨Set.Ico_subset_Icc_self hs, (hg s hs).2.le⟩
      intro s hs
      have h1 := closure_minimal hsub hcl
      rw [closure_Ico hT.ne] at h1
      exact (h1 hs).2
    have hF : ∀ s ∈ Set.Ico 0 T, HasDerivWithinAt θ (-M s (gradient Δ (θ s))) (Set.Ici s) s ∧
        2 * lam * (Δ (θ s) - δ) ≤ ⟪M s (gradient Δ (θ s)), gradient Δ (θ s)⟫_ℝ := fun s hs =>
      hflow s hs.1 fun u hu => hg u ⟨hu.1, hu.2.trans_lt hs.2⟩
    have hE : ∀ s ∈ Set.Ico 0 T, HasDerivWithinAt (fun s => Δ (θ s) - δ)
        (-⟪M s (gradient Δ (θ s)), gradient Δ (θ s)⟫_ℝ) (Set.Ici s) s := by
      intro s hs
      have h1 := ((hd _ (hball s (Set.Ico_subset_Icc_self hs))).hasFDerivAt.comp_hasDerivWithinAt s
        (hF s hs).1).sub_const δ
      refine h1.congr_deriv ?_
      rw [← inner_gradient, inner_neg_right, real_inner_comm]
    have hpos : ∀ s ∈ Set.Icc 0 T, 0 < Δ (θ s) - δ := fun s hs => by linarith [hge s hs]
    refine ⟨hge T (Set.right_mem_Icc.2 hT.le), ?_, ?_⟩
    · refine image_norm_le_of_norm_deriv_right_le_deriv_boundary' (f := fun s => θ s - θ 0)
        (f' := fun s => -M s (gradient Δ (θ s)))
        (B := fun s => κ * (Real.sqrt (Δ (θ 0) - δ) - Real.sqrt (Δ (θ s) - δ)))
        (B' := fun s => κ * -(-⟪M s (gradient Δ (θ s)), gradient Δ (θ s)⟫_ℝ /
          (2 * Real.sqrt (Δ (θ s) - δ)))) ?_ ?_ ?_ ?_ ?_ ?_ (Set.right_mem_Icc.2 hT.le)
      · exact hθT.sub continuousOn_const
      · exact fun s hs => (hF s hs).1.sub_const _
      · simp
      · exact continuousOn_const.mul (continuousOn_const.sub (hΔ.sub continuousOn_const).sqrt)
      · intro s hs
        exact (((hE s hs).sqrt (hpos s (Set.Ico_subset_Icc_self hs)).ne').const_sub _).const_mul κ
      · intro s hs
        have hp := hpos s (Set.Ico_subset_Icc_self hs)
        obtain ⟨a, ha⟩ : ∃ a, a = ⟪M s (gradient Δ (θ s)), gradient Δ (θ s)⟫_ℝ := ⟨_, rfl⟩
        obtain ⟨e, he⟩ : ∃ e, e = Δ (θ s) - δ := ⟨_, rfl⟩
        have h1 := (hF s hs).2
        have h2 := metric_sq_le (M s) (hsym s) (h0 s) (hm s) (gradient Δ (θ s))
        rw [← ha, ← he] at h1
        rw [← ha] at h2
        rw [← he] at hp
        show ‖-M s (gradient Δ (θ s))‖ ≤ κ * -(-⟪M s (gradient Δ (θ s)), gradient Δ (θ s)⟫_ℝ /
          (2 * Real.sqrt (Δ (θ s) - δ)))
        rw [norm_neg, ← ha, ← he, neg_div, neg_neg]
        have ha0 : 0 ≤ a := le_trans (by positivity) h1
        refine le_of_sq_le_sq_nonneg (by positivity) ?_
        rw [mul_pow, div_pow, mul_pow, Real.sq_sqrt hp.le, hκ2]
        refine h2.trans ?_
        rw [div_mul_div_comm, le_div_iff₀ (by positivity)]
        have h3 := mul_le_mul_of_nonneg_left h1 (mul_nonneg hmp.le ha0)
        nlinarith
    · have h1 : Real.log (Δ (θ T) - δ) ≤ Real.log (Δ (θ 0) - δ) + -(2 * lam) * T := by
        refine image_le_of_deriv_right_le_deriv_boundary (f := fun s => Real.log (Δ (θ s) - δ))
          (f' := fun s => -⟪M s (gradient Δ (θ s)), gradient Δ (θ s)⟫_ℝ / (Δ (θ s) - δ))
          (B := fun s => Real.log (Δ (θ 0) - δ) + -(2 * lam) * s) (B' := fun _ => -(2 * lam))
          ?_ ?_ ?_ ?_ ?_ ?_ (Set.right_mem_Icc.2 hT.le)
        · exact (hΔ.sub continuousOn_const).log fun s hs => (hpos s hs).ne'
        · exact fun s hs => (hE s hs).log (hpos s (Set.Ico_subset_Icc_self hs)).ne'
        · simp
        · exact continuousOn_const.add (continuousOn_const.mul continuousOn_id)
        · intro s _
          simpa using (((hasDerivAt_id' s).const_mul (-(2 * lam))).const_add
            (Real.log (Δ (θ 0) - δ))).hasDerivWithinAt
        · intro s hs
          have hp := hpos s (Set.Ico_subset_Icc_self hs)
          have h2 := (le_div_iff₀ hp).2 (hF s hs).2
          show -⟪M s (gradient Δ (θ s)), gradient Δ (θ s)⟫_ℝ / (Δ (θ s) - δ) ≤ -(2 * lam)
          rw [neg_div]
          linarith
      have h2 := Real.exp_le_exp.2 h1
      rwa [Real.exp_log (hpos T (Set.right_mem_Icc.2 hT.le)), Real.exp_add, Real.exp_log hE0] at h2
  -- the first time of the exit or of the threshold
  have hnot : ∃ T, 0 < T ∧ ¬∀ s ∈ Set.Ico 0 T, ‖θ s - θ 0‖ < r ∧ D < Δ (θ s) := by
    by_contra hc
    push_neg at hc
    obtain ⟨T, hT⟩ : ∃ T, T = Real.log ((Δ (θ 0) - δ) / (D - δ)) / (2 * lam) + 1 := ⟨_, rfl⟩
    have hlog : 0 ≤ Real.log ((Δ (θ 0) - δ) / (D - δ)) :=
      Real.log_nonneg ((one_le_div (by linarith)).2 (by linarith))
    have hT0 : 0 < T := by
      rw [hT]
      exact add_pos_of_nonneg_of_pos (div_nonneg hlog (by positivity)) one_pos
    obtain ⟨h1, _, h2⟩ := key T hT0 (fun s hs => (hc T hT0 s hs))
    have h3 : D - δ ≤ (Δ (θ 0) - δ) * Real.exp (-(2 * lam) * T) := by linarith
    have h4 := Real.log_le_log (by linarith) h3
    rw [Real.log_mul hE0.ne' (Real.exp_pos _).ne', Real.log_exp] at h4
    have h5 : 2 * lam * T = Real.log ((Δ (θ 0) - δ) / (D - δ)) + 2 * lam := by
      rw [hT]
      field_simp
    rw [Real.log_div hE0.ne' (by linarith)] at h5
    linarith
  obtain ⟨T, hT, hbad⟩ := hnot
  push_neg at hbad
  obtain ⟨s₀, hs₀, hbad⟩ := hbad
  -- the largest initial interval on which the conditions hold
  obtain ⟨S, hS⟩ : ∃ S : Set ℝ, S = {s | 0 ≤ s ∧ (‖θ s - θ 0‖ < r → Δ (θ s) ≤ D)} := ⟨_, rfl⟩
  have hne : S.Nonempty := ⟨s₀, by rw [hS]; exact ⟨hs₀.1, hbad⟩⟩
  have hbdd : BddBelow S := ⟨0, by rw [hS]; exact fun s hs => hs.1⟩
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = sInf S := ⟨_, rfl⟩
  have hτ0 : 0 ≤ τ := by
    rw [hτ]
    exact le_csInf hne (by rw [hS]; exact fun s hs => hs.1)
  have hgood : ∀ s ∈ Set.Ico 0 τ, ‖θ s - θ 0‖ < r ∧ D < Δ (θ s) := by
    intro s hs
    have h1 : s ∉ S := fun h => absurd (csInf_le hbdd h) (by rw [← hτ]; exact not_le.2 hs.2)
    rw [hS, Set.mem_setOf_eq] at h1
    push_neg at h1
    exact h1 hs.1
  -- the conditions are open on the right
  have hopen : ∀ t, 0 ≤ t → ‖θ t - θ 0‖ < r → D < Δ (θ t) →
      ∃ ε > 0, ∀ s ∈ Set.Ico t (t + ε), ‖θ s - θ 0‖ < r ∧ D < Δ (θ s) := by
    intro t ht h1 h2
    have hct : ContinuousWithinAt θ (Set.Ici t) t := (hcont t ht).mono (Set.Ici_subset_Ici.2 ht)
    have h3 : ∀ᶠ s in 𝓝[≥] t, ‖θ s - θ 0‖ < r :=
      Tendsto.eventually_lt_const h1 (hct.sub continuousWithinAt_const).norm
    have hmem : θ t ∈ Metric.closedBall (θ 0) r := by
      rw [Metric.mem_closedBall, dist_eq_norm]
      exact h1.le
    have h4 : ∀ᶠ s in 𝓝[≥] t, D < Δ (θ s) :=
      Tendsto.eventually_const_lt h2 ((hd _ hmem).continuousAt.comp_continuousWithinAt hct)
    obtain ⟨u, hu, h5⟩ := (mem_nhdsGE_iff_exists_Ico_subset).1 (h3.and h4)
    exact ⟨u - t, sub_pos.2 hu, fun s hs => h5 ⟨hs.1, by linarith [hs.2]⟩⟩
  have hτ1 : 0 < τ := by
    refine lt_of_le_of_ne hτ0 fun h => ?_
    obtain ⟨ε, hε, h1⟩ := hopen 0 le_rfl (by rw [sub_self, norm_zero]; exact hr0) hD
    have h2 : ε ≤ τ := by
      rw [hτ]
      refine le_csInf hne fun s hs => ?_
      rw [hS] at hs
      by_contra hc
      have h3 := h1 s ⟨hs.1, by linarith⟩
      exact absurd (hs.2 h3.1) (not_le.2 h3.2)
    linarith
  obtain ⟨h1, h2, h3⟩ := key τ hτ1 hgood
  have h4 : κ * (Real.sqrt (Δ (θ 0) - δ) - Real.sqrt (Δ (θ τ) - δ)) ≤
      κ * (Real.sqrt (Δ (θ 0) - δ) - Real.sqrt (D - δ)) :=
    mul_le_mul_of_nonneg_left (sub_le_sub_left (Real.sqrt_le_sqrt (by linarith)) _) hκ0
  have h5 : ‖θ τ - θ 0‖ < r := lt_of_le_of_lt (h2.trans h4) (by rw [hκ]; exact hr)
  have h6 : Δ (θ τ) ≤ D := by
    by_contra hc
    obtain ⟨ε, hε, h7⟩ := hopen τ hτ0 h5 (not_le.1 hc)
    have h8 : τ + ε ≤ sInf S := by
      refine le_csInf hne fun s hs => ?_
      have hs1 : τ ≤ s := by
        rw [hτ]
        exact csInf_le hbdd hs
      rw [hS] at hs
      by_contra hc'
      have h9 := h7 s ⟨hs1, by linarith⟩
      exact absurd (hs.2 h9.1) (not_le.2 h9.2)
    rw [← hτ] at h8
    linarith
  refine ⟨τ, hτ0, ?_, h6, by rw [← hκ]; exact h2.trans h4⟩
  have h7 : D - δ ≤ (Δ (θ 0) - δ) * Real.exp (-(2 * lam) * τ) := by linarith
  have h8 := Real.log_le_log (by linarith) h7
  rw [Real.log_mul hE0.ne' (Real.exp_pos _).ne', Real.log_exp] at h8
  rw [le_div_iff₀ (by positivity), Real.log_div hE0.ne' (by linarith)]
  linarith

end Path

end
end LTIntRelease.LTInt.Ch5
