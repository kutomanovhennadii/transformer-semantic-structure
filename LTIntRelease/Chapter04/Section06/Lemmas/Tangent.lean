/- Auxiliary lemmas for the proof of Theorem 426, items 1 to 3 (Section 4.6). They are not statements
of the paper; the statement is in `Section06.lean`. -/
import LTIntRelease.Chapter04.Section06.Definitions

namespace LTIntRelease.LTInt.Ch4
noncomputable section
open scoped Topology
open Filter

/-! ### Algebra of tables -/

section TableAlgebra
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {S : Type*} [NormedAddCommGroup S]
  [NormedSpace ℝ S]

theorem tableMul_one (s : ι → S) : tableMul s 1 = s := by
  funext j
  simp [tableMul, Matrix.one_apply]

theorem tableMul_zero (s : ι → S) : tableMul s 0 = 0 := by
  funext j
  simp [tableMul]

theorem tableMul_sub (s : ι → S) (M N : Matrix ι ι ℝ) :
    tableMul s (M - N) = tableMul s M - tableMul s N := by
  funext j
  simp [tableMul, sub_smul, Finset.sum_sub_distrib]

theorem tableMul_smul (s : ι → S) (c : ℝ) (M : Matrix ι ι ℝ) :
    tableMul s (c • M) = c • tableMul s M := by
  funext j
  simp [tableMul, smul_smul, Finset.smul_sum]

theorem tableMul_add_left (s s' : ι → S) (M : Matrix ι ι ℝ) :
    tableMul (s + s') M = tableMul s M + tableMul s' M := by
  funext j
  simp [tableMul, smul_add, Finset.sum_add_distrib]

theorem tableMul_sub_left (s s' : ι → S) (M : Matrix ι ι ℝ) :
    tableMul (s - s') M = tableMul s M - tableMul s' M := by
  funext j
  simp [tableMul, smul_sub, Finset.sum_sub_distrib]

theorem tableMul_smul_left (c : ℝ) (s : ι → S) (M : Matrix ι ι ℝ) :
    tableMul (c • s) M = c • tableMul s M := by
  funext j
  simp only [tableMul, Pi.smul_apply, Finset.smul_sum]
  exact Finset.sum_congr rfl fun k _ => smul_comm _ _ _

theorem tableMul_mul (s : ι → S) (M N : Matrix ι ι ℝ) :
    tableMul (tableMul s M) N = tableMul s (M * N) := by
  funext j
  simp only [tableMul, Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => by rw [mul_comm]

theorem tableMul_one_sub (s : ι → S) (t : ℝ) (P : Matrix ι ι ℝ) :
    tableMul s (1 - t • P) = s - t • tableMul s P := by
  rw [tableMul_sub, tableMul_one, tableMul_smul]

/-- The map `X ↦ X M` on tables as a continuous linear map. -/
def tmCLM (M : Matrix ι ι ℝ) : (ι → S) →L[ℝ] (ι → S) :=
  ContinuousLinearMap.pi fun j => ∑ l, (M l j) • (ContinuousLinearMap.proj (R := ℝ)
    (φ := fun _ : ι => S) l)

theorem tmCLM_apply (M : Matrix ι ι ℝ) (s : ι → S) : tmCLM M s = tableMul s M := by
  funext j
  simp [tmCLM, tableMul]

theorem tmCLM_one_sub (P : Matrix ι ι ℝ) (s : ℝ) (y : ι → S) :
    tmCLM (1 - s • P) y = y - s • tmCLM P y := by
  rw [tmCLM_apply, tmCLM_apply, tableMul_one_sub]

end TableAlgebra

/-! ### Two limit lemmas -/

theorem tendsto_clm_apply {α E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {l : Filter α} {c : α → E →L[ℝ] F} {u : α → E}
    {c₀ : E →L[ℝ] F} {u₀ : E} (hc : Tendsto c l (𝓝 c₀)) (hu : Tendsto u l (𝓝 u₀)) :
    Tendsto (fun x => c x (u x)) l (𝓝 (c₀ u₀)) := by
  have hcont : Continuous fun p : (E →L[ℝ] F) × E => p.1 p.2 :=
    isBoundedBilinearMap_apply.continuous
  exact (hcont.tendsto (c₀, u₀)).comp (hc.prodMk_nhds hu)

section Limits
variable {O : Type*} [NormedAddCommGroup O] [NormedSpace ℝ O]

/-- A uniform estimate of the `t`-derivative gives the limit of the mixed ratio. -/
theorem mixed_limit_core (Θ D : ℝ → ℝ → O) (H : O)
    (hD : ∀ᶠ q in 𝓝 (0 : ℝ × ℝ), HasDerivAt (fun t => Θ t q.2) (D q.1 q.2) q.1)
    (hb : ∀ ε > 0, ∀ᶠ q in 𝓝 (0 : ℝ × ℝ), ‖D q.1 q.2 - q.2 • H‖ ≤ ε * |q.2|) :
    Tendsto (fun q : ℝ × ℝ => (q.1 * q.2)⁻¹ • (Θ q.1 q.2 - Θ 0 q.2))
      (𝓝[{q : ℝ × ℝ | q.1 ≠ 0 ∧ q.2 ≠ 0}] 0) (𝓝 H) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 (hD.and (hb (ε / 2) (half_pos hε)))
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
  refine ⟨δ, hδ, fun q hq hqS => ?_⟩
  obtain ⟨t, s⟩ := q
  obtain ⟨ht0, hs0⟩ := hqS
  have hts : t * s ≠ 0 := mul_ne_zero ht0 hs0
  have hq' : |t| < δ ∧ |s| < δ := by
    rw [Prod.dist_eq, max_lt_iff] at hq
    simpa using hq
  have hseg : ∀ τ ∈ Set.uIcc 0 t, dist (τ, s) (0 : ℝ × ℝ) < δ := by
    intro τ hτ
    rw [Prod.dist_eq, max_lt_iff]
    refine ⟨?_, ?_⟩
    · have : |τ| ≤ |t| := by
        rcases Set.mem_uIcc.1 hτ with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [abs_of_nonneg h1, abs_of_nonneg (h1.trans h2)]; exact h2
        · rw [abs_of_nonpos h2, abs_of_nonpos (h1.trans h2)]; linarith
      simpa using this.trans_lt hq'.1
    · simpa using hq'.2
  set f : ℝ → O := fun τ => Θ τ s - τ • (s • H) with hf
  have hderiv : ∀ τ ∈ Set.uIcc 0 t, HasDerivWithinAt f (D τ s - s • H) (Set.uIcc 0 t) τ := by
    intro τ hτ
    have h1 := (hball (hseg τ hτ)).1
    have h2 : HasDerivAt (fun τ : ℝ => τ • (s • H)) (s • H) τ := by
      simpa using (hasDerivAt_id' τ).smul_const (s • H)
    exact (h1.sub h2).hasDerivWithinAt
  have hbound : ∀ τ ∈ Set.uIcc 0 t, ‖D τ s - s • H‖ ≤ ε / 2 * |s| := fun τ hτ =>
    (hball (hseg τ hτ)).2
  have hmvt := (convex_uIcc 0 t).norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbound
    Set.left_mem_uIcc Set.right_mem_uIcc
  have e : f t - f 0 = (Θ t s - Θ 0 s) - (t * s) • H := by
    simp only [hf, zero_mul, zero_smul, sub_zero, smul_smul]
    abel
  have e2 : (t * s)⁻¹ • (Θ t s - Θ 0 s) - H = (t * s)⁻¹ • (f t - f 0) := by
    rw [e, smul_sub (t * s)⁻¹ (Θ t s - Θ 0 s) ((t * s) • H), smul_smul, inv_mul_cancel₀ hts, one_smul]
  rw [dist_eq_norm, e2, norm_smul, norm_inv, Real.norm_eq_abs, abs_mul]
  rw [Real.norm_eq_abs, sub_zero] at hmvt
  have hpos : 0 < |t| * |s| := mul_pos (abs_pos.2 ht0) (abs_pos.2 hs0)
  calc (|t| * |s|)⁻¹ * ‖f t - f 0‖ ≤ (|t| * |s|)⁻¹ * (ε / 2 * |s| * |t|) :=
        mul_le_mul_of_nonneg_left hmvt (by positivity)
    _ = ε / 2 := by
        rw [show ε / 2 * |s| * |t| = |t| * |s| * (ε / 2) by ring, inv_mul_cancel_left₀ hpos.ne']
    _ < ε := half_lt_self hε

theorem eventually_ne_of_limit {O' : Type*} [NormedAddCommGroup O'] [NormedSpace ℝ O']
    (C : ℝ → ℝ → O) (H : O)
    (hlim : Tendsto (fun q : ℝ × ℝ => (q.1 * q.2)⁻¹ • C q.1 q.2)
      (𝓝[{q : ℝ × ℝ | q.1 ≠ 0 ∧ q.2 ≠ 0}] 0) (𝓝 H))
    (Q : O →L[ℝ] O') (hQ : Q H ≠ 0) :
    ∃ δ > 0, ∀ t s : ℝ, 0 < t → t < δ → 0 < s → s < δ → Q (C t s) ≠ 0 := by
  have h1 := ((Q.continuous.tendsto H).comp hlim).eventually_ne hQ
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at h1
  obtain ⟨δ, hδ, h⟩ := h1
  refine ⟨δ, hδ, fun t s ht1 ht2 hs1 hs2 => ?_⟩
  have hd : dist ((t, s) : ℝ × ℝ) 0 < δ := by
    rw [Prod.dist_eq, max_lt_iff]
    simp only [Prod.fst_zero, Prod.snd_zero, dist_zero_right, Real.norm_eq_abs]
    exact ⟨by rwa [abs_of_pos ht1], by rwa [abs_of_pos hs1]⟩
  have := h hd ⟨ht1.ne', hs1.ne'⟩
  intro h0
  apply this
  simp [h0]

end Limits

/-! ### Second derivative and the early mixed response -/

section Early
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {S Sa O : Type*} [NormedAddCommGroup S]
  [NormedSpace ℝ S] [NormedAddCommGroup Sa] [NormedSpace ℝ Sa] [NormedAddCommGroup O]
  [NormedSpace ℝ O]

theorem d2_eq {T : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T] (g : T → O) (x a b : T)
    (h : DifferentiableAt ℝ (fderiv ℝ g) x) : d2 g x a b = fderiv ℝ (fderiv ℝ g) x b a := by
  unfold d2
  rw [fderiv_clm_apply h (differentiableAt_const a)]
  simp

/-- The path `X_a (1 - t P_U)` of the early removal. -/
def pathE (PU : Matrix ι ι ℝ) (Xa : ι → Sa) (t : ℝ) : ι → Sa := Xa - t • tableMul Xa PU

/-- The late table `Y(t)` after the early removal. -/
def Ye (PU : Matrix ι ι ℝ) (F : (ι → Sa) → (ι → S)) (Xa : ι → Sa) (t : ℝ) : ι → S :=
  F (pathE PU Xa t)

/-- The transported direction at the point `t` of the path. -/
def we (PU : Matrix ι ι ℝ) (F : (ι → Sa) → (ι → S)) (Xa : ι → Sa) (t : ℝ) : ι → S :=
  fderiv ℝ F (pathE PU Xa t) (tableMul Xa PU)

/-- The removal `Y ↦ Y (1 - s P_V)` as a continuous linear map. -/
def Te (PV : Matrix ι ι ℝ) (s : ℝ) : (ι → S) →L[ℝ] (ι → S) := tmCLM (1 - s • PV)

/-- The late contrast of the table `Y(t)` in the direction `P_V`. -/
def thetaE (PU PV : Matrix ι ι ℝ) (g : (ι → S) → O) (F : (ι → Sa) → (ι → S)) (Xa : ι → Sa)
    (t s : ℝ) : O :=
  g (Te PV s (Ye PU F Xa t)) - g (Ye PU F Xa t)

/-- The derivative of `thetaE` in `t`. -/
def dE (PU PV : Matrix ι ι ℝ) (g : (ι → S) → O) (F : (ι → Sa) → (ι → S)) (Xa : ι → Sa)
    (t s : ℝ) : O :=
  fderiv ℝ g (Ye PU F Xa t) (we PU F Xa t) -
    fderiv ℝ g (Te PV s (Ye PU F Xa t)) (Te PV s (we PU F Xa t))

theorem Te_apply (PV : Matrix ι ι ℝ) (s : ℝ) (y : ι → S) : Te PV s y = y - s • tmCLM PV y :=
  tmCLM_one_sub PV s y

theorem earlyMixed_eq (PU PV : Matrix ι ι ℝ) (g : (ι → S) → O) (F : (ι → Sa) → (ι → S))
    (Xa : ι → Sa) (t s : ℝ) :
    earlyMixed g F Xa PU PV t s = thetaE PU PV g F Xa t s - thetaE PU PV g F Xa 0 s := by
  have h0 : Ye PU F Xa 0 = F Xa := by simp [Ye, pathE]
  have h1 : earlyTable F Xa PU t = Ye PU F Xa t := by
    simp only [earlyTable, Ye, pathE, tableMul_one_sub]
  simp only [earlyMixed, thetaE, h0, h1, Te, tmCLM_apply]
  abel

theorem transportedDirection_eq (PU : Matrix ι ι ℝ) (F : (ι → Sa) → (ι → S)) (Xa : ι → Sa) :
    transportedDirection F Xa PU = we PU F Xa 0 := by
  simp [transportedDirection, we, pathE]

theorem thetaE_hasDerivAt (PU PV : Matrix ι ι ℝ) (g : (ι → S) → O) (F : (ι → Sa) → (ι → S))
    (Xa : ι → Sa) (t s : ℝ) (hF : DifferentiableAt ℝ F (pathE PU Xa t))
    (hg1 : DifferentiableAt ℝ g (Ye PU F Xa t))
    (hg2 : DifferentiableAt ℝ g (Te PV s (Ye PU F Xa t))) :
    HasDerivAt (fun t => thetaE PU PV g F Xa t s) (dE PU PV g F Xa t s) t := by
  have hp : HasDerivAt (fun t : ℝ => pathE PU Xa t) (-(tableMul Xa PU)) t := by
    have := ((hasDerivAt_id' t).smul_const (tableMul Xa PU)).const_sub Xa
    simpa [pathE] using this
  have hY : HasDerivAt (fun t => Ye PU F Xa t) (-(we PU F Xa t)) t := by
    have := hF.hasFDerivAt.comp_hasDerivAt t hp
    simpa [Ye, we] using this
  have hTY : HasDerivAt (fun t => Te PV s (Ye PU F Xa t)) (-(Te PV s (we PU F Xa t))) t := by
    have := (Te PV s).hasFDerivAt.comp_hasDerivAt t hY
    simpa using this
  have h1 := hg2.hasFDerivAt.comp_hasDerivAt t hTY
  have h2 := hg1.hasFDerivAt.comp_hasDerivAt t hY
  have h3 := h1.sub h2
  unfold thetaE dE
  convert h3 using 1
  simp
  abel

theorem early_eventually_diff (PU PV : Matrix ι ι ℝ) (g : (ι → S) → O) (F : (ι → Sa) → (ι → S))
    (Xa : ι → Sa) (hg : ContDiffAt ℝ 2 g (F Xa)) (hF : ContDiffAt ℝ 1 F Xa) :
    ∀ᶠ q in 𝓝 (0 : ℝ × ℝ), DifferentiableAt ℝ F (pathE PU Xa q.1) ∧
      DifferentiableAt ℝ g (Ye PU F Xa q.1) ∧
      DifferentiableAt ℝ g (Te PV q.2 (Ye PU F Xa q.1)) := by
  have hp0 : Tendsto (fun q : ℝ × ℝ => pathE PU Xa q.1) (𝓝 0) (𝓝 Xa) := by
    have hc : Continuous fun q : ℝ × ℝ => pathE PU Xa q.1 := by
      unfold pathE
      fun_prop
    simpa [pathE] using hc.tendsto 0
  have hY0 : Tendsto (fun q : ℝ × ℝ => Ye PU F Xa q.1) (𝓝 0) (𝓝 (F Xa)) :=
    hF.continuousAt.tendsto.comp hp0
  have hT0 : Tendsto (fun q : ℝ × ℝ => Te PV q.2 (Ye PU F Xa q.1)) (𝓝 0) (𝓝 (F Xa)) := by
    simp only [Te_apply]
    have h2 : Tendsto (fun q : ℝ × ℝ => q.2) (𝓝 0) (𝓝 0) := by
      simpa using (continuous_snd.tendsto (0 : ℝ × ℝ))
    have h3 := hY0.sub (h2.smul ((tmCLM PV).continuous.continuousAt.tendsto.comp hY0))
    simpa using h3
  have eF : ∀ᶠ y in 𝓝 Xa, ContDiffAt ℝ 1 F y := hF.eventually (by simp)
  have eg : ∀ᶠ y in 𝓝 (F Xa), ContDiffAt ℝ 2 g y := hg.eventually (by simp)
  filter_upwards [hp0.eventually eF, hY0.eventually eg, hT0.eventually eg] with q h1 h2 h3
  exact ⟨(h1.differentiableAt (by norm_num)), (h2.differentiableAt (by norm_num)),
    (h3.differentiableAt (by norm_num))⟩

/-- The estimate behind the early limit, for a map `G` with a strict derivative `B` at `X`. -/
theorem strict_estimate {E₁ O₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup O₁] [NormedSpace ℝ O₁] (G : E₁ → E₁ →L[ℝ] O₁)
    (B : E₁ →L[ℝ] E₁ →L[ℝ] O₁) (X W : E₁) (P : E₁ →L[ℝ] E₁) (hGs : HasStrictFDerivAt G B X)
    (Y w : ℝ × ℝ → E₁) (hY : Tendsto Y (𝓝 0) (𝓝 X)) (hw : Tendsto w (𝓝 0) (𝓝 W)) (ε : ℝ)
    (hε : 0 < ε) :
    ∀ᶠ q in 𝓝 (0 : ℝ × ℝ),
      ‖G (Y q) (w q) - G (Y q - q.2 • P (Y q)) (w q - q.2 • P (w q)) -
        q.2 • (B (P X) W + G X (P W))‖ ≤ ε * |q.2| := by
  have h2 : Tendsto (fun q : ℝ × ℝ => q.2) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_snd.tendsto (0 : ℝ × ℝ))
  have hPY : Tendsto (fun q => P (Y q)) (𝓝 0) (𝓝 (P X)) :=
    P.continuous.continuousAt.tendsto.comp hY
  have hPw : Tendsto (fun q => P (w q)) (𝓝 0) (𝓝 (P W)) :=
    P.continuous.continuousAt.tendsto.comp hw
  have hx : Tendsto (fun q : ℝ × ℝ => Y q - q.2 • P (Y q)) (𝓝 0) (𝓝 X) := by
    have := hY.sub (h2.smul hPY)
    simpa using this
  have hφ : Tendsto (fun q : ℝ × ℝ => (Y q, Y q - q.2 • P (Y q))) (𝓝 0) (𝓝 (X, X)) :=
    hY.prodMk_nhds hx
  have hGc : ContinuousAt G X := hGs.continuousAt
  have ha : Tendsto (fun q : ℝ × ℝ => B (P (Y q)) (w q) +
      G (Y q - q.2 • P (Y q)) (P (w q)) - (B (P X) W + G X (P W))) (𝓝 0) (𝓝 0) := by
    have h5 : Tendsto (fun q => B (P (Y q))) (𝓝 0) (𝓝 (B (P X))) :=
      B.continuous.continuousAt.tendsto.comp hPY
    have h7 : Tendsto (fun q : ℝ × ℝ => G (Y q - q.2 • P (Y q))) (𝓝 0) (𝓝 (G X)) :=
      hGc.tendsto.comp hx
    have h9 := ((tendsto_clm_apply h5 hw).add (tendsto_clm_apply h7 hPw)).sub
      (tendsto_const_nhds (x := B (P X) W + G X (P W)))
    simpa using h9
  set K : ℝ := ‖P‖ * (‖X‖ + 1) * (‖W‖ + 1) with hK
  have hK0 : 0 ≤ K := by positivity
  have hK1 : K + 1 ≠ 0 := by positivity
  set ε' : ℝ := ε / (2 * (K + 1)) with hε'
  have hε'pos : 0 < ε' := by positivity
  have hε'K : ε' * K ≤ ε / 2 := by
    calc ε' * K ≤ ε' * (K + 1) := by nlinarith
      _ = ε / 2 := by rw [hε', div_mul_eq_mul_div, mul_div_mul_right _ _ hK1]
  have ea : ∀ᶠ q in 𝓝 (0 : ℝ × ℝ), ‖B (P (Y q)) (w q) +
      G (Y q - q.2 • P (Y q)) (P (w q)) - (B (P X) W + G X (P W))‖ ≤ ε / 2 := by
    filter_upwards [Metric.tendsto_nhds.1 ha (ε / 2) (half_pos hε)] with q hq
    rw [dist_zero_right] at hq
    exact hq.le
  have eE : ∀ᶠ q in 𝓝 (0 : ℝ × ℝ), ‖G (Y q) - G (Y q - q.2 • P (Y q)) -
      B (Y q - (Y q - q.2 • P (Y q)))‖ ≤ ε' * ‖Y q - (Y q - q.2 • P (Y q))‖ :=
    hφ.eventually (hGs.isLittleO.def hε'pos)
  have eY : ∀ᶠ q in 𝓝 (0 : ℝ × ℝ), ‖Y q‖ ≤ ‖X‖ + 1 := by
    filter_upwards [Metric.tendsto_nhds.1 hY 1 one_pos] with q hq
    rw [dist_eq_norm] at hq
    have := norm_sub_norm_le (Y q) X
    linarith
  have eW : ∀ᶠ q in 𝓝 (0 : ℝ × ℝ), ‖w q‖ ≤ ‖W‖ + 1 := by
    filter_upwards [Metric.tendsto_nhds.1 hw 1 one_pos] with q hq
    rw [dist_eq_norm] at hq
    have := norm_sub_norm_le (w q) W
    linarith
  filter_upwards [ea, eE, eY, eW] with q ha' hE hYn hwn
  set s := q.2 with hs
  set x := Y q - s • P (Y q) with hxdef
  have hid : G (Y q) (w q) - G x (w q - s • P (w q)) - s • (B (P X) W + G X (P W)) =
      s • (B (P (Y q)) (w q) + G x (P (w q)) - (B (P X) W + G X (P W))) +
        (G (Y q) - G x - B (Y q - x)) (w q) := by
    have e : Y q - x = s • P (Y q) := by simp [hxdef]
    rw [e]
    simp only [map_sub, map_smul, ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply]
    module
  rw [hid]
  have hdiff : ‖Y q - x‖ ≤ |s| * (‖P‖ * (‖X‖ + 1)) := by
    have e : Y q - x = s • P (Y q) := by simp [hxdef]
    rw [e, norm_smul, Real.norm_eq_abs]
    gcongr
    exact (P.le_opNorm _).trans (by gcongr)
  have h1 : ‖(G (Y q) - G x - B (Y q - x)) (w q)‖ ≤ ε' * (|s| * K) := by
    calc ‖(G (Y q) - G x - B (Y q - x)) (w q)‖
        ≤ ‖G (Y q) - G x - B (Y q - x)‖ * ‖w q‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (ε' * (|s| * (‖P‖ * (‖X‖ + 1)))) * (‖W‖ + 1) := by
          refine mul_le_mul (hE.trans ?_) hwn (norm_nonneg _) (by positivity)
          gcongr
      _ = ε' * (|s| * K) := by rw [hK]; ring
  calc ‖s • (B (P (Y q)) (w q) + G x (P (w q)) - (B (P X) W + G X (P W))) +
        (G (Y q) - G x - B (Y q - x)) (w q)‖
      ≤ ‖s • (B (P (Y q)) (w q) + G x (P (w q)) - (B (P X) W + G X (P W)))‖ +
        ‖(G (Y q) - G x - B (Y q - x)) (w q)‖ := norm_add_le _ _
    _ ≤ |s| * (ε / 2) + ε' * (|s| * K) := by
        refine add_le_add ?_ h1
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left ha' (abs_nonneg _)
    _ ≤ ε * |s| := by nlinarith [mul_le_mul_of_nonneg_left hε'K (abs_nonneg s)]

theorem early_estimate (PU PV : Matrix ι ι ℝ) (g : (ι → S) → O) (F : (ι → Sa) → (ι → S))
    (Xa : ι → Sa) (hg : ContDiffAt ℝ 2 g (F Xa)) (hF : ContDiffAt ℝ 1 F Xa) (ε : ℝ)
    (hε : 0 < ε) :
    ∀ᶠ q in 𝓝 (0 : ℝ × ℝ),
      ‖dE PU PV g F Xa q.1 q.2 - q.2 • (d2 g (F Xa) (we PU F Xa 0) (tableMul (F Xa) PV) +
        fderiv ℝ g (F Xa) (tableMul (we PU F Xa 0) PV))‖ ≤ ε * |q.2| := by
  have hGd : ContDiffAt ℝ 1 (fderiv ℝ g) (F Xa) := hg.fderiv_right (by norm_num)
  have hGs : HasStrictFDerivAt (fderiv ℝ g) (fderiv ℝ (fderiv ℝ g) (F Xa)) (F Xa) :=
    hGd.hasStrictFDerivAt le_rfl
  have hp0 : Tendsto (fun q : ℝ × ℝ => pathE PU Xa q.1) (𝓝 0) (𝓝 Xa) := by
    have hc : Continuous fun q : ℝ × ℝ => pathE PU Xa q.1 := by
      unfold pathE
      fun_prop
    simpa [pathE] using hc.tendsto 0
  have hY0 : Tendsto (fun q : ℝ × ℝ => Ye PU F Xa q.1) (𝓝 0) (𝓝 (F Xa)) :=
    hF.continuousAt.tendsto.comp hp0
  have hFd : ContDiffAt ℝ 0 (fderiv ℝ F) Xa := hF.fderiv_right (by norm_num)
  have hw0 : Tendsto (fun q : ℝ × ℝ => we PU F Xa q.1) (𝓝 0) (𝓝 (we PU F Xa 0)) := by
    have h3 : Tendsto (fun q : ℝ × ℝ => fderiv ℝ F (pathE PU Xa q.1)) (𝓝 0)
        (𝓝 (fderiv ℝ F Xa)) := hFd.continuousAt.tendsto.comp hp0
    have h4 := tendsto_clm_apply h3 (tendsto_const_nhds (x := tableMul Xa PU))
    simpa [we, pathE] using h4
  have key := strict_estimate (fderiv ℝ g) (fderiv ℝ (fderiv ℝ g) (F Xa)) (F Xa) (we PU F Xa 0)
    (tmCLM PV) hGs (fun q => Ye PU F Xa q.1) (fun q => we PU F Xa q.1) hY0 hw0 ε hε
  have hd2 : d2 g (F Xa) (we PU F Xa 0) (tableMul (F Xa) PV) =
      fderiv ℝ (fderiv ℝ g) (F Xa) (tmCLM PV (F Xa)) (we PU F Xa 0) := by
    rw [tmCLM_apply]
    exact d2_eq g _ _ _ hGs.hasFDerivAt.differentiableAt
  rw [hd2, ← tmCLM_apply PV (we PU F Xa 0)]
  filter_upwards [key] with q hq
  simpa only [dE, Te_apply] using hq

theorem early_limit (PU PV : Matrix ι ι ℝ) (g : (ι → S) → O) (F : (ι → Sa) → (ι → S))
    (Xa : ι → Sa) (hg : ContDiffAt ℝ 2 g (F Xa)) (hF : ContDiffAt ℝ 1 F Xa) :
    Tendsto (fun q : ℝ × ℝ => (q.1 * q.2)⁻¹ • earlyMixed g F Xa PU PV q.1 q.2)
      (𝓝[{q : ℝ × ℝ | q.1 ≠ 0 ∧ q.2 ≠ 0}] 0)
      (𝓝 (d2 g (F Xa) (transportedDirection F Xa PU) (tableMul (F Xa) PV) +
        fderiv ℝ g (F Xa) (tableMul (transportedDirection F Xa PU) PV))) := by
  rw [transportedDirection_eq]
  have := mixed_limit_core (thetaE PU PV g F Xa) (dE PU PV g F Xa)
    (d2 g (F Xa) (we PU F Xa 0) (tableMul (F Xa) PV) +
      fderiv ℝ g (F Xa) (tableMul (we PU F Xa 0) PV))
    (by
      filter_upwards [early_eventually_diff PU PV g F Xa hg hF] with q hq
      exact thetaE_hasDerivAt PU PV g F Xa q.1 q.2 hq.1 hq.2.1 hq.2.2)
    (early_estimate PU PV g F Xa hg hF)
  simpa only [earlyMixed_eq] using this

theorem earlyMixed_id (Pr : ProjectorPair ι) (g : (ι → S) → O) (X : ι → S) (t s : ℝ) :
    earlyMixed g (id : (ι → S) → (ι → S)) X Pr.PU Pr.PV t s =
      lateMixed g X (tableMul X Pr.PU) (tableMul X Pr.PV) t s := by
  have e3 : tableMul (tableMul X Pr.PU) Pr.PV = 0 := by
    rw [tableMul_mul, Pr.mul_zero, tableMul_zero]
  simp only [earlyMixed, lateMixed, earlyTable, id, tableMul_one_sub, tableMul_sub_left,
    tableMul_smul_left, e3, smul_zero, sub_zero]

/-- Item 1 of Theorem 426. -/
theorem late_limit (Pr : ProjectorPair ι) (g : (ι → S) → O) (X : ι → S)
    (hg : ContDiffAt ℝ 2 g X) :
    Tendsto (fun q : ℝ × ℝ => (q.1 * q.2)⁻¹ •
        lateMixed g X (tableMul X Pr.PU) (tableMul X Pr.PV) q.1 q.2)
      (𝓝[{q : ℝ × ℝ | q.1 ≠ 0 ∧ q.2 ≠ 0}] 0)
      (𝓝 (d2 g X (tableMul X Pr.PU) (tableMul X Pr.PV))) := by
  have h := early_limit Pr.PU Pr.PV g (id : (ι → S) → (ι → S)) X hg contDiffAt_id
  have e2 : transportedDirection (id : (ι → S) → (ι → S)) X Pr.PU = tableMul X Pr.PU := by
    simp [transportedDirection]
  have e3 : tableMul (tableMul X Pr.PU) Pr.PV = 0 := by
    rw [tableMul_mul, Pr.mul_zero, tableMul_zero]
  simp only [earlyMixed_id, e2, e3, map_zero, add_zero, id] at h
  exact h

/-- Item 2 of Theorem 426. -/
theorem late_ne {O' : Type*} [NormedAddCommGroup O'] [NormedSpace ℝ O'] (Pr : ProjectorPair ι)
    (g : (ι → S) → O) (X : ι → S) (hg : ContDiffAt ℝ 2 g X) (Q : O →L[ℝ] O')
    (hQ : Q (d2 g X (tableMul X Pr.PU) (tableMul X Pr.PV)) ≠ 0) :
    ∃ δ > 0, ∀ t s : ℝ, 0 < t → t < δ → 0 < s → s < δ →
      Q (lateMixed g X (tableMul X Pr.PU) (tableMul X Pr.PV) t s) ≠ 0 :=
  eventually_ne_of_limit (fun t s => lateMixed g X (tableMul X Pr.PU) (tableMul X Pr.PV) t s) _
    (late_limit Pr g X hg) Q hQ

end Early

end

end LTIntRelease.LTInt.Ch4
