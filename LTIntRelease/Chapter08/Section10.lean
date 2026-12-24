/- Chapter 8, Section 8.10 of the paper: "A Probabilistic Estimate of the Defect".
Corollary 780, Proposition 782, Theorem 783, Proposition 784, Lemma 785, Theorem 787. -/
import LTIntRelease.Chapter08.Section10.Lemmas

namespace LTIntRelease.LTInt.Ch8
open Finset P04 Ch5 Ch6 Support Filter Topology MeasureTheory
noncomputable section
universe u v w

/-! ### Corollary 780. Probabilistic estimate of the decrease of the defect -/

section Starts
variable {Ω : Type u} [Fintype Ω] {A : Type u} [Fintype A] [DecidableEq A]
  {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Corollary 780. Probabilistic estimate of the decrease of the defect. `S` is the space of
starts with the probability `ν`, `θ s` is the trajectory of the start `s`, and `bad` is the set of
the starts for which the conditions of Theorem 777 have not been established. -/
theorem probabilistic_decrease {L : PredictionSetting Ω A E} {U : SemanticHierarchy Ω}
    {C : TrialCatalog.{u}} {X : CatalogExecution C E} (N : NaturalReading L U X) {S : Type w} [MeasurableSpace S]
    (ν : Measure S) [IsProbabilityMeasure ν] (θ : S → ℕ → E) (l : ℕ) (η Λ d J K : ℝ)
    (D : S → Set E) (δ₀ H₀ : ℝ) (hδ₀ : 0 ≤ δ₀) (bad : Set S)
    (hbad : ν bad ≤ ENNReal.ofReal δ₀)
    (hgood : ∀ s ∉ bad, AcquisitionComparison N η Λ d J K (D s) (θ s) l ∧
      L.excess (θ s l) - d ≤ H₀)
    (X₀ : X.Space) (mV mX : ℝ)
    (hV : Integrable (fun s => ‖N.residualPart (θ s l)‖ ^ 2) ν)
    (hmV : ∫ s, ‖N.residualPart (θ s l)‖ ^ 2 ∂ν ≤ mV)
    (hX : Integrable (fun s => ‖N.naturalPart (θ s l) - X₀‖ ^ 2) ν)
    (hmX : ∫ s, ‖N.naturalPart (θ s l) - X₀‖ ^ 2 ∂ν ≤ mX)
    (v x : ℝ) (hv : 0 < v) (hx : 0 < x) :
    let F₀ := Real.sqrt (N.kappa * d) + v + 4 * Real.sqrt (K * H₀ / J)
    let B₀ := ‖X₀‖ - x - v
    let δ := δ₀ + mV / v ^ 2 + mX / x ^ 2
    F₀ < B₀ → δ < 1 →
      let good := {s | ∃ cInf : ℝ,
        Tendsto (fun t => X.complement (θ s t)) atTop (𝓝 cInf) ∧
        1 - F₀ ^ 2 ≤ cInf ∧ B₀ ^ 2 - F₀ ^ 2 ≤ cInf - X.complement (θ s l)}
      -- the exceptional starts have the measure at most `δ`, the good ones at least `1 - δ`
      ν goodᶜ ≤ ENNReal.ofReal δ ∧ ENNReal.ofReal (1 - δ) ≤ ν good ∧ 0 < B₀ ^ 2 - F₀ ^ 2 := by
  intro F₀ B₀ δ hFB hδ
  have hmV0 : 0 ≤ mV := le_trans (integral_nonneg fun s => sq_nonneg _) hmV
  have hmX0 : 0 ≤ mX := le_trans (integral_nonneg fun s => sq_nonneg _) hmX
  have ha : 0 ≤ mV / v ^ 2 := div_nonneg hmV0 (sq_nonneg v)
  have hb : 0 ≤ mX / x ^ 2 := div_nonneg hmX0 (sq_nonneg x)
  have hδ0 : 0 ≤ δ := by
    show 0 ≤ δ₀ + mV / v ^ 2 + mX / x ^ 2
    linarith
  have hF₀0 : 0 ≤ F₀ := by
    show 0 ≤ Real.sqrt (N.kappa * d) + v + 4 * Real.sqrt (K * H₀ / J)
    positivity
  have hA₁ : ν {s | v ^ 2 ≤ ‖N.residualPart (θ s l)‖ ^ 2} ≤ ENNReal.ofReal (mV / v ^ 2) :=
    probdec_markov ν (fun s => ‖N.residualPart (θ s l)‖ ^ 2) hV (fun s => sq_nonneg _) mV
      (v ^ 2) (by positivity) hmV
  have hA₂ : ν {s | x ^ 2 ≤ ‖N.naturalPart (θ s l) - X₀‖ ^ 2} ≤ ENNReal.ofReal (mX / x ^ 2) :=
    probdec_markov ν (fun s => ‖N.naturalPart (θ s l) - X₀‖ ^ 2) hX (fun s => sq_nonneg _) mX
      (x ^ 2) (by positivity) hmX
  have hpos : 0 < B₀ ^ 2 - F₀ ^ 2 := by
    have := mul_pos (sub_pos.2 hFB) (by linarith : 0 < B₀ + F₀)
    nlinarith
  intro good
  suffices h : goodᶜ ⊆ bad ∪ {s | v ^ 2 ≤ ‖N.residualPart (θ s l)‖ ^ 2} ∪
      {s | x ^ 2 ≤ ‖N.naturalPart (θ s l) - X₀‖ ^ 2} ∧
      ν (bad ∪ {s | v ^ 2 ≤ ‖N.residualPart (θ s l)‖ ^ 2} ∪
        {s | x ^ 2 ≤ ‖N.naturalPart (θ s l) - X₀‖ ^ 2}) ≤ ENNReal.ofReal δ from
    ⟨(measure_mono h.1).trans h.2, probdec_measure_ge ν good _ δ h.1 h.2 hδ0 hδ, hpos⟩
  refine ⟨?_, ?_⟩
  · intro s hs
    by_contra hsU
    apply hs
    have hnb : s ∉ bad := fun h => hsU (Or.inl (Or.inl h))
    have h1 : ¬ v ^ 2 ≤ ‖N.residualPart (θ s l)‖ ^ 2 := fun h => hsU (Or.inl (Or.inr h))
    have h2 : ¬ x ^ 2 ≤ ‖N.naturalPart (θ s l) - X₀‖ ^ 2 := fun h => hsU (Or.inr h)
    have hv' : ‖N.residualPart (θ s l)‖ ≤ v := by
      by_contra hcon
      push_neg at hcon
      exact h1 (pow_le_pow_left₀ hv.le hcon.le 2)
    have hx' : ‖N.naturalPart (θ s l) - X₀‖ ≤ x := by
      by_contra hcon
      push_neg at hcon
      exact h2 (pow_le_pow_left₀ hx.le hcon.le 2)
    obtain ⟨hacq, hH⟩ := hgood s hnb
    have hK := hacq.K_pos
    have hJ := hacq.J_pos
    have hlD : θ s l ∈ D s :=
      interior_subset (hacq.ball (Metric.mem_closedBall_self (by positivity)))
    have hroot : Real.sqrt (L.excess (θ s l) - d) ≤ Real.sqrt H₀ := Real.sqrt_le_sqrt hH
    have e1 : Real.sqrt (K * H₀ / J) = Real.sqrt (K / J) * Real.sqrt H₀ := by
      rw [← Real.sqrt_mul (by positivity)]
      congr 1
      ring
    have hF0 : 0 ≤ acquisitionBound N d J K (θ s l) := by
      unfold acquisitionBound
      positivity
    have hFle : acquisitionBound N d J K (θ s l) ≤ F₀ := by
      have h3 := mul_le_mul_of_nonneg_left hroot (Real.sqrt_nonneg (K / J))
      have e2 : F₀ = Real.sqrt (N.kappa * d) + v + 4 * Real.sqrt (K * H₀ / J) := rfl
      unfold acquisitionBound
      rw [e2, e1]
      nlinarith [hv', h3]
    have hB : B₀ ≤ ‖N.naturalPart (θ s l)‖ - ‖N.residualPart (θ s l)‖ := by
      have h4 : ‖X₀‖ - ‖N.naturalPart (θ s l)‖ ≤ ‖N.naturalPart (θ s l) - X₀‖ :=
        (norm_sub_norm_le X₀ (N.naturalPart (θ s l))).trans_eq (norm_sub_rev _ _)
      have e3 : B₀ = ‖X₀‖ - x - v := rfl
      linarith
    have hFB' : acquisitionBound N d J K (θ s l) <
        ‖N.naturalPart (θ s l)‖ - ‖N.residualPart (θ s l)‖ := by linarith
    have T4 := training_under_acquisition_cost N η Λ d J K (D s) (θ s) l hacq
    dsimp only at T4
    obtain ⟨-, -, cInf, hc, h4⟩ := T4
    obtain ⟨h4a, -⟩ := h4 hFB'
    have hlim := limit_complement_ge N η Λ d J K (D s) (θ s) l hacq cInf hc
    have h6 := pow_le_pow_left₀ hF0 hFle 2
    show ∃ cInf : ℝ, Tendsto (fun t => X.complement (θ s t)) atTop (𝓝 cInf) ∧
      1 - F₀ ^ 2 ≤ cInf ∧ B₀ ^ 2 - F₀ ^ 2 ≤ cInf - X.complement (θ s l)
    refine ⟨cInf, hc, ?_, ?_⟩
    · linarith
    · have hB0 : 0 ≤ B₀ := by linarith
      have h5 := pow_le_pow_left₀ hB0 hB 2
      linarith
  · have e : ENNReal.ofReal δ = ENNReal.ofReal δ₀ + ENNReal.ofReal (mV / v ^ 2) +
        ENNReal.ofReal (mX / x ^ 2) := by
      show ENNReal.ofReal (δ₀ + mV / v ^ 2 + mX / x ^ 2) = _
      rw [ENNReal.ofReal_add (by linarith) hb, ENNReal.ofReal_add hδ₀ ha]
    rw [e]
    calc ν (bad ∪ {s | v ^ 2 ≤ ‖N.residualPart (θ s l)‖ ^ 2} ∪
          {s | x ^ 2 ≤ ‖N.naturalPart (θ s l) - X₀‖ ^ 2})
        ≤ ν (bad ∪ {s | v ^ 2 ≤ ‖N.residualPart (θ s l)‖ ^ 2}) +
          ν {s | x ^ 2 ≤ ‖N.naturalPart (θ s l) - X₀‖ ^ 2} := measure_union_le _ _
      _ ≤ (ν bad + ν {s | v ^ 2 ≤ ‖N.residualPart (θ s l)‖ ^ 2}) +
          ν {s | x ^ 2 ≤ ‖N.naturalPart (θ s l) - X₀‖ ^ 2} :=
        add_le_add (measure_union_le _ _) (le_refl _)
      _ ≤ _ := add_le_add (add_le_add hbad hA₁) hA₂

end Starts

/-! ### Proposition 782. Direct contract for a mosaic -/

section Mosaic
variable {X : Type u} [Fintype X] [DecidableEq X] {Block : Type u} [Fintype Block]
  {V : Block → Type v} [∀ e, NormedAddCommGroup (V e)] [∀ e, InnerProductSpace ℝ (V e)]
  {C : Type u} [Fintype C] {W : Type w} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

/-- Proposition 782. Direct contract for a mosaic. The spectral constant `κ_R` of the residual
donor pairs is `A.spectralConstant T.H`. -/
theorem direct_mosaic_contract (A : Assembly X Block) (src : A.Idx → Block → X) :
    -- a common Lipschitz estimate of the full action gives the contract without jumps
    (∀ (T : JointState X C (PiLp 2 V) W) (Lip : ℝ), 0 ≤ Lip →
      (∀ h, mosaicDeviation A src T h ≤ Lip * ‖(mosaicRecord A src T h + A.residual T h) -
        (T.J (A.donor h) + T.R (A.donor h))‖) →
      MosaicContract A src T Lip Lip (fun _ => 0)) ∧
    -- 1. the estimate of the actual full response
    (∀ (T : JointState X C (PiLp 2 V) W) (LJ LR : ℝ) (j : A.Idx → ℝ),
      MosaicContract A src T LJ LR j →
      Real.sqrt (∑ h, A.weight h * mosaicDeviation A src T h ^ 2) ≤
        LJ * recordDeviation A src T +
          LR * Real.sqrt (A.spectralConstant T.H) * rowNorm T.μ T.R +
          Real.sqrt (∑ h, A.weight h * j h ^ 2)) ∧
    -- 2. the estimate through the cost with the same constants
    ∀ (T : JointPrice X C (PiLp 2 V) W) (j : A.Idx → ℝ),
      MosaicContract A src T.toJointState T.LJ T.LR j →
      Real.sqrt (∑ h, A.weight h * mosaicDeviation A src T.toJointState h ^ 2) ≤
        T.LJ * recordDeviation A src T.toJointState +
          Real.sqrt (A.spectralConstant T.H) * ((T.cost - T.a) / (1 - T.H.α)) +
          Real.sqrt (∑ h, A.weight h * j h ^ 2) := by
  refine ⟨?_, fun T LJ LR j hc => mosaic_estimate A src T LJ LR j hc,
    fun T j hc => mosaic_estimate_cost A src T j hc⟩
  · intro T Lip hL hLip
    refine ⟨hL, hL, fun _ => le_refl _, fun h => ?_⟩
    have h2 : ‖(mosaicRecord A src T h + A.residual T h) - (T.J (A.donor h) + T.R (A.donor h))‖ ≤
        ‖mosaicRecord A src T h - T.J (A.donor h)‖ + ‖A.residual T h - T.R (A.donor h)‖ := by
      rw [add_sub_add_comm]
      exact norm_add_le _ _
    have h3 := mul_le_mul_of_nonneg_left h2 hL
    have h1 := hLip h
    linarith

end Mosaic

/-! ### Theorem 783. General quantitative bound of the functional error -/

/-- Theorem 783. General quantitative bound of the functional error. -/
theorem functional_error_bound :
    -- the bound for proved bounds `r_h` of the differences of the full responses
    (∀ (Γ : ComparableGroup.{u}) (r : Γ.Hist → ℝ), (∀ h, Γ.responseGap h ≤ r h) →
      Real.sqrt Γ.rawDefect ≤ Real.sqrt (2 * Γ.c * Γ.risk) +
        Real.sqrt (∑ h, Γ.ω h * r h ^ 2) + Real.sqrt (∑ h, Γ.ω h * Γ.targetGap h ^ 2)) ∧
    -- an actual common affine output reading
    (∀ {F A : Type u} [Fintype F] [DecidableEq F] [Fintype A] [Nonempty A] (W : Matrix A F ℝ)
      (b : A → ℝ) (a a' : F → ℝ),
      lawDist (softmax (fun α => W.mulVec a α + b α)) (softmax (fun α => W.mulVec a' α + b α)) ≤
          euclidNorm (W.mulVec (a - a')) ∧
        euclidNorm (W.mulVec (a - a')) ≤ opNorm W * euclidNorm (a - a')) ∧
    -- without a stronger estimate
    ∀ (Γ : ComparableGroup.{u}) (h : Γ.Hist), Γ.responseGap h ≤ Real.sqrt 2 := by
  refine ⟨fun Γ r hr => functional_error_bound_item1 Γ r hr, ?_, fun Γ h =>
    functional_error_bound_lawDist_le (Γ.law_q h) (Γ.law_Q _)⟩
  intro F A _ _ _ _ W b a a'
  refine ⟨?_, functional_error_bound_opNorm W (a - a')⟩
  have e : W.mulVec (a - a') =
      fun α => (W.mulVec a α + b α) - (W.mulVec a' α + b α) := by
    funext α
    rw [Matrix.mulVec_sub]
    simp only [Pi.sub_apply]
    ring
  rw [e]
  exact functional_error_bound_softmax_lip (fun α => W.mulVec a' α + b α)
    (fun α => W.mulVec a α + b α)

/-! ### Proposition 784. Summary bound by groups of the catalog -/

/-- Proposition 784. Summary bound by groups of the catalog. -/
theorem summary_bound_by_groups :
    -- 1. a naturally covered group
    (∀ Γ : ComparableGroup.{u}, Γ.NaturallyCovered →
      Γ.rawDefect ≤ Γ.c * Γ.naturalDefect ∧ Γ.c * Γ.naturalDefect ≤ 2 * Γ.c * Γ.risk) ∧
    -- 2. a contrastively covered group: the bound of `r_i`, and the risk coefficient `C_{i,0}`
    -- for a zero remainder
    ((∀ (T : AffineTables.{u}) (c : ℝ) (hc : 0 ≤ c)
        (hcover : ∀ x, ∑ h ∈ univ.filter (fun h => T.base h = x), T.μ h ≤ c * T.w x)
        (μ : ℝ), 0 < μ →
        let Γ := contrastGroup T c hc hcover
        let r := Real.sqrt (∑ h, Γ.ω h * Γ.responseGap h ^ 2)
        -- the coverage by the intraclass differences
        ((LinearMap.range T.D.mulVecLin ≤ LinearMap.range T.X.mulVecLin →
          (∀ x, HessianBound μ (T.logits (T.mean x)) (T.logits (T.a x))) →
          let C : Matrix T.Row T.Hist ℝ := pinv T.X * T.D
          r ≤ Real.sqrt (2 * Γ.risk / μ) * opNorm C ∧
            Γ.rawDefect ≤ (Real.sqrt (2 * c) + Real.sqrt (2 / μ) * opNorm C) ^ 2 * Γ.risk) ∧
        -- the coverage by the whole natural table
        (T.b = 0 → (∀ x α, 0 < T.p x α) →
          (∀ x, HessianBound μ (centeredLog (T.p x)) (T.logits (T.a x))) →
          let C : Matrix T.Row T.Hist ℝ := pinv T.H * T.D
          let U : Matrix T.Feature T.Hist ℝ := (1 - T.H * pinv T.H) * T.D
          let Ts : Matrix T.A T.Hist ℝ := T.Lstar * C
          r ≤ Real.sqrt (2 * Γ.risk / μ) * opNorm C + frobNorm (Ts + T.W * U) ∧
            (Ts + T.W * U = 0 →
              Γ.rawDefect ≤ (Real.sqrt (2 * c) + Real.sqrt (2 / μ) * opNorm C) ^ 2 * Γ.risk)))) ∧
      -- the joint donor contrast of two groups of ports
      ∀ (T : TwoGroupTables.{u}) {Hist : Type u} [Fintype Hist] [DecidableEq Hist]
        (DA : Matrix T.FA Hist ℝ) (Ts : Matrix T.A Hist ℝ) (μ : ℝ), 0 < μ →
        (∀ x, HessianBound μ (centeredLog (T.p x)) (T.logits x)) →
        let C : Matrix T.Row Hist ℝ := pinv T.J * DA
        let UA : Matrix T.FA Hist ℝ := (1 - T.J * pinv T.J) * DA
        frobNorm (T.WA * DA - Ts) ≤ Real.sqrt (2 * T.LN / μ) * opNorm C +
          frobNorm ((T.Lstar * T.PB * C - Ts) + T.WA * UA)) ∧
    -- 3. a group with a price
    ((∀ G : PriceGroup.{u, v}, Real.sqrt G.M.group.rawDefect ≤
        Real.sqrt (2 * G.M.c * G.M.group.risk) + G.priceTerm) ∧
      -- the terms of a more general mosaic
      (∀ {X : Type u} [Fintype X] [DecidableEq X] {Block : Type u} [Fintype Block]
        {V : Block → Type v} [∀ e, NormedAddCommGroup (V e)] [∀ e, InnerProductSpace ℝ (V e)]
        {C : Type u} [Fintype C] {A₀ : Type u} [Fintype A₀]
        (T : JointPrice X C (PiLp 2 V) (EuclideanSpace ℝ A₀)) (A : Assembly X Block)
        (M : ResponseComparisons T.toJointState A.Idx A.weight A.donor),
        (∀ Jh : A.Idx → PiLp 2 V, (∀ h, M.act h = T.G (Jh h) (A.residual T.toJointState h)) →
          (∀ h, T.ctxNorm (T.G (T.J (A.donor h)) (A.residual T.toJointState h) -
            T.Y (A.donor h)) ≤ T.LR * ‖A.residual T.toJointState h - T.R (A.donor h)‖) →
          Real.sqrt M.group.rawDefect ≤ Real.sqrt (2 * M.c * M.group.risk) +
            Real.sqrt (∑ h, A.weight h * T.ctxNorm (T.G (Jh h) (A.residual T.toJointState h) -
              T.G (T.J (A.donor h)) (A.residual T.toJointState h)) ^ 2) +
            Real.sqrt (A.spectralConstant T.H) * T.B) ∧
        ∀ (src : A.Idx → Block → X) (j : A.Idx → ℝ),
          (∀ h, M.act h = T.G (mosaicRecord A src T.toJointState h)
            (A.residual T.toJointState h)) →
          MosaicContract A src T.toJointState T.LJ T.LR j →
          Real.sqrt M.group.rawDefect ≤ Real.sqrt (2 * M.c * M.group.risk) +
            T.LJ * recordDeviation A src T.toJointState +
            Real.sqrt (A.spectralConstant T.H) * ((T.cost - T.a) / (1 - T.H.α)) +
            Real.sqrt (∑ h, A.weight h * j h ^ 2)) ∧
      -- the auxiliary budget without neutral removal (Proposition 665)
      ∀ {X : Type u} [Fintype X] [DecidableEq X] {C : Type u} [Fintype C] {V : Type v}
        [NormedAddCommGroup V] [InnerProductSpace ℝ V] {A : Type u} [Fintype A]
        (T : JointState X C V (EuclideanSpace ℝ A)) (LJ LR : ℝ), 0 ≤ LJ → 0 ≤ LR →
        (∀ x t, T.ctxNorm (T.G (T.J x) (T.R x) - T.G (T.J t) (T.R x)) ≤
          LJ * ‖T.J x - T.J t‖) →
        (∀ t x x', T.ctxNorm (T.G (T.J t) (T.R x) - T.G (T.J t) (T.R x')) ≤
          LR * ‖T.R x - T.R x'‖) →
        ∀ (lam : X → X → ℝ)
          (M : ResponseComparisons T (X × X) (fun k => lam k.1 k.2) Prod.snd),
          (∀ k : X × X, M.act k = T.G (T.J k.2) (T.R k.1)) →
          Real.sqrt M.group.rawDefect ≤ Real.sqrt (2 * M.c * M.group.risk) +
            Real.sqrt (spectralConstant T.H lam) * ((Real.sqrt 2 * (LJ * rowNorm T.μ T.J) +
              LR * rowNorm T.μ T.R - T.a) / (1 - T.H.α))) ∧
    -- 4. a group with physical coverage: the estimate of Remark 728 and the bound of the group
    (∀ G : PhysicalGroup.{u, v},
      (∀ x x', G.allowed x x' →
        (G.cls x = G.cls x' → ‖G.a x - G.a x'‖ ≤ G.groupRadius) ∧
        ∀ Δ : ℝ, Δ ≤ ‖G.signature (G.cls x) - G.signature (G.cls x')‖ → 0 < G.La →
          (Δ - 2 * G.B₀ * Real.sqrt G.sampleRisk - G.Lr * G.δ) / G.La ≤ ‖G.a x - G.a x'‖) ∧
      Real.sqrt G.group.rawDefect ≤ Real.sqrt (2 * G.c * G.group.risk) + G.remainderTerm) ∧
    -- 5. disjoint groups with zero additional contrastive and mosaic remainders
    ∀ {IN IA IE IP : Type u} [Fintype IN] [Fintype IA] [Fintype IE] [Fintype IP]
      (ΓN : IN → ComparableGroup.{u}) (_ : ∀ i, (ΓN i).NaturallyCovered)
      (ΓA : IA → ComparableGroup.{u}) (C₀ : IA → ℝ)
      (_ : ∀ i, (ΓA i).rawDefect ≤ C₀ i ^ 2 * (ΓA i).risk)
      (GE : IE → PriceGroup.{u, v}) (GP : IP → PhysicalGroup.{u, v}),
      ∑ i, (ΓN i).rawDefect + ∑ i, (ΓA i).rawDefect + ∑ i, (GE i).M.group.rawDefect +
          ∑ i, (GP i).group.rawDefect ≤
        ∑ i, 2 * (ΓN i).c * (ΓN i).risk + ∑ i, C₀ i ^ 2 * (ΓA i).risk +
          ∑ i, (Real.sqrt (2 * (GE i).M.c * (GE i).M.group.risk) + (GE i).priceTerm) ^ 2 +
          ∑ i, (Real.sqrt (2 * (GP i).c * (GP i).group.risk) + (GP i).remainderTerm) ^ 2 := by
  refine ⟨fun Γ h => summary_bound_item1 Γ h, ⟨?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro T c hc hcover μ hμ Γ r
    refine ⟨fun hcov hH => ?_, fun hb hp hH => ?_⟩
    · intro C
      exact summary_bound_contrast_2a T c hc hcover μ hμ hcov hH
    · intro C U Ts
      exact summary_bound_contrast_2b T c hc hcover μ hμ hb hp hH
  · intro T Hist _ _ DA Ts μ hμ hH C UA
    exact (joint_donor_contrast T DA Ts).2.1 μ hμ hH
  · exact fun G => summary_bound_price G
  · intro X _ _ Block _ V _ _ C _ A₀ _ T A M
    exact ⟨fun Jh hact hLR => summary_bound_mosaic_i T A M Jh hact hLR,
      fun src j hact hcon => summary_bound_mosaic_ii T A M src j hact hcon⟩
  · intro X _ _ C _ V _ _ A _ T LJ LR hJ hR hread hres lam M hact
    exact summary_bound_neutral T LJ LR hJ hR hread hres lam M hact
  · intro G
    exact ⟨fun x x' hxx => ⟨fun hc => summary_bound_phys_radius G x x' hxx hc,
      fun Δ hΔ hLa => summary_bound_phys_lower G x x' hxx Δ hΔ hLa⟩,
      summary_bound_phys_bound G⟩
  · intro IN IA IE IP _ _ _ _ ΓN hN ΓA C₀ hA GE GP
    refine add_le_add (add_le_add (add_le_add (sum_le_sum fun i _ => ?_)
      (sum_le_sum fun i _ => hA i)) (sum_le_sum fun i _ => ?_)) (sum_le_sum fun i _ => ?_)
    · exact (summary_bound_item1 (ΓN i) (hN i)).1.trans (summary_bound_item1 (ΓN i) (hN i)).2
    · exact (Real.sqrt_le_iff.1 (summary_bound_price (GE i))).2
    · exact (Real.sqrt_le_iff.1 (summary_bound_phys_bound (GP i))).2

/-! ### Lemma 785. Chain estimate of the total variation -/

/-- Lemma 785. Chain estimate of the total variation. -/
theorem chain_total_variation {S : Type u} [Fintype S] [DecidableEq S]
    (p q : List S → S → ℝ) (hp : ∀ c, IsLaw (p c)) (hq : ∀ c, IsLaw (q c)) (n : ℕ) :
    totalVariation (generatedLaw p n) (generatedLaw q n) ≤
      ∑ k ∈ range n, ∑ c : Fin k → S,
        generatedLaw p k c * totalVariation (p (List.ofFn c)) (q (List.ofFn c)) := by
  induction n with
  | zero => simp [totalVariation, generatedLaw]
  | succ n ih =>
    rw [sum_range_succ]
    have key := chain_tv_step p q hp hq n
    linarith

/-! ### Theorem 787. Exact discrete functional factor at a nonzero error -/

/-- Theorem 787. Exact discrete functional factor at a nonzero error. -/
theorem exact_discrete_factor {C : TrialCatalog.{u}} (F : FunctionalReading C)
    (U : UpperEstimate F) :
    -- 1. the bounds
    (0 ≤ F.defect ∧ F.defect ≤ U.value ∧ U.value ≤ 1) ∧
    ∀ B : SufficientBlocks F, U.value < B.wmin * min 1 (B.γ ^ 2 / 4) →
      -- 2. the blocks identify the correct class; no mandatory row is absent or uncertified
      ((∀ b, B.Identifies b (B.truth b) ∧
          ∀ s, s ≠ B.truth b → ¬ B.Identifies b s ∧ B.distTo b (B.truth b) < B.distTo b s) ∧
        ∀ i ∈ B.mandatory, ¬ (F.status i).Uncertified ∧ i.1 ∉ F.linkAbsent ∧
          i.1 ∉ U.linkUnknown) ∧
      -- 3. the exact functional factor on the covered discrete quotient
      ∀ S : ActionSystem.{v, w}, CatalogSufficient B S →
        ∃ (φ : ∀ i, S.Cls i ≃ S.ContextClass i)
          (Φ : ∀ i j, S.Word i j → S.ContextClass i → Option (S.ContextClass j)),
          (∀ i z, φ i (S.target i z) = S.contextClass i z) ∧
          (∀ i j (a : S.Word i j) z o, ActionSystem.actWord a z o →
            Φ i j a (S.contextClass i z) = o.map (S.contextClass j)) ∧
          (∀ i j (a : S.Word i j) s,
            Φ i j a (φ i s) = (ActionSystem.extWord a s).map (φ j)) ∧
          ∀ i j k (a : S.Word i j) (b : S.Word j k) c,
            Φ i k (a.comp b) c = (Φ i j a c).bind (Φ j k b) := by
  refine ⟨⟨F.defect_le.1, exact_discrete_factor_defect_le U,
    exact_discrete_factor_value_le_one U⟩, ?_⟩
  intro B hv
  have hblocks := exact_discrete_factor_blocks U B hv
  refine ⟨⟨hblocks, exact_discrete_factor_mandatory U B hv⟩, ?_⟩
  intro S hS
  exact exact_discrete_factor_item3 B (fun b => (hblocks b).1) S hS

end
end LTIntRelease.LTInt.Ch8
