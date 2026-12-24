/- Chapter 6, Section 6.3 of the paper: "Gradient Contribution and the Value of the Lower Unit". -/
import LTIntRelease.Chapter06.Section02
import LTIntRelease.Chapter06.Section03.Lemmas.Remainder
import LTIntRelease.Chapter06.Section03.Lemmas.DescentStep

namespace LTIntRelease.LTInt.Ch6
open scoped InnerProductSpace Topology
open Finset Filter Support
noncomputable section

/-! ### Definitions 585, 587 and 588: `LabeledSample`, `Element.Reads`, `Element.contribMatrix` and
`Element.contribSetting` in `Section03/Definitions.lean`. -/

section Contributions
variable {Ξ Word : Type*} [Fintype Ξ] [Fintype Word] [DecidableEq Ξ] {c : Corpus Ξ Word} {V W : Type*}
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W] {U I J : Type*} [Fintype I]
  [Fintype J] {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {S : Type*} [Fintype S] [DecidableEq S]

open Classical in
/-- Theorem 589. Gradient contributions and their balance.
Item 1: the contribution of a reader is assembled from the class sensitivities, and these from the
contributions of all values `τ` of the accumulated unit in all continuations.
Item 2: the decomposition of the contribution of an arbitrary element and its three special cases; the
setting is taken in an arbitrary direction `w`, in particular along each coordinate.
Item 3: the balance at a local minimum; the class indicator is a combination of the features of the
elements `e' j` of one boundary, each stationary in its own output matrix.
Item 4: under a deficit no trainable element is switched off. -/
theorem gradient_contributions_and_their_balance [TopologicalSpace V] (e : Element c V W U I J H)
    (z : LabeledSample Ξ S) {Ω : Type*} [Fintype Ω] (L : Realizations c Ω) {T : Type*} (E : Ω → T)
    {K : Type*} {κ : Type*} [Fintype κ] {V' W' U' J' : κ → Type*}
    [∀ j, NormedAddCommGroup (W' j)] [∀ j, InnerProductSpace ℝ (W' j)] [∀ j, Fintype (J' j)]
    (e' : ∀ j, Element c (V' j) (W' j) (U' j) I (J' j) H) :
    (∀ (ϑ : V) (A : EuclideanSpace ℝ (I × J)) (ω : W) (α : S → EuclideanSpace ℝ J),
      e.Regular ϑ A ω → e.Reads z ϑ ω α →
      e.contribMatrix z.Z ϑ A ω = ∑ s, outer (z.classSensitivity (e.δ ϑ A ω) s) (α s) ∧
      (∀ s, z.classSensitivity (e.δ ϑ A ω) s =
        ∑ τ ∈ univ.image E, ∑ ξ ∈ z.cls s, ∑ ξ' ∈ univ.filter (fun ξ' => c.text ξ <+: c.text ξ'),
          ContinuousLinearMap.adjoint ((e.rest ϑ).stateDeriv (e.table ϑ A ω) ξ ξ')
            (L.unitUndertraining E (e.rest ϑ) (e.table ϑ A ω) ξ' τ)) ∧
      (∀ s, ∑ ξ ∈ z.cls s, c.P ξ • outer (perRepetition c (e.δ ϑ A ω) ξ -
        z.classAvg c (perRepetition c (e.δ ϑ A ω)) s) (e.feature ϑ ω ξ) = 0) ∧
      ∀ α' : S → W →L[ℝ] EuclideanSpace ℝ J, (∀ ξ ∈ z.Z, e.featureDeriv ϑ ω ξ = α' (z.σ ξ)) →
        e.contribSetting z.Z ϑ A ω =
          ∑ s, ContinuousLinearMap.adjoint (α' s) (actT A (z.classSensitivity (e.δ ϑ A ω) s))) ∧
    (∀ (ϑ : V) (A : EuclideanSpace ℝ (I × J)) (ω : W),
      let d := perRepetition c (e.δ ϑ A ω)
      let a := e.feature ϑ ω
      let D := z.classAvg c d
      (z.mass c)⁻¹ • e.contribMatrix z.Z ϑ A ω =
        outer (z.avg c d) (z.avg c a) +
          ∑ s, z.share c s • outer (D s - z.avg c d) (z.classAvg c a s - z.avg c a) +
          z.avg c (fun ξ => outer (d ξ - D (z.σ ξ)) (a ξ - z.classAvg c a (z.σ ξ))) ∧
      (∀ w, let b := fun ξ => act A (e.featureDeriv ϑ ω ξ w)
        (z.mass c)⁻¹ * ⟪e.contribSetting z.Z ϑ A ω, w⟫_ℝ =
          ⟪z.avg c d, z.avg c b⟫_ℝ +
            ∑ s, z.share c s * ⟪D s - z.avg c d, z.classAvg c b s - z.avg c b⟫_ℝ +
            z.avg c (fun ξ => ⟪d ξ - D (z.σ ξ), b ξ - z.classAvg c b (z.σ ξ)⟫_ℝ)) ∧
      ((∀ s s', z.classAvg c a s = z.classAvg c a s') →
        ∑ s, z.share c s • outer (D s - z.avg c d) (z.classAvg c a s - z.avg c a) = 0) ∧
      (A = 0 → e.contribSetting z.Z ϑ A ω = 0) ∧
      (∀ α, e.Reads z ϑ ω α →
        z.avg c (fun ξ => outer (d ξ - D (z.σ ξ)) (a ξ - z.classAvg c a (z.σ ξ))) = 0) ∧
      ∀ (role : Ξ → K), CorrelationImmune z c role →
        (∀ ξ ∈ z.Z, ∀ ξ' ∈ z.Z, role ξ = role ξ' → e.u ϑ ξ = e.u ϑ ξ') →
        ∀ (A' : EuclideanSpace ℝ (I × J)) (ω' : W),
          ∑ ξ ∈ z.Z, c.P ξ • outer (D (z.σ ξ) - z.avg c d) (e.feature ϑ ω' ξ) = 0 ∧
          ∑ ξ ∈ z.Z, c.P ξ • ContinuousLinearMap.adjoint (e.featureDeriv ϑ ω' ξ)
            (actT A' (D (z.σ ξ) - z.avg c d)) = 0) ∧
    ((∀ (ϑ : V) (A : EuclideanSpace ℝ (I × J)), ∀ ω ∈ e.Ω, e.Regular ϑ A ω →
      IsLocalMin (fun θ : V × EuclideanSpace ℝ (I × J) × W => e.risk θ.1 θ.2.1 θ.2.2) (ϑ, A, ω) →
      e.contribMatrix univ ϑ A ω = 0 ∧ e.contribSetting univ ϑ A ω = 0) ∧
      ∀ (B : Boundary c (EuclideanSpace ℝ I) H) (y : Ξ → EuclideanSpace ℝ I) (ϑ : ∀ j, V' j)
        (A : ∀ j, EuclideanSpace ℝ (I × J' j)) (ω : ∀ j, W' j),
        (∀ j, (e' j).rest (ϑ j) = B ∧ (e' j).table (ϑ j) (A j) (ω j) = y) →
        (∀ ξ, DifferentiableAt ℝ (B.Φ ξ) y) →
        (∀ j, IsLocalMin (fun A' => (e' j).risk (ϑ j) A' (ω j)) (A j)) →
        ∀ (s : S) (v : ∀ j, EuclideanSpace ℝ (J' j)),
          (∀ ξ, ∑ j, ⟪v j, (e' j).feature (ϑ j) (ω j) ξ⟫_ℝ = if ξ ∈ z.Z ∧ z.σ ξ = s then 1 else 0) →
          z.classSensitivity (B.sensitivity y) s = 0) ∧
    ∀ (ϑ : V) (A : EuclideanSpace ℝ (I × J)), ∀ ω ∈ e.Ω,
      IsLocalMin (fun θ : V × EuclideanSpace ℝ (I × J) × W => e.risk θ.1 θ.2.1 θ.2.2) (ϑ, A, ω) →
      ∀ Rbar, e.risk ϑ A ω ≤ Rbar → e.Deficit Rbar → IsConnected e.Ω →
      (∀ ξ j, AnalyticOnNhd ℝ (fun ω => e.a ω (e.u ϑ ξ) j) e.Ω) →
      (∀ ξ, DifferentiableAt ℝ ((e.rest ϑ).Φ ξ) (e.b ϑ)) → ¬ (A = 0 ∧ e.Trainable ϑ) := by
  refine ⟨fun ϑ A ω α hr hα => ⟨?_, fun s => ?_, fun s => ?_, fun α' hα' => ?_⟩,
    fun ϑ A ω => ⟨?_, fun w => ?_, fun hconst => ?_, fun hA => ?_, fun α hα => ?_,
      fun role hrole hu A' ω' => ⟨?_, ?_⟩⟩, ⟨fun ϑ A ω hω hr hmin => e.balance hω hr hmin, ?_⟩,
    fun ϑ A ω hω hmin Rbar hR hdef hconn hana h =>
      no_switched_off_trainable_element_at_a_local_minimum e hω hmin hR hdef hconn hana h⟩
  · rw [Element.contribMatrix, ← z.sum_cls]
    refine Finset.sum_congr rfl fun s _ => ?_
    have h1 : outer (z.classSensitivity (e.δ ϑ A ω) s) (α s) =
        outerB (∑ ξ ∈ z.cls s, e.δ ϑ A ω ξ) (α s) := rfl
    rw [h1, map_sum, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun ξ hξ => ?_
    rw [hα ξ (Finset.mem_filter.1 hξ).1, (Finset.mem_filter.1 hξ).2]
    rfl
  · rw [LabeledSample.classSensitivity, Finset.sum_comm]
    refine Finset.sum_congr rfl fun ξ _ => ?_
    have hs : (e.rest ϑ).sensitivity (e.table ϑ A ω) ξ =
        ∑ ξ' ∈ univ.filter (fun ξ' => c.text ξ <+: c.text ξ'),
          ContinuousLinearMap.adjoint ((e.rest ϑ).stateDeriv (e.table ϑ A ω) ξ ξ')
            ((e.rest ϑ).undertraining (e.table ϑ A ω) ξ') := by
      convert summation_over_continuations (e.rest ϑ) hr ξ
    rw [Element.δ, hs, Finset.sum_comm]
    refine Finset.sum_congr rfl fun ξ' _ => ?_
    rw [← map_sum, (contribution_of_repetitions (e.rest ϑ) L E (e.table ϑ A ω) ξ').2]
    congr 1
    refine Finset.sum_subset (Finset.filter_subset _ _) fun τ hτ hτ' => ?_
    have h0 : L.unitMass E ξ' τ = 0 :=
      le_antisymm (not_lt.1 fun h => hτ' (Finset.mem_filter.2 ⟨hτ, h⟩))
        (Finset.sum_nonneg fun ω _ => L.μ_nonneg ω)
    rw [Realizations.unitUndertraining, h0, zero_smul]
  · have h1 := congrArg (fun x => outerB x (α s))
      (z.class_deviation c (perRepetition c (e.δ ϑ A ω)) s)
    simp only [map_sum, map_smul, map_zero, LinearMap.sum_apply, LinearMap.smul_apply,
      LinearMap.zero_apply, outerB_apply] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun ξ hξ => ?_
    rw [hα ξ (Finset.mem_filter.1 hξ).1, (Finset.mem_filter.1 hξ).2]
  · refine ext_inner_right ℝ fun w => ?_
    rw [e.contribSetting_inner, sum_inner, ← z.sum_cls]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [ContinuousLinearMap.adjoint_inner_left, actT_inner, LabeledSample.classSensitivity, sum_inner]
    refine Finset.sum_congr rfl fun ξ hξ => ?_
    rw [hα' ξ (Finset.mem_filter.1 hξ).1, (Finset.mem_filter.1 hξ).2]
  · have h1 := z.decomposition c outerB (perRepetition c (e.δ ϑ A ω)) (e.feature ϑ ω)
    simp only [outerB_apply] at h1
    rw [← h1, Element.contribMatrix]
    congr 1
    refine Finset.sum_congr rfl fun ξ _ => ?_
    have h2 := congrArg (fun x => outerB x (e.feature ϑ ω ξ))
      (LabeledSample.smul_perRepetition c (e.δ ϑ A ω) ξ)
    simp only [map_smul, LinearMap.smul_apply, outerB_apply] at h2
    exact h2.symm
  · have h1 := z.decomposition c innerB (perRepetition c (e.δ ϑ A ω))
      (fun ξ => act A (e.featureDeriv ϑ ω ξ w))
    simp only [innerB_apply, smul_eq_mul] at h1
    refine Eq.trans ?_ h1
    show (z.mass c)⁻¹ * ⟪e.contribSetting z.Z ϑ A ω, w⟫_ℝ = _
    rw [e.contribSetting_inner]
    congr 1
    refine Finset.sum_congr rfl fun ξ _ => ?_
    rw [← real_inner_smul_left, LabeledSample.smul_perRepetition]
  · refine Finset.sum_eq_zero fun s _ => ?_
    have h1 : z.avg c (e.feature ϑ ω) = z.classAvg c (e.feature ϑ ω) s := by
      rw [z.avg_eq_share, Finset.sum_congr rfl fun s' _ => by rw [hconst s' s], ← Finset.sum_smul,
        z.share_sum, one_smul]
    rw [h1, sub_self, ← outerB_apply, map_zero, smul_zero]
  · subst hA
    refine Finset.sum_eq_zero fun ξ _ => ?_
    have h1 : actT (0 : EuclideanSpace ℝ (I × J)) (e.δ ϑ 0 ω ξ) = 0 := by
      refine ext_inner_right ℝ fun x => ?_
      rw [actT_inner, act_zero, inner_zero_right, inner_zero_left]
    rw [h1, map_zero]
  · have h1 : ∀ ξ ∈ z.Z, e.feature ϑ ω ξ - z.classAvg c (e.feature ϑ ω) (z.σ ξ) = 0 := by
      intro ξ hξ
      have h2 : z.classAvg c (e.feature ϑ ω) (z.σ ξ) = α (z.σ ξ) := by
        rw [LabeledSample.classAvg, Finset.sum_congr rfl fun ξ' hξ' => by
          rw [hα ξ' (Finset.mem_filter.1 hξ').1, (Finset.mem_filter.1 hξ').2], ← Finset.sum_smul,
          smul_smul]
        have h3 : (z.classMass c (z.σ ξ))⁻¹ * ∑ ξ' ∈ z.cls (z.σ ξ), c.P ξ' = 1 :=
          inv_mul_cancel₀ (z.classMass_pos c _).ne'
        rw [h3, one_smul]
      rw [h2, hα ξ hξ, sub_self]
    rw [LabeledSample.avg, Finset.sum_eq_zero fun ξ hξ => ?_, smul_zero]
    beta_reduce
    rw [h1 ξ hξ, ← outerB_apply, map_zero, smul_zero]
  · have h1 := z.immune_zero c hrole outerB (z.classAvg c (perRepetition c (e.δ ϑ A ω)))
      (e.feature ϑ ω') (fun ξ hξ ξ' hξ' h => by rw [Element.feature, Element.feature, hu ξ hξ ξ' hξ' h])
    rw [← z.avg_eq_share] at h1
    exact h1
  · refine ext_inner_right ℝ fun w => ?_
    have h1 := z.immune_zero c hrole innerB (z.classAvg c (perRepetition c (e.δ ϑ A ω)))
      (fun ξ => act A' (e.featureDeriv ϑ ω' ξ w)) (fun ξ hξ ξ' hξ' h => by
        simp only [Element.featureDeriv, hu ξ hξ ξ' hξ' h])
    rw [← z.avg_eq_share] at h1
    rw [inner_zero_left, sum_inner, ← h1]
    refine Finset.sum_congr rfl fun ξ _ => ?_
    rw [real_inner_smul_left, ContinuousLinearMap.adjoint_inner_left, actT_inner]
    rfl
  · intro B y ϑ A ω hB hΦ hmin s v hv
    refine class_balance z (B.sensitivity y) (fun j => (e' j).feature (ϑ j) (ω j)) (fun j => ?_) s v hv
    obtain ⟨h1, h2⟩ := hB j
    have h3 : (e' j).Regular (ϑ j) (A j) (ω j) := by
      intro ξ
      rw [h1, h2]
      exact hΦ ξ
    have h4 := gradient_zero_of_min ((e' j).hasGradientAt_matrix h3) (hmin j)
    simp only [Element.δ, h1, h2] at h4
    exact h4

/-- Corollary 590. Mean prediction by value: at the last boundary with linear logits
`G_σ(s) = P_Z(s) Wᵀ(q̄(s) - p̄(s))`; if `W`, `b` are free and the class indicator is affine in the final
states, then at a local minimum `q̄(s) = p̄(s)`. -/
theorem mean_prediction_by_value [Nonempty Word] (z : LabeledSample Ξ S) (B : Boundary c H H)
    (hlast : ∀ ξ y, B.Φ ξ y = y ξ) (R : H →L[ℝ] EuclideanSpace ℝ Word) (b : EuclideanSpace ℝ Word)
    (hOut : ∀ h, B.Out h = softmaxE (R h + b)) (y : Ξ → H) (s : S) :
    z.classSensitivity (B.sensitivity y) s = z.classMass c s • ContinuousLinearMap.adjoint R
        ((WithLp.equiv 2 (Word → ℝ)).symm fun v =>
          z.classAvg c (fun ξ => B.Out (y ξ)) s v - z.classAvg c c.p s v) ∧
      (IsLocalMin (fun q : (H →L[ℝ] EuclideanSpace ℝ Word) × EuclideanSpace ℝ Word =>
          ∑ ξ, c.P ξ * logLoss (fun x => softmaxE (q.1 x + q.2)) (c.p ξ) (y ξ)) (R, b) →
        (∃ (r : H) (r₀ : ℝ), ∀ ξ, ⟪r, y ξ⟫_ℝ + r₀ = if ξ ∈ z.Z ∧ z.σ ξ = s then 1 else 0) →
        z.classAvg c (fun ξ => B.Out (y ξ)) s = z.classAvg c c.p s) := by
  refine ⟨?_, fun hmin ⟨r, r₀, hr⟩ => ?_⟩
  · have h1 : ∀ ξ, B.sensitivity y ξ = c.P ξ • ContinuousLinearMap.adjoint R
        ((WithLp.equiv 2 (Word → ℝ)).symm fun v => B.Out (y ξ) v - c.p ξ v) := by
      intro ξ
      rw [sensitivity_last B hlast, Boundary.undertraining,
        softmax_loss_gradient R b hOut (c.p_sum ξ), hlast]
    rw [LabeledSample.classSensitivity, Finset.sum_congr rfl fun ξ _ => h1 ξ, ← map_smul]
    simp only [← map_smul (ContinuousLinearMap.adjoint R)]
    rw [← map_sum]
    congr 1
    ext v
    rw [sum_smul_coord]
    show _ = z.classMass c s *
      (z.classAvg c (fun ξ => B.Out (y ξ)) s v - z.classAvg c c.p s v)
    rw [classAvg_apply, classAvg_apply, ← mul_sub, ← mul_assoc,
      mul_inv_cancel₀ (z.classMass_pos c s).ne', one_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun ξ _ => ?_
    show c.P ξ * (B.Out (y ξ) v - c.p ξ v) = _
    ring
  · funext v
    rw [classAvg_apply, classAvg_apply]
    congr 1
    simp only [hOut]
    exact mean_prediction_of_min c z y R b hmin s r r₀ hr v

end Contributions

/-! ### Definition 593: `asVector` and `FreeCoordinate` in `Section03/Definitions.lean`. -/

/-- Proposition 594. Width of a two-factor interface. The preserved readings are `T = O V X`; the risk `R`
is a function of the product `O V`, whose entries are the coefficients of all readings. In item 3 the
rearranged factors `O₁`, `V₁` preserve the readings and the value of the risk. -/
theorem width_of_a_two_factor_interface {I J N : Type*} [Fintype I] [DecidableEq I] [Fintype J]
    [Fintype N] [DecidableEq N] {m : ℕ} (O : Matrix I (Fin m) ℝ) (V : Matrix (Fin m) J ℝ)
    (X : Matrix J N ℝ) :
    (∃ (O₁ : Matrix I (Fin m) ℝ) (V₁ : Matrix (Fin m) J ℝ), O₁ * V₁ * X = O * V * X ∧
      ∃ F : Finset (Fin m), F.card = m - (O * V * X).rank ∧ ∀ j ∈ F, FreeCoordinate O₁ V₁ j) ∧
    (∀ (m' : ℕ) (O₁ : Matrix I (Fin m') ℝ) (V₁ : Matrix (Fin m') J ℝ), O₁ * V₁ * X = O * V * X →
      (O * V * X).rank ≤ m') ∧
    ∀ (R : EuclideanSpace ℝ (I × J) → ℝ) (O₁ : Matrix I (Fin m) ℝ) (V₁ : Matrix (Fin m) J ℝ)
      (j : Fin m) (a : I → ℝ) (b : J → ℝ), O₁ * V₁ * X = O * V * X →
      R (asVector (O₁ * V₁)) = R (asVector (O * V)) → FreeCoordinate O₁ V₁ j →
      ∑ i, a i ^ 2 = 1 → ∑ l, b l ^ 2 = 1 → Matrix.vecMul b X = 0 →
      DifferentiableAt ℝ R (asVector (O₁ * V₁)) →
      ⟪gradient R (asVector (O₁ * V₁)), asVector (Matrix.of fun i l => a i * b l)⟫_ℝ < 0 →
      ∃ t₀ > (0 : ℝ), ∀ t : ℝ, 0 < t → t < t₀ →
        ∃ (O₂ : Matrix I (Fin m) ℝ) (V₂ : Matrix (Fin m) J ℝ),
          O₂ * V₂ = O₁ * V₁ + t • Matrix.of (fun i l => a i * b l) ∧ O₂ * V₂ * X = O * V * X ∧
          R (asVector (O₂ * V₂)) < R (asVector (O * V)) := by
  have hrank : ∀ (m' : ℕ) (O₁ : Matrix I (Fin m') ℝ) (V₁ : Matrix (Fin m') J ℝ),
      O₁ * V₁ * X = O * V * X → (O * V * X).rank ≤ m' := by
    intro m' O₁ V₁ h
    rw [← h, Matrix.mul_assoc]
    refine (Matrix.rank_mul_le_left O₁ (V₁ * X)).trans ?_
    simpa using Matrix.rank_le_card_width O₁
  refine ⟨?_, hrank, ?_⟩
  · obtain ⟨C, L, hCL⟩ := rank_factorization (O * V * X)
    obtain ⟨O₁, V₁, h1, F, hF, hfree⟩ := embed_factors (hrank m O V rfl) C (L * (O * V))
    refine ⟨O₁, V₁, ?_, F, hF, hfree⟩
    rw [h1, Matrix.mul_assoc C, Matrix.mul_assoc L]
    exact hCL
  · intro R O₁ V₁ j a b hX hR hj _ _ hb hd hneg
    obtain ⟨t₀, ht₀, h⟩ := decrease_along hd hneg
    refine ⟨t₀, ht₀, fun t h1 h2 => ⟨_, _, free_coordinate_product hj a b h1.le, ?_, ?_⟩⟩
    · rw [free_coordinate_product hj a b h1.le, Matrix.add_mul, hX, add_eq_left, Matrix.smul_mul]
      have h3 : (Matrix.of fun i l => a i * b l) * X = 0 := by
        ext i n
        rw [Matrix.mul_apply, Matrix.zero_apply]
        have h4 : ∑ l, b l * X l n = 0 := congrFun hb n
        calc ∑ l, a i * b l * X l n = a i * ∑ l, b l * X l n := by
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun l _ => mul_assoc _ _ _
          _ = 0 := by rw [h4, mul_zero]
      rw [h3, smul_zero]
    · rw [free_coordinate_product hj a b h1.le, ← hR]
      exact h t h1 h2

/-- Proposition 595. Acquisition saving for a ready-made representation. Item 1: the change `c` of a zero
reader of the value `s b*x` that gives the readings `t a b*x` costs `t² / s²`. Item 2: two zero factors with
`C B = t a b*` cost `2 t`. -/
theorem acquisition_saving_for_a_ready_made_representation {I J M : Type*} [Fintype I] [Fintype J]
    [Fintype M] [Nonempty M] {t : ℝ} (ht : 0 < t) {a : EuclideanSpace ℝ I} {b : EuclideanSpace ℝ J}
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) :
    (∀ s : ℝ, 0 < s → IsLeast {r | ∃ c : EuclideanSpace ℝ I,
      (∀ x, (s * ⟪b, x⟫_ℝ) • c = (t * ⟪b, x⟫_ℝ) • a) ∧ r = ‖c‖ ^ 2} (t ^ 2 / s ^ 2)) ∧
    IsLeast {r | ∃ (C : Matrix I M ℝ) (B : Matrix M J ℝ),
      C * B = t • Matrix.of (fun i l => a i * b l) ∧
        r = ∑ i, ∑ j, C i j ^ 2 + ∑ j, ∑ l, B j l ^ 2} (2 * t) := by
  classical
  have ha2 : ∑ i, a i ^ 2 = 1 := by rw [← Ch5.natcanc_norm_sq, ha, one_pow]
  have hb2 : ∑ l, b l ^ 2 = 1 := by rw [← Ch5.natcanc_norm_sq, hb, one_pow]
  refine ⟨fun s hs => ?_, ⟨?_, ?_⟩⟩
  · have hnorm : ‖(t / s) • a‖ ^ 2 = t ^ 2 / s ^ 2 := by
      rw [norm_smul, ha, mul_one, Real.norm_eq_abs, sq_abs, div_pow]
    refine ⟨⟨(t / s) • a, fun x => ?_, hnorm.symm⟩, ?_⟩
    · rw [smul_smul]
      congr 1
      field_simp
      ring
    · rintro r ⟨c, hc, rfl⟩
      have h1 := hc b
      rw [real_inner_self_eq_norm_sq, hb, one_pow, mul_one, mul_one] at h1
      have h2 : c = (t / s) • a := by
        rw [div_eq_inv_mul, ← smul_smul, ← h1, smul_smul, inv_mul_cancel₀ hs.ne', one_smul]
      rw [h2, hnorm]
  · obtain ⟨j₀⟩ := ‹Nonempty M›
    have hfree : FreeCoordinate (0 : Matrix I M ℝ) (0 : Matrix M J ℝ) j₀ :=
      ⟨fun _ => rfl, fun _ => rfl⟩
    have h1 := free_coordinate_product hfree (fun i => a i) (fun l => b l) ht.le
    rw [zero_add, zero_add, Matrix.zero_mul, zero_add] at h1
    refine ⟨_, _, h1, ?_⟩
    have h2 : ∀ (y : ℝ) (j : M), (if j = j₀ then Real.sqrt t * y else 0) ^ 2 =
        if j = j₀ then t * y ^ 2 else 0 := by
      intro y j
      split_ifs
      · rw [mul_pow, Real.sq_sqrt ht.le]
      · ring
    have h3 : ∑ i, ∑ j, (if j = j₀ then Real.sqrt t * a i else 0) ^ 2 = t := by
      simp only [h2, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      rw [← Finset.mul_sum, ha2, mul_one]
    have h4 : ∑ j, ∑ l, (if j = j₀ then Real.sqrt t * b l else 0) ^ 2 = t := by
      rw [Finset.sum_comm]
      simp only [h2, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      rw [← Finset.mul_sum, hb2, mul_one]
    show 2 * t = ∑ i, ∑ j, (if j = j₀ then Real.sqrt t * a i else 0) ^ 2 +
      ∑ j, ∑ l, (if j = j₀ then Real.sqrt t * b l else 0) ^ 2
    rw [h3, h4]
    ring
  · rintro r ⟨C, B, h, rfl⟩
    exact product_cost ha2 hb2 h

/-- Proposition 597. Quantitative strengthening of the theorem on gradient contributions. The full
gradient `G = ∑ w_x d_x a_xᵀ` equals `D Hᵀ + E` with `‖E‖_F ≤ √(v_a v_d)`. The lower bound `σ` is imposed on
all vectors (full column rank, `σ_min(H) ≥ σ`) or only on the image of `Hᵀ` (`σ_min⁺(H) ≥ σ`). -/
theorem quantitative_gradient_contributions {ι I J S : Type*} [Fintype ι] [Fintype I] [Fintype J]
    [Fintype S] [DecidableEq S] {w : ι → ℝ} (hw : ∀ x, 0 ≤ w x) {s : ι → S}
    (hs : ∀ c, 0 < rowWeight w s c) (d : ι → I → ℝ) (a : ι → J → ℝ) :
    let G : Matrix I J ℝ := Matrix.of fun i j => ∑ x, w x * (d x i * a x j)
    let D := averageTable w s d
    let H := averageTable w s a
    let v := Real.sqrt (withinVariance w s a * withinVariance w s d)
    (∃ E, G = D * H.transpose + E ∧ frobNorm E ≤ v) ∧
    (∀ σ > 0, (∀ y : S → ℝ, σ ^ 2 * ∑ c, y c ^ 2 ≤ ∑ j, (H.mulVec y) j ^ 2) →
      σ * frobNorm D ≤ frobNorm G + v) ∧
    ∀ σ > 0, (∀ u : J → ℝ, σ ^ 2 * ∑ c, (H.transpose.mulVec u) c ^ 2 ≤
        ∑ j, (H.mulVec (H.transpose.mulVec u)) j ^ 2) →
      σ * frobNorm (D * (pinv H * H)) ≤ frobNorm G + v := by
  intro G D H v
  obtain ⟨E, hE⟩ : ∃ E : Matrix I J ℝ, E = Matrix.of fun i j => ∑ x, w x *
      ((d x i - rowAverage w s d (s x) i) * (a x j - rowAverage w s a (s x) j)) := ⟨_, rfl⟩
  have h1 : G = D * H.transpose + E := by
    ext i j
    rw [Matrix.add_apply, hE]
    exact average_remainder hw hs d a i j
  have h2 : frobNorm E ≤ v := by
    rw [hE]
    exact weighted_outer_le hw (fun x i => d x i - rowAverage w s d (s x) i)
      (fun x j => a x j - rowAverage w s a (s x) j)
  have h3 : frobNorm (D * H.transpose) ≤ frobNorm G + v := by
    have h4 : D * H.transpose = G + -E := by rw [h1, add_neg_cancel_right]
    have h5 : frobNorm (-E) = frobNorm E := by
      unfold frobNorm
      simp only [Matrix.neg_apply, neg_sq]
    rw [h4]
    refine (frobNorm_add_le _ _).trans ?_
    rw [h5]
    linarith
  refine ⟨⟨E, h1, h2⟩, fun σ hσ h => (lower_bound_rows hσ.le D fun i => h (D i)).trans h3,
    fun σ hσ h => ?_⟩
  have hp := pinv_spec H
  have h6 : D * (pinv H * H) * H.transpose = D * H.transpose := by
    have h7 : pinv H * H * H.transpose = H.transpose := by
      calc pinv H * H * H.transpose = (pinv H * H).transpose * H.transpose := by rw [hp.domain_symm]
        _ = (H * (pinv H * H)).transpose := (Matrix.transpose_mul _ _).symm
        _ = H.transpose := by rw [← Matrix.mul_assoc, hp.left]
    rw [Matrix.mul_assoc, h7]
  rw [← h6] at h3
  refine (lower_bound_rows hσ.le _ fun i => ?_).trans h3
  have h8 : (D * (pinv H * H)) i = H.transpose.mulVec ((pinv H).transpose.mulVec (D i)) := by
    funext c
    rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, hp.domain_symm, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun c' _ => ?_
    have h9 : (pinv H * H) c' c = (pinv H * H) c c' := congrFun (congrFun hp.domain_symm c) c'
    rw [h9, mul_comm]
  rw [h8]
  exact h _

section Natural
variable {Θ ι Word : Type*} [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [CompleteSpace Θ]
  [Fintype ι] [DecidableEq ι] [Fintype Word] [Nonempty Word] (N : NaturalRows ι Word) (Z : Finset ι)

/-- Theorem 598. Accessible acquisition of a natural labeled sample. `A` is the full Jacobian of the
weighted centered logits, `z` the full residual, `d` the correction on the sample, `L` the excess of the
natural NLL on the sample, `N.risk l` the natural risk. -/
theorem accessible_acquisition_of_a_natural_labeled_sample [FiniteDimensional ℝ Θ]
    {l : Θ → ι → Word → ℝ} {θ : Θ} (hc : ∀ x ∈ Z, ∑ v, l θ x v = 0) (hp : ∀ x ∈ Z, ∀ v, 0 < N.p x v)
    {μ : ℝ} (hμ : 0 < μ) (hH : ∀ x ∈ Z, Ch5.HessianBound μ (Ch5.centeredLog (N.p x)) (l θ x))
    {A : Θ →L[ℝ] EuclideanSpace ℝ (ι × Word)} (hA : HasFDerivAt (fun θ => N.weighted (l θ)) A θ) :
    let L := N.excess Z (l θ)
    let d := N.correction Z (l θ)
    let z := N.residual univ (l θ)
    (‖d‖ ^ 2 ≤ 2 * L / μ ∧ ⟪z, d⟫_ℝ ≤ -L) ∧
    (∀ K > 0, ∀ u, A u = d → ‖u‖ ≤ Real.sqrt (K * L) →
      fderiv ℝ (N.risk l) θ u ≤ -L ∧ L / K ≤ ‖gradient (N.risk l) θ‖ ^ 2) ∧
    (∀ σ > 0, (∃ u, A u = d) → (∀ u ∈ (LinearMap.ker A)ᗮ, σ * ‖u‖ ≤ ‖A u‖) →
      ∃ u, A u = d ∧ ‖u‖ ≤ Real.sqrt (2 / (μ * σ ^ 2) * L)) ∧
    ∀ K > 0, ∀ ε ≥ 0, ∀ u, ‖u‖ ≤ Real.sqrt (K * L) → ‖A u - d‖ ≤ ε * Real.sqrt L →
      L ≤ 2 * K * ‖gradient (N.risk l) θ‖ ^ 2 + 2 * ε ^ 2 * ‖z‖ ^ 2 := by
  intro L d z
  have hg := N.nll_hasGradientAt hA univ
  have hgrad : gradient (N.risk l) θ = ContinuousLinearMap.adjoint A z := hg.gradient
  have hL : 0 ≤ L := N.excess_nonneg Z (l θ)
  have h1 : ‖d‖ ^ 2 ≤ 2 * L / μ := N.correction_norm_sq hμ hc hp hH
  have h2 : ⟪z, d⟫_ℝ ≤ -L := N.residual_inner_correction hp
  refine ⟨⟨h1, h2⟩, fun K hK u hu hn => ⟨?_, ?_⟩, fun σ hσ hd hker => ?_, fun K hK ε hε u hn hu => ?_⟩
  · have h3 : fderiv ℝ (N.risk l) θ u = ⟪gradient (N.risk l) θ, u⟫_ℝ :=
      grad_inner hg.hasFDerivAt.differentiableAt u
    rw [h3, hgrad, ContinuousLinearMap.adjoint_inner_left, hu]
    exact h2
  · have h3 := excess_from_preimage A (ε := 0) hL hK.le le_rfl h2 hn
      (by rw [hu, sub_self, norm_zero, zero_mul])
    rw [zero_mul, add_zero, ← hgrad] at h3
    have h4 := pow_le_pow_left₀ (Real.sqrt_nonneg L) h3 2
    rw [mul_pow, Real.sq_sqrt hL, Real.sq_sqrt hK.le] at h4
    rw [div_le_iff₀ hK]
    linarith
  · obtain ⟨u, hu, hn⟩ := small_preimage A hker hd
    refine ⟨u, hu, Real.le_sqrt_of_sq_le ?_⟩
    have h3 := pow_le_pow_left₀ (mul_nonneg hσ.le (norm_nonneg u)) hn 2
    rw [mul_pow] at h3
    have h4 := h3.trans h1
    rw [le_div_iff₀ hμ] at h4
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    linarith
  · have h3 := excess_from_preimage A hL hK.le hε h2 hn hu
    rw [← hgrad] at h3
    have h4 := pow_le_pow_left₀ (Real.sqrt_nonneg L) h3 2
    rw [Real.sq_sqrt hL] at h4
    have h5 := Real.sq_sqrt hK.le
    have h6 : (Real.sqrt K * ‖gradient (N.risk l) θ‖) ^ 2 = K * ‖gradient (N.risk l) θ‖ ^ 2 := by
      rw [mul_pow, h5]
    have h7 := sq_nonneg (Real.sqrt K * ‖gradient (N.risk l) θ‖ - ε * ‖z‖)
    have h8 : (ε * ‖z‖) ^ 2 = ε ^ 2 * ‖z‖ ^ 2 := mul_pow _ _ _
    nlinarith

/-- Proposition 599. Acquisition under a lower bound on the adjoint Jacobian. The lower bound `σ` is
required on the residual space of the sample, the tables supported on `Z` with zero sums over the
symbols. `g_Z` and `g_B` are the gradients of the parts of the risk of the sample and of the remaining
rows; the step is `θ' = θ - η (g_Z + g_B)`. -/
theorem acquisition_under_a_lower_bound_on_the_adjoint_jacobian {l : Θ → ι → Word → ℝ} {θ : Θ}
    (hc : ∀ x ∈ Z, ∑ v, l θ x v = 0) (hp : ∀ x ∈ Z, ∀ v, 0 < N.p x v) {μ : ℝ} (hμ : 0 < μ)
    (hH : ∀ x ∈ Z, Ch5.HessianBound μ (Ch5.centeredLog (N.p x)) (l θ x))
    {A : Θ →L[ℝ] EuclideanSpace ℝ (ι × Word)} (hA : HasFDerivAt (fun θ => N.weighted (l θ)) A θ)
    {σ : ℝ} (hσ : 0 < σ)
    (hlow : ∀ r : EuclideanSpace ℝ (ι × Word), (∀ x ∉ Z, ∀ v, r (x, v) = 0) →
      (∀ x, ∑ v, r (x, v) = 0) → σ * ‖r‖ ≤ ‖ContinuousLinearMap.adjoint A r‖) :
    let gZ := gradient (fun θ => N.nll Z (l θ)) θ
    let gB := gradient (fun θ => N.nll Zᶜ (l θ)) θ
    σ ^ 2 * μ * N.excess Z (l θ) ≤ ‖gZ‖ ^ 2 ∧
    ∀ ρ b η M, 0 ≤ ρ → ρ < 1 → 0 ≤ b → 0 < η → -ρ * ‖gZ‖ ^ 2 - b * ‖gZ‖ ≤ ⟪gZ, gB⟫_ℝ →
      (∀ t ∈ Set.Icc (0 : ℝ) 1,
        DifferentiableAt ℝ (fun θ => N.nll Z (l θ)) (θ + t • (-η • (gZ + gB))) ∧
        ‖gradient (fun θ => N.nll Z (l θ)) (θ + t • (-η • (gZ + gB))) - gZ‖ ≤
          M * ‖t • (-η • (gZ + gB))‖) →
      N.excess Z (l (θ - η • (gZ + gB))) ≤
        (1 - η * (1 - ρ) * σ ^ 2 * μ / 2) * N.excess Z (l θ) + η * b ^ 2 / (2 * (1 - ρ)) +
          M * η ^ 2 / 2 * ‖gZ + gB‖ ^ 2 := by
  intro gZ gB
  have hgZ : gZ = ContinuousLinearMap.adjoint A (N.residual Z (l θ)) :=
    (N.nll_hasGradientAt hA Z).gradient
  have hL := N.excess_nonneg Z (l θ)
  have h1 : σ ^ 2 * μ * N.excess Z (l θ) ≤ ‖gZ‖ ^ 2 := by
    have h2 := hlow (N.residual Z (l θ))
      (fun x hx v => by
        show (if x ∈ Z then _ else (0 : ℝ)) = 0
        rw [if_neg hx])
      (fun x => by
        by_cases hx : x ∈ Z
        · have h3 : ∀ v, (N.residual Z (l θ)) (x, v) =
              Real.sqrt (N.w x) * (Ch5.softmax (l θ x) v - N.p x v) := fun v => by
            show (if x ∈ Z then _ else (0 : ℝ)) = _
            rw [if_pos hx]
          rw [Finset.sum_congr rfl fun v _ => h3 v, ← Finset.mul_sum, Finset.sum_sub_distrib,
            Ch5.natcanc_sum_softmax, N.p_sum, sub_self, mul_zero]
        · refine Finset.sum_eq_zero fun v _ => ?_
          show (if x ∈ Z then _ else (0 : ℝ)) = 0
          rw [if_neg hx])
    rw [← hgZ] at h2
    have h3 := pow_le_pow_left₀ (mul_nonneg hσ.le (norm_nonneg _)) h2 2
    rw [mul_pow] at h3
    have h4 := N.excess_le_residual hμ hc hp hH
    rw [le_div_iff₀ (by positivity)] at h4
    have h5 := mul_le_mul_of_nonneg_left h4 (sq_nonneg σ)
    have h6 : 0 ≤ σ ^ 2 * μ * N.excess Z (l θ) := by positivity
    nlinarith
  refine ⟨h1, fun ρ b η M hρ hρ1 hb hη hint hstep => ?_⟩
  have h2 := descent_step rfl h1 hρ1 hη hint hstep
  have h3 := N.excess_eq Z (l θ)
  rw [N.excess_eq Z (l (θ - η • (gZ + gB)))]
  linarith

/-- Proposition 600. Elimination of accessible functional variability. The rows of a class have a common
target law `p c`, which may have zero components; `N.rowMean Z s l c` are the averaged logits of the class,
`N.variability Z s` is `V_ℓ` for the logits and `V_N` for the predictions. -/
theorem elimination_of_accessible_functional_variability {S : Type*} [DecidableEq S] (s : ι → S)
    {p : S → Word → ℝ} (hlaw : ∀ x ∈ Z, N.p x = p (s x)) {l : Θ → ι → Word → ℝ} {θ : Θ} :
    N.excess Z (l θ) =
        ∑ c ∈ Z.image s, (∑ x ∈ Z.filter (fun x => s x = c), N.w x) *
          P04.finiteKL (p c) (Ch5.softmax (N.rowMean Z s (l θ) c)) +
        ∑ x ∈ Z, N.w x *
          P04.finiteKL (Ch5.softmax (N.rowMean Z s (l θ) (s x))) (Ch5.softmax (l θ x)) ∧
    N.variability Z s (fun x => Ch5.softmax (l θ x)) ≤ N.variability Z s (l θ) ∧
    ∀ μ > 0, (∀ x ∈ Z, ∑ v, l θ x v = 0) →
      (∀ x ∈ Z, Ch5.HessianBound μ (N.rowMean Z s (l θ) (s x)) (l θ x)) →
      μ * N.variability Z s (l θ) ≤ ⟪N.residual univ (l θ), N.deviation Z s (l θ)⟫_ℝ ∧
      ∀ A : Θ →L[ℝ] EuclideanSpace ℝ (ι × Word), HasFDerivAt (fun θ => N.weighted (l θ)) A θ →
        ∀ K ≥ 0, ∀ ε ≥ 0, ∀ u, ‖u‖ ≤ K * Real.sqrt (N.variability Z s (l θ)) →
        ‖A u + N.deviation Z s (l θ)‖ ≤ ε * Real.sqrt (N.variability Z s (l θ)) →
        Real.sqrt (N.variability Z s (l θ)) ≤
          (K * ‖gradient (N.risk l) θ‖ + ε * ‖N.residual univ (l θ)‖) / μ := by
  refine ⟨?_, ?_, fun μ hμ hc hH => ?_⟩
  · rw [N.excess_split Z s hlaw]
    congr 1
    rw [← Finset.sum_fiberwise_of_maps_to (t := Z.image s) (g := s)
      (fun x hx => Finset.mem_image_of_mem s hx)]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [(Finset.mem_filter.1 hx).2]
  · refine (N.variability_le Z s _ fun c => Ch5.softmax (N.rowMean Z s (l θ) c)).trans ?_
    exact Finset.sum_le_sum fun x _ =>
      mul_le_mul_of_nonneg_left (Ch5.contcov_softmax_lipschitz _ _) (N.w_pos x).le
  · have h1 := N.residual_inner_deviation Z s hlaw hc hH
    refine ⟨h1, fun A hA K hK ε hε u hu hAu => ?_⟩
    obtain ⟨V, hV⟩ : ∃ V, V = N.variability Z s (l θ) := ⟨_, rfl⟩
    have hV0 : 0 ≤ V := by rw [hV]; exact N.variability_nonneg Z s _
    have hgrad : gradient (N.risk l) θ = ContinuousLinearMap.adjoint A (N.residual univ (l θ)) :=
      (N.nll_hasGradientAt hA univ).gradient
    rw [← hV] at h1 hu hAu ⊢
    have h2 : ⟪gradient (N.risk l) θ, u⟫_ℝ = ⟪N.residual univ (l θ), A u + N.deviation Z s (l θ)⟫_ℝ -
        ⟪N.residual univ (l θ), N.deviation Z s (l θ)⟫_ℝ := by
      rw [hgrad, ContinuousLinearMap.adjoint_inner_left, inner_add_right, add_sub_cancel_right]
    have h3 := (abs_le.1 (abs_real_inner_le_norm (gradient (N.risk l) θ) u)).1
    have h4 := real_inner_le_norm (N.residual univ (l θ)) (A u + N.deviation Z s (l θ))
    have h5 := mul_le_mul_of_nonneg_left hu (norm_nonneg (gradient (N.risk l) θ))
    have h6 := mul_le_mul_of_nonneg_left hAu (norm_nonneg (N.residual univ (l θ)))
    rw [le_div_iff₀ hμ]
    rcases eq_or_lt_of_le (Real.sqrt_nonneg V) with h0 | hpos
    · rw [← h0, zero_mul]
      positivity
    · refine le_of_mul_le_mul_right ?_ hpos
      have h7 : Real.sqrt V * μ * Real.sqrt V = μ * V := by
        calc _ = μ * (Real.sqrt V * Real.sqrt V) := by ring
          _ = _ := by rw [Real.mul_self_sqrt hV0]
      have h8 : (K * ‖gradient (N.risk l) θ‖ + ε * ‖N.residual univ (l θ)‖) * Real.sqrt V =
          ‖gradient (N.risk l) θ‖ * (K * Real.sqrt V) +
            ‖N.residual univ (l θ)‖ * (ε * Real.sqrt V) := by ring
      rw [h7, h8]
      linarith

end Natural

/-- Theorem 601. Forced remainder under preservation of readings. The reader `ℓ_x = W a_x + b` is centered;
`P` is the orthogonal projector onto `M⊥` (symmetric, idempotent, with kernel `M`). The risk is the natural
NLL of the sample plus the other uses `r`, which depend only on the restriction of `W` to `M`; the class
averages of the inputs lie in `M`. The upper curvature is at most one for every softmax, so it is not a
condition. -/
theorem forced_remainder_under_preservation_of_readings {ι Word J S : Type*} [Fintype ι]
    [DecidableEq ι] [Fintype Word] [Nonempty Word] [Fintype J] [DecidableEq J] [DecidableEq S]
    (N : NaturalRows ι Word) (Z : Finset ι) (s : ι → S) (a : ι → J → ℝ) (b : Word → ℝ)
    (W : EuclideanSpace ℝ (Word × J)) (M : Submodule ℝ (J → ℝ)) {P : Matrix J J ℝ}
    (hPs : P.transpose = P) (hPi : P * P = P) (hPM : ∀ v, P.mulVec v = 0 ↔ v ∈ M) :
    let X := N.differences Z s a
    let K := P * X
    let Xf := X * (1 - pinv K * K)
    let ρ := frobNorm (asMatrix W * Xf)
    let Δ := -(asMatrix W * X * pinv K * P)
    let V := N.variability Z s (NaturalRows.readerLogits a b W)
    (IsLeast {r | ∃ Δ : Matrix Word J ℝ, (∀ v ∈ M, Δ.mulVec v = 0) ∧
        r = frobNorm ((asMatrix W + Δ) * X) ^ 2} (ρ ^ 2) ∧
      (∀ v ∈ M, Δ.mulVec v = 0) ∧ frobNorm ((asMatrix W + Δ) * X) ^ 2 = ρ ^ 2) ∧
    ∀ (p : S → Word → ℝ) (R r : EuclideanSpace ℝ (Word × J) → ℝ) (g : EuclideanSpace ℝ (Word × J)),
      (∀ x ∈ Z, N.p x = p (s x)) → (∀ x ∈ Z, N.rowMean Z s a (s x) ∈ M) →
      (∀ W', R W' = N.nll Z (NaturalRows.readerLogits a b W') + r W') →
      (∀ W', (∀ v ∈ M, (asMatrix W').mulVec v = (asMatrix W).mulVec v) → r W' = r W) →
      HasGradientAt R g W → (∀ x ∈ Z, ∑ v, NaturalRows.readerLogits a b W x v = 0) → ∀ μ > 0,
      (∀ x ∈ Z, Ch5.HessianBound μ (N.rowMean Z s (NaturalRows.readerLogits a b W) (s x))
        (NaturalRows.readerLogits a b W x)) →
      Real.sqrt V ≤ 2 * (‖g‖ * opNorm (pinv K)) / μ + ρ / Real.sqrt μ ∧
      (IsLocalMin R W → ρ ^ 2 ≤ V ∧ V ≤ ρ ^ 2 / μ ∧ (ρ = 0 → V = 0)) := by
  intro X K Xf ρ Δ V
  obtain ⟨hΔ, hΔX⟩ := optimal_change hPi hPM (asMatrix W) X
  have hleast := forced_remainder_least hPi hPM (asMatrix W) X
  have hρ : 0 ≤ ρ := frobNorm_nonneg _
  have hVX : V = frobNorm (asMatrix W * X) ^ 2 := N.variability_reader Z s a b W
  refine ⟨⟨hleast, hΔ, by show frobNorm ((asMatrix W + Δ) * X) ^ 2 = _; rw [hΔX]⟩, ?_⟩
  intro p R r g hlaw hmean hR hr hg hc μ hμ hH
  have hV0 : 0 ≤ V := N.variability_nonneg Z s _
  have hsqrt : Real.sqrt V = frobNorm (asMatrix W * X) := by
    rw [hVX, Real.sqrt_sq (frobNorm_nonneg _)]
  -- the competitor
  have hact : ∀ t : ℝ, asMatrix (W + t • asVector Δ) = asMatrix W + t • Δ := fun t => rfl
  have h1 : ∀ t : ℝ, r (W + t • asVector Δ) = r W := by
    intro t
    refine hr _ fun v hv => ?_
    rw [hact, Matrix.add_mulVec, Matrix.smul_mulVec_assoc, hΔ v hv, smul_zero, add_zero]
  have h2 := N.nll_convex_step Z a b hR h1 hg
  have hnorm : ‖asVector Δ‖ ≤ Real.sqrt V * opNorm (pinv K) := by
    have h3 : ‖asVector Δ‖ = frobNorm Δ := (frobNorm_eq_euclidean_norm Δ).symm
    have h4 : Δ = -(asMatrix W * X * pinv K) := by
      show -(asMatrix W * X * pinv K * P) = _
      rw [Matrix.mul_assoc (asMatrix W * X), pinv_projector hPi hPs X]
    have h5 : frobNorm (-(asMatrix W * X * pinv K)) = frobNorm (asMatrix W * X * pinv K) := by
      unfold frobNorm
      simp only [Matrix.neg_apply, neg_sq]
    rw [h3, h4, h5, hsqrt]
    exact frobNorm_mul_le _ _
  have hW1 : W + asVector Δ = W + (1 : ℝ) • asVector Δ := by rw [one_smul]
  have hV1 : N.variability Z s (NaturalRows.readerLogits a b (W + asVector Δ)) = ρ ^ 2 := by
    rw [N.variability_reader, hW1, hact, one_smul]
    show frobNorm ((asMatrix W + Δ) * X) ^ 2 = _
    rw [hΔX]
  have hm : ∀ x ∈ Z, N.rowMean Z s (NaturalRows.readerLogits a b W) (s x) =
      N.rowMean Z s (NaturalRows.readerLogits a b (W + asVector Δ)) (s x) := by
    intro x hx
    funext v
    rw [N.rowMean_reader Z s a b _ hx, N.rowMean_reader Z s a b _ hx]
    congr 1
    have h3 : ∑ j, Δ v j * N.rowMean Z s a (s x) j = 0 := congrFun (hΔ _ (hmean x hx)) v
    have h4 : ∀ j, (W + asVector Δ) (v, j) * N.rowMean Z s a (s x) j =
        W (v, j) * N.rowMean Z s a (s x) j + Δ v j * N.rowMean Z s a (s x) j := fun j => add_mul _ _ _
    rw [Finset.sum_congr rfl fun j _ => h4 j, Finset.sum_add_distrib, h3, add_zero]
  have hgap := N.nll_gap Z s hlaw hm
  have hlow : μ / 2 * V ≤ ∑ x ∈ Z, N.w x *
      P04.finiteKL (Ch5.softmax (N.rowMean Z s (NaturalRows.readerLogits a b W) (s x)))
        (Ch5.softmax (NaturalRows.readerLogits a b W x)) := by
    show μ / 2 * ∑ x ∈ Z, _ ≤ _
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun x hx => ?_
    rw [Ch5.natcanc_kl_softmax]
    have h3 := Ch5.natcanc_lse_taylor μ _ _
      (by rw [Finset.sum_sub_distrib, hc x hx, N.rowMean_centered Z s hc, sub_zero]) (hH x hx)
    have h4 := mul_le_mul_of_nonneg_left h3 (N.w_pos x).le
    linarith
  have hupp : ∑ x ∈ Z, N.w x *
      P04.finiteKL (Ch5.softmax (N.rowMean Z s (NaturalRows.readerLogits a b (W + asVector Δ)) (s x)))
        (Ch5.softmax (NaturalRows.readerLogits a b (W + asVector Δ) x)) ≤ ρ ^ 2 / 2 := by
    rw [← hV1, NaturalRows.variability, Finset.sum_div]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (kl_softmax_upper _ _) (N.w_pos x).le
  have h6 := mul_le_mul_of_nonneg_left hnorm (norm_nonneg g)
  have hsq : Real.sqrt V ^ 2 = V := Real.sq_sqrt hV0
  have hmain : μ * Real.sqrt V ^ 2 ≤ ρ ^ 2 + 2 * (‖g‖ * opNorm (pinv K)) * Real.sqrt V := by
    rw [hsq]
    have h7 : ‖g‖ * (Real.sqrt V * opNorm (pinv K)) = ‖g‖ * opNorm (pinv K) * Real.sqrt V := by ring
    rw [h7] at h6
    linarith
  refine ⟨quadratic_bound hμ hρ (mul_nonneg (norm_nonneg g) (norm_nonneg _)) hmain, fun hmin => ?_⟩
  have hg0 := gradient_zero_of_min hg hmin
  rw [hg0, norm_zero, zero_mul, mul_zero, zero_mul, add_zero, hsq] at hmain
  have h8 : V ≤ ρ ^ 2 / μ := by
    rw [le_div_iff₀ hμ]
    linarith
  refine ⟨?_, h8, fun h0 => le_antisymm ?_ hV0⟩
  · rw [hVX]
    exact hleast.2 ⟨0, fun v _ => Matrix.zero_mulVec v, by rw [add_zero]⟩
  · rw [h0] at h8
    simpa using h8

end
end LTIntRelease.LTInt.Ch6
