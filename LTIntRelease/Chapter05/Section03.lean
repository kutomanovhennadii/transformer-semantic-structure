/- Chapter 5, Section 5.3 of the paper: "Loss of information inside the computation".
Theorem 462 `two_components`, Proposition 464 `sufficient_boundary`, Corollary 465 `transfer_of_loss`,
Theorem 470 `natural_risk_consistency`, Proposition 472 `fisher_decomposition`,
Corollary 473 `transfer_along_transition`.
KNOWN, not proved here: Proposition 468 (functional variability of realizations). -/
import LTIntRelease.Chapter05.Section03.Definitions
import LTIntRelease.Chapter05.Section03.Lemmas

namespace LTIntRelease.LTInt.Ch5
open Finset Classical P04 Filter Topology
noncomputable section
universe u v

/- Definition 457 (complete state and the prediction from it) is not formalized: the complete state
enters the theorems only through the random variable `Z` and the prediction `q`. -/
/- Definition 459 (ports and the reader of the boundary) is not formalized: ports are not used in
the results 462-473. -/
/- Definition 460: `relEntropy` in `Section03/Definitions.lean`. -/
/- Definition 461: `excessLoss`, `readingLoss`, `levelExcess`, `levelInformationLoss`,
`levelReadingError` in `Section03/Definitions.lean`. -/

/-- Theorem 462. Two components of the error. Finite setting: `Ω` is a finite probability space,
`X, C, Y, Z` are its random variables with finite values, `q z c` is the prediction. In item 2 the
state is `Z = f(X)`, the context is fixed, `g` is a hierarchy of observations and the reader of the
boundary is `q · c₀`. Item 4 is stated as follows: `I_{j,l}` does not depend on the reading, so
`Δ_j ≥ I_{j,l}` for every admissible reading `q'`, and the reading error vanishes for a calibrated
reading. -/
theorem two_components {Ω ξ γ η ζ B : Type*} [Fintype Ω] [Fintype η] [Fintype B]
    (μ : FiniteLaw Ω)
    (X : Ω → ξ) (C : Ω → γ) (Y : Ω → η) (Z : Ω → ζ) (q : ζ → γ → η → ℝ)
    (hind : μ.CondIndep Y Z (fun ω => (X ω, C ω)))
    (hadm : AdmissiblePrediction μ X C Y Z q) :
    -- 1.
    excessLoss μ X C Y Z q =
      μ.condMutualInfo Y X (fun ω => (Z ω, C ω)) + readingLoss μ C Y Z q ∧
    -- 2.
    (∀ (c₀ : γ) (f : ξ → ζ) (m : ℕ) (g : ℕ → η → B), (∀ ω, C ω = c₀) → (∀ ω, Z ω = f (X ω)) →
      IsObservationHierarchy m g →
      excessLoss μ X C Y Z q = ∑ j ∈ Icc 1 m, levelExcess μ X Y Z (fun z => q z c₀) g j ∧
      ∀ j ∈ Icc 1 m, levelExcess μ X Y Z (fun z => q z c₀) g j =
        levelInformationLoss μ X Y Z g j + levelReadingError μ Y Z (fun z => q z c₀) g j) ∧
    -- 3.
    (0 ≤ μ.condMutualInfo Y X (fun ω => (Z ω, C ω)) ∧ 0 ≤ readingLoss μ C Y Z q ∧
      ∀ (c₀ : γ) (f : ξ → ζ) (m : ℕ) (g : ℕ → η → B), (∀ ω, C ω = c₀) → (∀ ω, Z ω = f (X ω)) →
        IsObservationHierarchy m g → ∀ j ∈ Icc 1 m,
          0 ≤ levelInformationLoss μ X Y Z g j ∧
            0 ≤ levelReadingError μ Y Z (fun z => q z c₀) g j) ∧
    -- 4.
    (∀ (c₀ : γ) (f : ξ → ζ) (m : ℕ) (g : ℕ → η → B), (∀ ω, C ω = c₀) → (∀ ω, Z ω = f (X ω)) →
      IsObservationHierarchy m g → ∀ j ∈ Icc 1 m,
        (∀ q' : ζ → η → ℝ, AdmissibleReading μ X Y Z q' →
          levelInformationLoss μ X Y Z g j ≤ levelExcess μ X Y Z q' g j) ∧
        ((∀ ω, 0 < μ.mass ω → ∀ b, inducedCond (fun z => q z c₀) g j (Z ω) b
            (g (j - 1) (Y ω)) = μ.condProb (fun ω => g j (Y ω))
              (fun ω => (Z ω, g (j - 1) (Y ω))) b (Z ω, g (j - 1) (Y ω))) →
          levelReadingError μ Y Z (fun z => q z c₀) g j = 0)) := by
  refine ⟨two_components_one μ X C Y Z q hind hadm, ?_, ?_, ?_⟩
  · intro c₀ f m g hC hZ hg
    have hqr := reading_of_prediction μ X C Y Z q c₀ hC hadm
    exact ⟨excess_sum_levels μ X C Y Z q c₀ f m g hC hZ hg hadm, fun j _ =>
      levelExcess_split μ X Y Z (fun z => q z c₀) g j f hZ hqr⟩
  · refine ⟨μ.condMutualInfo_nonneg _ _ _, reading_nonneg μ X C Y Z q hadm, ?_⟩
    intro c₀ f m g hC hZ hg j _
    exact ⟨μ.condMutualInfo_nonneg _ _ _,
      levelReadingError_nonneg μ X Y Z _ g j (reading_of_prediction μ X C Y Z q c₀ hC hadm)⟩
  · intro c₀ f m g hC hZ hg j _
    refine ⟨fun q' hq' => ?_, fun hcal => levelReadingError_eq_zero μ X Y Z _ g j hcal⟩
    rw [levelExcess_split μ X Y Z q' g j f hZ hq']
    have := levelReadingError_nonneg μ X Y Z q' g j hq'
    linarith

/- Definition 463: `predictiveFactor`, `separationSq`, `recoveryError` in
`Section03/Definitions.lean`. -/

/-- Proposition 464. Sufficient boundary. The classes are the attained values of the predictive
factor `S = (p_x^c)_c` (`predictiveFactor`); `n` is their number and `d²` is `separationSq`. The
context `C` is independent of `(X, Z)` and has the positive law `ν = P(C = ·)`. Item 6 uses Fano's
inequality as the hypothesis `fano` (`FanoInequality`, Cover and Thomas, Elements of Information
Theory, Theorem 2.10.1), stated for arbitrary finite laws. -/
theorem sufficient_boundary (fano : FanoInequality.{u})
    {Ω ξ γ η ζ : Type u} [Fintype Ω] [Fintype ξ] [Fintype γ] [Fintype η] (μ : FiniteLaw Ω)
    (X : Ω → ξ) (C : Ω → γ) (Y : Ω → η) (Z : Ω → ζ) (q : ζ → γ → η → ℝ)
    (hind : μ.CondIndep Y Z (fun ω => (X ω, C ω)))
    (hadm : AdmissiblePrediction μ X C Y Z q)
    (hC : μ.Indep C (fun ω => (X ω, Z ω))) (hν : ∀ c, 0 < μ.prob C c) :
    -- 1.
    (excessLoss μ X C Y Z q = 0 ↔
      ((∃ s₀ : ζ → γ → η → ℝ, ∀ ω, 0 < μ.mass ω → predictiveFactor μ X C Y ω = s₀ (Z ω)) ∧
        ∀ ω, 0 < μ.mass ω → ∀ c, q (Z ω) c =
          fun y => μ.condProb Y (fun ω => (Z ω, C ω)) y (Z ω, c))) ∧
    -- 2.
    μ.mutualInfo X Z = μ.entropy (predictiveFactor μ X C Y) -
      μ.condEntropy (predictiveFactor μ X C Y) Z +
      μ.condMutualInfo X Z (predictiveFactor μ X C Y) ∧
    -- 3.
    (excessLoss μ X C Y Z q = 0 → μ.entropy (predictiveFactor μ X C Y) ≤ μ.mutualInfo X Z) ∧
    -- 4.
    (excessLoss μ X C Y Z q = 0 → ∀ f : ξ → ζ, (∀ ω, Z ω = f (X ω)) →
      μ.entropy Z = μ.entropy (predictiveFactor μ X C Y) +
        μ.condEntropy Z (predictiveFactor μ X C Y) ∧
      (μ.entropy Z = μ.entropy (predictiveFactor μ X C Y) →
        ∀ ω ω', 0 < μ.mass ω → 0 < μ.mass ω' →
          (Z ω = Z ω' ↔ predictiveFactor μ X C Y ω = predictiveFactor μ X C Y ω'))) ∧
    -- 5.
    (2 ≤ (attainedClasses μ (predictiveFactor μ X C Y)).card →
      0 < separationSq μ C (predictiveFactor μ X C Y) ∧
      separationSq μ C (predictiveFactor μ X C Y) / 2 *
          μ.expect (fun ω => 1 - ∑ s ∈ attainedClasses μ (predictiveFactor μ X C Y),
            μ.condProb (predictiveFactor μ X C Y) Z s (Z ω) ^ 2) ≤ excessLoss μ X C Y Z q ∧
      separationSq μ C (predictiveFactor μ X C Y) / 2 * recoveryError μ (predictiveFactor μ X C Y) Z ≤
        separationSq μ C (predictiveFactor μ X C Y) / 2 *
          μ.expect (fun ω => 1 - ∑ s ∈ attainedClasses μ (predictiveFactor μ X C Y),
            μ.condProb (predictiveFactor μ X C Y) Z s (Z ω) ^ 2)) ∧
    -- 6.
    (2 ≤ (attainedClasses μ (predictiveFactor μ X C Y)).card →
      μ.condEntropy (predictiveFactor μ X C Y) Z ≤
        Real.binEntropy (min (2 * excessLoss μ X C Y Z q / separationSq μ C (predictiveFactor μ X C Y))
            (1 - 1 / ((attainedClasses μ (predictiveFactor μ X C Y)).card : ℝ))) +
          min (2 * excessLoss μ X C Y Z q / separationSq μ C (predictiveFactor μ X C Y))
            (1 - 1 / ((attainedClasses μ (predictiveFactor μ X C Y)).card : ℝ)) *
            Real.log ((attainedClasses μ (predictiveFactor μ X C Y)).card - 1)) := by
  have hSω : ∀ ω c, predictiveFactor μ X C Y ω c = trueLaw μ X C Y (X ω) c := fun _ _ => rfl
  have hchain := mutual_chain μ X Z (predictiveFactor μ X C Y)
    (fun x c => trueLaw μ X C Y x c) (fun ω => rfl)
  refine ⟨⟨fun h0 => item1_forward μ X C Y Z q hind hadm hC hν h0,
    fun h => item1_backward μ X C Y Z q hind h.1 h.2⟩, hchain, ?_, ?_, ?_, ?_⟩
  · intro h0
    obtain ⟨s₀, hs₀⟩ := (item1_forward μ X C Y Z q hind hadm hC hν h0).1
    have h1 := condEntropy_eq_zero_of_fun μ (predictiveFactor μ X C Y) Z s₀ hs₀
    have h2 := μ.condMutualInfo_nonneg X Z (predictiveFactor μ X C Y)
    rw [h1] at hchain
    linarith
  · intro h0 f _
    obtain ⟨s₀, hs₀⟩ := (item1_forward μ X C Y Z q hind hadm hC hν h0).1
    refine ⟨entropy_chain μ (predictiveFactor μ X C Y) Z s₀ hs₀, fun hH ω ω' hω hω' => ⟨?_, ?_⟩⟩
    · intro hz
      rw [hs₀ ω hω, hs₀ ω' hω', hz]
    · intro hs
      have h1 := entropy_chain μ (predictiveFactor μ X C Y) Z s₀ hs₀
      have h2 : μ.condEntropy Z (predictiveFactor μ X C Y) = 0 := by linarith
      exact fun_of_condEntropy_zero μ Z (predictiveFactor μ X C Y) h2 hω hω' hs
  · intro hcard
    have hd := separationSq_pos μ C (predictiveFactor μ X C Y) hν hcard
    exact ⟨hd, excess_ge_separation μ X C Y Z q (predictiveFactor μ X C Y) hSω hadm hC,
      mul_le_mul_of_nonneg_left (recovery_le μ _ Z) (by linarith)⟩
  · intro hcard
    exact fano_bound fano μ X C Y Z q (predictiveFactor μ X C Y) hSω hadm hC hν hcard

/-- Corollary 465. Transfer of the loss. Two successive boundaries `Z_l = f(X)` and `Z_{l+1} = F(Z_l)`
of one computation have the same final prediction: the readings `q_l` and `q_{l+1}` agree,
`q_l(Z_l) = q_{l+1}(Z_{l+1})`. -/
theorem transfer_of_loss {Ω ξ ζ ζ' η B : Type*} [Fintype Ω] [Fintype η] [Fintype B]
    (μ : FiniteLaw Ω)
    (X : Ω → ξ) (Y : Ω → η) (Zl : Ω → ζ) (Zn : Ω → ζ') (ql : ζ → η → ℝ) (qn : ζ' → η → ℝ)
    (f : ξ → ζ) (F : ζ → ζ') (m : ℕ) (g : ℕ → η → B) (hg : IsObservationHierarchy m g)
    (hZ : ∀ ω, Zl ω = f (X ω)) (hF : ∀ ω, Zn ω = F (Zl ω))
    (hq : AdmissibleReading μ X Y Zl ql)
    (hsame : ∀ ω, 0 < μ.mass ω → ql (Zl ω) = qn (Zn ω)) :
    ∀ j ∈ Icc 1 m,
      levelInformationLoss μ X Y Zn g j - levelInformationLoss μ X Y Zl g j =
          μ.condMutualInfo (fun ω => g j (Y ω)) Zl (fun ω => (Zn ω, g (j - 1) (Y ω))) ∧
        μ.condMutualInfo (fun ω => g j (Y ω)) Zl (fun ω => (Zn ω, g (j - 1) (Y ω))) =
          levelReadingError μ Y Zl ql g j - levelReadingError μ Y Zn qn g j ∧
        0 ≤ μ.condMutualInfo (fun ω => g j (Y ω)) Zl (fun ω => (Zn ω, g (j - 1) (Y ω))) := by
  intro j _
  have hZn : ∀ ω, Zn ω = (fun x => F (f x)) (X ω) := fun ω => by simp only [hF ω, hZ ω]
  refine ⟨?_, ?_, μ.condMutualInfo_nonneg _ _ _⟩
  · unfold levelInformationLoss
    rw [μ.condMutualInfo_eq, μ.condMutualInfo_eq, μ.condMutualInfo_eq, ← μ.expect_sub]
    refine μ.expect_congr_pos _ _ fun ω hω => ?_
    rw [condProb_drop_state μ (fun ω => g j (Y ω)) X Zn (fun ω => g (j - 1) (Y ω))
        (fun x => F (f x)) hZn ω,
      condProb_drop_state μ (fun ω => g j (Y ω)) X Zl (fun ω => g (j - 1) (Y ω)) f hZ ω,
      condProb_drop_state μ (fun ω => g j (Y ω)) Zl Zn (fun ω => g (j - 1) (Y ω)) F hF ω]
    ring
  · unfold levelReadingError
    rw [← μ.expect_sub, μ.condMutualInfo_eq]
    refine μ.expect_congr_pos _ _ fun ω hω => ?_
    obtain ⟨hq0, _, hqs⟩ := hq ω hω
    have h1 : 0 < μ.condProb (fun ω => g j (Y ω)) (fun ω => (Zl ω, g (j - 1) (Y ω)))
        (g j (Y ω)) (Zl ω, g (j - 1) (Y ω)) := μ.condProb_pos _ _ hω
    have h2 : 0 < μ.condProb (fun ω => g j (Y ω)) (fun ω => (Zn ω, g (j - 1) (Y ω)))
        (g j (Y ω)) (Zn ω, g (j - 1) (Y ω)) := μ.condProb_pos _ _ hω
    have h3 : 0 < inducedCond ql g j (Zl ω) (g j (Y ω)) (g (j - 1) (Y ω)) :=
      inducedCond_pos ql g j _ _ _ hq0 (Y ω) (hqs _ (μ.condProb_pos Y X hω)) rfl rfl
    have h4 : inducedCond qn g j (Zn ω) (g j (Y ω)) (g (j - 1) (Y ω)) =
        inducedCond ql g j (Zl ω) (g j (Y ω)) (g (j - 1) (Y ω)) := by
      unfold inducedCond
      rw [hsame ω hω]
    rw [h4, condProb_drop_state μ (fun ω => g j (Y ω)) Zl Zn (fun ω => g (j - 1) (Y ω)) F hF ω,
      Real.log_div h1.ne' h3.ne', Real.log_div h2.ne' h3.ne']
    ring

/- Proposition 468 is a standard fact (the decomposition of the variance over classes; Mathlib:
`ProbabilityTheory.variance`-type identities, in the finite form `weighted_variance_split`) and is not
proved here. -/

/- Definition 469: `naturalExcessRisk`, `naturalVariability`, `naturalSqError` in
`Section03/Definitions.lean`. -/

/-- Theorem 470. Expected risk and consistency of functional responses. `w` are the weights of the
rows `x`, `s x` is the label, `p c` the true law of the label `c`, `q x` the prediction on the row.
`‖·‖²` is the squared Euclidean norm `sqDist`. In item 2 the pair measure `lam` lives on the pairs
with a common label; in items 2 and 3 the constants are arbitrary real numbers. -/
theorem natural_risk_consistency {ι σ η : Type*} [Fintype ι] [Fintype η]
    (w : ι → ℝ) (hw : ∀ x, 0 < w x) (s : ι → σ) (p : σ → η → ℝ) (q : ι → η → ℝ)
    (hp : ∀ x y, 0 ≤ p (s x) y) (hp1 : ∀ x, ∑ y, p (s x) y = 1)
    (hq : ∀ x y, 0 ≤ q x y) (hq1 : ∀ x, ∑ y, q x y = 1)
    (hsupp : ∀ x y, 0 < p (s x) y → 0 < q x y) :
    -- 1.
    (naturalVariability w s q ≤ naturalSqError w s p q ∧
      naturalSqError w s p q = naturalVariability w s q +
        ∑ c ∈ univ.image s, classMass w s c * sqDist (classMean w s q c) (p c) ∧
      naturalSqError w s p q ≤ 2 * naturalExcessRisk w s p q) ∧
    -- 2.
    (∀ (lam : ι → ι → ℝ) (c₁ c₂ : ℝ), (∀ x y, 0 ≤ lam x y) → (∀ x y, s x ≠ s y → lam x y = 0) →
      (∀ x, ∑ y, lam x y ≤ c₁ * w x) → (∀ y, ∑ x, lam x y ≤ c₂ * w y) →
      ∑ x, ∑ y, lam x y * sqDist (q x) (q y) ≤ 2 * (c₁ + c₂) * naturalVariability w s q ∧
        2 * (c₁ + c₂) * naturalVariability w s q ≤ 4 * (c₁ + c₂) * naturalExcessRisk w s p q) ∧
    -- 3.
    (∀ (ν : ι → ℝ) (c : ℝ), (∀ x, 0 ≤ ν x) → (∀ x, ν x ≤ c * w x) →
      ∑ x, ν x * sqDist (q x) (p (s x)) ≤ 2 * c * naturalExcessRisk w s p q) := by
  have hsplit := natural_split w hw s p q
  have hD := natural_sqError_le w hw s p q hp hp1 hq hq1 hsupp
  have hL := natural_excess_nonneg w hw s p q hp hq
  have hVD : naturalVariability w s q ≤ naturalSqError w s p q := by
    rw [hsplit]
    have : 0 ≤ ∑ c ∈ univ.image s, classMass w s c * sqDist (classMean w s q c) (p c) :=
      Finset.sum_nonneg fun c hc =>
        mul_nonneg (Finset.sum_nonneg fun x _ => (hw x).le) (sqDist_nonneg _ _)
    linarith
  have hV2L : naturalVariability w s q ≤ 2 * naturalExcessRisk w s p q := by linarith
  refine ⟨⟨hVD, hsplit, by linarith⟩, ?_, ?_⟩
  · intro lam c₁ c₂ hlam hlab h1 h2
    obtain ⟨e, he⟩ : ∃ e : ι → ℝ, ∀ x, e x = sqDist (q x) (classMean w s q (s x)) :=
      ⟨_, fun _ => rfl⟩
    have he0 : ∀ x, 0 ≤ e x := fun x => by rw [he x]; exact sqDist_nonneg _ _
    have hV : naturalVariability w s q = ∑ x, w x * e x := by
      unfold naturalVariability
      exact Finset.sum_congr rfl fun x _ => by rw [he x]
    have hpair : ∀ x y, lam x y * sqDist (q x) (q y) ≤ lam x y * (2 * e x + 2 * e y) := by
      intro x y
      by_cases hxy : s x = s y
      · refine mul_le_mul_of_nonneg_left ?_ (hlam x y)
        have h := sqDist_two (q x) (q y) (classMean w s q (s x))
        rw [he x, he y, ← hxy]
        exact h
      · rw [hlab x y hxy]
        simp
    have hsplit2 : ∑ x, ∑ y, lam x y * (2 * e x + 2 * e y) =
        2 * ∑ x, ∑ y, lam x y * e x + 2 * ∑ x, ∑ y, lam x y * e y := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun y _ => by ring
    have t1 : ∑ x, ∑ y, lam x y * e x = ∑ x, (∑ y, lam x y) * e x := by simp_rw [Finset.sum_mul]
    have t2 : ∑ x, ∑ y, lam x y * e y = ∑ y, (∑ x, lam x y) * e y := by
      simp_rw [Finset.sum_mul]
      exact Finset.sum_comm
    have hA : ∑ x, (∑ y, lam x y) * e x ≤ c₁ * ∑ x, w x * e x := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun x _ => by
        calc (∑ y, lam x y) * e x ≤ (c₁ * w x) * e x :=
              mul_le_mul_of_nonneg_right (h1 x) (he0 x)
          _ = c₁ * (w x * e x) := by ring
    have hB : ∑ y, (∑ x, lam x y) * e y ≤ c₂ * ∑ x, w x * e x := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun y _ => by
        calc (∑ x, lam x y) * e y ≤ (c₂ * w y) * e y :=
              mul_le_mul_of_nonneg_right (h2 y) (he0 y)
          _ = c₂ * (w y * e y) := by ring
    have hfirst : ∑ x, ∑ y, lam x y * sqDist (q x) (q y) ≤
        2 * (c₁ + c₂) * naturalVariability w s q := by
      have hsum := Finset.sum_le_sum fun x (_ : x ∈ univ) =>
        Finset.sum_le_sum fun y (_ : y ∈ univ) => hpair x y
      rw [hV]
      linarith
    refine ⟨hfirst, ?_⟩
    by_cases hne : Nonempty ι
    · have hc₁ : 0 ≤ c₁ := nonneg_of_bound w hw hne (fun x => ∑ y, lam x y) c₁
        (fun x => Finset.sum_nonneg fun y _ => hlam x y) h1
      have hc₂ : 0 ≤ c₂ := nonneg_of_bound w hw hne (fun y => ∑ x, lam x y) c₂
        (fun y => Finset.sum_nonneg fun x _ => hlam x y) h2
      have := mul_nonneg (add_nonneg hc₁ hc₂) (sub_nonneg.mpr hV2L)
      nlinarith
    · haveI := not_nonempty_iff.mp hne
      simp [naturalVariability, naturalExcessRisk]
  · intro ν c hν hνc
    by_cases hne : Nonempty ι
    · have hc : 0 ≤ c := nonneg_of_bound w hw hne ν c hν hνc
      calc ∑ x, ν x * sqDist (q x) (p (s x)) ≤ ∑ x, (c * w x) * sqDist (q x) (p (s x)) :=
            Finset.sum_le_sum fun x _ =>
              mul_le_mul_of_nonneg_right (hνc x) (sqDist_nonneg _ _)
        _ = c * naturalSqError w s p q := by
            unfold naturalSqError
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun x _ => by ring
        _ ≤ c * (2 * naturalExcessRisk w s p q) :=
            mul_le_mul_of_nonneg_left (by linarith) hc
        _ = 2 * c * naturalExcessRisk w s p q := by ring
    · haveI := not_nonempty_iff.mp hne
      simp [naturalExcessRisk]

/- Definition 471: `score`, `levelScore`, `levelProj`, `levelIncrement`, `fisherForm`,
`levelFisherForm`, `levelKernel`, `levelFisherKernel` in `Section03/Definitions.lean`. -/

/-- Proposition 472. Decomposition of the Fisher information. The argument space `E` is finite
dimensional, the outcome space `η` is finite, `Q z` is a positive law, differentiable
on the open set `U` (twice continuously differentiable for item 4), `g` is a hierarchy of observations, `z₀ ∈ U`. Items 3 and 4
are stated for the true law `P` (in item 4 `P = Q z₀`). `D_v` is `fderiv · z₀ v`. -/
theorem fisher_decomposition {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {η B : Type*} [Fintype η]
    (Q : E → η → ℝ) (U : Set E) (hU : IsOpen U) (z₀ : E) (hz₀ : z₀ ∈ U)
    (hpos : ∀ z ∈ U, ∀ y, 0 < Q z y) (hsum : ∀ z ∈ U, ∑ y, Q z y = 1)
    (hdiff : ∀ y, DifferentiableOn ℝ (fun z => Q z y) U)
    (m : ℕ) (g : ℕ → η → B) (hg : IsObservationHierarchy m g) :
    -- 1.
    ((∀ v, ∀ j ∈ Icc 1 m, ∀ y,
        levelScore Q g j z₀ v y = levelIncrement Q g j z₀ (score Q z₀ v) y) ∧
      (∀ v w, fisherForm Q z₀ v w = ∑ j ∈ Icc 1 m, levelFisherForm Q g j z₀ v w) ∧
      (∀ j, j ≤ m → (levelKernel Q g j z₀ : Set E) =
        ⋂ i ∈ Icc 1 j, levelFisherKernel Q g i z₀)) ∧
    -- 2.
    (∀ j ∈ Icc 1 m, levelKernel Q g j z₀ ≤ levelKernel Q g (j - 1) z₀ ∧
      (∀ u ∈ levelKernel Q g j z₀, ∀ v, levelFisherForm Q g j z₀ u v = 0) ∧
      (∀ v, 0 ≤ levelFisherForm Q g j z₀ v v) ∧
      ∀ v ∈ levelKernel Q g (j - 1) z₀, v ∉ levelKernel Q g j z₀ →
        0 < levelFisherForm Q g j z₀ v v) ∧
    -- 3.
    (∀ (P : η → ℝ) (v : E), fderiv ℝ (fullRisk P Q) z₀ v =
      -∑ j ∈ Icc 1 m, ∑ y, P y * levelScore Q g j z₀ v y) ∧
    -- 4.
    ((∀ y, ContDiffOn ℝ 2 (fun z => Q z y) U) → ∀ j ∈ Icc 1 m, ∀ v w : E,
      fderiv ℝ (fun z => fderiv ℝ (levelRisk (Q z₀) Q g j) z v) z₀ w =
        levelFisherForm Q g j z₀ v w) := by
  have hd : ∀ y, DifferentiableAt ℝ (fun z => Q z y) z₀ := fun y =>
    (hdiff y).differentiableAt (hU.mem_nhds hz₀)
  have hp0 : ∀ y, 0 < Q z₀ y := hpos z₀ hz₀
  have hFk : ∀ i ∈ Icc 1 m, ∀ u ∈ levelKernel Q g i z₀, ∀ w,
      levelFisherForm Q g i z₀ u w = 0 := by
    intro i hi u hu w
    have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
    have him : i ≤ m := (Finset.mem_Icc.mp hi).2
    have hu1 := kernel_step Q U hU z₀ hz₀ hpos hdiff g m hg hi1 him hu
    rw [mem_levelKernel_iff Q U hU z₀ hz₀ hpos hdiff] at hu hu1
    have hs : ∀ y, levelScore Q g i z₀ u y = 0 := fun y => by
      rw [levelScore_eq Q U hU z₀ hz₀ hpos hdiff g i u y]
      unfold levelIncrement
      rw [hu y, hu1 y, sub_zero]
    unfold levelFisherForm
    exact Finset.sum_eq_zero fun y _ => by rw [hs y]; ring
  obtain ⟨P, hP⟩ : ∃ P : E → E → ℕ → ℝ, ∀ v w i, P v w i = ∑ y, Q z₀ y *
      levelProj Q g i z₀ (score Q z₀ v) y * levelProj Q g i z₀ (score Q z₀ w) y :=
    ⟨_, fun _ _ _ => rfl⟩
  have hFF : ∀ v w, ∀ j ∈ Icc 1 m,
      levelFisherForm Q g j z₀ v w = P v w j - P v w (j - 1) := fun v w j hj => by
    rw [levelFisherForm_eq Q U hU z₀ hz₀ hpos hdiff g m hg (Finset.mem_Icc.mp hj).1
      (Finset.mem_Icc.mp hj).2 v w, hP, hP]
  have hPm : ∀ v w, P v w m = fisherForm Q z₀ v w := fun v w => by
    rw [hP]
    unfold fisherForm
    exact Finset.sum_congr rfl fun y _ => by
      rw [levelProj_last Q g m hg z₀ hp0, levelProj_last Q g m hg z₀ hp0]
  have hP0 : ∀ v w, P v w 0 = 0 := fun v w => by
    rw [hP]
    exact Finset.sum_eq_zero fun y _ => by
      rw [levelProj_zero Q U hU z₀ hz₀ hsum hpos hdiff g m hg v y]
      ring
  refine ⟨⟨fun v j _ y => levelScore_eq Q U hU z₀ hz₀ hpos hdiff g j v y, fun v w => ?_,
    fun j hjm => ?_⟩, fun j hj => ?_, fun Pt v => ?_, ?_⟩
  · rw [Finset.sum_congr rfl (hFF v w), sum_Icc_telescope (P v w) m, hPm, hP0, sub_zero]
  · ext v
    simp only [SetLike.mem_coe, Set.mem_iInter, Finset.mem_Icc, levelFisherKernel,
      Set.mem_setOf_eq]
    constructor
    · intro hv i hi w
      have hvi : v ∈ levelKernel Q g i z₀ := by
        have h1 := kernel_anti Q U hU z₀ hz₀ hpos hdiff g m hg (j - i) i (by omega)
        have e : i + (j - i) = j := by omega
        rw [e] at h1
        exact h1 hv
      exact hFk i (Finset.mem_Icc.mpr ⟨hi.1, by omega⟩) v hvi w
    · intro h
      rw [mem_levelKernel_iff Q U hU z₀ hz₀ hpos hdiff]
      have key : ∀ i, i ≤ j → ∀ y, levelProj Q g i z₀ (score Q z₀ v) y = 0 := by
        intro i
        induction i with
        | zero => intro _ y; exact levelProj_zero Q U hU z₀ hz₀ hsum hpos hdiff g m hg v y
        | succ i ih =>
          intro hi y
          have hs := levelScore_zero_of_fisher Q z₀ hp0 g (i + 1) v
            (h (i + 1) ⟨by omega, hi⟩ v) y
          rw [levelScore_eq Q U hU z₀ hz₀ hpos hdiff g (i + 1) v y] at hs
          unfold levelIncrement at hs
          rw [Nat.add_sub_cancel, ih (by omega) y] at hs
          linarith
      exact key j le_rfl
  · have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    have hjm : j ≤ m := (Finset.mem_Icc.mp hj).2
    refine ⟨kernel_step Q U hU z₀ hz₀ hpos hdiff g m hg hj1 hjm, hFk j hj,
      fun v => levelFisherForm_self_nonneg Q z₀ hp0 g j v, ?_⟩
    intro v hv1 hv2
    rw [mem_levelKernel_iff Q U hU z₀ hz₀ hpos hdiff] at hv1 hv2
    push_neg at hv2
    obtain ⟨y0, hy0⟩ := hv2
    have hs : levelScore Q g j z₀ v y0 ≠ 0 := by
      rw [levelScore_eq Q U hU z₀ hz₀ hpos hdiff g j v y0]
      unfold levelIncrement
      rw [hv1 y0, sub_zero]
      exact hy0
    unfold levelFisherForm
    refine Finset.sum_pos' (fun y _ => ?_) ⟨y0, mem_univ _, ?_⟩
    · rw [mul_assoc]
      exact mul_nonneg (hp0 y).le (mul_self_nonneg _)
    · rw [mul_assoc]
      exact mul_pos (hp0 y0) (mul_self_pos.mpr hs)
  · have hlog : ∀ y, HasFDerivAt (fun z => Real.log (Q z y))
        (fderiv ℝ (fun z => Real.log (Q z y)) z₀) z₀ := fun y =>
      ((hd y).log (hp0 y).ne').hasFDerivAt
    have hfull : HasFDerivAt (fun z => ∑ y, Pt y * -Real.log (Q z y))
        (∑ y, Pt y • -(fderiv ℝ (fun z => Real.log (Q z y)) z₀)) z₀ :=
      HasFDerivAt.sum fun y _ => ((hlog y).neg).const_mul (Pt y)
    change fderiv ℝ (fun z => ∑ y, Pt y * -Real.log (Q z y)) z₀ v = _
    rw [hfull.fderiv, ContinuousLinearMap.sum_apply]
    simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.neg_apply, smul_eq_mul]
    have e : ∀ y, Pt y * -fderiv ℝ (fun z => Real.log (Q z y)) z₀ v =
        -∑ j ∈ Icc 1 m, Pt y * levelScore Q g j z₀ v y := fun y => by
      rw [← Finset.mul_sum, ← score_eq_sum Q U hU z₀ hz₀ hsum hpos hdiff g m hg v y, mul_neg]
      rfl
    rw [Finset.sum_congr rfl fun y _ => e y, Finset.sum_neg_distrib]
    exact congrArg Neg.neg Finset.sum_comm
  · intro hC j hj v w
    exact fderiv_fderiv_levelRisk Q U hU z₀ hz₀ hpos hdiff hC g m hg (Finset.mem_Icc.mp hj).1
      (Finset.mem_Icc.mp hj).2 v w

/-- Corollary 473. Transfer along an actual transition. Two readers `Q₁` (on `E₁`) and `Q₂` (on `E₂`)
of the same outcome space and hierarchy produce the same laws near `z₀`: `Q₁ z = Q₂ (F z)`. `D F` is
`fderiv ℝ F z₀`. Item 2 says that `[v] ↦ [D F v]` is a well defined, injective, form preserving map
of `K_{j-1}¹ / K_j¹` into `K_{j-1}² / K_j²`; item 3 is the chain rule for successive transitions. -/
theorem transfer_along_transition {E₁ : Type u} {E₂ : Type v}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
    {η B : Type*} [Fintype η] (Q₁ : E₁ → η → ℝ) (Q₂ : E₂ → η → ℝ) (F : E₁ → E₂) (z₀ : E₁)
    (m : ℕ) (g : ℕ → η → B) (hg : IsObservationHierarchy m g)
    (hF : DifferentiableAt ℝ F z₀) (hpos : ∀ y, 0 < Q₂ (F z₀) y)
    (hdiff : ∀ y, DifferentiableAt ℝ (fun z' => Q₂ z' y) (F z₀))
    (hQ : ∀ᶠ z in 𝓝 z₀, Q₁ z = Q₂ (F z)) :
    -- 1.
    ((∀ j ∈ Icc 1 m, ∀ v w, levelFisherForm Q₁ g j z₀ v w =
        levelFisherForm Q₂ g j (F z₀) (fderiv ℝ F z₀ v) (fderiv ℝ F z₀ w)) ∧
      (∀ j, j ≤ m → levelKernel Q₁ g j z₀ =
        (levelKernel Q₂ g j (F z₀)).comap (fderiv ℝ F z₀ : E₁ →L[ℝ] E₂).toLinearMap)) ∧
    -- 2.
    (∀ j ∈ Icc 1 m, ∀ v ∈ levelKernel Q₁ g (j - 1) z₀, ∀ v' ∈ levelKernel Q₁ g (j - 1) z₀,
      fderiv ℝ F z₀ v ∈ levelKernel Q₂ g (j - 1) (F z₀) ∧
      (v - v' ∈ levelKernel Q₁ g j z₀ ↔
        fderiv ℝ F z₀ v - fderiv ℝ F z₀ v' ∈ levelKernel Q₂ g j (F z₀)) ∧
      levelFisherForm Q₂ g j (F z₀) (fderiv ℝ F z₀ v) (fderiv ℝ F z₀ v') =
        levelFisherForm Q₁ g j z₀ v v') ∧
    -- 3.
    (∀ {E₃ : Type*} [NormedAddCommGroup E₃] [NormedSpace ℝ E₃] (Q₃ : E₃ → η → ℝ) (G : E₂ → E₃),
      DifferentiableAt ℝ G (F z₀) → (∀ᶠ z' in 𝓝 (F z₀), Q₂ z' = Q₃ (G z')) →
      (∀ᶠ z in 𝓝 z₀, Q₁ z = Q₃ (G (F z))) ∧
        ∀ v, fderiv ℝ (G ∘ F) z₀ v = fderiv ℝ G (F z₀) (fderiv ℝ F z₀ v)) := by
  have hk : ∀ j, levelKernel Q₁ g j z₀ =
      (levelKernel Q₂ g j (F z₀)).comap (fderiv ℝ F z₀ : E₁ →L[ℝ] E₂).toLinearMap :=
    fun j => levelKernel_transfer Q₁ Q₂ F z₀ g j hF hdiff hQ
  have hf : ∀ j v w, levelFisherForm Q₁ g j z₀ v w =
      levelFisherForm Q₂ g j (F z₀) (fderiv ℝ F z₀ v) (fderiv ℝ F z₀ w) :=
    fun j v w => levelFisherForm_transfer Q₁ Q₂ F z₀ g j hF hpos hdiff hQ v w
  refine ⟨⟨fun j _ => hf j, fun j _ => hk j⟩, ?_, ?_⟩
  · intro j _ v hv v' _
    refine ⟨?_, ?_, (hf j v v').symm⟩
    · rw [hk] at hv
      exact hv
    · have h : v - v' ∈ levelKernel Q₁ g j z₀ ↔
          (fderiv ℝ F z₀ : E₁ →L[ℝ] E₂).toLinearMap (v - v') ∈ levelKernel Q₂ g j (F z₀) := by
        rw [hk j]
        exact Submodule.mem_comap
      rw [h]
      simp only [ContinuousLinearMap.coe_coe, map_sub]
  · intro E₃ _ _ Q₃ G hG hQ'
    have h1 : ∀ᶠ z in 𝓝 z₀, Q₂ (F z) = Q₃ (G (F z)) := hF.continuousAt.tendsto.eventually hQ'
    refine ⟨hQ.mp (h1.mono fun z h2 h3 => h3.trans h2), fun v => ?_⟩
    rw [fderiv_comp z₀ hG hF]
    rfl

end
end LTIntRelease.LTInt.Ch5
