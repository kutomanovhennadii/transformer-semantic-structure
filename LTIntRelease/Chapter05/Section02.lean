/- Chapter 5, Section 5.2 of the paper: "Recognition of the hierarchy of nested semantic patterns".
Definition 454 (`languageLaw`, `modelLaw`, `languageVariant`, `modelVariant`).
Lemma 455: `refinement_of_model_distribution`.
Theorem 456: `recognition_hierarchy`.
KNOWN numbers: none. -/
import LTIntRelease.Chapter05.Section02.Lemmas

namespace LTIntRelease.LTInt.Ch5
open Finset P01R P04
noncomputable section
universe u v

/-! ### Definition 454. Model distribution and its variants -/

/- Definition 454: `SemanticHierarchy`, `Unit`, `unit`, `Terminal`, `languageLaw`, `modelLaw`,
`interpretationAt`, `languageVariant`, `modelVariant`, `nextGivenVariant` in
`Section02/Definitions.lean`. -/

section Statements
variable {Ω : Type u} [Fintype Ω] {A : Type u} [Fintype A] [DecidableEq A]
  {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! Helper lemmas of Lemma 455 and Theorem 456. -/

variable (L : PredictionSetting Ω A E)

/-- Lemma 455. Refinement of the model distribution. Item 1 is proved for every prefix `x`
(in particular for `x ∈ Ξ`). In items 2 and 3 the unfinished string `xa` of positive language
probability is `x ++ [a] ∈ Ξ`; the denominator in item 2 is the probability that the generated
continuation begins with `a`. Item 3 states the rule of conditional restriction with normalization
for the variants of the model, and their consistency with the truncation of the hierarchy,
`⊥ ↦ ⊥`. -/
theorem refinement_of_model_distribution (L : PredictionSetting Ω A E) (U : SemanticHierarchy Ω)
    {θ : E} (hθ : θ ∈ L.Θ) :
    -- 1.
    (∀ x : List A, ∑ w, L.modelLaw θ x w = 1) ∧
    -- 2.
    (∀ (x : List A) (a : A), x ++ [a] ∈ L.Ξ → ∀ w : L.Terminal (x ++ [a]),
      ∃ w' : L.Terminal x, w'.1 = a :: w.1 ∧
        L.modelLaw θ (x ++ [a]) w = L.modelLaw θ x w' /
          ∑ v ∈ univ.filter (fun v : L.Terminal x => v.1.head? = some a), L.modelLaw θ x v) ∧
    -- 3.
    ((∀ (k : ℕ) (x : List A) (a : A), x ++ [a] ∈ L.Ξ → ∀ τ : Option (U.Unit k),
      L.modelVariant U θ k (x ++ [a]) τ =
        L.modelVariant U θ k x τ * L.nextGivenVariant U θ k x a τ /
          ∑ τ' ∈ univ.filter (fun τ' => L.modelVariant U θ k x τ' ≠ 0),
            L.modelVariant U θ k x τ' * L.nextGivenVariant U θ k x a τ') ∧
    (∀ (k : ℕ) (x : List A) (τ : Option (U.Unit k)),
      L.modelVariant U θ k x τ =
        ∑ τ' ∈ univ.filter (fun τ' : Option (U.Unit (k + 1)) =>
          Option.map (ladderTruncate k) τ' = τ), L.modelVariant U θ (k + 1) x τ')) ∧
    -- 4.
    (∀ x ∈ L.Ξ, ∀ (k : ℕ) (a : A), L.q θ x a =
      ∑ τ ∈ univ.filter (fun τ => L.modelVariant U θ k x τ ≠ 0),
        L.modelVariant U θ k x τ * L.nextGivenVariant U θ k x a τ) := by
  refine ⟨fun x => (recog_model_laws L hθ x).2, ?_, ⟨?_, ?_⟩, ?_⟩
  · intro x a hxa w
    have hx := recog_Xi_of_append L hxa
    refine ⟨⟨a :: w.1, recog_cons_terminal L hx a w⟩, rfl, ?_⟩
    rw [recog_filter_sum L hθ hx a, recog_model_cons L θ hx a w]
    exact (mul_div_cancel_left₀ _ (L.q_pos θ hθ x a).ne').symm
  · intro k x a hxa τ
    have hx := recog_Xi_of_append L hxa
    have hq := L.q_pos θ hθ x a
    rw [recog_mixture L U hθ hx k a, recog_variant_mul_next L U hθ k x a τ,
      ← recog_variant_cons L U hθ hx k a τ]
    field_simp
  · intro k x τ
    unfold PredictionSetting.modelVariant interpreted
    symm
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [← Finset.mul_sum]
    congr 1
    exact (recog_interp_map L.μ L.Y (U.unit (k + 1)) (ladderTruncate k) (x ++ w.1) τ).symm
  · intro x hx k a
    exact (recog_mixture L U hθ hx k a).symm

/-- Theorem 456. Recognition hierarchy. `Δ_x(θ)` is `excessOver θ x`, `P_x` is `languageLaw x`,
`Q_θ^x` is `modelLaw θ x`, `r_x^{θ,k}` and `r_x^k` are `modelVariant` and `languageVariant`,
`KL` is `finiteKL`. Items 1-3 are stated for every `x ∈ Ξ`, so that item 4 ("at each of these
prefixes the estimates of Items 1-3 hold, and the variants are refined by Lemma 455") is the
instance of items 1-3 at the prefixes of the chain and Lemma 455. In item 3 the threshold is
`τ₀ ≥ 0` (a distance). -/
theorem recognition_hierarchy (L : PredictionSetting Ω A E) (U : SemanticHierarchy Ω)
    {θ : E} (hθ : θ ∈ L.Θ) :
    (∀ x ∈ L.Ξ,
      -- 1.
      (finiteKL (L.languageLaw x) (L.modelLaw θ x) = L.excessOver θ x / L.P x ∧
        totalVariation (L.languageLaw x) (L.modelLaw θ x) ≤
          Real.sqrt (L.excessOver θ x / (2 * L.P x)) ∧
        ∀ k, totalVariation (L.modelVariant U θ k x) (L.languageVariant U k x) ≤
          Real.sqrt (L.excessOver θ x / (2 * L.P x))) ∧
      -- 2.
      (∀ (k : ℕ) (τ : Option (U.Unit k)) (ε : ℝ), 1 - ε ≤ L.languageVariant U k x τ →
        1 - ε - Real.sqrt (L.excessOver θ x / (2 * L.P x)) ≤ L.modelVariant U θ k x τ) ∧
      -- 3.
      (∀ τ₀ : ℝ, 0 ≤ τ₀ →
        (∃ k, τ₀ ≤ totalVariation (L.modelVariant U θ k x) (L.languageVariant U k x)) →
          2 * L.P x * τ₀ ^ 2 ≤ L.excessOver θ x)) ∧
    -- 4.
    (∀ (n : ℕ) (xs : Fin n → List A), (∀ i, xs i ∈ L.Ξ) → (∀ i j, i ≤ j → xs i <+: xs j) →
      ∀ i j, i ≤ j → L.P (xs j) ≤ L.P (xs i) ∧ L.excessOver θ (xs j) ≤ L.excessOver θ (xs i)) := by
  refine ⟨fun x hx => ?_, ?_⟩
  · obtain ⟨hpos, _⟩ := (risk_mem_Xi L x).mp hx
    have hP : 0 < L.P x := hpos
    obtain ⟨b1, b2, b3⟩ := recog_bounds L U hθ hx
    have hm : ∑ w, L.languageLaw x w = ∑ w, L.modelLaw θ x w := by
      rw [(recog_language_laws L hθ hP).2, (recog_model_laws L hθ x).2]
    have hd : ∀ (k : ℕ) (τ : Option (U.Unit k)),
        |L.languageVariant U k x τ - L.modelVariant U θ k x τ| ≤
          totalVariation (L.modelVariant U θ k x) (L.languageVariant U k x) := fun k τ =>
      (interpreted_class_diff (L.interpretationAt U k x) (L.languageLaw x) (L.modelLaw θ x) hm
        (fun w => interpretation_normalized L.μ L.Y (U.unit k) (x ++ w.1)) τ).trans
        (recog_TV_comm _ _).le
    refine ⟨⟨b1, b2, fun k => (b3 k).2⟩, ?_, ?_⟩
    · intro k τ ε h
      have h1 := (abs_le.mp (hd k τ)).2
      have h2 := (b3 k).2
      linarith
    · rintro τ₀ h0 ⟨k, hk⟩
      have h1 := (b3 k).1
      have h2 : τ₀ ^ 2 ≤ (totalVariation (L.modelVariant U θ k x) (L.languageVariant U k x)) ^ 2 :=
        pow_le_pow_left₀ h0 hk 2
      exact le_trans (mul_le_mul_of_nonneg_left h2 (by linarith)) h1
  · intro n xs hxs hch i j hij
    obtain ⟨c, hc⟩ := hch i j hij
    refine ⟨?_, ?_⟩
    · show P01R.cylP L.μ L.Y (xs j) ≤ P01R.cylP L.μ L.Y (xs i)
      rw [← hc]
      exact P01R.cylP_mono L.Y L.μ_nonneg _ _
    · unfold PredictionSetting.excessOver
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun x' hx' => ?_)
        (fun x' _ _ => recog_term_nonneg L hθ x')
      simp only [Finset.mem_filter] at hx' ⊢
      exact ⟨hx'.1, (hch i j hij).trans hx'.2⟩

end Statements
end
end LTIntRelease.LTInt.Ch5
