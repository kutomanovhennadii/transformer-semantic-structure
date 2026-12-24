/- Section G.5 (Two Finite Examples and Their Scope): the ports of the table language and helper lemmas. -/
import LTIntRelease.Chapter06.Core.LegacyIndexActualQuery
import LTIntRelease.Chapter06.Core.LegacyAdaptiveQueries
import LTIntRelease.Chapter06.Core.LegacyAddressInformation
import LTIntRelease.Chapter06.Core.LegacyDenseSuffixPorts
import LTIntRelease.Chapter06.Core.LegacyTreeAlmostSureSelection
import LTIntRelease.Chapter06.Core.LegacyTreeCommonGridModels
import LTIntRelease.Chapter06.Core.LegacyTreeJointNLLGrid

namespace LTIntRelease.LTInt.AppG
open Finset P05 P01R
noncomputable section

/-! ### Definition 838. Language of the Table

The table `B` is `P05.IndexBits n = Fin n → Fin n → Bool`, `n * n` independent equiprobable bits with the mass
`P05.indexTableMass n`. The text with its start and end symbols is `P05.indexFullStream B u v b`, the joint law of the
table, of the two roles `u`, `v` and of the response `b`, which equals `B u v` with probability `3/4`, is
`P05.indexWorldMass n`. The mean excess risk of the last response is `P05.indexFinalRisk n hn z`, the difference of the
logits of the two possible responses is `P05.indexLogitContrast`. -/

/-- The binary entropy `h₂` in bits. -/
def entropyBits (e : ℝ) : ℝ := binaryEntropyNats e / Real.log 2

/-- The response depends on only one role of the pair or is constant. -/
def OneRole {n : ℕ} {Z : Type*} (f : Fin n × Fin n → Z) : Prop :=
  (∃ y, ∀ x, f x = y) ∨ (∃ g : Fin n → Z, ∀ x, f x = g x.1) ∨ ∃ g : Fin n → Z, ∀ x, f x = g x.2

/-- The covering codes of the ports and the stability of the recovery. `H x a` are the logits of the last response
recovered from the responses `a` of the ports; the code of the port `j` for one argument has `cap j` values and costs
`cost j` bits; within the bounds `R j` two responses with one code differ by at most `2 * eps j`, and such a difference
in all ports changes the logarithm of the ratio of the two probabilities by less than `γ`. An exact code is the case
`eps j = 0`. -/
structure PortCode {n J : ℕ} {Y : Fin J → Type*} [∀ j, NormedAddCommGroup (Y j)]
    (H : (Fin n × Fin n) → (∀ j, Y j) → IndexFullToken n → ℝ) (γ : ℝ) where
  R : Fin J → ℝ
  eps : Fin J → ℝ
  cap : Fin J → ℕ
  quant : ∀ j, Y j → Fin (cap j)
  cost : Fin J → ℝ
  cap_pos : ∀ j, 0 < cap j
  cap_le : ∀ j, Real.log (cap j : ℝ) ≤ cost j * Real.log 2
  cover : ∀ j a b, ‖a‖ ≤ R j → ‖b‖ ≤ R j → quant j a = quant j b → dist a b ≤ 2 * eps j
  stable : ∀ x (a b : ∀ j, Y j), (∀ j, ‖a j‖ ≤ R j) → (∀ j, ‖b j‖ ≤ R j) → (∀ j, dist (a j) (b j) ≤ 2 * eps j) →
    |indexLogitContrast (H x a) - indexLogitContrast (H x b)| < γ

theorem fin_three (r : Fin 3) : r = 0 ∨ r = 1 ∨ r = 2 := by
  revert r
  decide

theorem oneRole_iff {n J : ℕ} {Ω : Type*} {Y : Fin J → Type*} (u₀ : Fin n) (S : ∀ j, Ω → Fin n × Fin n → Y j)
    (j : Fin J) (w : Ω) : OneRole (S j w) ↔ ∃ r : Fin 3, roleSep u₀ S j w r := by
  constructor
  · rintro (⟨y, h⟩ | ⟨g, h⟩ | ⟨g, h⟩)
    · exact ⟨0, fun x => by rw [h, h]⟩
    · exact ⟨1, fun x => by rw [h, h]; simp [roleAddress, roleIndex]⟩
    · exact ⟨2, fun x => by rw [h, h]; simp [roleAddress, roleIndex]⟩
  · rintro ⟨r, hr⟩
    rcases fin_three r with rfl | rfl | rfl
    · exact Or.inl ⟨S j w (u₀, u₀), fun x => (hr x).trans (by simp [roleAddress])⟩
    · exact Or.inr (Or.inl ⟨fun u => S j w (u, u₀), fun x => (hr x).trans (by simp [roleAddress, roleIndex])⟩)
    · exact Or.inr (Or.inr ⟨fun u => S j w (u₀, u), fun x => (hr x).trans (by simp [roleAddress, roleIndex])⟩)

theorem OneRole.comp {n : ℕ} {Q Z : Type*} {q : Fin n × Fin n → Q} (h : OneRole q) (r : Q → Z) :
    OneRole fun x => r (q x) := by
  rcases h with ⟨y, h⟩ | ⟨g, h⟩ | ⟨g, h⟩
  · exact Or.inl ⟨r y, fun x => congrArg r (h x)⟩
  · exact Or.inr (Or.inl ⟨fun u => r (g u), fun x => congrArg r (h x)⟩)
  · exact Or.inr (Or.inr ⟨fun u => r (g u), fun x => congrArg r (h x)⟩)

theorem log_two_pos : 0 < Real.log 2 := Real.log_pos one_lt_two

theorem cost_nonneg {cap : ℕ} (h : 0 < cap) {c : ℝ} (hc : Real.log (cap : ℝ) ≤ c * Real.log 2) : 0 ≤ c := by
  have h1 : 0 ≤ Real.log (cap : ℝ) := Real.log_nonneg (by exact_mod_cast h)
  exact nonneg_of_mul_nonneg_left (h1.trans hc) log_two_pos

theorem portBudget_eq (n J : ℕ) (c : Fin J → ℝ) :
    indexPortBudget n J c = (J : ℝ) * (Real.log 3 / Real.log 2) + n * ∑ j, c j := by
  unfold indexPortBudget
  rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_sum]

/-- The inversion of `h₂` on `[0, 1/2]` in a lower bound of a risk. -/
theorem price_threshold {m C d Δ : ℝ} (hm : 0 < m) (hC : 0 ≤ C) (hCm : C ≤ m) (hd : 0 < d) (hΔ : 0 ≤ Δ)
    (hinfo : Δ / d ≤ 1 / 2 → m * (1 - binaryEntropyNats (Δ / d) / Real.log 2) ≤ C) :
    (∃! r, r ∈ Set.Icc (0 : ℝ) (1 / 2) ∧ entropyBits r = 1 - C / m) ∧
      ∀ r ∈ Set.Icc (0 : ℝ) (1 / 2), entropyBits r = 1 - C / m → d * r ≤ Δ := by
  have e : ∀ r, entropyBits r = 1 - C / m ↔ binaryEntropyNats r = (1 - C / m) * Real.log 2 :=
    fun r => div_eq_iff log_two_pos.ne'
  constructor
  · simp only [e]
    exact index_inverse_entropy_exists_unique m C hm ⟨hC, hCm⟩
  · intro r hr h
    exact T95_risk_threshold m C d Δ r hm hd hr hΔ ((e r).1 h) hinfo

theorem binaryEntropy_symm (e : ℝ) : binaryEntropyNats (1 - e) = binaryEntropyNats e := by
  unfold binaryEntropyNats
  rw [sub_sub_cancel, add_comm]

theorem prb_not {Ω : Type*} [Fintype Ω] (μ : Ω → ℝ) (h1 : ∑ w, μ w = 1) (X : Ω → Bool) :
    prb μ (fun w => !X w) true = 1 - prb μ X true := by
  have h2 := sum_prb μ X
  rw [Fintype.sum_bool, h1] at h2
  have h3 : prb μ (fun w => !X w) true = prb μ X false := by
    unfold prb
    refine sum_congr (filter_congr fun w _ => ?_) fun _ _ => rfl
    show (!X w) = true ↔ X w = false
    cases X w <;> decide
  rw [h3]
  linarith

theorem excess_split {X : Type*} [Fintype X] (P A Q : X → ℝ) :
    ∑ x, P x * A x - ∑ x, P x * treeExactNLL P x =
      treeTextKL P Q + ∑ x, P x * (A x - treeExactNLL Q x) := by
  unfold treeTextKL treeExactNLL
  rw [← sum_sub_distrib, ← sum_add_distrib]
  exact sum_congr rfl fun x _ => by ring

/-- The full negative log-probability of the text of the table under the actual two-block model: the sum over all
predicted positions, including the end of the text. -/
def twoBlockNLL (n : ℕ) (hn : 0 < n) (η : ℝ) : ℝ :=
  ∑ i : Fin (indexPredictionCount n), ∑ w : IndexLawWorld n, indexWorldMass n w *
    (-Real.log (LTIntRelease.LTabs.A04.soft univ
      (LTIntRelease.Literature.ModernCausal.DenseDecoder.logits (indexWitnessModel n hn η)
        (indexFullStream w.1 w.2.1 w.2.2.1 w.2.2.2) i.val) (indexNextAt i.val w)))

theorem twoBlockNLL_excess (n : ℕ) (hn : 0 < n) {η : ℝ} (hη : 0 < η) :
    twoBlockNLL n hn η - indexBayesNLL n < η := by
  have h := (index_actual_two_block_nll_witness n hn η hη).2
  refine lt_of_eq_of_lt (congrArg (fun t => t - indexBayesNLL n) ?_) h
  unfold twoBlockNLL indexObservedNLL
  refine sum_congr rfl fun i _ => sum_congr rfl fun w _ => ?_
  have h1 : LTIntRelease.Literature.ModernCausal.DenseDecoder.logits (indexWitnessModel n hn η)
      (indexFullStream w.1 w.2.1 w.2.2.1 w.2.2.2) i.val =
      actualScheduledLogit n hn w.1 w.2.1 w.2.2.1 w.2.2.2 (indexConcretePlan n η).marker (indexConcretePlan n η).joint
        1 (indexConcretePlan n η).scale (indexConcretePlan n η).suppress (by norm_num) i.val :=
    funext fun t => index_model_logits_exact hn w.1 w.2.1 w.2.2.1 w.2.2.2 _ _ _ _ _ _ i.val i.isLt t
  rw [h1]

end
end LTIntRelease.LTInt.AppG
