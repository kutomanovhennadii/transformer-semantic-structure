/- Section G.2 (Transfer of the Strict Price Estimate): Lemma 819. -/
import LTIntRelease.Chapter06.Core.LegacyFiniteResourceChain

namespace LTIntRelease.LTInt.AppG
open Filter Set P05
noncomputable section

/-! ### Lemma 819. Finite chain of operators -/

/-- The composition of the first `j` steps of a chain of operators. -/
def chainMap {V : ℕ → Type} (F : ∀ j, V j → V (j + 1)) : ∀ j, V 0 → V j
  | 0 => id
  | j + 1 => F j ∘ chainMap F j

/-- Lemma 819 (Finite chain of operators). At the step `j < N` the operators `F n j` and their derivatives converge as
`n → ∞` to `G j` and its derivative uniformly on the compact set `S j` (`ResourceTail`: this convergence, the
differentiability of the late operators and the continuous differentiability of the limit). The set `S (j + 1)`
contains a neighborhood of radius `ρ j > 0` of the image `G j (S j)`. Then from a common index on all compositions are
defined on `S 0`, that is, their values stay in the sets `S j`, and the full compositions converge on `S 0` together
with the first derivatives. -/
theorem finite_chain_of_operators {V : ℕ → Type} [∀ j, NormedAddCommGroup (V j)] [∀ j, NormedSpace ℝ (V j)] {N : ℕ}
    (hN : 0 < N) (F : ℕ → ∀ j, V j → V (j + 1)) (G : ∀ j, V j → V (j + 1)) (S : ∀ j, Set (V j))
    (hS : ∀ j < N, IsCompact (S j)) (h : ∀ j < N, ResourceTail (S j) (fun n => F n j) (G j)) (ρ : ℕ → ℝ)
    (hρ : ∀ j, j + 1 < N → 0 < ρ j ∧ ∀ x ∈ S j, Metric.ball (G j x) (ρ j) ⊆ S (j + 1)) :
    (∃ n₀, ∀ n ≥ n₀, ∀ j < N, MapsTo (chainMap (F n) j) (S 0) (S j)) ∧
      resourceUniformC1On (S 0) (fun n => chainMap (F n) N) (chainMap G N) := by
  have key : ∀ k, k < N → (∀ᶠ n in atTop, ∀ j ≤ k, MapsTo (chainMap (F n) j) (S 0) (S j)) ∧
      MapsTo (chainMap G k) (S 0) (S k) ∧
      ResourceTail (S 0) (fun n => chainMap (F n) (k + 1)) (chainMap G (k + 1)) := by
    intro k
    induction k with
    | zero =>
      intro hk
      refine ⟨Eventually.of_forall fun n j hj => ?_, fun x hx => hx, h 0 hk⟩
      obtain rfl := Nat.le_zero.1 hj
      exact fun x hx => hx
    | succ k ih =>
      intro hk
      obtain ⟨h1, h2, h3⟩ := ih (Nat.lt_of_succ_lt hk)
      obtain ⟨hr, hb⟩ := hρ k hk
      have h4 := resource_mixed_image h3.close hr fun x hx => hb _ (h2 hx)
      refine ⟨?_, h4.1, resource_chain_step (hS 0 hN) (hS (k + 1) hk) h3 (h (k + 1) hk) h4⟩
      filter_upwards [h1, h4.2] with n hn hn' j hj
      rcases Nat.le_succ_iff.1 hj with hj | rfl
      · exact hn j hj
      · exact hn'
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, by omega⟩
  obtain ⟨h1, -, h3⟩ := key m (Nat.lt_succ_self m)
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 h1
  exact ⟨⟨n₀, fun n hn j hj => hn₀ n hn j (Nat.lt_succ_iff.1 hj)⟩, h3.close⟩

end
end LTIntRelease.LTInt.AppG
