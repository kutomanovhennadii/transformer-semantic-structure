/- Section H.4 (Restriction on exact coincidence of laws): Proposition 851. -/
import LTIntRelease.AppendixH.Section04.Lemmas

namespace LTIntRelease.LTInt.AppH
open Finset Ch6 MeasureTheory
noncomputable section

/-! ### Proposition 851. Preservation of separate roles after removal of the projection -/

/-- Proposition 851 (Preservation of separate roles after removal of the projection). The roles `u`, `v` are the
coordinates of a uniform pair of elements of the cyclic group of order `k`, and `s = u + v`. The first part states
that each role is independent of `s` and that the removal of the projection `P_H`, `H ⊆ L²₀(s)`, does not change a
key or a value that depends on one role. In the second part the parameters are the embeddings of the tokens, one row
of the projection of values and all other parameters `P` of the profile; `U` is a connected open domain that contains
a choice with embeddings along one axis `j` and a nonzero coefficient of this axis. For almost all parameters of `U`
the mean of the values of the first layer separates all pairs with distinct multisets of tokens. -/
theorem preservation_of_separate_roles :
    (∀ (k : ℕ) [NeZero k] (μ : ZMod k × ZMod k → ℝ), (∀ p, μ p = 1 / (k : ℝ) ^ 2) →
      (∀ a s, ∑ p : ZMod k × ZMod k, (if p.1 = a ∧ p.1 + p.2 = s then μ p else 0) =
        (∑ p : ZMod k × ZMod k, if p.1 = a then μ p else 0) *
          ∑ p : ZMod k × ZMod k, if p.1 + p.2 = s then μ p else 0) ∧
      (∀ b s, ∑ p : ZMod k × ZMod k, (if p.2 = b ∧ p.1 + p.2 = s then μ p else 0) =
        (∑ p : ZMod k × ZMod k, if p.2 = b then μ p else 0) *
          ∑ p : ZMod k × ZMod k, if p.1 + p.2 = s then μ p else 0) ∧
      ∀ {r : ℕ} (H : SemanticSpace μ (fun p : ZMod k × ZMod k => p.1 + p.2) r) {V : Type} [AddCommGroup V]
        [Module ℝ V] (g : ZMod k → V),
        (fun p : ZMod k × ZMod k => g p.1 - H.proj (fun p => g p.1) p) = (fun p => g p.1) ∧
        (fun p : ZMod k × ZMod k => g p.2 - H.proj (fun p => g p.2) p) = fun p => g p.2) ∧
    ∀ {A Ω P : Type} [Fintype A] [Fintype Ω] [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
      {d n : ℕ} [MeasurableSpace ((A → Fin d → ℝ) × (Fin d → ℝ) × P)]
      [BorelSpace ((A → Fin d → ℝ) × (Fin d → ℝ) × P)] (vol : Measure ((A → Fin d → ℝ) × (Fin d → ℝ) × P))
      [vol.IsAddHaarMeasure] (word : Ω → Fin n → A),
      (∀ p q, p ≠ q → (univ : Finset (Fin n)).val.map (word p) ≠ (univ : Finset (Fin n)).val.map (word q)) →
      ∀ {ε : ℝ}, 0 < ε → ∀ (γ : Fin d → ℝ) (U : Set ((A → Fin d → ℝ) × (Fin d → ℝ) × P)), IsOpen U →
      IsPreconnected U → ∀ (j : Fin d) (x : A → ℝ) (w : Fin d → ℝ) (ρ : P), γ j ≠ 0 → w j ≠ 0 →
      ((fun a => Pi.single j (x a) : A → Fin d → ℝ), w, ρ) ∈ U →
      vol (U ∩ {θ | ∃ p q, p ≠ q ∧ meanValue ε γ θ.1 θ.2.1 (word p) = meanValue ε γ θ.1 θ.2.1 (word q)}) = 0 := by
  constructor
  · intro k _ μ hμ
    have hk : (k : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne k
    have hs : ∀ s, ∑ p : ZMod k × ZMod k, (if p.1 + p.2 = s then μ p else 0) = 1 / k := by
      intro s
      simp only [hμ]
      rw [Fintype.sum_prod_type]
      show ∑ a : ZMod k, ∑ b : ZMod k, (if a + b = s then 1 / (k : ℝ) ^ 2 else 0) = _
      rw [sum_congr rfl fun a _ => sum_right (1 / (k : ℝ) ^ 2) a s, sum_const, card_univ, ZMod.card, nsmul_eq_mul]
      field_simp
      ring
    refine ⟨fun a s => ?_, fun b s => ?_, fun {_} H {V} _ _ g => ?_⟩
    · rw [hs]
      simp only [hμ]
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
      have h1 : ∀ a' : ZMod k, ∑ b : ZMod k, (if a' = a ∧ a' + b = s then 1 / (k : ℝ) ^ 2 else 0) =
          if a' = a then 1 / (k : ℝ) ^ 2 else 0 := by
        intro a'
        by_cases h : a' = a
        · simp only [h, true_and, if_true]
          exact sum_right _ a s
        · simp only [h, false_and, if_false, sum_const_zero]
      have h2 : ∀ a' : ZMod k, ∑ _b : ZMod k, (if a' = a then 1 / (k : ℝ) ^ 2 else 0) =
          if a' = a then 1 / (k : ℝ) else 0 := by
        intro a'
        rw [sum_const, card_univ, ZMod.card, nsmul_eq_mul]
        by_cases h : a' = a
        · rw [if_pos h, if_pos h]
          field_simp
          ring
        · rw [if_neg h, if_neg h, mul_zero]
      show ∑ a', ∑ b : ZMod k, (if a' = a ∧ a' + b = s then 1 / (k : ℝ) ^ 2 else 0) =
        (∑ a', ∑ _b : ZMod k, if a' = a then 1 / (k : ℝ) ^ 2 else 0) * (1 / (k : ℝ))
      rw [sum_congr rfl fun a' _ => h1 a', sum_congr rfl fun a' _ => h2 a', sum_ite_eq', sum_ite_eq',
        if_pos (mem_univ _), if_pos (mem_univ _)]
      field_simp
      try ring
    · rw [hs]
      simp only [hμ]
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type, sum_comm]
      have h1 : ∀ b' : ZMod k, ∑ a : ZMod k, (if b' = b ∧ a + b' = s then 1 / (k : ℝ) ^ 2 else 0) =
          if b' = b then 1 / (k : ℝ) ^ 2 else 0 := by
        intro b'
        by_cases h : b' = b
        · simp only [h, true_and, if_true]
          exact sum_left _ b s
        · simp only [h, false_and, if_false, sum_const_zero]
      show ∑ b', ∑ a : ZMod k, (if b' = b ∧ a + b' = s then 1 / (k : ℝ) ^ 2 else 0) =
        (∑ _a : ZMod k, ∑ b', if b' = b then 1 / (k : ℝ) ^ 2 else 0) * (1 / (k : ℝ))
      rw [sum_congr rfl fun b' _ => h1 b', sum_ite_eq', if_pos (mem_univ _), sum_const, card_univ, ZMod.card,
        nsmul_eq_mul]
      field_simp
      try ring
    · obtain ⟨h1, h2⟩ := role_projection hμ H g
      constructor
      · funext p
        rw [h1]
        exact sub_zero _
      · funext p
        rw [h2]
        exact sub_zero _
  · intro A Ω P _ _ _ _ _ d n _ _ vol _ word hword ε hε γ U hU hconn j x w ρ hγ hw hmem
    have h1 : U ∩ {θ | ∃ p q, p ≠ q ∧ meanValue ε γ θ.1 θ.2.1 (word p) = meanValue ε γ θ.1 θ.2.1 (word q)} ⊆
        ⋃ pq : {pq : Ω × Ω // pq.1 ≠ pq.2}, U ∩ {θ | meanValue ε γ θ.1 θ.2.1 (word pq.1.1) -
          meanValue ε γ θ.1 θ.2.1 (word pq.1.2) = 0} := by
      rintro θ ⟨hθ, p, q, hpq, h⟩
      exact Set.mem_iUnion.2 ⟨⟨(p, q), hpq⟩, hθ, sub_eq_zero.2 h⟩
    refine measure_mono_null h1 ((measure_iUnion_null_iff).2 fun pq => ?_)
    obtain ⟨θ₀, hθ₀, hne⟩ := exists_separating_parameter hε γ hU hγ hw hmem (hword _ _ pq.2)
    exact P05.pattern_analytic_minor_null vol U hU hconn
      (fun θ => meanValue ε γ θ.1 θ.2.1 (word pq.1.1) - meanValue ε γ θ.1 θ.2.1 (word pq.1.2))
      (fun θ _ => (meanValue_analytic hε γ (word pq.1.1) θ).sub (meanValue_analytic hε γ (word pq.1.2) θ)) θ₀ hθ₀ hne

end
end LTIntRelease.LTInt.AppH
