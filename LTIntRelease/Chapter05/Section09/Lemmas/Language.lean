/- Helper lemmas of Lemma 543: the conditional laws of the language and the loss on a pair of alternatives. -/
import LTIntRelease.Chapter05.Section09.Definitions

namespace LTIntRelease.LTInt.Ch5
open Finset P01R P04
noncomputable section

namespace TwoStep

theorem log_three_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)

/-! ### The loss on a pair -/

theorem ell_hasDerivAt (t : ℝ) : HasDerivAt ell
    (Real.exp (Real.log 3 * t) * Real.log 3 / (1 + Real.exp (Real.log 3 * t)) - 3 / 4 * Real.log 3) t := by
  have h1 : HasDerivAt (fun t : ℝ => Real.log 3 * t) (Real.log 3) t := by
    simpa using (hasDerivAt_id' t).const_mul (Real.log 3)
  have h2 := (h1.exp.const_add 1).log (by positivity)
  exact h2.sub (h1.const_mul (3 / 4))

theorem phi_hasDerivAt (t : ℝ) : HasDerivAt phi
    (Real.exp (Real.log 3 * t) * Real.log 3 / (1 + Real.exp (Real.log 3 * t)) - 3 / 4 * Real.log 3) t :=
  (ell_hasDerivAt t).sub_const _

theorem phi_convex : ConvexOn ℝ Set.univ phi := by
  refine Monotone.convexOn_univ_of_deriv (fun t => (phi_hasDerivAt t).differentiableAt) ?_
  intro s t hst
  rw [(phi_hasDerivAt s).deriv, (phi_hasDerivAt t).deriv]
  have hk := log_three_pos
  have h1 : Real.exp (Real.log 3 * s) ≤ Real.exp (Real.log 3 * t) :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hst hk.le)
  have h2 := Real.exp_pos (Real.log 3 * s)
  have h3 := Real.exp_pos (Real.log 3 * t)
  have h4 : Real.exp (Real.log 3 * s) * Real.log 3 / (1 + Real.exp (Real.log 3 * s)) ≤
      Real.exp (Real.log 3 * t) * Real.log 3 / (1 + Real.exp (Real.log 3 * t)) := by
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith [mul_le_mul_of_nonneg_right h1 hk.le]
  linarith

theorem phi_antitone : AntitoneOn phi (Set.Iic 1) := by
  refine antitoneOn_of_deriv_nonpos (convex_Iic 1)
    (fun t _ => (phi_hasDerivAt t).continuousAt.continuousWithinAt)
    (fun t _ => (phi_hasDerivAt t).differentiableAt.differentiableWithinAt) fun t ht => ?_
  rw [interior_Iic] at ht
  rw [(phi_hasDerivAt t).deriv]
  have hk := log_three_pos
  have h1 : Real.exp (Real.log 3 * t) ≤ 3 := by
    calc Real.exp (Real.log 3 * t) ≤ Real.exp (Real.log 3) :=
          Real.exp_le_exp.2 (mul_le_of_le_one_right hk.le (le_of_lt ht))
      _ = 3 := Real.exp_log (by norm_num)
  have h2 := Real.exp_pos (Real.log 3 * t)
  have h3 : Real.exp (Real.log 3 * t) * Real.log 3 / (1 + Real.exp (Real.log 3 * t)) ≤
      3 / 4 * Real.log 3 := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  linarith

theorem lt_of_phi_lt {a s : ℝ} (hs : s < 1) (h : phi a < phi s) : s < a := by
  by_contra hc
  push_neg at hc
  exact absurd (phi_antitone (Set.mem_Iic.2 (hc.trans hs.le)) (Set.mem_Iic.2 hs.le) hc) (not_le.2 h)

/-- The excess loss on a law supported on two alternatives with the probabilities `3/4` and `1/4`. -/
theorem pair_kl_pos {A : Type*} [Fintype A] (p q : A → ℝ) (a b : A) (hab : a ≠ b)
    (ha : p a = 3 / 4) (hb : p b = 1 / 4) (h0 : ∀ c, c ≠ a ∧ c ≠ b → p c = 0)
    (hq : ∀ c, 0 < q c) (hq1 : ∑ c, q c = 1) :
    phi ((Real.log (q a) - Real.log (q b)) / Real.log 3) ≤ finiteKL p q := by
  classical
  have hp1 : ∑ c, p c = 1 := by
    rw [Fintype.sum_eq_add a b hab h0, ha, hb]
    norm_num
  have h1 : finiteKL p q = 3 / 4 * (Real.log (3 / 4) - Real.log (q a)) +
      1 / 4 * (Real.log (1 / 4) - Real.log (q b)) := by
    rw [finiteKL_eq_log p q hq (by rw [hp1, hq1]),
      Fintype.sum_eq_add a b hab (fun c hc => by rw [h0 c hc, zero_mul]), ha, hb]
  have h2 : q a + q b ≤ 1 := by
    rw [← hq1, ← Finset.sum_pair hab]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun c _ _ => (hq c).le
  have hk := log_three_pos
  have h3 : Real.log 3 * ((Real.log (q a) - Real.log (q b)) / Real.log 3) =
      Real.log (q a) - Real.log (q b) := mul_div_cancel₀ _ hk.ne'
  have h4 : Real.log (1 + Real.exp (Real.log (q a) - Real.log (q b))) ≤ -Real.log (q b) := by
    rw [Real.exp_sub, Real.exp_log (hq a), Real.exp_log (hq b), ← Real.log_inv]
    refine Real.log_le_log (add_pos one_pos (div_pos (hq a) (hq b))) ?_
    rw [← div_self (hq b).ne', ← add_div, inv_eq_one_div]
    exact div_le_div_of_nonneg_right (by linarith) (hq b).le
  have h5 : ell 1 = Real.log 4 - 3 / 4 * Real.log 3 := by
    unfold ell
    rw [mul_one, Real.exp_log (by norm_num)]
    norm_num
  have h6 : Real.log (3 / 4) = Real.log 3 - Real.log 4 := Real.log_div (by norm_num) (by norm_num)
  have h7 : Real.log (1 / 4) = -Real.log 4 := by rw [one_div, Real.log_inv]
  rw [h1, h6, h7]
  unfold phi
  rw [h5]
  unfold ell
  rw [h3]
  linarith

theorem pair_kl {A : Type*} [Fintype A] (p q : A → ℝ) (a b : A) (hab : a ≠ b) (t : Bool)
    (ha : p a = pr t) (hb : p b = 1 - pr t) (h0 : ∀ c, c ≠ a ∧ c ≠ b → p c = 0)
    (hq : ∀ c, 0 < q c) (hq1 : ∑ c, q c = 1) :
    phi (sgn t * ((Real.log (q a) - Real.log (q b)) / Real.log 3)) ≤ finiteKL p q := by
  cases t
  · have h := pair_kl_pos p q b a hab.symm (by rw [hb]; norm_num [pr]) (by rw [ha]; norm_num [pr])
      (fun c hc => h0 c ⟨hc.2, hc.1⟩) hq hq1
    refine le_trans (le_of_eq ?_) h
    congr 1
    simp only [sgn, Bool.false_eq_true, if_false]
    ring
  · have h := pair_kl_pos p q a b hab (by rw [ha]; norm_num [pr]) (by rw [hb]; norm_num [pr]) h0 hq hq1
    refine le_trans (le_of_eq ?_) h
    congr 1
    simp only [sgn, if_true, one_mul]

/-! ### The conditional laws of the language -/

theorem cylP_eq (x : List Word) (c : Idx → Prop) [DecidablePred c] (h : ∀ ω, x <+: text ω ↔ c ω) :
    cylP weight text x = ∑ ω, if c ω then weight ω else 0 := by
  classical
  unfold cylP cyl
  rw [Finset.sum_filter]
  exact Finset.sum_congr rfl fun ω _ => if_congr (h ω) rfl rfl

theorem sum_idx (f : Idx → ℝ) : ∑ ω, f ω = ∑ s : Bool × Bool, (f (s, none) +
    (f (s, some (true, true)) + f (s, some (true, false)) + (f (s, some (false, true)) +
      f (s, some (false, false))))) := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Fintype.sum_option, Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]

theorem prefix_x₁ : ∀ (s : Bool × Bool) (ω : Idx), x₁ s <+: text ω ↔ ω.1 = s := by decide +kernel

theorem prefix_along : ∀ (s : Bool × Bool) (ω : Idx),
    x₁ s ++ [.along] <+: text ω ↔ ω.1 = s ∧ ω.2 ≠ none := by decide +kernel

theorem prefix_back : ∀ (s : Bool × Bool) (ω : Idx),
    x₁ s ++ [.back] <+: text ω ↔ ω.1 = s ∧ ω.2 = none := by decide +kernel

theorem prefix_other₁ : ∀ (s : Bool × Bool) (a : Word), a ≠ .along ∧ a ≠ .back →
    ∀ ω : Idx, x₁ s ++ [a] <+: text ω ↔ False := by decide +kernel

theorem prefix_x₂ : ∀ (s : (Bool × Bool) × Bool) (ω : Idx), x₂ s <+: text ω ↔
    ω.1 = s.1 ∧ (ω.2 = some (s.2, true) ∨ ω.2 = some (s.2, false)) := by decide +kernel

theorem prefix_and : ∀ (s : (Bool × Bool) × Bool) (ω : Idx), x₂ s ++ [.and] <+: text ω ↔
    ω.1 = s.1 ∧ ω.2 = some (s.2, true) := by decide +kernel

theorem prefix_eos : ∀ (s : (Bool × Bool) × Bool) (ω : Idx), x₂ s ++ [.eos] <+: text ω ↔
    ω.1 = s.1 ∧ ω.2 = some (s.2, false) := by decide +kernel

theorem prefix_other₂ : ∀ (s : (Bool × Bool) × Bool) (a : Word), a ≠ .and ∧ a ≠ .eos →
    ∀ ω : Idx, x₂ s ++ [a] <+: text ω ↔ False := by decide +kernel

theorem P_x₁ (s : Bool × Bool) : cylP weight text (x₁ s) = 1 / 4 := by
  rw [cylP_eq _ _ (prefix_x₁ s), sum_idx, Finset.sum_eq_single s]
  · simp only [if_true, weight, Bool.false_eq_true, if_false]
    ring
  · intro s' _ h
    simp only [if_neg h, add_zero]
  · exact fun h => absurd (Finset.mem_univ s) h

theorem P_along (s : Bool × Bool) :
    cylP weight text (x₁ s ++ [.along]) = 1 / 4 * pr (s.1 == s.2) := by
  rw [cylP_eq _ _ (prefix_along s), sum_idx, Finset.sum_eq_single s]
  · simp only [true_and, ne_eq, not_true_eq_false, reduceCtorEq, not_false_eq_true, if_true, if_false,
      weight, Bool.false_eq_true]
    ring
  · intro s' _ h
    simp only [h, false_and, if_false, add_zero]
  · exact fun h => absurd (Finset.mem_univ s) h

theorem P_back (s : Bool × Bool) :
    cylP weight text (x₁ s ++ [.back]) = 1 / 4 * (1 - pr (s.1 == s.2)) := by
  rw [cylP_eq _ _ (prefix_back s), sum_idx, Finset.sum_eq_single s]
  · simp only [true_and, reduceCtorEq, if_true, if_false, weight, add_zero]
  · intro s' _ h
    simp only [h, false_and, if_false, add_zero]
  · exact fun h => absurd (Finset.mem_univ s) h

theorem P_x₂ (s : (Bool × Bool) × Bool) :
    cylP weight text (x₂ s) = 1 / 4 * pr (s.1.1 == s.1.2) * (1 / 2) := by
  obtain ⟨s, w⟩ := s
  rw [cylP_eq _ _ (prefix_x₂ (s, w)), sum_idx, Finset.sum_eq_single s]
  · cases w <;> simp [weight] <;> ring
  · intro s' _ h
    simp only [h, false_and, if_false, add_zero]
  · exact fun h => absurd (Finset.mem_univ s) h

theorem P_and (s : (Bool × Bool) × Bool) : cylP weight text (x₂ s ++ [.and]) =
    1 / 4 * pr (s.1.1 == s.1.2) * (1 / 2) * pr ((s.1.1 == s.1.2) == s.2) := by
  obtain ⟨s, w⟩ := s
  rw [cylP_eq _ _ (prefix_and (s, w)), sum_idx, Finset.sum_eq_single s]
  · cases w <;> simp [weight]
  · intro s' _ h
    simp only [h, false_and, if_false, add_zero]
  · exact fun h => absurd (Finset.mem_univ s) h

theorem P_eos (s : (Bool × Bool) × Bool) : cylP weight text (x₂ s ++ [.eos]) =
    1 / 4 * pr (s.1.1 == s.1.2) * (1 / 2) * (1 - pr ((s.1.1 == s.1.2) == s.2)) := by
  obtain ⟨s, w⟩ := s
  rw [cylP_eq _ _ (prefix_eos (s, w)), sum_idx, Finset.sum_eq_single s]
  · cases w <;> simp [weight]
  · intro s' _ h
    simp only [h, false_and, if_false, add_zero]
  · exact fun h => absurd (Finset.mem_univ s) h

theorem P_zero (x : List Word) (h : ∀ ω : Idx, x <+: text ω ↔ False) : cylP weight text x = 0 := by
  rw [cylP_eq x (fun _ => False) h]
  simp

theorem pr_pos (b : Bool) : 0 < pr b := by cases b <;> norm_num [pr]

theorem quarter_le_pr (b : Bool) : 1 / 4 ≤ pr b := by cases b <;> norm_num [pr]

theorem χ_eq (s : Bool × Bool) : χ s = sgn (s.1 == s.2) := by
  obtain ⟨u, v⟩ := s
  cases u <;> cases v <;> norm_num [χ, sgn]

theorem τ_eq (s : (Bool × Bool) × Bool) : τ s = sgn ((s.1.1 == s.1.2) == s.2) := by
  obtain ⟨⟨u, v⟩, w⟩ := s
  cases u <;> cases v <;> cases w <;> norm_num [τ, χ, sgn]

section Laws
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {L : PredictionSetting Idx Word E}

theorem IsLanguage.P_eq (hL : IsLanguage L) (x : List Word) : L.P x = cylP weight text x := by
  unfold PredictionSetting.P
  rw [hL.μ, hL.Y]

theorem kl_x₁ (hL : IsLanguage L) {θ : E} (hθ : θ ∈ L.Θ) (s : Bool × Bool) :
    phi (χ s * Y₁ L θ s) ≤ finiteKL (L.p (x₁ s)) (L.q θ (x₁ s)) := by
  rw [χ_eq]
  refine pair_kl _ _ _ _ (by decide) _ ?_ ?_ ?_ (L.q_pos θ hθ _) (L.q_sum θ hθ _)
  · unfold PredictionSetting.p
    rw [hL.P_eq, hL.P_eq, P_along, P_x₁]
    ring
  · unfold PredictionSetting.p
    rw [hL.P_eq, hL.P_eq, P_back, P_x₁]
    ring
  · intro c hc
    unfold PredictionSetting.p
    rw [hL.P_eq, P_zero _ (prefix_other₁ s c hc), zero_div]

theorem kl_x₂ (hL : IsLanguage L) {θ : E} (hθ : θ ∈ L.Θ) (s : (Bool × Bool) × Bool) :
    phi (τ s * Y₂ L θ s) ≤ finiteKL (L.p (x₂ s)) (L.q θ (x₂ s)) := by
  have h := pr_pos (s.1.1 == s.1.2)
  rw [τ_eq]
  refine pair_kl _ _ _ _ (by decide) _ ?_ ?_ ?_ (L.q_pos θ hθ _) (L.q_sum θ hθ _)
  · unfold PredictionSetting.p
    rw [hL.P_eq, hL.P_eq, P_and, P_x₂]
    exact mul_div_cancel_left₀ _ (by positivity)
  · unfold PredictionSetting.p
    rw [hL.P_eq, hL.P_eq, P_eos, P_x₂]
    exact mul_div_cancel_left₀ _ (by positivity)
  · intro c hc
    unfold PredictionSetting.p
    rw [hL.P_eq, P_zero _ (prefix_other₂ s c hc), zero_div]

theorem kl_nonneg (L : PredictionSetting Idx Word E) {θ : E} (hθ : θ ∈ L.Θ) {x : List Word}
    (hx : x ∈ L.Ξ) : 0 ≤ finiteKL (L.p x) (L.q θ x) :=
  (mul_nonneg zero_le_two (sq_nonneg _)).trans (finite_pinsker _ _
    (fun a => div_nonneg (cylP_nonneg L.Y L.μ_nonneg _) (cylP_nonneg L.Y L.μ_nonneg _))
    (L.q_pos θ hθ x) (risk_p_sum L hx) (L.q_sum θ hθ x))

/-- The mean of `φ` over equiprobable probes is at least `φ` of the mean. -/
theorem phi_mean_le {ι : Type*} [Fintype ι] (n : ℝ) (hn : (Fintype.card ι : ℝ) = n) (h0 : 0 < n)
    (y : ι → ℝ) : phi ((∑ i, y i) / n) ≤ (∑ i, phi (y i)) / n := by
  have h := phi_convex.map_sum_le (t := Finset.univ) (w := fun _ : ι => n⁻¹) (p := y)
    (fun _ _ => (inv_pos.2 h0).le)
    (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hn, mul_inv_cancel₀ h0.ne'])
    (fun _ _ => Set.mem_univ _)
  simp only [smul_eq_mul, ← Finset.mul_sum] at h
  rw [div_eq_inv_mul, div_eq_inv_mul]
  exact h

theorem probes_injective : ∀ a b : (Bool × Bool) ⊕ ((Bool × Bool) × Bool),
    Sum.elim x₁ x₂ a = Sum.elim x₁ x₂ b → a = b := by decide +kernel

theorem eos_not_mem : ∀ a : (Bool × Bool) ⊕ ((Bool × Bool) × Bool),
    Word.eos ∉ Sum.elim x₁ x₂ a := by decide +kernel

theorem excess_ge (hL : IsLanguage L) {θ : E} (hθ : θ ∈ L.Θ) :
    Δ₁ L θ + Δ₂ L θ / 4 ≤ L.excess θ := by
  classical
  have hP : ∀ a, 0 < L.P (Sum.elim x₁ x₂ a) := by
    rintro (s | s)
    · show 0 < L.P (x₁ s)
      rw [hL.P_eq, P_x₁]
      norm_num
    · show 0 < L.P (x₂ s)
      rw [hL.P_eq, P_x₂]
      have := pr_pos (s.1.1 == s.1.2)
      positivity
  have hmem : ∀ a, Sum.elim x₁ x₂ a ∈ L.Ξ := fun a =>
    (risk_mem_Xi L _).2 ⟨hP a, by rw [hL.eos]; exact eos_not_mem a⟩
  have h1 : ∑ a, L.P (Sum.elim x₁ x₂ a) *
      finiteKL (L.p (Sum.elim x₁ x₂ a)) (L.q θ (Sum.elim x₁ x₂ a)) ≤ L.excess θ := by
    rw [risk_excess_eq L θ hθ,
      ← Finset.sum_image (s := Finset.univ) (g := Sum.elim x₁ x₂)
        (f := fun x => L.P x * finiteKL (L.p x) (L.q θ x)) (fun a _ b _ h => probes_injective a b h)]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun x hx _ =>
      mul_nonneg ((risk_mem_Xi L x).1 hx).1.le (kl_nonneg L hθ hx)
    intro x hx
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.1 hx
    exact hmem a
  refine le_trans ?_ h1
  rw [Fintype.sum_sum_type]
  unfold Δ₁ Δ₂
  rw [div_div]
  refine add_le_add ?_ ?_
  · rw [Finset.sum_div]
    refine Finset.sum_le_sum fun s _ => le_of_eq ?_
    show _ = L.P (x₁ s) * finiteKL (L.p (x₁ s)) (L.q θ (x₁ s))
    rw [hL.P_eq, P_x₁]
    ring
  · rw [Finset.sum_div]
    refine Finset.sum_le_sum fun s _ => ?_
    show _ ≤ L.P (x₂ s) * finiteKL (L.p (x₂ s)) (L.q θ (x₂ s))
    rw [hL.P_eq, P_x₂]
    have h2 : 0 ≤ finiteKL (L.p (x₂ s)) (L.q θ (x₂ s)) := kl_nonneg L hθ (hmem (Sum.inr s))
    have h3 := quarter_le_pr (s.1.1 == s.1.2)
    nlinarith

end Laws

end TwoStep

end
end LTIntRelease.LTInt.Ch5
