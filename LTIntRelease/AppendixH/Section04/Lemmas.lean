/- Section H.4 (Restriction on exact coincidence of laws): the mean of the values of the first layer and the helper
lemmas of Proposition 851. -/
import LTIntRelease.Chapter01.Section02.Definitions
import LTIntRelease.Chapter06.Section04.Definitions
import LTIntRelease.Chapter06.Core.LegacyAnalyticNull

namespace LTIntRelease.LTInt.AppH
open Finset Filter Ch1 Ch6
open scoped Topology
noncomputable section

/-! ### Two independent uniform roles -/

section Roles
variable {k : ℕ} [NeZero k]

theorem sum_right (m : ℝ) (a s : ZMod k) : ∑ b : ZMod k, (if a + b = s then m else 0) = m := by
  have h : ∀ b : ZMod k, (a + b = s) ↔ b = s - a := fun b => ⟨fun h => by rw [← h]; ring, fun h => by rw [h]; ring⟩
  simp only [h]
  rw [sum_ite_eq', if_pos (mem_univ _)]

theorem sum_left (m : ℝ) (b s : ZMod k) : ∑ a : ZMod k, (if a + b = s then m else 0) = m := by
  have h : ∀ a : ZMod k, (a + b = s) ↔ b + a = s := fun a => by rw [add_comm]
  simp only [h]
  exact sum_right m b s

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- The projection onto functions of the sum annihilates every function of one role. -/
theorem role_projection {μ : ZMod k × ZMod k → ℝ} (hμ : ∀ p, μ p = 1 / (k : ℝ) ^ 2) {r : ℕ}
    (H : SemanticSpace μ (fun p : ZMod k × ZMod k => p.1 + p.2) r) (g : ZMod k → V) :
    H.proj (fun p => g p.1) = 0 ∧ H.proj (fun p => g p.2) = 0 := by
  have hk : (k : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne k
  -- the sum of a direction over all values of the sum is zero
  have hzero : ∀ j, ∑ s : ZMod k, H.h j (s, 0) = 0 := by
    intro j
    have h1 := H.centered j
    have h2 : ∀ p : ZMod k × ZMod k, μ p * H.h j p = 1 / (k : ℝ) ^ 2 * H.h j (p.1 + p.2, 0) := fun p => by
      rw [hμ, H.semantic j p (p.1 + p.2, 0) (by simp)]
    rw [sum_congr rfl fun p _ => h2 p, ← mul_sum, Fintype.sum_prod_type] at h1
    have h3 : ∀ a : ZMod k, ∑ b : ZMod k, H.h j (a + b, 0) = ∑ s : ZMod k, H.h j (s, 0) := fun a =>
      Fintype.sum_equiv (Equiv.addLeft a) _ _ fun b => rfl
    simp only [h3] at h1
    rw [sum_const, card_univ, ZMod.card, nsmul_eq_mul] at h1
    have h4 : (1 / (k : ℝ) ^ 2) * k ≠ 0 := mul_ne_zero (one_div_ne_zero (pow_ne_zero 2 hk)) hk
    rw [← mul_assoc] at h1
    exact (mul_eq_zero.1 h1).resolve_left h4
  have hcoef : ∀ j, ∀ a b : ZMod k, μ (a, b) * H.h j (a, b) = 1 / (k : ℝ) ^ 2 * H.h j (a + b, 0) := fun j a b => by
    rw [hμ, H.semantic j (a, b) (a + b, 0) (by simp)]
  constructor
  · funext x
    refine sum_eq_zero fun j _ => ?_
    have h1 : ∑ y : ZMod k × ZMod k, (μ y * H.h j y) • g y.1 = 0 := by
      rw [Fintype.sum_prod_type]
      refine sum_eq_zero fun a _ => ?_
      show ∑ b, (μ (a, b) * H.h j (a, b)) • g a = 0
      rw [← sum_smul, sum_congr rfl fun b _ => hcoef j a b, ← mul_sum,
        Fintype.sum_equiv (Equiv.addLeft a) (fun b => H.h j (a + b, 0)) (fun s => H.h j (s, 0)) fun b => rfl, hzero j,
        mul_zero, zero_smul]
    show H.h j x • ∑ y : ZMod k × ZMod k, (μ y * H.h j y) • g y.1 = 0
    rw [h1, smul_zero]
  · funext x
    refine sum_eq_zero fun j _ => ?_
    have h1 : ∑ y : ZMod k × ZMod k, (μ y * H.h j y) • g y.2 = 0 := by
      rw [Fintype.sum_prod_type, sum_comm]
      refine sum_eq_zero fun b _ => ?_
      show ∑ a, (μ (a, b) * H.h j (a, b)) • g b = 0
      rw [← sum_smul, sum_congr rfl fun a _ => hcoef j a b, ← mul_sum,
        Fintype.sum_equiv (Equiv.addRight b) (fun a => H.h j (a + b, 0)) (fun s => H.h j (s, 0)) fun a => rfl, hzero j,
        mul_zero, zero_smul]
    show H.h j x • ∑ y : ZMod k × ZMod k, (μ y * H.h j y) • g y.2 = 0
    rw [h1, smul_zero]

end Roles

/-! ### The mean of the values of the first layer -/

/-- One coordinate of the value of a token with the embedding `x`: the row `w` of the projection of values applied to
RMSNorm with the scales `γ` and the addition `ε`. The rotation of RoPE acts on queries and keys only. -/
def tokenValue {d : ℕ} (ε : ℝ) (γ w x : Fin d → ℝ) : ℝ := ∑ l, w l * rmsNorm ε γ 0 x l

/-- The mean of this coordinate over the positions of a prefix. -/
def meanValue {A : Type*} {d n : ℕ} (ε : ℝ) (γ : Fin d → ℝ) (emb : A → Fin d → ℝ) (w : Fin d → ℝ)
    (word : Fin n → A) : ℝ := (n : ℝ)⁻¹ * ∑ i, tokenValue ε γ w (emb (word i))

/-- The normalization of an embedding along one axis. -/
def axisValue (d : ℕ) (ε t : ℝ) : ℝ := t / Real.sqrt (t ^ 2 / d + ε)

theorem axisValue_injective {d : ℕ} {ε : ℝ} (hε : 0 < ε) : Function.Injective (axisValue d ε) := by
  intro s t h
  have hA : ∀ x : ℝ, 0 < Real.sqrt (x ^ 2 / d + ε) := fun x => Real.sqrt_pos.2 (by positivity)
  have hsq : ∀ x : ℝ, Real.sqrt (x ^ 2 / d + ε) ^ 2 = x ^ 2 / d + ε := fun x => Real.sq_sqrt (by positivity)
  unfold axisValue at h
  have h1 : s ^ 2 = t ^ 2 := by
    have h2 := congrArg (fun x => x ^ 2) h
    simp only [div_pow, hsq] at h2
    rw [div_eq_div_iff (by positivity) (by positivity)] at h2
    have h3 : ε * (s ^ 2 - t ^ 2) = 0 := by linear_combination h2
    exact sub_eq_zero.1 ((mul_eq_zero.1 h3).resolve_left hε.ne')
  rw [h1] at h
  exact (div_left_inj' (hA t).ne').1 h

theorem tokenValue_axis {d : ℕ} (ε : ℝ) (γ w : Fin d → ℝ) (j : Fin d) (t : ℝ) :
    tokenValue ε γ w (Pi.single j t) = w j * γ j * axisValue d ε t := by
  have h1 : ∑ l, (Pi.single j t : Fin d → ℝ) l ^ 2 = t ^ 2 := by
    rw [sum_eq_single j (fun b _ hb => by rw [Pi.single_eq_of_ne hb, zero_pow two_ne_zero])
      fun h => (h (mem_univ j)).elim, Pi.single_eq_same]
  unfold tokenValue rmsNorm normMap
  rw [h1, sum_eq_single j (fun b _ hb => by
    show w b * (γ b * ((Pi.single j t : Fin d → ℝ) b / _) + 0) = 0
    rw [Pi.single_eq_of_ne hb, zero_div, mul_zero, add_zero, mul_zero]) fun h => (h (mem_univ j)).elim]
  show w j * (γ j * ((Pi.single j t : Fin d → ℝ) j / _) + 0) = _
  rw [Pi.single_eq_same, add_zero, mul_assoc]
  rfl

/-! ### Analyticity and a parameter that separates two words -/

section Analytic
variable {A : Type} [Fintype A] {d n : ℕ} {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

theorem meanValue_analytic {ε : ℝ} (hε : 0 < ε) (γ : Fin d → ℝ) (word : Fin n → A)
    (θ : (A → Fin d → ℝ) × (Fin d → ℝ) × P) :
    AnalyticAt ℝ (fun θ : (A → Fin d → ℝ) × (Fin d → ℝ) × P => meanValue ε γ θ.1 θ.2.1 word) θ := by
  have he : ∀ a l, AnalyticAt ℝ (fun θ : (A → Fin d → ℝ) × (Fin d → ℝ) × P => θ.1 a l) θ := fun a l =>
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) l).comp
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : A => Fin d → ℝ) a).comp
        (ContinuousLinearMap.fst ℝ (A → Fin d → ℝ) ((Fin d → ℝ) × P)))).analyticAt θ
  have hw : ∀ l, AnalyticAt ℝ (fun θ : (A → Fin d → ℝ) × (Fin d → ℝ) × P => θ.2.1 l) θ := fun l =>
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) l).comp
      ((ContinuousLinearMap.fst ℝ (Fin d → ℝ) P).comp
        (ContinuousLinearMap.snd ℝ (A → Fin d → ℝ) ((Fin d → ℝ) × P)))).analyticAt θ
  have hs : ∀ a, AnalyticAt ℝ (fun θ : (A → Fin d → ℝ) × (Fin d → ℝ) × P =>
      (∑ j, θ.1 a j * θ.1 a j) * (d : ℝ)⁻¹ + ε) θ := fun a =>
    ((Finset.analyticAt_sum _ fun j _ => (he a j).mul (he a j)).mul analyticAt_const).add analyticAt_const
  have hpos : ∀ a, 0 < (∑ j, θ.1 a j * θ.1 a j) * (d : ℝ)⁻¹ + ε := fun a =>
    add_pos_of_nonneg_of_pos (mul_nonneg (sum_nonneg fun j _ => mul_self_nonneg _) (by positivity)) hε
  have hr : ∀ a, AnalyticAt ℝ (fun θ : (A → Fin d → ℝ) × (Fin d → ℝ) × P =>
      (Real.sqrt ((∑ j, θ.1 a j * θ.1 a j) * (d : ℝ)⁻¹ + ε))⁻¹) θ := fun a => by
    have h1 : AnalyticAt ℝ Real.sqrt ((∑ j, θ.1 a j * θ.1 a j) * (d : ℝ)⁻¹ + ε) :=
      (Real.contDiffAt_sqrt (hpos a).ne').analyticAt
    exact (AnalyticAt.comp (g := Real.sqrt) (f := fun θ : (A → Fin d → ℝ) × (Fin d → ℝ) × P =>
      (∑ j, θ.1 a j * θ.1 a j) * (d : ℝ)⁻¹ + ε) (x := θ) h1 (hs a)).inv (Real.sqrt_pos.2 (hpos a)).ne'
  have h1 : AnalyticAt ℝ (fun θ : (A → Fin d → ℝ) × (Fin d → ℝ) × P => (n : ℝ)⁻¹ * ∑ i, ∑ l, θ.2.1 l *
      (γ l * (θ.1 (word i) l * (Real.sqrt ((∑ j, θ.1 (word i) j * θ.1 (word i) j) * (d : ℝ)⁻¹ + ε))⁻¹))) θ :=
    analyticAt_const.mul (Finset.analyticAt_sum _ fun i _ => Finset.analyticAt_sum _ fun l _ =>
      (hw l).mul (analyticAt_const.mul ((he (word i) l).mul (hr (word i)))))
  refine h1.congr (Eventually.of_forall fun θ' => ?_)
  show _ = (n : ℝ)⁻¹ * ∑ i, ∑ l, θ'.2.1 l * (γ l * (θ'.1 (word i) l /
    Real.sqrt ((∑ j, θ'.1 (word i) j ^ 2) / d + ε)) + 0)
  simp only [add_zero, div_eq_mul_inv, pow_two]

/-- Near a choice with embeddings along one axis there is a choice that separates two words with distinct multisets of
tokens. -/
theorem exists_separating_parameter {ε : ℝ} (hε : 0 < ε) (γ : Fin d → ℝ) {U : Set ((A → Fin d → ℝ) × (Fin d → ℝ) × P)}
    (hU : IsOpen U) {j : Fin d} (hγ : γ j ≠ 0) {x : A → ℝ} {w : Fin d → ℝ} {ρ : P} (hw : w j ≠ 0)
    (hmem : ((fun a => Pi.single j (x a) : A → Fin d → ℝ), w, ρ) ∈ U) {p q : Fin n → A}
    (hpq : (univ : Finset (Fin n)).val.map p ≠ (univ : Finset (Fin n)).val.map q) :
    ∃ θ ∈ U, meanValue ε γ θ.1 θ.2.1 p - meanValue ε γ θ.1 θ.2.1 q ≠ 0 := by
  classical
  obtain ⟨a, ha⟩ : ∃ a, ((univ : Finset (Fin n)).val.map p).count a ≠ ((univ : Finset (Fin n)).val.map q).count a := by
    by_contra h
    push_neg at h
    exact hpq (Multiset.ext.2 h)
  have hn : (n : ℝ) ≠ 0 := by
    intro h
    have h' : n = 0 := by exact_mod_cast h
    subst h'
    exact hpq rfl
  have hcount : ∀ (word : Fin n → A) (c : ℝ), ∑ i, (if word i = a then c else 0) =
      (((univ : Finset (Fin n)).val.map word).count a : ℝ) * c := by
    intro word c
    rw [← sum_filter, sum_const, nsmul_eq_mul, Multiset.count_map]
    congr 2
    have h2 : (univ.filter fun i => word i = a) = univ.filter fun i => a = word i :=
      filter_congr fun i _ => eq_comm
    rw [h2]
    rfl
  let θ : ℝ → (A → Fin d → ℝ) × (Fin d → ℝ) × P := fun t =>
    (fun b => Pi.single j (x b + if b = a then t else 0), w, ρ)
  have hθ0 : θ 0 = (fun a => Pi.single j (x a), w, ρ) := by
    refine Prod.ext (funext fun b => ?_) rfl
    show (Pi.single j (x b + if b = a then (0 : ℝ) else 0) : Fin d → ℝ) = Pi.single j (x b)
    rw [ite_self, add_zero]
  have hcont : Continuous θ := by
    refine Continuous.prodMk (continuous_pi fun b => ?_) continuous_const
    refine (continuous_single j).comp ?_
    by_cases hb : b = a
    · simp only [if_pos hb]
      exact continuous_const.add continuous_id
    · simp only [if_neg hb]
      exact continuous_const
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), θ t ∈ U :=
    (hcont.continuousAt.eventually_mem (hU.mem_nhds (by rw [hθ0]; exact hmem))).filter_mono nhdsWithin_le_nhds
  obtain ⟨t, htU, ht⟩ := (hev.and self_mem_nhdsWithin).exists
  have hval : ∀ (t : ℝ) (word : Fin n → A), meanValue ε γ (θ t).1 (θ t).2.1 word =
      (n : ℝ)⁻¹ * ∑ i, w j * γ j * axisValue d ε (x (word i) + if word i = a then t else 0) := by
    intro t word
    show (n : ℝ)⁻¹ * ∑ i, tokenValue ε γ w (Pi.single j (x (word i) + if word i = a then t else 0)) = _
    simp only [tokenValue_axis]
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = w j * γ j * (axisValue d ε (x a + t) - axisValue d ε (x a)) := ⟨_, rfl⟩
  have hδ0 : δ ≠ 0 := by
    rw [hδ]
    refine mul_ne_zero (mul_ne_zero hw hγ) (sub_ne_zero.2 fun h => ?_)
    have h1 := axisValue_injective (d := d) hε h
    have h2 : (0 : ℝ) < t := ht
    linarith
  have hdiff : ∀ word : Fin n → A, meanValue ε γ (θ t).1 (θ t).2.1 word - meanValue ε γ (θ 0).1 (θ 0).2.1 word =
      (n : ℝ)⁻¹ * ((((univ : Finset (Fin n)).val.map word).count a : ℝ) * δ) := by
    intro word
    rw [hval, hval, ← mul_sub, ← sum_sub_distrib, ← hcount]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    by_cases hi : word i = a
    · rw [if_pos hi, if_pos hi, if_pos hi, hi, hδ, add_zero, mul_sub]
    · rw [if_neg hi, if_neg hi, if_neg hi, sub_self]
  by_cases h0 : meanValue ε γ (θ 0).1 (θ 0).2.1 p - meanValue ε γ (θ 0).1 (θ 0).2.1 q = 0
  · refine ⟨θ t, htU, fun h1 => ?_⟩
    have h2 := hdiff p
    have h3 := hdiff q
    have h4 : (n : ℝ)⁻¹ * δ * ((((univ : Finset (Fin n)).val.map p).count a : ℝ) -
        ((univ : Finset (Fin n)).val.map q).count a) = 0 := by linear_combination h1 - h0 - h2 + h3
    have h5 := (mul_eq_zero.1 h4).resolve_left (mul_ne_zero (inv_ne_zero hn) hδ0)
    exact ha (by exact_mod_cast sub_eq_zero.1 h5)
  · exact ⟨θ 0, by rw [hθ0]; exact hmem, h0⟩

end Analytic

end
end LTIntRelease.LTInt.AppH
