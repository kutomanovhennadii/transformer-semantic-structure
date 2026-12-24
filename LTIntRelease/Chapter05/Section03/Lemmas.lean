/- Auxiliary lemmas for the proofs of Section 5.3 of the paper. They are not statements of the paper;
the statements are in `Section03.lean`. -/
import LTIntRelease.Chapter05.Section03.Definitions

namespace LTIntRelease.LTInt.Ch5
open Finset Classical P04
noncomputable section
universe u

/-! ### Relative entropy -/

/-- The refined Pinsker estimate used in the proof of Proposition 464 and in Theorem 470:
`‖p - q‖₂² ≤ D(p ‖ q)` for finite laws with `q > 0` on the support of `p`. -/
theorem sq_norm_sub_le_KL {W : Type*} [Fintype W] (p q : W → ℝ) (hp : ∀ w, 0 ≤ p w)
    (hq : ∀ w, 0 ≤ q w) (hsupp : ∀ w, 0 < p w → 0 < q w) (hp1 : ∑ w, p w = 1)
    (hq1 : ∑ w, q w = 1) : ∑ w, (p w - q w) ^ 2 ≤ finiteKL p q := by
  have h1 : ∑ w, (p w - q w) ^ 2 ≤ (∑ w, |p w - q w|) ^ 2 / 2 := by
    have hu0 : ∑ w, (p w - q w) = 0 := by rw [Finset.sum_sub_distrib, hp1, hq1, sub_self]
    have hsa := Finset.sum_sq_le_sq_sum_of_nonneg (s := univ)
      (f := fun w => max (p w - q w) 0) (fun w _ => le_max_right _ _)
    have hsb := Finset.sum_sq_le_sq_sum_of_nonneg (s := univ)
      (f := fun w => max (-(p w - q w)) 0) (fun w _ => le_max_right _ _)
    have hsq : ∑ w, (p w - q w) ^ 2 =
        ∑ w, (max (p w - q w) 0) ^ 2 + ∑ w, (max (-(p w - q w)) 0) ^ 2 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun w _ => ?_
      rcases le_total 0 (p w - q w) with h | h
      · rw [max_eq_left h, max_eq_right (by linarith)]; ring
      · rw [max_eq_right h, max_eq_left (by linarith)]; ring
    have habs : ∑ w, |p w - q w| =
        ∑ w, max (p w - q w) 0 + ∑ w, max (-(p w - q w)) 0 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun w _ => ?_
      rcases le_total 0 (p w - q w) with h | h
      · rw [abs_of_nonneg h, max_eq_left h, max_eq_right (by linarith)]; ring
      · rw [abs_of_nonpos h, max_eq_right h, max_eq_left (by linarith)]; ring
    have hdiff : ∑ w, max (p w - q w) 0 - ∑ w, max (-(p w - q w)) 0 = 0 := by
      rw [← Finset.sum_sub_distrib]
      refine Eq.trans (Finset.sum_congr rfl fun w _ => ?_) hu0
      rcases le_total 0 (p w - q w) with h | h
      · rw [max_eq_left h, max_eq_right (by linarith)]; ring
      · rw [max_eq_right h, max_eq_left (by linarith)]; ring
    rw [hsq, habs]
    nlinarith
  -- restriction to the support of `q`
  have restr : ∀ f : W → ℝ, (∀ w, ¬ 0 < q w → f w = 0) →
      ∑ w, f w = ∑ w : {w // 0 < q w}, f w.1 := by
    intro f hf
    rw [← Finset.sum_subtype (univ.filter fun w => 0 < q w) (fun w => by simp) f,
      Finset.sum_filter]
    exact Finset.sum_congr rfl fun w _ => by by_cases h : 0 < q w <;> simp [h, hf w]
  have hp0 : ∀ w, ¬ 0 < q w → p w = 0 := fun w h =>
    le_antisymm (not_lt.mp fun h' => h (hsupp w h')) (hp w)
  have hq0 : ∀ w, ¬ 0 < q w → q w = 0 := fun w h => le_antisymm (not_lt.mp h) (hq w)
  have hpT : ∑ w : {w // 0 < q w}, p w.1 = 1 := by rw [← restr p hp0, hp1]
  have hqT : ∑ w : {w // 0 < q w}, q w.1 = 1 := by rw [← restr q hq0, hq1]
  have habs : ∑ w, |p w - q w| = ∑ w : {w // 0 < q w}, |p w.1 - q w.1| :=
    restr _ fun w h => by rw [hp0 w h, hq0 w h]; simp
  have hKL : finiteKL p q = finiteKL (fun w : {w // 0 < q w} => p w.1)
      (fun w : {w // 0 < q w} => q w.1) := by
    unfold finiteKL
    exact restr (fun w => q w * InformationTheory.klFun (p w / q w))
      fun w h => by
        show q w * _ = 0
        rw [hq0 w h, zero_mul]
  have hP := finite_pinsker (fun w : {w // 0 < q w} => p w.1) (fun w : {w // 0 < q w} => q w.1)
    (fun w => hp _) (fun w => w.2) hpT hqT
  unfold totalVariation at hP
  dsimp only at hP
  calc ∑ w, (p w - q w) ^ 2 ≤ (∑ w, |p w - q w|) ^ 2 / 2 := h1
    _ = 2 * ((∑ w, |p w - q w|) / 2) ^ 2 := by ring
    _ = 2 * ((∑ w : {w // 0 < q w}, |p w.1 - q w.1|) / 2) ^ 2 := by rw [habs]
    _ ≤ _ := hP
    _ = finiteKL p q := hKL.symm

/-- The relative entropy of two laws with `q > 0` on the support of `p` is the sum of the paper. -/
theorem finiteKL_eq_sum_log {W : Type*} [Fintype W] (p q : W → ℝ) (hp : ∀ w, 0 ≤ p w)
    (hsupp : ∀ w, 0 < p w → 0 < q w) (hm : ∑ w, p w = ∑ w, q w) :
    finiteKL p q = ∑ w, p w * (Real.log (p w) - Real.log (q w)) := by
  unfold finiteKL
  have h : ∀ w, q w * InformationTheory.klFun (p w / q w) =
      p w * (Real.log (p w) - Real.log (q w)) + q w - p w := by
    intro w
    by_cases h0 : p w = 0
    · simp [h0, InformationTheory.klFun]
    · have hq := hsupp w (lt_of_le_of_ne (hp w) (Ne.symm h0))
      rw [InformationTheory.klFun_apply, Real.log_div h0 hq.ne']
      field_simp [hq.ne']
  rw [Finset.sum_congr rfl fun w _ => h w, Finset.sum_sub_distrib, Finset.sum_add_distrib, hm]
  ring

/-- The relative entropy of two nonnegative functions is nonnegative. -/
theorem finiteKL_nonneg' {W : Type*} [Fintype W] (p q : W → ℝ) (hp : ∀ w, 0 ≤ p w)
    (hq : ∀ w, 0 ≤ q w) : 0 ≤ finiteKL p q :=
  Finset.sum_nonneg fun w _ =>
    mul_nonneg (hq w) (InformationTheory.klFun_nonneg (div_nonneg (hp w) (hq w)))

/-! ### Finite laws: probabilities and expectations -/

namespace FiniteLaw
variable {Ω : Type*} [Fintype Ω] (μ : FiniteLaw Ω)

theorem prob_nonneg {α : Type*} (U : Ω → α) (a : α) : 0 ≤ μ.prob U a :=
  Finset.sum_nonneg fun ω _ => μ.nonneg ω

theorem prob_pos_of_mass_pos {α : Type*} (U : Ω → α) {ω : Ω} (h : 0 < μ.mass ω) :
    0 < μ.prob U (U ω) :=
  lt_of_lt_of_le h (Finset.single_le_sum (f := μ.mass) (fun i _ => μ.nonneg i)
    (by simp : ω ∈ univ.filter fun ω' => U ω' = U ω))

theorem prob_congr {α β : Type*} {U : Ω → α} {V : Ω → β} {a : α} {b : β}
    (h : ∀ ω, U ω = a ↔ V ω = b) : μ.prob U a = μ.prob V b := by
  unfold prob
  exact Finset.sum_congr (Finset.filter_congr fun ω _ => h ω) fun _ _ => rfl

theorem prob_mono {α β : Type*} {U : Ω → α} {V : Ω → β} {a : α} {b : β}
    (h : ∀ ω, U ω = a → V ω = b) : μ.prob U a ≤ μ.prob V b :=
  Finset.sum_le_sum_of_subset_of_nonneg
    (fun ω hω => by
      simp only [mem_filter, mem_univ, true_and] at hω ⊢
      exact h ω hω)
    fun ω _ _ => μ.nonneg ω

theorem exists_mass_pos {α : Type*} (U : Ω → α) (a : α) (h : 0 < μ.prob U a) :
    ∃ ω, U ω = a ∧ 0 < μ.mass ω := by
  by_contra hne
  push_neg at hne
  have : μ.prob U a ≤ 0 := Finset.sum_nonpos fun ω hω => hne ω (mem_filter.mp hω).2
  linarith

theorem condProb_nonneg {α β : Type*} (U : Ω → α) (V : Ω → β) (a : α) (b : β) :
    0 ≤ μ.condProb U V a b :=
  div_nonneg (μ.prob_nonneg _ _) (μ.prob_nonneg _ _)

theorem condProb_pos {α β : Type*} (U : Ω → α) (V : Ω → β) {ω : Ω} (h : 0 < μ.mass ω) :
    0 < μ.condProb U V (U ω) (V ω) :=
  div_pos (μ.prob_pos_of_mass_pos (fun ω => (U ω, V ω)) h) (μ.prob_pos_of_mass_pos V h)

theorem condProb_mul_prob {α β : Type*} (U : Ω → α) (V : Ω → β) (a : α) (b : β) :
    μ.condProb U V a b * μ.prob V b = μ.prob (fun ω => (U ω, V ω)) (a, b) := by
  unfold condProb
  by_cases h : μ.prob V b = 0
  · have hle : μ.prob (fun ω => (U ω, V ω)) (a, b) ≤ μ.prob V b :=
      μ.prob_mono fun ω hω => (Prod.mk.inj hω).2
    have := μ.prob_nonneg (fun ω => (U ω, V ω)) (a, b)
    rw [h] at hle ⊢
    simp only [mul_zero]
    linarith
  · exact div_mul_cancel₀ _ h

theorem condProb_le_one {α β : Type*} (U : Ω → α) (V : Ω → β) (a : α) (b : β) :
    μ.condProb U V a b ≤ 1 := by
  unfold condProb
  have hle : μ.prob (fun ω => (U ω, V ω)) (a, b) ≤ μ.prob V b :=
    μ.prob_mono fun ω hω => (Prod.mk.inj hω).2
  rcases (μ.prob_nonneg V b).lt_or_eq with h | h
  · exact (div_le_one h).mpr hle
  · rw [← h]; simp

theorem sum_condProb {α β : Type*} [Fintype α] (U : Ω → α) (V : Ω → β) (b : β)
    (h : 0 < μ.prob V b) : ∑ a, μ.condProb U V a b = 1 := by
  unfold condProb
  rw [← Finset.sum_div]
  have : ∑ a, μ.prob (fun ω => (U ω, V ω)) (a, b) = μ.prob V b := by
    unfold prob
    rw [← Finset.sum_fiberwise (univ.filter fun ω => V ω = b) U μ.mass]
    refine Finset.sum_congr rfl fun a _ => ?_
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext ω
    simp [and_comm]
  rw [this, div_self h.ne']

theorem expect_congr_pos (f g : Ω → ℝ) (h : ∀ ω, 0 < μ.mass ω → f ω = g ω) :
    μ.expect f = μ.expect g := by
  unfold expect
  refine Finset.sum_congr rfl fun ω _ => ?_
  rcases (μ.nonneg ω).lt_or_eq with hp | hz
  · rw [h ω hp]
  · rw [← hz]; simp

theorem expect_nonneg (f : Ω → ℝ) (h : ∀ ω, 0 < μ.mass ω → 0 ≤ f ω) : 0 ≤ μ.expect f := by
  unfold expect
  refine Finset.sum_nonneg fun ω _ => ?_
  rcases (μ.nonneg ω).lt_or_eq with hp | hz
  · exact mul_nonneg hp.le (h ω hp)
  · rw [← hz]; simp

theorem expect_add (f g : Ω → ℝ) :
    μ.expect (fun ω => f ω + g ω) = μ.expect f + μ.expect g := by
  unfold expect
  simp only [mul_add, Finset.sum_add_distrib]

theorem expect_sub (f g : Ω → ℝ) :
    μ.expect (fun ω => f ω - g ω) = μ.expect f - μ.expect g := by
  unfold expect
  simp only [mul_sub, Finset.sum_sub_distrib]

theorem expect_sum {ι : Type*} (s : Finset ι) (f : ι → Ω → ℝ) :
    μ.expect (fun ω => ∑ i ∈ s, f i ω) = ∑ i ∈ s, μ.expect (f i) := by
  unfold expect
  simp_rw [Finset.mul_sum]
  exact Finset.sum_comm

theorem expect_const_mul (c : ℝ) (f : Ω → ℝ) :
    μ.expect (fun ω => c * f ω) = c * μ.expect f := by
  unfold expect
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun ω _ => by ring

theorem expect_ind_eq {α β : Type*} (V : Ω → β) (Y : Ω → α) (y : α) (K : β → ℝ) :
    μ.expect (fun ω => K (V ω) * if Y ω = y then 1 else 0) =
      μ.expect (fun ω => K (V ω) * μ.condProb Y V y (V ω)) := by
  have h : ∀ F : Ω → ℝ, μ.expect F =
      ∑ v ∈ univ.image V, ∑ ω ∈ univ.filter (fun ω => V ω = v), μ.mass ω * F ω := by
    intro F
    unfold expect
    exact (Finset.sum_fiberwise_of_maps_to
      (fun ω _ => mem_image_of_mem V (mem_univ ω)) _).symm
  rw [h, h]
  refine Finset.sum_congr rfl fun v _ => ?_
  have e1 : ∑ ω ∈ univ.filter (fun ω => V ω = v),
      μ.mass ω * (K (V ω) * if Y ω = y then 1 else 0) =
        K v * μ.prob (fun ω => (Y ω, V ω)) (y, v) := by
    calc _ = ∑ ω ∈ univ.filter (fun ω => V ω = v),
          if Y ω = y then K v * μ.mass ω else 0 := by
          refine Finset.sum_congr rfl fun ω hω => ?_
          rw [(mem_filter.mp hω).2]
          split_ifs <;> ring
      _ = ∑ ω ∈ (univ.filter fun ω => V ω = v).filter (fun ω => Y ω = y), K v * μ.mass ω :=
          (Finset.sum_filter _ _).symm
      _ = _ := by
          rw [← Finset.mul_sum]
          unfold prob
          congr 2
          ext ω
          simp [and_comm]
  have e2 : ∑ ω ∈ univ.filter (fun ω => V ω = v),
      μ.mass ω * (K (V ω) * μ.condProb Y V y (V ω)) =
        K v * (μ.condProb Y V y v * μ.prob V v) := by
    calc _ = ∑ ω ∈ univ.filter (fun ω => V ω = v), μ.mass ω * (K v * μ.condProb Y V y v) :=
          Finset.sum_congr rfl fun ω hω => by rw [(mem_filter.mp hω).2]
      _ = (∑ ω ∈ univ.filter (fun ω => V ω = v), μ.mass ω) * (K v * μ.condProb Y V y v) := by
          rw [Finset.sum_mul]
      _ = _ := by unfold prob; ring
  rw [e1, e2, μ.condProb_mul_prob]

/-- The tower property: conditioning an outcome `Y` on a variable `V`. -/
theorem expect_tower {α β : Type*} [Fintype α] (V : Ω → β) (Y : Ω → α) (G : β → α → ℝ) :
    μ.expect (fun ω => G (V ω) (Y ω)) =
      μ.expect (fun ω => ∑ y, μ.condProb Y V y (V ω) * G (V ω) y) := by
  have h1 : ∀ ω, G (V ω) (Y ω) = ∑ y, G (V ω) y * (if Y ω = y then 1 else 0) := by
    intro ω; simp
  calc μ.expect (fun ω => G (V ω) (Y ω))
      = μ.expect (fun ω => ∑ y, G (V ω) y * (if Y ω = y then 1 else 0)) :=
        congrArg μ.expect (funext h1)
    _ = ∑ y, μ.expect (fun ω => G (V ω) y * (if Y ω = y then 1 else 0)) := μ.expect_sum _ _
    _ = ∑ y, μ.expect (fun ω => G (V ω) y * μ.condProb Y V y (V ω)) :=
        Finset.sum_congr rfl fun y _ => μ.expect_ind_eq V Y y (fun v => G v y)
    _ = μ.expect (fun ω => ∑ y, μ.condProb Y V y (V ω) * G (V ω) y) := by
        rw [expect_sum]
        simp_rw [mul_comm]

/-- The mean relative entropy of the conditional law of `Y` given `V` and a prediction `Φ (V)` is
the mean `ln` of the ratio taken at the outcome. -/
theorem expect_finiteKL {α β : Type*} [Fintype α] (V : Ω → β) (Y : Ω → α) (Φ : β → α → ℝ)
    (hΦ : ∀ ω, 0 < μ.mass ω → (∀ y, 0 ≤ Φ (V ω) y) ∧ ∑ y, Φ (V ω) y = 1 ∧
      ∀ y, 0 < μ.condProb Y V y (V ω) → 0 < Φ (V ω) y) :
    μ.expect (fun ω => finiteKL (fun y => μ.condProb Y V y (V ω)) (Φ (V ω))) =
      μ.expect (fun ω => Real.log (μ.condProb Y V (Y ω) (V ω)) -
        Real.log (Φ (V ω) (Y ω))) := by
  rw [μ.expect_tower V Y (fun v y => Real.log (μ.condProb Y V y v) - Real.log (Φ v y))]
  refine μ.expect_congr_pos _ _ fun ω hω => ?_
  obtain ⟨h0, h1, h2⟩ := hΦ ω hω
  rw [finiteKL_eq_sum_log _ _ (fun y => μ.condProb_nonneg Y V y _) h2
    ((μ.sum_condProb Y V _ (μ.prob_pos_of_mass_pos V hω)).trans h1.symm)]

/-- `I(U; V ∣ W) = E[ln P(U ∣ V, W) - ln P(U ∣ W)]`. -/
theorem condMutualInfo_eq {α β γ : Type*} (U : Ω → α) (V : Ω → β) (W : Ω → γ) :
    μ.condMutualInfo U V W = μ.expect (fun ω =>
      Real.log (μ.condProb U (fun ω => (V ω, W ω)) (U ω) (V ω, W ω)) -
        Real.log (μ.condProb U W (U ω) (W ω))) := by
  unfold condMutualInfo
  refine μ.expect_congr_pos _ _ fun ω hω => ?_
  have hP := μ.prob_pos_of_mass_pos W hω
  have hB := μ.prob_pos_of_mass_pos (fun ω => (U ω, W ω)) hω
  have hC := μ.prob_pos_of_mass_pos (fun ω => (V ω, W ω)) hω
  have hA := μ.prob_pos_of_mass_pos (fun ω => ((U ω, V ω), W ω)) hω
  have hAA : μ.prob (fun ω' => (U ω', (V ω', W ω'))) (U ω, (V ω, W ω)) =
      μ.prob (fun ω' => ((U ω', V ω'), W ω')) ((U ω, V ω), W ω) :=
    μ.prob_congr fun ω' => by simp [Prod.ext_iff, and_assoc]
  have hD := μ.condProb_pos U (fun ω => (V ω, W ω)) hω
  have hB' := μ.condProb_pos U W hω
  simp only [condProb] at hD hB' ⊢
  rw [hAA] at hD ⊢
  rw [← Real.log_div hD.ne' hB'.ne']
  congr 1
  field_simp
  ring

/-- `I(U; V ∣ W)` is the mean relative entropy of `P(U ∣ V, W)` from `P(U ∣ W)`. -/
theorem condMutualInfo_eq_kl {α β γ : Type*} [Fintype α] (U : Ω → α) (V : Ω → β) (W : Ω → γ) :
    μ.condMutualInfo U V W = μ.expect (fun ω =>
      finiteKL (fun a => μ.condProb U (fun ω => (V ω, W ω)) a (V ω, W ω))
        (fun a => μ.condProb U W a (W ω))) := by
  rw [μ.condMutualInfo_eq]
  symm
  exact μ.expect_finiteKL (fun ω => (V ω, W ω)) U (fun vw a => μ.condProb U W a vw.2)
    fun ω hω => ⟨fun y => μ.condProb_nonneg U W y _,
      μ.sum_condProb U W _ (μ.prob_pos_of_mass_pos W hω), fun y hy => by
        have h1 : 0 < μ.prob (fun ω => (U ω, (V ω, W ω))) (y, (V ω, W ω)) := by
          have := mul_pos hy (μ.prob_pos_of_mass_pos (fun ω => (V ω, W ω)) hω)
          rwa [μ.condProb_mul_prob] at this
        have h2 : μ.prob (fun ω => (U ω, W ω)) (y, W ω) ≥
            μ.prob (fun ω => (U ω, (V ω, W ω))) (y, (V ω, W ω)) :=
          μ.prob_mono fun ω' hω' => by simp_all [Prod.ext_iff]
        exact div_pos (lt_of_lt_of_le h1 h2) (μ.prob_pos_of_mass_pos W hω)⟩

theorem condMutualInfo_nonneg {α β γ : Type*} [Fintype α] (U : Ω → α) (V : Ω → β) (W : Ω → γ) :
    0 ≤ μ.condMutualInfo U V W := by
  rw [μ.condMutualInfo_eq_kl]
  exact μ.expect_nonneg _ fun ω _ => finiteKL_nonneg' _ _
    (fun a => μ.condProb_nonneg _ _ _ _) (fun a => μ.condProb_nonneg _ _ _ _)

end FiniteLaw

/-! ### Helpers of Theorem 470 -/

theorem sqDist_nonneg {η : Type*} [Fintype η] (u v : η → ℝ) : 0 ≤ sqDist u v :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- `‖a - b‖² ≤ 2‖a - m‖² + 2‖b - m‖²`. -/
theorem sqDist_two {η : Type*} [Fintype η] (a b m : η → ℝ) :
    sqDist a b ≤ 2 * sqDist a m + 2 * sqDist b m := by
  unfold sqDist
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun y _ => by nlinarith [sq_nonneg (a y + b y - 2 * m y)]

/-- The decomposition of the weighted second moment about a point over a finite set. -/
theorem weighted_variance_split {ι : Type*} (S : Finset ι) (w a : ι → ℝ) (p M m : ℝ)
    (hM : ∑ x ∈ S, w x = M) (hm : ∑ x ∈ S, w x * a x = M * m) :
    ∑ x ∈ S, w x * (a x - p) ^ 2 = ∑ x ∈ S, w x * (a x - m) ^ 2 + M * (m - p) ^ 2 := by
  have h0 : ∑ x ∈ S, w x * (a x - m) = 0 := by
    have : ∑ x ∈ S, w x * (a x - m) = ∑ x ∈ S, w x * a x - (∑ x ∈ S, w x) * m := by
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun x _ => by ring
    rw [this, hM, hm]
    ring
  have hx : ∀ x, w x * (a x - p) ^ 2 =
      w x * (a x - m) ^ 2 + 2 * (m - p) * (w x * (a x - m)) + w x * (m - p) ^ 2 := fun x => by ring
  rw [Finset.sum_congr rfl fun x _ => hx x, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, h0, ← Finset.sum_mul, hM]
  ring

section Natural
variable {ι σ η : Type*} [Fintype ι] [Fintype η]

/-- The class split of the weighted squared distance to a point. -/
theorem class_split (w : ι → ℝ) (s : ι → σ) (q : ι → η → ℝ) (c : σ)
    (hM : classMass w s c ≠ 0) (pc : η → ℝ) :
    ∑ x ∈ univ.filter (fun x => s x = c), w x * sqDist (q x) pc =
      ∑ x ∈ univ.filter (fun x => s x = c), w x * sqDist (q x) (classMean w s q c) +
        classMass w s c * sqDist (classMean w s q c) pc := by
  have key : ∀ y, ∑ x ∈ univ.filter (fun x => s x = c), w x * (q x y - pc y) ^ 2 =
      ∑ x ∈ univ.filter (fun x => s x = c), w x * (q x y - classMean w s q c y) ^ 2 +
        classMass w s c * (classMean w s q c y - pc y) ^ 2 := fun y =>
    weighted_variance_split _ w (fun x => q x y) (pc y) (classMass w s c) (classMean w s q c y)
      rfl (by unfold classMean; field_simp)
  have e : ∀ pc' : η → ℝ, ∑ x ∈ univ.filter (fun x => s x = c), w x * sqDist (q x) pc' =
      ∑ y, ∑ x ∈ univ.filter (fun x => s x = c), w x * (q x y - pc' y) ^ 2 := by
    intro pc'
    unfold sqDist
    simp_rw [Finset.mul_sum]
    exact Finset.sum_comm
  rw [e pc, e (classMean w s q c)]
  unfold sqDist
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun y _ => key y

theorem sum_by_label (s : ι → σ) (F : ι → ℝ) :
    ∑ x, F x = ∑ c ∈ univ.image s, ∑ x ∈ univ.filter (fun x => s x = c), F x :=
  (Finset.sum_fiberwise_of_maps_to (fun x _ => mem_image_of_mem s (mem_univ x)) F).symm

theorem classMass_pos (w : ι → ℝ) (hw : ∀ x, 0 < w x) (s : ι → σ) {c : σ}
    (hc : c ∈ univ.image s) : 0 < classMass w s c := by
  obtain ⟨x0, _, rfl⟩ := mem_image.mp hc
  exact Finset.sum_pos (fun x _ => hw x) ⟨x0, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩

/-- The natural squared error is the variability plus the error of the class means. -/
theorem natural_split (w : ι → ℝ) (hw : ∀ x, 0 < w x) (s : ι → σ) (p : σ → η → ℝ)
    (q : ι → η → ℝ) :
    naturalSqError w s p q = naturalVariability w s q +
      ∑ c ∈ univ.image s, classMass w s c * sqDist (classMean w s q c) (p c) := by
  unfold naturalSqError naturalVariability
  rw [sum_by_label s, sum_by_label s, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c hc => ?_
  have hM : classMass w s c ≠ 0 := (classMass_pos w hw s hc).ne'
  have h1 : ∑ x ∈ univ.filter (fun x => s x = c), w x * sqDist (q x) (p (s x)) =
      ∑ x ∈ univ.filter (fun x => s x = c), w x * sqDist (q x) (p c) :=
    Finset.sum_congr rfl fun x hx => by rw [(mem_filter.mp hx).2]
  have h2 : ∑ x ∈ univ.filter (fun x => s x = c),
        w x * sqDist (q x) (classMean w s q (s x)) =
      ∑ x ∈ univ.filter (fun x => s x = c), w x * sqDist (q x) (classMean w s q c) :=
    Finset.sum_congr rfl fun x hx => by rw [(mem_filter.mp hx).2]
  rw [h1, h2, class_split w s q c hM (p c)]

theorem natural_excess_nonneg (w : ι → ℝ) (hw : ∀ x, 0 < w x) (s : ι → σ) (p : σ → η → ℝ)
    (q : ι → η → ℝ) (hp : ∀ x y, 0 ≤ p (s x) y) (hq : ∀ x y, 0 ≤ q x y) :
    0 ≤ naturalExcessRisk w s p q :=
  Finset.sum_nonneg fun x _ => mul_nonneg (hw x).le (finiteKL_nonneg' _ _ (hp x) (hq x))

/-- The natural squared error is at most the natural excess risk (refined Pinsker). -/
theorem natural_sqError_le (w : ι → ℝ) (hw : ∀ x, 0 < w x) (s : ι → σ) (p : σ → η → ℝ)
    (q : ι → η → ℝ) (hp : ∀ x y, 0 ≤ p (s x) y) (hp1 : ∀ x, ∑ y, p (s x) y = 1)
    (hq : ∀ x y, 0 ≤ q x y) (hq1 : ∀ x, ∑ y, q x y = 1)
    (hsupp : ∀ x y, 0 < p (s x) y → 0 < q x y) :
    naturalSqError w s p q ≤ naturalExcessRisk w s p q := by
  refine Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (hw x).le
  have := sq_norm_sub_le_KL (p (s x)) (q x) (hp x) (hq x) (hsupp x) (hp1 x) (hq1 x)
  unfold sqDist
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun y _ => by ring)) this

theorem nonneg_of_bound (w : ι → ℝ) (hw : ∀ x, 0 < w x) (hne : Nonempty ι) (ν : ι → ℝ)
    (c : ℝ) (hν : ∀ x, 0 ≤ ν x) (hνc : ∀ x, ν x ≤ c * w x) : 0 ≤ c := by
  obtain ⟨x⟩ := hne
  by_contra h
  have := mul_neg_of_neg_of_pos (not_le.mp h) (hw x)
  linarith [hν x, hνc x]

end Natural

/-! ### Helpers of Theorem 462 and Corollary 465 -/

namespace FiniteLaw
variable {Ω : Type*} [Fintype Ω] (μ : FiniteLaw Ω)

theorem condProb_congr {α β β' : Type*} (U : Ω → α) (V : Ω → β) (V' : Ω → β') (a : α) (b : β)
    (b' : β') (h : ∀ ω, V ω = b ↔ V' ω = b') : μ.condProb U V a b = μ.condProb U V' a b' := by
  unfold condProb
  rw [μ.prob_congr (U := fun ω => (U ω, V ω)) (V := fun ω => (U ω, V' ω)) (a := (a, b))
    (b := (a, b')) (fun ω => by simp only [Prod.mk.injEq, h ω]), μ.prob_congr h]

theorem condProb_comp_inj {α α' β : Type*} (U : Ω → α) (V : Ω → β) (e : α → α')
    (he : Function.Injective e) (a : α) (b : β) :
    μ.condProb (fun ω => e (U ω)) V (e a) b = μ.condProb U V a b := by
  unfold condProb
  rw [μ.prob_congr (U := fun ω => (e (U ω), V ω)) (V := fun ω => (U ω, V ω)) (a := (e a, b))
    (b := (a, b)) (fun ω => by simp only [Prod.mk.injEq, he.eq_iff])]

theorem condProb_const_event {α β : Type*} (U : Ω → α) (V : Ω → β) (a : α) (b : β)
    (h : ∀ ω, U ω = a) (hb : 0 < μ.prob V b) : μ.condProb U V a b = 1 := by
  unfold condProb
  rw [μ.prob_congr (U := fun ω => (U ω, V ω)) (V := V) (a := (a, b)) (b := b)
    (fun ω => by simp [Prod.ext_iff, h ω]), div_self hb.ne']

/-- Conditional independence removes the extra variable from the conditioning. -/
theorem condProb_of_condIndep {α β ζ τ : Type*} (Y : Ω → α) (Z : Ω → ζ) (W : Ω → β)
    (V : Ω → τ) (hV : ∀ ω ω', V ω = V ω' ↔ (W ω = W ω' ∧ Z ω = Z ω'))
    (hind : μ.CondIndep Y Z W) {ω : Ω} (hω : 0 < μ.mass ω) (y : α) :
    μ.condProb Y V y (V ω) = μ.condProb Y W y (W ω) := by
  have hb : μ.prob V (V ω) = μ.condProb Z W (Z ω) (W ω) * μ.prob W (W ω) := by
    rw [μ.condProb_mul_prob]
    exact μ.prob_congr fun ω' => by
      simp only [hV ω' ω, Prod.mk.injEq]
      try tauto
  have ha : μ.prob (fun ω => (Y ω, V ω)) (y, V ω) =
      μ.condProb Y W y (W ω) * (μ.condProb Z W (Z ω) (W ω) * μ.prob W (W ω)) := by
    have h1 := hind y (Z ω) (W ω)
    rw [← mul_assoc, ← h1, μ.condProb_mul_prob]
    exact μ.prob_congr fun ω' => by
      simp only [Prod.mk.injEq, hV ω' ω]
      try tauto
  have hpos : 0 < μ.condProb Z W (Z ω) (W ω) * μ.prob W (W ω) := by
    rw [← hb]
    exact μ.prob_pos_of_mass_pos V hω
  show μ.prob (fun ω => (Y ω, V ω)) (y, V ω) / μ.prob V (V ω) = _
  rw [ha, hb, mul_div_assoc, div_self hpos.ne', mul_one]

end FiniteLaw

theorem condProb_drop_state {Ω ξ ζ α β : Type*} [Fintype Ω] (μ : FiniteLaw Ω) (U : Ω → α)
    (X : Ω → ξ) (Z : Ω → ζ) (W : Ω → β) (f : ξ → ζ) (hZ : ∀ ω, Z ω = f (X ω)) (ω : Ω) :
    μ.condProb U (fun ω => (X ω, (Z ω, W ω))) (U ω) (X ω, (Z ω, W ω)) =
      μ.condProb U (fun ω => (X ω, W ω)) (U ω) (X ω, W ω) :=
  μ.condProb_congr U _ _ _ _ _ fun ω' => by
    simp only [Prod.mk.injEq]
    constructor
    · rintro ⟨h1, _, h3⟩
      exact ⟨h1, h3⟩
    · rintro ⟨h1, h3⟩
      exact ⟨h1, by rw [hZ, hZ, h1], h3⟩

/-! #### The induced conditional law -/

theorem inducedCond_nonneg {η ζ B : Type*} [Fintype η] (q : ζ → η → ℝ) (g : ℕ → η → B) (j : ℕ)
    (z : ζ) (b a : B) (hq : ∀ y, 0 ≤ q z y) : 0 ≤ inducedCond q g j z b a :=
  div_nonneg (Finset.sum_nonneg fun y _ => hq y) (Finset.sum_nonneg fun y _ => hq y)

theorem inducedCond_pos {η ζ B : Type*} [Fintype η] (q : ζ → η → ℝ) (g : ℕ → η → B) (j : ℕ)
    (z : ζ) (b a : B) (hq : ∀ y, 0 ≤ q z y) (y0 : η) (hy0 : 0 < q z y0) (h1 : g j y0 = b)
    (h2 : g (j - 1) y0 = a) : 0 < inducedCond q g j z b a := by
  have hn : q z y0 ≤ ∑ y ∈ univ.filter (fun y => g j y = b ∧ g (j - 1) y = a), q z y :=
    Finset.single_le_sum (f := fun y => q z y) (fun y _ => hq y) (by simp [h1, h2])
  have hd : ∑ y ∈ univ.filter (fun y => g j y = b ∧ g (j - 1) y = a), q z y ≤
      ∑ y ∈ univ.filter (fun y => g (j - 1) y = a), q z y :=
    Finset.sum_le_sum_of_subset_of_nonneg
      (fun y hy => by simp only [mem_filter, mem_univ, true_and] at hy ⊢; exact hy.2)
      (fun y _ _ => hq y)
  exact div_pos (lt_of_lt_of_le hy0 hn) (lt_of_lt_of_le hy0 (hn.trans hd))

theorem inducedCond_sum {η ζ B : Type*} [Fintype η] [Fintype B] (q : ζ → η → ℝ)
    (g : ℕ → η → B) (j : ℕ) (z : ζ) (a : B) (y0 : η) (hq : ∀ y, 0 ≤ q z y) (hy0 : 0 < q z y0)
    (h2 : g (j - 1) y0 = a) : ∑ b, inducedCond q g j z b a = 1 := by
  have hd : 0 < ∑ y ∈ univ.filter (fun y => g (j - 1) y = a), q z y :=
    lt_of_lt_of_le hy0
      (Finset.single_le_sum (f := fun y => q z y) (fun y _ => hq y) (by simp [h2]))
  unfold inducedCond
  rw [← Finset.sum_div, div_eq_one_iff_eq hd.ne']
  refine Eq.trans ?_ (Finset.sum_fiberwise (univ.filter fun y => g (j - 1) y = a)
    (fun y => g j y) (fun y => q z y))
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr ?_ fun _ _ => rfl
  ext y
  simp only [mem_filter, mem_univ, true_and]
  tauto

theorem inducedCond_eq {η ζ B : Type*} [Fintype η] (q : ζ → η → ℝ) (g : ℕ → η → B) (j : ℕ)
    (hco : ∀ y y', g j y = g j y' → g (j - 1) y = g (j - 1) y') (z : ζ) (y : η) :
    inducedCond q g j z (g j y) (g (j - 1) y) =
      (∑ y' ∈ univ.filter (fun y' => g j y' = g j y), q z y') /
        ∑ y' ∈ univ.filter (fun y' => g (j - 1) y' = g (j - 1) y), q z y' := by
  unfold inducedCond
  congr 1
  refine Finset.sum_congr (Finset.filter_congr fun y' _ => ?_) fun _ _ => rfl
  exact ⟨fun h => h.1, fun h => ⟨h, hco _ _ h⟩⟩

theorem sum_Icc_telescope (f : ℕ → ℝ) (n : ℕ) :
    ∑ j ∈ Icc 1 n, (f j - f (j - 1)) = f n - f 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih, Nat.add_sub_cancel]
    ring

theorem condProb_level_split {Ω ξ η B : Type*} [Fintype Ω] (μ : FiniteLaw Ω) (X : Ω → ξ)
    (Y : Ω → η) (g : ℕ → η → B) (j : ℕ)
    (hco : ∀ y y', g j y = g j y' → g (j - 1) y = g (j - 1) y') {ω : Ω}
    (hω : 0 < μ.mass ω) :
    μ.condProb (fun ω => g j (Y ω)) (fun ω => (X ω, g (j - 1) (Y ω))) (g j (Y ω))
        (X ω, g (j - 1) (Y ω)) =
      μ.condProb (fun ω => g j (Y ω)) X (g j (Y ω)) (X ω) /
        μ.condProb (fun ω => g (j - 1) (Y ω)) X (g (j - 1) (Y ω)) (X ω) := by
  have hP2 : 0 < μ.prob (fun ω => (g (j - 1) (Y ω), X ω)) (g (j - 1) (Y ω), X ω) :=
    μ.prob_pos_of_mass_pos (fun ω => (g (j - 1) (Y ω), X ω)) hω
  have hPX : 0 < μ.prob X (X ω) := μ.prob_pos_of_mass_pos X hω
  have e1 : μ.prob (fun ω => (g j (Y ω), (X ω, g (j - 1) (Y ω))))
      (g j (Y ω), (X ω, g (j - 1) (Y ω))) =
      μ.prob (fun ω => (g j (Y ω), X ω)) (g j (Y ω), X ω) :=
    μ.prob_congr fun ω' => by
      simp only [Prod.mk.injEq]
      constructor
      · rintro ⟨h1, h2, _⟩
        exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩
        exact ⟨h1, h2, hco _ _ h1⟩
  have e2 : μ.prob (fun ω => (X ω, g (j - 1) (Y ω))) (X ω, g (j - 1) (Y ω)) =
      μ.prob (fun ω => (g (j - 1) (Y ω), X ω)) (g (j - 1) (Y ω), X ω) :=
    μ.prob_congr fun ω' => by
      simp only [Prod.mk.injEq]
      tauto
  simp only [FiniteLaw.condProb]
  rw [e1, e2]
  have h2 := hP2.ne'
  have h3 := hPX.ne'
  field_simp

/-- The telescoping identity along a hierarchy of observations up to the level `k`. -/
theorem log_chain_upto {Ω ξ η ζ B : Type*} [Fintype Ω] [Fintype η] (μ : FiniteLaw Ω) (X : Ω → ξ)
    (Y : Ω → η) (Z : Ω → ζ) (qr : ζ → η → ℝ) (g : ℕ → η → B) (m : ℕ)
    (hg : IsObservationHierarchy m g) (hqr : AdmissibleReading μ X Y Z qr) {ω : Ω}
    (hω : 0 < μ.mass ω) (k : ℕ) (hk : k ≤ m) :
    Real.log (μ.condProb (fun ω => g k (Y ω)) X (g k (Y ω)) (X ω)) - Real.log
        (∑ y' ∈ univ.filter (fun y' => g k y' = g k (Y ω)), qr (Z ω) y') =
      ∑ j ∈ Icc 1 k, Real.log
        (μ.condProb (fun ω => g j (Y ω)) (fun ω => (X ω, g (j - 1) (Y ω))) (g j (Y ω))
            (X ω, g (j - 1) (Y ω)) /
          inducedCond qr g j (Z ω) (g j (Y ω)) (g (j - 1) (Y ω))) := by
  obtain ⟨hq0, hq1, hqs⟩ := hqr ω hω
  have hqpos : 0 < qr (Z ω) (Y ω) := hqs _ (μ.condProb_pos Y X hω)
  obtain ⟨a, ha⟩ : ∃ a : ℕ → ℝ, ∀ j, a j =
      Real.log (μ.condProb (fun ω => g j (Y ω)) X (g j (Y ω)) (X ω)) := ⟨_, fun _ => rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : ℕ → ℝ, ∀ j, b j = Real.log
      (∑ y' ∈ univ.filter (fun y' => g j y' = g j (Y ω)), qr (Z ω) y') := ⟨_, fun _ => rfl⟩
  have hco : ∀ j ∈ Icc 1 k, ∀ y y', g j y = g j y' → g (j - 1) y = g (j - 1) y' := by
    intro j hj y y' h
    obtain ⟨hj1, hjk⟩ := mem_Icc.mp hj
    have := hg.coarser (j - 1) (by omega) y y'
    rw [Nat.sub_add_cancel hj1] at this
    exact this h
  have hQ : ∀ j, 0 < ∑ y' ∈ univ.filter (fun y' => g j y' = g j (Y ω)), qr (Z ω) y' := fun j =>
    lt_of_lt_of_le hqpos (Finset.single_le_sum (f := fun y' => qr (Z ω) y')
      (fun y _ => hq0 y) (by simp))
  have hp : ∀ j, 0 < μ.condProb (fun ω => g j (Y ω)) X (g j (Y ω)) (X ω) := fun j =>
    μ.condProb_pos (fun ω => g j (Y ω)) X hω
  have hterm : ∀ j ∈ Icc 1 k, Real.log
      (μ.condProb (fun ω => g j (Y ω)) (fun ω => (X ω, g (j - 1) (Y ω))) (g j (Y ω))
          (X ω, g (j - 1) (Y ω)) /
        inducedCond qr g j (Z ω) (g j (Y ω)) (g (j - 1) (Y ω))) =
      (a j - a (j - 1)) - (b j - b (j - 1)) := by
    intro j hj
    rw [condProb_level_split μ X Y g j (hco j hj) hω, inducedCond_eq qr g j (hco j hj) (Z ω) (Y ω),
      ha j, ha (j - 1), hb j, hb (j - 1),
      Real.log_div (div_pos (hp j) (hp (j - 1))).ne' (div_pos (hQ j) (hQ (j - 1))).ne',
      Real.log_div (hp j).ne' (hp (j - 1)).ne', Real.log_div (hQ j).ne' (hQ (j - 1)).ne']
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, sum_Icc_telescope a k,
    sum_Icc_telescope b k]
  have ha0 : a 0 = 0 := by
    rw [ha 0, μ.condProb_const_event (fun ω => g 0 (Y ω)) X (g 0 (Y ω)) (X ω)
      (fun ω' => hg.const_zero _ _) (μ.prob_pos_of_mass_pos X hω), Real.log_one]
  have hb0 : b 0 = 0 := by
    rw [hb 0]
    have : univ.filter (fun y' => g 0 y' = g 0 (Y ω)) = univ :=
      Finset.filter_true_of_mem fun y' _ => hg.const_zero _ _
    rw [this, hq1, Real.log_one]
  rw [ha0, hb0, ← ha k, ← hb k]
  ring

/-- The telescoping identity along the whole hierarchy of observations. -/
theorem log_chain {Ω ξ η ζ B : Type*} [Fintype Ω] [Fintype η] (μ : FiniteLaw Ω) (X : Ω → ξ)
    (Y : Ω → η) (Z : Ω → ζ) (qr : ζ → η → ℝ) (g : ℕ → η → B) (m : ℕ)
    (hg : IsObservationHierarchy m g) (hqr : AdmissibleReading μ X Y Z qr) {ω : Ω}
    (hω : 0 < μ.mass ω) :
    Real.log (μ.condProb Y X (Y ω) (X ω)) - Real.log (qr (Z ω) (Y ω)) =
      ∑ j ∈ Icc 1 m, Real.log
        (μ.condProb (fun ω => g j (Y ω)) (fun ω => (X ω, g (j - 1) (Y ω))) (g j (Y ω))
            (X ω, g (j - 1) (Y ω)) /
          inducedCond qr g j (Z ω) (g j (Y ω)) (g (j - 1) (Y ω))) := by
  rw [← log_chain_upto μ X Y Z qr g m hg hqr hω m le_rfl,
    μ.condProb_comp_inj Y X (g m) hg.injective_last]
  have h : univ.filter (fun y' => g m y' = g m (Y ω)) = {Y ω} := by
    ext y'
    simp [hg.injective_last.eq_iff]
  rw [h, Finset.sum_singleton]

/-! #### Readings -/

theorem reading_of_prediction {Ω ξ γ η ζ : Type*} [Fintype Ω] [Fintype η] (μ : FiniteLaw Ω)
    (X : Ω → ξ) (C : Ω → γ) (Y : Ω → η) (Z : Ω → ζ) (q : ζ → γ → η → ℝ) (c₀ : γ)
    (hC : ∀ ω, C ω = c₀) (hadm : AdmissiblePrediction μ X C Y Z q) :
    AdmissibleReading μ X Y Z (fun z => q z c₀) := by
  intro ω hω
  obtain ⟨h0, h1, h2⟩ := hadm ω hω
  rw [hC ω] at h0 h1 h2
  refine ⟨h0, h1, fun y hy => h2 y ?_⟩
  have : μ.condProb Y (fun ω => (X ω, C ω)) y (X ω, c₀) = μ.condProb Y X y (X ω) :=
    μ.condProb_congr Y _ X y _ _ fun ω' => by simp [Prod.ext_iff, hC ω']
  show 0 < μ.condProb Y (fun ω => (X ω, C ω)) y (X ω, c₀)
  rw [this]
  exact hy

theorem levelExcess_split {Ω ξ η ζ B : Type*} [Fintype Ω] [Fintype η] (μ : FiniteLaw Ω)
    (X : Ω → ξ) (Y : Ω → η) (Z : Ω → ζ) (qr : ζ → η → ℝ) (g : ℕ → η → B) (j : ℕ) (f : ξ → ζ)
    (hZ : ∀ ω, Z ω = f (X ω)) (hqr : AdmissibleReading μ X Y Z qr) :
    levelExcess μ X Y Z qr g j =
      levelInformationLoss μ X Y Z g j + levelReadingError μ Y Z qr g j := by
  unfold levelExcess levelInformationLoss levelReadingError
  rw [μ.condMutualInfo_eq, ← μ.expect_add]
  refine μ.expect_congr_pos _ _ fun ω hω => ?_
  obtain ⟨hq0, _, hqs⟩ := hqr ω hω
  have h1 : 0 < μ.condProb (fun ω => g j (Y ω)) (fun ω => (X ω, g (j - 1) (Y ω)))
      (g j (Y ω)) (X ω, g (j - 1) (Y ω)) := μ.condProb_pos _ _ hω
  have h2 : 0 < μ.condProb (fun ω => g j (Y ω)) (fun ω => (Z ω, g (j - 1) (Y ω)))
      (g j (Y ω)) (Z ω, g (j - 1) (Y ω)) := μ.condProb_pos _ _ hω
  have h3 : 0 < inducedCond qr g j (Z ω) (g j (Y ω)) (g (j - 1) (Y ω)) :=
    inducedCond_pos qr g j _ _ _ hq0 (Y ω) (hqs _ (μ.condProb_pos Y X hω)) rfl rfl
  rw [condProb_drop_state μ (fun ω => g j (Y ω)) X Z (fun ω => g (j - 1) (Y ω)) f hZ ω,
    Real.log_div h1.ne' h3.ne', Real.log_div h2.ne' h3.ne']
  ring

theorem levelReadingError_nonneg {Ω ξ η ζ B : Type*} [Fintype Ω] [Fintype η] [Fintype B]
    (μ : FiniteLaw Ω) (X : Ω → ξ) (Y : Ω → η) (Z : Ω → ζ) (qr : ζ → η → ℝ) (g : ℕ → η → B)
    (j : ℕ) (hqr : AdmissibleReading μ X Y Z qr) : 0 ≤ levelReadingError μ Y Z qr g j := by
  have hΦ : ∀ ω, 0 < μ.mass ω →
      (∀ b, 0 ≤ inducedCond qr g j (Z ω) b (g (j - 1) (Y ω))) ∧
      ∑ b, inducedCond qr g j (Z ω) b (g (j - 1) (Y ω)) = 1 ∧
      ∀ b, 0 < μ.condProb (fun ω => g j (Y ω)) (fun ω => (Z ω, g (j - 1) (Y ω))) b
          (Z ω, g (j - 1) (Y ω)) → 0 < inducedCond qr g j (Z ω) b (g (j - 1) (Y ω)) := by
    intro ω hω
    obtain ⟨hq0, _, hqs⟩ := hqr ω hω
    refine ⟨fun b => inducedCond_nonneg qr g j _ b _ hq0,
      inducedCond_sum qr g j _ _ (Y ω) hq0 (hqs _ (μ.condProb_pos Y X hω)) rfl, fun b hb => ?_⟩
    have hpv : 0 < μ.prob (fun ω => (Z ω, g (j - 1) (Y ω))) (Z ω, g (j - 1) (Y ω)) :=
      μ.prob_pos_of_mass_pos (fun ω => (Z ω, g (j - 1) (Y ω))) hω
    have h1 := mul_pos hb hpv
    rw [μ.condProb_mul_prob] at h1
    obtain ⟨ω', hω'1, hω'2⟩ := μ.exists_mass_pos _ _ h1
    simp only [Prod.mk.injEq] at hω'1
    obtain ⟨hb', hz', ha'⟩ := hω'1
    have hq' := (hqr ω' hω'2).2.2 _ (μ.condProb_pos Y X hω'2)
    rw [hz'] at hq'
    exact inducedCond_pos qr g j (Z ω) b (g (j - 1) (Y ω)) hq0 (Y ω') hq' hb' ha'
  have h := μ.expect_finiteKL (fun ω => (Z ω, g (j - 1) (Y ω))) (fun ω => g j (Y ω))
    (fun v b => inducedCond qr g j v.1 b v.2) hΦ
  have e : levelReadingError μ Y Z qr g j = μ.expect (fun ω => Real.log
      (μ.condProb (fun ω => g j (Y ω)) (fun ω => (Z ω, g (j - 1) (Y ω))) (g j (Y ω))
        (Z ω, g (j - 1) (Y ω))) -
        Real.log (inducedCond qr g j (Z ω) (g j (Y ω)) (g (j - 1) (Y ω)))) := by
    unfold levelReadingError
    refine μ.expect_congr_pos _ _ fun ω hω => ?_
    obtain ⟨hq0, _, hqs⟩ := hqr ω hω
    have h2 : 0 < μ.condProb (fun ω => g j (Y ω)) (fun ω => (Z ω, g (j - 1) (Y ω)))
        (g j (Y ω)) (Z ω, g (j - 1) (Y ω)) := μ.condProb_pos _ _ hω
    have h3 : 0 < inducedCond qr g j (Z ω) (g j (Y ω)) (g (j - 1) (Y ω)) :=
      inducedCond_pos qr g j _ _ _ hq0 (Y ω) (hqs _ (μ.condProb_pos Y X hω)) rfl rfl
    exact Real.log_div h2.ne' h3.ne'
  rw [e]
  refine le_of_le_of_eq ?_ h
  exact μ.expect_nonneg _ fun ω hω => finiteKL_nonneg' _ _
    (fun b => μ.condProb_nonneg _ _ _ _) (fun b => (hΦ ω hω).1 b)

theorem levelReadingError_eq_zero {Ω ξ η ζ B : Type*} [Fintype Ω] [Fintype η]
    (μ : FiniteLaw Ω) (X : Ω → ξ) (Y : Ω → η) (Z : Ω → ζ) (qr : ζ → η → ℝ) (g : ℕ → η → B)
    (j : ℕ)
    (hcal : ∀ ω, 0 < μ.mass ω → ∀ b, inducedCond qr g j (Z ω) b (g (j - 1) (Y ω)) =
      μ.condProb (fun ω => g j (Y ω)) (fun ω => (Z ω, g (j - 1) (Y ω))) b
        (Z ω, g (j - 1) (Y ω))) : levelReadingError μ Y Z qr g j = 0 := by
  unfold levelReadingError
  rw [μ.expect_congr_pos _ (fun _ => (0 : ℝ)) fun ω hω => ?_]
  · simp [FiniteLaw.expect]
  · rw [hcal ω hω, div_self (μ.condProb_pos (fun ω => g j (Y ω))
      (fun ω => (Z ω, g (j - 1) (Y ω))) hω).ne', Real.log_one]

/-! #### The level decomposition of the excess for a constant context -/

theorem excess_const_eq {Ω ξ γ η ζ : Type*} [Fintype Ω] [Fintype η] (μ : FiniteLaw Ω)
    (X : Ω → ξ) (C : Ω → γ) (Y : Ω → η) (Z : Ω → ζ) (q : ζ → γ → η → ℝ) (c₀ : γ) (f : ξ → ζ)
    (hC : ∀ ω, C ω = c₀) (hZ : ∀ ω, Z ω = f (X ω)) (hadm : AdmissiblePrediction μ X C Y Z q) :
    excessLoss μ X C Y Z q = μ.expect (fun ω =>
      Real.log (μ.condProb Y X (Y ω) (X ω)) - Real.log (q (Z ω) c₀ (Y ω))) := by
  have hqr := reading_of_prediction μ X C Y Z q c₀ hC hadm
  have hΦ : ∀ ω, 0 < μ.mass ω → (∀ y, 0 ≤ q (f (X ω)) c₀ y) ∧ ∑ y, q (f (X ω)) c₀ y = 1 ∧
      ∀ y, 0 < μ.condProb Y X y (X ω) → 0 < q (f (X ω)) c₀ y := by
    intro ω hω
    have := hqr ω hω
    simp only [hZ ω] at this
    exact this
  have h := μ.expect_finiteKL X Y (fun x y => q (f x) c₀ y) hΦ
  unfold excessLoss
  have e : μ.expect (fun ω => relEntropy (trueLaw μ X C Y (X ω) (C ω)) (q (Z ω) (C ω))) =
      μ.expect (fun ω => finiteKL (fun y => μ.condProb Y X y (X ω)) (fun y => q (f (X ω)) c₀ y)) := by
    refine μ.expect_congr_pos _ _ fun ω hω => ?_
    have : trueLaw μ X C Y (X ω) (C ω) = fun y => μ.condProb Y X y (X ω) := by
      funext y
      exact μ.condProb_congr Y _ X y _ _ fun ω' => by
        simp [Prod.ext_iff, hC ω', hC ω]
    rw [this, hZ ω, hC ω]
  rw [e]
  refine h.trans (μ.expect_congr_pos _ _ fun ω hω => ?_)
  rw [hZ ω]

theorem excess_sum_levels {Ω ξ γ η ζ B : Type*} [Fintype Ω] [Fintype η] (μ : FiniteLaw Ω)
    (X : Ω → ξ) (C : Ω → γ) (Y : Ω → η) (Z : Ω → ζ) (q : ζ → γ → η → ℝ) (c₀ : γ) (f : ξ → ζ)
    (m : ℕ) (g : ℕ → η → B) (hC : ∀ ω, C ω = c₀) (hZ : ∀ ω, Z ω = f (X ω))
    (hg : IsObservationHierarchy m g) (hadm : AdmissiblePrediction μ X C Y Z q) :
    excessLoss μ X C Y Z q = ∑ j ∈ Icc 1 m, levelExcess μ X Y Z (fun z => q z c₀) g j := by
  have hqr := reading_of_prediction μ X C Y Z q c₀ hC hadm
  rw [excess_const_eq μ X C Y Z q c₀ f hC hZ hadm]
  refine (μ.expect_congr_pos _ _ fun ω hω =>
    log_chain μ X Y Z (fun z => q z c₀) g m hg hqr hω).trans ?_
  rw [μ.expect_sum]
  rfl

/-! #### Item 1 -/

theorem condProb_V_eq {Ω ξ γ η ζ : Type*} [Fintype Ω] [Fintype η] (μ : FiniteLaw Ω)
    (X : Ω → ξ) (C : Ω → γ) (Y : Ω → η) (Z : Ω → ζ)
    (hind : μ.CondIndep Y Z (fun ω => (X ω, C ω))) {ω : Ω} (hω : 0 < μ.mass ω) (y : η) :
    μ.condProb Y (fun ω => (X ω, (Z ω, C ω))) y (X ω, (Z ω, C ω)) =
      trueLaw μ X C Y (X ω) (C ω) y := by
  have hV : ∀ ω ω', (X ω, (Z ω, C ω)) = (X ω', (Z ω', C ω')) ↔
      ((X ω, C ω) = (X ω', C ω') ∧ Z ω = Z ω') := by
    intro ω ω'
    simp only [Prod.mk.injEq]
    tauto
  exact μ.condProb_of_condIndep Y Z (fun ω => (X ω, C ω)) (fun ω => (X ω, (Z ω, C ω))) hV hind
    hω y

theorem excess_eq_log {Ω ξ γ η ζ : Type*} [Fintype Ω] [Fintype η] (μ : FiniteLaw Ω)
    (X : Ω → ξ) (C : Ω → γ) (Y : Ω → η) (Z : Ω → ζ) (q : ζ → γ → η → ℝ)
    (hind : μ.CondIndep Y Z (fun ω => (X ω, C ω))) (hadm : AdmissiblePrediction μ X C Y Z q) :
    excessLoss μ X C Y Z q = μ.expect (fun ω =>
      Real.log (μ.condProb Y (fun ω => (X ω, (Z ω, C ω))) (Y ω) (X ω, (Z ω, C ω))) -
        Real.log (q (Z ω) (C ω) (Y ω))) := by
  have hcond : ∀ ω, 0 < μ.mass ω → ∀ y,
      μ.condProb Y (fun ω => (X ω, (Z ω, C ω))) y (X ω, (Z ω, C ω)) =
        trueLaw μ X C Y (X ω) (C ω) y := fun ω hω y => condProb_V_eq μ X C Y Z hind hω y
  have hΦ : ∀ ω, 0 < μ.mass ω → (∀ y, 0 ≤ q (Z ω) (C ω) y) ∧ ∑ y, q (Z ω) (C ω) y = 1 ∧
      ∀ y, 0 < μ.condProb Y (fun ω => (X ω, (Z ω, C ω))) y (X ω, (Z ω, C ω)) →
        0 < q (Z ω) (C ω) y := by
    intro ω hω
    obtain ⟨h0, h1, h2⟩ := hadm ω hω
    exact ⟨h0, h1, fun y hy => h2 y (by rw [← hcond ω hω y]; exact hy)⟩
  have h := μ.expect_finiteKL (fun ω => (X ω, (Z ω, C ω))) Y (fun v y => q v.2.1 v.2.2 y) hΦ
  unfold excessLoss
  have e : μ.expect (fun ω => relEntropy (trueLaw μ X C Y (X ω) (C ω)) (q (Z ω) (C ω))) =
      μ.expect (fun ω => finiteKL
        (fun y => μ.condProb Y (fun ω => (X ω, (Z ω, C ω))) y (X ω, (Z ω, C ω)))
        (fun y => q (Z ω) (C ω) y)) := by
    refine μ.expect_congr_pos _ _ fun ω hω => ?_
    have : (fun y => μ.condProb Y (fun ω => (X ω, (Z ω, C ω))) y (X ω, (Z ω, C ω))) =
        trueLaw μ X C Y (X ω) (C ω) := funext (hcond ω hω)
    rw [this]
  rw [e]
  exact h

theorem reading_support {Ω ξ γ η ζ : Type*} [Fintype Ω] [Fintype η] (μ : FiniteLaw Ω)
    (X : Ω → ξ) (C : Ω → γ) (Y : Ω → η) (Z : Ω → ζ) (q : ζ → γ → η → ℝ)
    (hadm : AdmissiblePrediction μ X C Y Z q) {ω : Ω} (hω : 0 < μ.mass ω) {y : η}
    (hy : 0 < μ.condProb Y (fun ω => (Z ω, C ω)) y (Z ω, C ω)) : 0 < q (Z ω) (C ω) y := by
  have hpv : 0 < μ.prob (fun ω => (Z ω, C ω)) (Z ω, C ω) :=
    μ.prob_pos_of_mass_pos (fun ω => (Z ω, C ω)) hω
  have h2 := mul_pos hy hpv
  rw [μ.condProb_mul_prob] at h2
  obtain ⟨ω', hω'1, hω'2⟩ := μ.exists_mass_pos _ _ h2
  simp only [Prod.mk.injEq] at hω'1
  obtain ⟨hy', hz', hc'⟩ := hω'1
  have := (hadm ω' hω'2).2.2 y (by
    show 0 < μ.condProb Y (fun ω => (X ω, C ω)) y (X ω', C ω')
    rw [← hy']
    exact μ.condProb_pos Y (fun ω => (X ω, C ω)) hω'2)
  rwa [hz', hc'] at this

theorem reading_eq_log {Ω ξ γ η ζ : Type*} [Fintype Ω] [Fintype η] (μ : FiniteLaw Ω)
    (X : Ω → ξ) (C : Ω → γ) (Y : Ω → η) (Z : Ω → ζ) (q : ζ → γ → η → ℝ)
    (hadm : AdmissiblePrediction μ X C Y Z q) :
    readingLoss μ C Y Z q = μ.expect (fun ω =>
      Real.log (μ.condProb Y (fun ω => (Z ω, C ω)) (Y ω) (Z ω, C ω)) -
        Real.log (q (Z ω) (C ω) (Y ω))) := by
  have hΦ : ∀ ω, 0 < μ.mass ω → (∀ y, 0 ≤ q (Z ω) (C ω) y) ∧ ∑ y, q (Z ω) (C ω) y = 1 ∧
      ∀ y, 0 < μ.condProb Y (fun ω => (Z ω, C ω)) y (Z ω, C ω) → 0 < q (Z ω) (C ω) y := by
    intro ω hω
    obtain ⟨h0, h1, _⟩ := hadm ω hω
    exact ⟨h0, h1, fun y hy => reading_support μ X C Y Z q hadm hω hy⟩
  exact μ.expect_finiteKL (fun ω => (Z ω, C ω)) Y (fun v y => q v.1 v.2 y) hΦ

theorem two_components_one {Ω ξ γ η ζ : Type*} [Fintype Ω] [Fintype η] (μ : FiniteLaw Ω)
    (X : Ω → ξ) (C : Ω → γ) (Y : Ω → η) (Z : Ω → ζ) (q : ζ → γ → η → ℝ)
    (hind : μ.CondIndep Y Z (fun ω => (X ω, C ω))) (hadm : AdmissiblePrediction μ X C Y Z q) :
    excessLoss μ X C Y Z q =
      μ.condMutualInfo Y X (fun ω => (Z ω, C ω)) + readingLoss μ C Y Z q := by
  rw [excess_eq_log μ X C Y Z q hind hadm, μ.condMutualInfo_eq, reading_eq_log μ X C Y Z q hadm,
    ← μ.expect_add]
  exact μ.expect_congr_pos _ _ fun ω _ => by ring

theorem reading_nonneg {Ω ξ γ η ζ : Type*} [Fintype Ω] [Fintype η] (μ : FiniteLaw Ω)
    (X : Ω → ξ) (C : Ω → γ) (Y : Ω → η) (Z : Ω → ζ) (q : ζ → γ → η → ℝ)
    (hadm : AdmissiblePrediction μ X C Y Z q) : 0 ≤ readingLoss μ C Y Z q :=
  μ.expect_nonneg _ fun ω hω => finiteKL_nonneg' _ _ (fun y => μ.condProb_nonneg _ _ _ _)
    (fun y => (hadm ω hω).1 y)

/-! ### Pairwise form of the variance (Proposition 464, item 5) -/

/-- The variance of a finite law about a point is half the mean pairwise squared distance plus the
squared distance of the mean from the point. -/
theorem pair_identity {κ : Type*} (T : Finset κ) (π a : κ → ℝ) (u : ℝ)
    (h1 : ∑ s ∈ T, π s = 1) :
    ∑ s ∈ T, π s * (a s - u) ^ 2 =
      (∑ s ∈ T, ∑ t ∈ T, π s * π t * (a s - a t) ^ 2) / 2 + (∑ s ∈ T, π s * a s - u) ^ 2 := by
  have ha : ∑ s ∈ T, ∑ t ∈ T, π s * π t * a s ^ 2 = ∑ s ∈ T, π s * a s ^ 2 := by
    refine Finset.sum_congr rfl fun s _ => ?_
    calc ∑ t ∈ T, π s * π t * a s ^ 2 = ∑ t ∈ T, π t * (π s * a s ^ 2) :=
          Finset.sum_congr rfl fun t _ => by ring
      _ = (∑ t ∈ T, π t) * (π s * a s ^ 2) := by rw [← Finset.sum_mul]
      _ = π s * a s ^ 2 := by rw [h1, one_mul]
  have hb : ∑ s ∈ T, ∑ t ∈ T, π s * π t * a t ^ 2 = ∑ t ∈ T, π t * a t ^ 2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    calc ∑ s ∈ T, π s * π t * a t ^ 2 = ∑ s ∈ T, π s * (π t * a t ^ 2) :=
          Finset.sum_congr rfl fun s _ => by ring
      _ = (∑ s ∈ T, π s) * (π t * a t ^ 2) := by rw [← Finset.sum_mul]
      _ = π t * a t ^ 2 := by rw [h1, one_mul]
  have hc : ∑ s ∈ T, ∑ t ∈ T, π s * π t * (a s * a t) = (∑ s ∈ T, π s * a s) ^ 2 := by
    calc ∑ s ∈ T, ∑ t ∈ T, π s * π t * (a s * a t)
        = ∑ s ∈ T, (π s * a s) * ∑ t ∈ T, π t * a t := by
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun t _ => by ring
      _ = (∑ s ∈ T, π s * a s) * ∑ t ∈ T, π t * a t := by rw [← Finset.sum_mul]
      _ = (∑ s ∈ T, π s * a s) ^ 2 := (sq _).symm
  have hsum : ∑ s ∈ T, ∑ t ∈ T, π s * π t * (a s - a t) ^ 2 =
      ∑ s ∈ T, π s * a s ^ 2 - 2 * (∑ s ∈ T, π s * a s) ^ 2 + ∑ t ∈ T, π t * a t ^ 2 := by
    calc ∑ s ∈ T, ∑ t ∈ T, π s * π t * (a s - a t) ^ 2
        = ∑ s ∈ T, ∑ t ∈ T, (π s * π t * a s ^ 2 - 2 * (π s * π t * (a s * a t)) +
            π s * π t * a t ^ 2) :=
          Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => by ring
      _ = ∑ s ∈ T, ∑ t ∈ T, π s * π t * a s ^ 2 - 2 * ∑ s ∈ T, ∑ t ∈ T, π s * π t * (a s * a t) +
            ∑ s ∈ T, ∑ t ∈ T, π s * π t * a t ^ 2 := by
          simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      _ = _ := by rw [ha, hb, hc]
  have hm : ∑ s ∈ T, π s * (a s - u) ^ 2 =
      ∑ s ∈ T, π s * a s ^ 2 - 2 * u * ∑ s ∈ T, π s * a s + u ^ 2 := by
    calc ∑ s ∈ T, π s * (a s - u) ^ 2
        = ∑ s ∈ T, (π s * a s ^ 2 - 2 * u * (π s * a s) + u ^ 2 * π s) :=
          Finset.sum_congr rfl fun s _ => by ring
      _ = _ := by
          simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, h1]
          ring
  rw [hm, hsum]
  ring

/-- The lower bound of the weighted mean squared distance of a family of vectors from a point by the
separation of the family. -/
theorem variance_lower {κ K : Type*} [Fintype K] (T : Finset κ) (π : κ → ℝ) (hπ : ∀ s, 0 ≤ π s)
    (h1 : ∑ s ∈ T, π s = 1) (w : K → ℝ) (hw : ∀ k, 0 ≤ w k) (a : κ → K → ℝ) (u : K → ℝ)
    (d2 : ℝ) (hd : ∀ s ∈ T, ∀ t ∈ T, s ≠ t → d2 ≤ ∑ k, w k * (a s k - a t k) ^ 2) :
    d2 / 2 * (1 - ∑ s ∈ T, π s ^ 2) ≤ ∑ s ∈ T, π s * ∑ k, w k * (a s k - u k) ^ 2 := by
  -- the identity for each coordinate
  have hk : ∀ k, ∑ s ∈ T, π s * (a s k - u k) ^ 2 =
      (∑ s ∈ T, ∑ t ∈ T, π s * π t * (a s k - a t k) ^ 2) / 2 +
        (∑ s ∈ T, π s * a s k - u k) ^ 2 := fun k =>
    pair_identity T π (fun s => a s k) (u k) h1
  have hL : ∑ s ∈ T, π s * ∑ k, w k * (a s k - u k) ^ 2 =
      ∑ k, w k * ∑ s ∈ T, π s * (a s k - u k) ^ 2 := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun s _ => by ring
  have hP : ∑ k, w k * ((∑ s ∈ T, ∑ t ∈ T, π s * π t * (a s k - a t k) ^ 2) / 2) =
      (∑ s ∈ T, ∑ t ∈ T, π s * π t * ∑ k, w k * (a s k - a t k) ^ 2) / 2 := by
    simp only [Finset.sum_div, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun k _ => by ring
  have hlow : ∑ k, w k * ((∑ s ∈ T, ∑ t ∈ T, π s * π t * (a s k - a t k) ^ 2) / 2) ≤
      ∑ s ∈ T, π s * ∑ k, w k * (a s k - u k) ^ 2 := by
    rw [hL]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [hk k]
    have := mul_nonneg (hw k) (sq_nonneg (∑ s ∈ T, π s * a s k - u k))
    rw [mul_add]
    linarith
  have hsep : d2 * (1 - ∑ s ∈ T, π s ^ 2) ≤
      ∑ s ∈ T, ∑ t ∈ T, π s * π t * ∑ k, w k * (a s k - a t k) ^ 2 := by
    have e1 : ∀ s ∈ T, ∑ t ∈ T, π s * π t * (if s = t then 0 else d2) = d2 * π s * (1 - π s) := by
      intro s hs
      have : ∑ t ∈ T, π s * π t * (if s = t then 0 else d2) =
          ∑ t ∈ T, (π s * d2 * π t - if s = t then π s * d2 * π s else 0) :=
        Finset.sum_congr rfl fun t _ => by
          by_cases h : s = t
          · subst h; simp
          · simp only [h, if_false]; ring
      rw [this, Finset.sum_sub_distrib, ← Finset.mul_sum, h1, Finset.sum_ite_eq, if_pos hs]
      ring
    have e2 : ∑ s ∈ T, d2 * π s * (1 - π s) = d2 * (1 - ∑ s ∈ T, π s ^ 2) := by
      have : ∀ s, d2 * π s * (1 - π s) = d2 * π s - d2 * π s ^ 2 := fun s => by ring
      simp only [this, Finset.sum_sub_distrib, ← Finset.mul_sum, h1]
      ring
    rw [← e2, Finset.sum_congr rfl fun s hs => (e1 s hs).symm]
    refine Finset.sum_le_sum fun s hs => Finset.sum_le_sum fun t ht => ?_
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (hπ s) (hπ t))
    by_cases hst : s = t
    · simp only [hst, if_true]
      exact Finset.sum_nonneg fun k _ => mul_nonneg (hw k) (sq_nonneg _)
    · simp only [hst, if_false]
      exact hd s hs t ht hst
  linarith

/-! ### Helpers of Proposition 464 -/

namespace FiniteLaw
variable {Ω : Type*} [Fintype Ω] (μ : FiniteLaw Ω)

theorem prob_congr_pos {α β : Type*} {U : Ω → α} {V : Ω → β} {a : α} {b : β}
    (h : ∀ ω, 0 < μ.mass ω → (U ω = a ↔ V ω = b)) : μ.prob U a = μ.prob V b := by
  unfold prob
  rw [Finset.sum_filter, Finset.sum_filter]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rcases (μ.nonneg ω).lt_or_eq with hp | hz
  · by_cases h1 : U ω = a
    · rw [if_pos h1, if_pos ((h ω hp).mp h1)]
    · rw [if_neg h1, if_neg (fun h2 => h1 ((h ω hp).mpr h2))]
  · rw [← hz]
    simp

theorem expect_tower_finset {α β : Type*} (t : Finset α) (V : Ω → β) (Y : Ω → α)
    (ht : ∀ ω, 0 < μ.mass ω → Y ω ∈ t) (G : β → α → ℝ) :
    μ.expect (fun ω => G (V ω) (Y ω)) =
      μ.expect (fun ω => ∑ y ∈ t, μ.condProb Y V y (V ω) * G (V ω) y) := by
  have h1 : ∀ ω, 0 < μ.mass ω →
      G (V ω) (Y ω) = ∑ y ∈ t, G (V ω) y * (if Y ω = y then 1 else 0) := by
    intro ω hω
    simp [Finset.sum_ite_eq, ht ω hω]
  calc μ.expect (fun ω => G (V ω) (Y ω))
      = μ.expect (fun ω => ∑ y ∈ t, G (V ω) y * (if Y ω = y then 1 else 0)) :=
        μ.expect_congr_pos _ _ h1
    _ = ∑ y ∈ t, μ.expect (fun ω => G (V ω) y * (if Y ω = y then 1 else 0)) := μ.expect_sum _ _
    _ = ∑ y ∈ t, μ.expect (fun ω => G (V ω) y * μ.condProb Y V y (V ω)) :=
        Finset.sum_congr rfl fun y _ => μ.expect_ind_eq V Y y (fun v => G v y)
    _ = μ.expect (fun ω => ∑ y ∈ t, μ.condProb Y V y (V ω) * G (V ω) y) := by
        rw [expect_sum]
        simp_rw [mul_comm]

theorem expect_mono (f g : Ω → ℝ) (h : ∀ ω, 0 < μ.mass ω → f ω ≤ g ω) :
    μ.expect f ≤ μ.expect g := by
  unfold expect
  refine Finset.sum_le_sum fun ω _ => ?_
  rcases (μ.nonneg ω).lt_or_eq with hp | hz
  · exact mul_le_mul_of_nonneg_left (h ω hp) hp.le
  · rw [← hz]
    simp

theorem expect_eq_zero_pos (f : Ω → ℝ) (h0 : ∀ ω, 0 < μ.mass ω → 0 ≤ f ω)
    (h : μ.expect f = 0) : ∀ ω, 0 < μ.mass ω → f ω = 0 := by
  intro ω hω
  have hnn : ∀ ω', 0 ≤ μ.mass ω' * f ω' := fun ω' => by
    rcases (μ.nonneg ω').lt_or_eq with hp | hz
    · exact mul_nonneg hp.le (h0 ω' hp)
    · rw [← hz]
      simp
  unfold expect at h
  have := (Finset.sum_eq_zero_iff_of_nonneg (fun ω' _ => hnn ω')).mp h ω (mem_univ _)
  rcases mul_eq_zero.mp this with h1 | h1
  · exact absurd h1 hω.ne'
  · exact h1

theorem expect_indicator {α : Type*} (V : Ω → α) (v : α) :
    μ.expect (fun ω => if V ω = v then (1 : ℝ) else 0) = μ.prob V v := by
  unfold expect prob
  rw [Finset.sum_filter]
  exact Finset.sum_congr rfl fun ω _ => by by_cases h : V ω = v <;> simp [h]

theorem expect_cell {α : Type*} (V : Ω → α) (v : α) (K : α → ℝ)
    (hK : ∀ u, K u = if u = v then 1 else 0) (a : ℝ) :
    μ.expect (fun ω => K (V ω) * a) = a * μ.prob V v := by
  rw [← μ.expect_indicator V v, ← μ.expect_const_mul a]
  exact μ.expect_congr_pos _ _ fun ω _ => by rw [hK]; ring

theorem condProb_unit {α : Type*} (U : Ω → α) (a : α) :
    μ.condProb U (fun _ => ()) a () = μ.prob U a := by
  have h1 : μ.prob (fun _ : Ω => ()) () = 1 := by
    unfold prob
    simp [μ.sum_one]
  unfold condProb
  rw [h1, div_one]
  exact μ.prob_congr fun ω => by simp

theorem expect_indep {κ γ : Type*} [Fintype γ] (W : Ω → κ) (C : Ω → γ) (hC : μ.Indep C W)
    (Φ : κ → γ → ℝ) :
    μ.expect (fun ω => Φ (W ω) (C ω)) =
      μ.expect (fun ω => ∑ c, μ.prob C c * Φ (W ω) c) := by
  rw [μ.expect_tower W C (fun w c => Φ w c)]
  refine μ.expect_congr_pos _ _ fun ω hω => ?_
  refine Finset.sum_congr rfl fun c _ => ?_
  have hpw : 0 < μ.prob W (W ω) := μ.prob_pos_of_mass_pos W hω
  have h : μ.condProb C W c (W ω) = μ.prob C c := by
    unfold condProb
    rw [hC c (W ω), mul_div_assoc, div_self hpw.ne', mul_one]
  rw [h]

theorem cell_exists {κ γ : Type*} (W : Ω → κ) (C : Ω → γ) (hC : μ.Indep C W)
    (hν : ∀ c, 0 < μ.prob C c) {ω : Ω} (hω : 0 < μ.mass ω) (c : γ) :
    ∃ ω', 0 < μ.mass ω' ∧ C ω' = c ∧ W ω' = W ω := by
  have hpw : 0 < μ.prob W (W ω) := μ.prob_pos_of_mass_pos W hω
  have hp : 0 < μ.prob (fun ω => (C ω, W ω)) (c, W ω) := by
    rw [hC c (W ω)]
    exact mul_pos (hν c) hpw
  obtain ⟨ω', h1, h2⟩ := μ.exists_mass_pos _ _ hp
  simp only [Prod.mk.injEq] at h1
  exact ⟨ω', h2, h1.1, h1.2⟩

end FiniteLaw

theorem eq_of_kl_zero {W : Type*} [Fintype W] (p q : W → ℝ) (hp : ∀ w, 0 ≤ p w)
    (hq : ∀ w, 0 ≤ q w) (hs : ∀ w, 0 < p w → 0 < q w) (hp1 : ∑ w, p w = 1)
    (hq1 : ∑ w, q w = 1) (h : finiteKL p q = 0) : p = q := by
  have h1 := sq_norm_sub_le_KL p q hp hq hs hp1 hq1
  rw [h] at h1
  have h2 : ∑ w, (p w - q w) ^ 2 = 0 :=
    le_antisymm h1 (Finset.sum_nonneg fun w _ => sq_nonneg _)
  funext w
  have h3 := (Finset.sum_eq_zero_iff_of_nonneg (fun w _ => sq_nonneg (p w - q w))).mp h2 w
    (mem_univ _)
  have h4 : p w - q w = 0 := pow_eq_zero_iff (two_ne_zero) |>.mp h3
  linarith

theorem finiteKL_self {W : Type*} [Fintype W] (p : W → ℝ) : finiteKL p p = 0 := by
  unfold finiteKL
  refine Finset.sum_eq_zero fun w _ => ?_
  by_cases h : p w = 0
  · simp [h]
  · rw [div_self h]
    simp [InformationTheory.klFun_one]

theorem trueLaw_law {Ω ξ γ η : Type*} [Fintype Ω] [Fintype η] (μ : FiniteLaw Ω) (X : Ω → ξ)
    (C : Ω → γ) (Y : Ω → η) {ω : Ω} (hω : 0 < μ.mass ω) :
    (∀ y, 0 ≤ trueLaw μ X C Y (X ω) (C ω) y) ∧ ∑ y, trueLaw μ X C Y (X ω) (C ω) y = 1 :=
  ⟨fun y => μ.condProb_nonneg _ _ _ _,
    μ.sum_condProb Y (fun ω => (X ω, C ω)) (X ω, C ω)
      (show 0 < μ.prob (fun ω => (X ω, C ω)) (X ω, C ω) from
        μ.prob_pos_of_mass_pos _ hω)⟩

theorem excess_zero_terms {Ω ξ γ η ζ : Type*} [Fintype Ω] [Fintype η] (μ : FiniteLaw Ω)
    (X : Ω → ξ) (C : Ω → γ) (Y : Ω → η) (Z : Ω → ζ) (q : ζ → γ → η → ℝ)
    (hadm : AdmissiblePrediction μ X C Y Z q) (h0 : excessLoss μ X C Y Z q = 0) {ω : Ω}
    (hω : 0 < μ.mass ω) : trueLaw μ X C Y (X ω) (C ω) = q (Z ω) (C ω) := by
  have hnn : ∀ ω, 0 < μ.mass ω →
      0 ≤ relEntropy (trueLaw μ X C Y (X ω) (C ω)) (q (Z ω) (C ω)) := fun ω hω =>
    finiteKL_nonneg' _ _ (fun y => μ.condProb_nonneg _ _ _ _) (fun y => (hadm ω hω).1 y)
  have h1 := μ.expect_eq_zero_pos _ hnn h0 ω hω
  obtain ⟨hq0, hq1, hqs⟩ := hadm ω hω
  obtain ⟨hp0, hp1⟩ := trueLaw_law μ X C Y hω
  exact eq_of_kl_zero _ _ hp0 hq0 hqs hp1 hq1 h1

theorem reading_zero_terms {Ω ξ γ η ζ : Type*} [Fintype Ω] [Fintype η] (μ : FiniteLaw Ω)
    (X : Ω → ξ) (C : Ω → γ) (Y : Ω → η) (Z : Ω → ζ) (q : ζ → γ → η → ℝ)
    (hadm : AdmissiblePrediction μ X C Y Z q) (h0 : readingLoss μ C Y Z q = 0) {ω : Ω}
    (hω : 0 < μ.mass ω) :
    (fun y => μ.condProb Y (fun ω => (Z ω, C ω)) y (Z ω, C ω)) = q (Z ω) (C ω) := by
  have hnn : ∀ ω, 0 < μ.mass ω → 0 ≤ relEntropy
      (fun y => μ.condProb Y (fun ω => (Z ω, C ω)) y (Z ω, C ω)) (q (Z ω) (C ω)) :=
    fun ω hω => finiteKL_nonneg' _ _ (fun y => μ.condProb_nonneg _ _ _ _)
      (fun y => (hadm ω hω).1 y)
  have h1 := μ.expect_eq_zero_pos _ hnn h0 ω hω
  obtain ⟨hq0, hq1, _⟩ := hadm ω hω
  exact eq_of_kl_zero _ _ (fun y => μ.condProb_nonneg _ _ _ _)  hq0
    (fun y hy => reading_support μ X C Y Z q hadm hω hy)
    (μ.sum_condProb Y (fun ω => (Z ω, C ω)) (Z ω, C ω)
      (show 0 < μ.prob (fun ω => (Z ω, C ω)) (Z ω, C ω) from μ.prob_pos_of_mass_pos _ hω))
    hq1 h1

/-- The averaging lemma: if all the true laws in a cell `(Z, C) = (z, c)` give the same mass `r` to
`y`, so does the law of `Y` given the cell. -/
theorem condProb_avg {Ω ξ γ η ζ : Type*} [Fintype Ω] [Fintype η] (μ : FiniteLaw Ω)
    (X : Ω → ξ) (C : Ω → γ) (Y : Ω → η) (Z : Ω → ζ)
    (hind : μ.CondIndep Y Z (fun ω => (X ω, C ω))) (y : η) (z : ζ) (c : γ) (r : ℝ)
    (hpos : 0 < μ.prob (fun ω => (Z ω, C ω)) (z, c))
    (hconst : ∀ ω, 0 < μ.mass ω → Z ω = z → C ω = c → trueLaw μ X C Y (X ω) c y = r) :
    μ.condProb Y (fun ω => (Z ω, C ω)) y (z, c) = r := by
  obtain ⟨K, hK⟩ : ∃ K : ζ × γ → ℝ, ∀ u, K u = if u = (z, c) then 1 else 0 := ⟨_, fun _ => rfl⟩
  have e1 := μ.expect_ind_eq (fun ω => (Z ω, C ω)) Y y K
  have e2 := μ.expect_ind_eq (fun ω => (X ω, (Z ω, C ω))) Y y (fun v => K v.2)
  have e12 : μ.expect (fun ω => K (Z ω, C ω) * μ.condProb Y (fun ω => (Z ω, C ω)) y (Z ω, C ω)) =
      μ.expect (fun ω => K (Z ω, C ω) *
        μ.condProb Y (fun ω => (X ω, (Z ω, C ω))) y (X ω, (Z ω, C ω))) := e1.symm.trans e2
  have e3 : μ.expect (fun ω => K (Z ω, C ω) *
      μ.condProb Y (fun ω => (X ω, (Z ω, C ω))) y (X ω, (Z ω, C ω))) =
      μ.expect (fun ω => K (Z ω, C ω) * r) := by
    refine μ.expect_congr_pos _ _ fun ω hω => ?_
    by_cases hk : (Z ω, C ω) = (z, c)
    · have hz : Z ω = z := (Prod.mk.injEq _ _ _ _ ▸ hk).1
      have hc : C ω = c := (Prod.mk.injEq _ _ _ _ ▸ hk).2
      rw [condProb_V_eq μ X C Y Z hind hω y, hc, hconst ω hω hz hc]
    · rw [hK, if_neg hk]
      simp
  have e4 : μ.expect (fun ω => K (Z ω, C ω) * μ.condProb Y (fun ω => (Z ω, C ω)) y (Z ω, C ω)) =
      μ.expect (fun ω => K (Z ω, C ω) * μ.condProb Y (fun ω => (Z ω, C ω)) y (z, c)) := by
    refine μ.expect_congr_pos _ _ fun ω hω => ?_
    by_cases hk : (Z ω, C ω) = (z, c)
    · rw [hk]
    · rw [hK, if_neg hk]
      simp
  have hK' := fun a => μ.expect_cell (fun ω => (Z ω, C ω)) (z, c) K
    (fun u => by rw [hK]; by_cases h : u = (z, c) <;> simp [h]) a
  rw [e4, hK', e3, hK'] at e12
  exact mul_right_cancel₀ hpos.ne' e12

/-! #### Item 1 -/

theorem item1_forward {Ω ξ γ η ζ : Type*} [Fintype Ω] [Fintype η] (μ : FiniteLaw Ω)
    (X : Ω → ξ) (C : Ω → γ) (Y : Ω → η) (Z : Ω → ζ) (q : ζ → γ → η → ℝ)
    (hind : μ.CondIndep Y Z (fun ω => (X ω, C ω))) (hadm : AdmissiblePrediction μ X C Y Z q)
    (hC : μ.Indep C (fun ω => (X ω, Z ω))) (hν : ∀ c, 0 < μ.prob C c)
    (h0 : excessLoss μ X C Y Z q = 0) :
    (∃ s₀ : ζ → γ → η → ℝ, ∀ ω, 0 < μ.mass ω → predictiveFactor μ X C Y ω = s₀ (Z ω)) ∧
      ∀ ω, 0 < μ.mass ω → ∀ c, q (Z ω) c =
        fun y => μ.condProb Y (fun ω => (Z ω, C ω)) y (Z ω, c) := by
  refine ⟨⟨fun z c => q z c, fun ω hω => ?_⟩, fun ω hω c => ?_⟩
  · funext c
    obtain ⟨ω', hω', hc', hw'⟩ := μ.cell_exists (fun ω => (X ω, Z ω)) C hC hν hω c
    simp only [Prod.mk.injEq] at hw'
    have := excess_zero_terms μ X C Y Z q hadm h0 hω'
    rw [hc', hw'.1, hw'.2] at this
    exact this
  · have hR : readingLoss μ C Y Z q = 0 := by
      have h1 := two_components_one μ X C Y Z q hind hadm
      have h2 := μ.condMutualInfo_nonneg Y X (fun ω => (Z ω, C ω))
      have h3 := reading_nonneg μ X C Y Z q hadm
      linarith
    obtain ⟨ω', hω', hc', hw'⟩ := μ.cell_exists (fun ω => (X ω, Z ω)) C hC hν hω c
    simp only [Prod.mk.injEq] at hw'
    have := reading_zero_terms μ X C Y Z q hadm hR hω'
    rw [hc', hw'.2] at this
    exact this.symm

theorem item1_backward {Ω ξ γ η ζ : Type*} [Fintype Ω] [Fintype η] (μ : FiniteLaw Ω)
    (X : Ω → ξ) (C : Ω → γ) (Y : Ω → η) (Z : Ω → ζ) (q : ζ → γ → η → ℝ)
    (hind : μ.CondIndep Y Z (fun ω => (X ω, C ω)))
    (h1 : ∃ s₀ : ζ → γ → η → ℝ, ∀ ω, 0 < μ.mass ω → predictiveFactor μ X C Y ω = s₀ (Z ω))
    (h2 : ∀ ω, 0 < μ.mass ω → ∀ c, q (Z ω) c =
        fun y => μ.condProb Y (fun ω => (Z ω, C ω)) y (Z ω, c)) :
    excessLoss μ X C Y Z q = 0 := by
  obtain ⟨s₀, hs₀⟩ := h1
  unfold excessLoss
  rw [μ.expect_congr_pos _ (fun _ => (0 : ℝ)) fun ω hω => ?_]
  · simp [FiniteLaw.expect]
  · have : trueLaw μ X C Y (X ω) (C ω) = q (Z ω) (C ω) := by
      rw [h2 ω hω (C ω)]
      funext y
      symm
      refine condProb_avg μ X C Y Z hind y (Z ω) (C ω) _
        (μ.prob_pos_of_mass_pos (fun ω => (Z ω, C ω)) hω) fun ω' hω' hz _ => ?_
      have e1 : predictiveFactor μ X C Y ω' (C ω) = s₀ (Z ω) (C ω) := by
        rw [hs₀ ω' hω', hz]
      have e2 : predictiveFactor μ X C Y ω (C ω) = s₀ (Z ω) (C ω) := by
        rw [hs₀ ω hω]
      exact congrFun (e1.trans e2.symm) y
    rw [this]
    exact finiteKL_self _

/-! #### Item 2 -/

theorem log_chain_alg (pxz px pz ps psz : ℝ) (h1 : 0 < pxz) (h2 : 0 < px) (h3 : 0 < pz)
    (h4 : 0 < ps) (h5 : 0 < psz) :
    Real.log (pxz / (px * pz)) = -Real.log ps + Real.log (psz / pz) +
      Real.log ((pxz / ps) / ((px / ps) * (psz / ps))) := by
  have e1 : (pxz / ps) / ((px / ps) * (psz / ps)) = pxz * ps / (px * psz) := by
    field_simp
    ring
  rw [e1, Real.log_div h1.ne' (mul_pos h2 h3).ne', Real.log_div h5.ne' h3.ne',
    Real.log_div (mul_pos h1 h4).ne' (mul_pos h2 h5).ne', Real.log_mul h1.ne' h4.ne',
    Real.log_mul h2.ne' h5.ne', Real.log_mul h2.ne' h3.ne']
  ring

/-- Chain rule for the mutual information when `S` is a function of `X`. -/
theorem mutual_chain {Ω ξ σ ζ : Type*} [Fintype Ω] (μ : FiniteLaw Ω) (X : Ω → ξ) (Z : Ω → ζ)
    (S : Ω → σ) (φ : ξ → σ) (hS : ∀ ω, S ω = φ (X ω)) :
    μ.mutualInfo X Z = μ.entropy S - μ.condEntropy S Z + μ.condMutualInfo X Z S := by
  simp only [FiniteLaw.mutualInfo, FiniteLaw.condMutualInfo, FiniteLaw.entropy,
    FiniteLaw.condEntropy, FiniteLaw.condProb_unit]
  rw [← μ.expect_sub, ← μ.expect_add]
  refine μ.expect_congr_pos _ _ fun ω hω => ?_
  have p1 : 0 < μ.prob (fun ω => (X ω, Z ω)) (X ω, Z ω) := μ.prob_pos_of_mass_pos _ hω
  have p2 : 0 < μ.prob X (X ω) := μ.prob_pos_of_mass_pos _ hω
  have p3 : 0 < μ.prob Z (Z ω) := μ.prob_pos_of_mass_pos _ hω
  have p4 : 0 < μ.prob S (S ω) := μ.prob_pos_of_mass_pos _ hω
  have p5 : 0 < μ.prob (fun ω => (S ω, Z ω)) (S ω, Z ω) := μ.prob_pos_of_mass_pos _ hω
  have E1 : μ.prob (fun ω => ((X ω, Z ω), S ω)) ((X ω, Z ω), S ω) =
      μ.prob (fun ω => (X ω, Z ω)) (X ω, Z ω) :=
    μ.prob_congr fun ω' => by
      simp only [Prod.mk.injEq]
      constructor
      · rintro ⟨⟨h1, h2⟩, _⟩
        exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩
        exact ⟨⟨h1, h2⟩, by rw [hS ω', hS ω, h1]⟩
  have E2 : μ.prob (fun ω => (X ω, S ω)) (X ω, S ω) = μ.prob X (X ω) :=
    μ.prob_congr fun ω' => by
      simp only [Prod.mk.injEq]
      constructor
      · rintro ⟨h1, _⟩
        exact h1
      · intro h1
        exact ⟨h1, by rw [hS ω', hS ω, h1]⟩
  have E3 : μ.prob (fun ω => (Z ω, S ω)) (Z ω, S ω) =
      μ.prob (fun ω => (S ω, Z ω)) (S ω, Z ω) :=
    μ.prob_congr fun ω' => by
      simp only [Prod.mk.injEq]
      tauto
  simp only [FiniteLaw.condProb]
  rw [E1, E2, E3]
  have := log_chain_alg _ _ _ _ _ p1 p2 p3 p4 p5
  linarith

/-! #### Items 3 and 4 -/

theorem condEntropy_eq_zero_of_fun {Ω σ ζ : Type*} [Fintype Ω] (μ : FiniteLaw Ω) (S : Ω → σ)
    (Z : Ω → ζ) (s₀ : ζ → σ) (hs : ∀ ω, 0 < μ.mass ω → S ω = s₀ (Z ω)) :
    μ.condEntropy S Z = 0 := by
  unfold FiniteLaw.condEntropy
  rw [μ.expect_congr_pos _ (fun _ => (0 : ℝ)) fun ω hω => ?_]
  · simp [FiniteLaw.expect]
  · have hp : μ.prob (fun ω => (S ω, Z ω)) (S ω, Z ω) = μ.prob Z (Z ω) :=
      μ.prob_congr_pos fun ω' hω' => by
        simp only [Prod.mk.injEq]
        constructor
        · rintro ⟨_, h⟩
          exact h
        · intro h
          exact ⟨by rw [hs ω' hω', hs ω hω, h], h⟩
    have : μ.condProb S Z (S ω) (Z ω) = 1 := by
      unfold FiniteLaw.condProb
      rw [hp, div_self (μ.prob_pos_of_mass_pos Z hω).ne']
    rw [this]
    simp

theorem entropy_chain {Ω σ ζ : Type*} [Fintype Ω] (μ : FiniteLaw Ω) (S : Ω → σ) (Z : Ω → ζ)
    (s₀ : ζ → σ) (hs : ∀ ω, 0 < μ.mass ω → S ω = s₀ (Z ω)) :
    μ.entropy Z = μ.entropy S + μ.condEntropy Z S := by
  unfold FiniteLaw.entropy FiniteLaw.condEntropy
  rw [← μ.expect_add]
  refine μ.expect_congr_pos _ _ fun ω hω => ?_
  have hp : μ.prob (fun ω => (Z ω, S ω)) (Z ω, S ω) = μ.prob Z (Z ω) :=
    μ.prob_congr_pos fun ω' hω' => by
      simp only [Prod.mk.injEq]
      constructor
      · rintro ⟨h, _⟩
        exact h
      · intro h
        exact ⟨h, by rw [hs ω' hω', hs ω hω, h]⟩
  have p3 : 0 < μ.prob Z (Z ω) := μ.prob_pos_of_mass_pos Z hω
  have p4 : 0 < μ.prob S (S ω) := μ.prob_pos_of_mass_pos S hω
  unfold FiniteLaw.condProb
  rw [hp, Real.log_div p3.ne' p4.ne']
  ring

theorem fun_of_condEntropy_zero {Ω σ ζ : Type*} [Fintype Ω] (μ : FiniteLaw Ω) (Z : Ω → ζ)
    (S : Ω → σ) (h : μ.condEntropy Z S = 0) {ω ω' : Ω} (hω : 0 < μ.mass ω)
    (hω' : 0 < μ.mass ω') (hS : S ω = S ω') : Z ω = Z ω' := by
  have hnn : ∀ ω, 0 < μ.mass ω → 0 ≤ -Real.log (μ.condProb Z S (Z ω) (S ω)) := fun ω hω => by
    have := Real.log_nonpos (μ.condProb_nonneg Z S (Z ω) (S ω)) (μ.condProb_le_one Z S _ _)
    linarith
  have h1 := μ.expect_eq_zero_pos _ hnn h ω hω
  have h2 : Real.log (μ.condProb Z S (Z ω) (S ω)) = 0 := by linarith
  have h3 : μ.condProb Z S (Z ω) (S ω) = 1 :=
    Real.eq_one_of_pos_of_log_eq_zero (μ.condProb_pos Z S hω) h2
  have h4 := μ.condProb_mul_prob Z S (Z ω) (S ω)
  rw [h3, one_mul] at h4
  by_contra hne
  have hlt : μ.prob (fun ω => (Z ω, S ω)) (Z ω, S ω) < μ.prob S (S ω) := by
    unfold FiniteLaw.prob
    refine Finset.sum_lt_sum_of_subset ?_ (Finset.mem_filter.mpr ⟨mem_univ ω', hS.symm⟩) ?_
      hω' ?_
    · intro x hx
      simp only [mem_filter, mem_univ, true_and, Prod.mk.injEq] at hx ⊢
      exact hx.2
    · intro hmem
      simp only [mem_filter, mem_univ, true_and, Prod.mk.injEq] at hmem
      exact hne hmem.1.symm
    · intro j _ _
      exact μ.nonneg j
  linarith

/-! #### Item 5 -/

theorem separationSq_le {Ω γ η : Type*} [Fintype Ω] [Fintype γ] [Fintype η] (μ : FiniteLaw Ω)
    (C : Ω → γ) (S : Ω → γ → η → ℝ) {s t : γ → η → ℝ} (hs : s ∈ attainedClasses μ S)
    (ht : t ∈ attainedClasses μ S) (hst : s ≠ t) :
    separationSq μ C S ≤ ∑ c, μ.prob C c * ∑ y, (s c y - t c y) ^ 2 := by
  unfold separationSq
  refine csInf_le (Finset.bddBelow _) ?_
  rw [Finset.mem_coe, Finset.mem_image]
  exact ⟨(s, t), Finset.mem_offDiag.mpr ⟨hs, ht, hst⟩, rfl⟩

theorem separationSq_pos {Ω γ η : Type*} [Fintype Ω] [Fintype γ] [Fintype η] (μ : FiniteLaw Ω)
    (C : Ω → γ) (S : Ω → γ → η → ℝ) (hν : ∀ c, 0 < μ.prob C c)
    (h2 : 2 ≤ (attainedClasses μ S).card) : 0 < separationSq μ C S := by
  obtain ⟨s, hs, t, ht, hst⟩ := Finset.one_lt_card.mp h2
  have hne : ((attainedClasses μ S).offDiag.image
      fun st => ∑ c, μ.prob C c * ∑ y, (st.1 c y - st.2 c y) ^ 2).Nonempty :=
    ⟨_, Finset.mem_image_of_mem _
      (show (s, t) ∈ (attainedClasses μ S).offDiag from Finset.mem_offDiag.mpr ⟨hs, ht, hst⟩)⟩
  have hmem := hne.csInf_mem
  unfold separationSq
  obtain ⟨st, hst', hval⟩ := Finset.mem_image.mp hmem
  rw [← hval]
  have hne2 : st.1 ≠ st.2 := (Finset.mem_offDiag.mp hst').2.2
  obtain ⟨c0, y0, hy0⟩ : ∃ c y, st.1 c y ≠ st.2 c y := by
    by_contra hcon
    push_neg at hcon
    exact hne2 (funext fun c => funext fun y => hcon c y)
  refine Finset.sum_pos' (fun c _ => mul_nonneg (hν c).le
    (Finset.sum_nonneg fun y _ => sq_nonneg _)) ⟨c0, mem_univ _, mul_pos (hν c0) ?_⟩
  exact Finset.sum_pos' (fun y _ => sq_nonneg _) ⟨y0, mem_univ _, by
    have := sub_ne_zero.mpr hy0
    positivity⟩

theorem mem_attained {Ω σ : Type*} [Fintype Ω] (μ : FiniteLaw Ω) (S : Ω → σ) {ω : Ω}
    (hω : 0 < μ.mass ω) : S ω ∈ attainedClasses μ S :=
  Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem S (mem_univ ω), μ.prob_pos_of_mass_pos S hω⟩

theorem sum_attained {Ω σ ζ : Type*} [Fintype Ω] (μ : FiniteLaw Ω) (S : Ω → σ) (Z : Ω → ζ)
    {ω : Ω} (hω : 0 < μ.mass ω) :
    ∑ s ∈ attainedClasses μ S, μ.condProb S Z s (Z ω) = 1 := by
  have hpz : 0 < μ.prob Z (Z ω) := μ.prob_pos_of_mass_pos Z hω
  unfold FiniteLaw.condProb
  rw [← Finset.sum_div, div_eq_one_iff_eq hpz.ne']
  have key : ∀ s, μ.prob (fun ω => (S ω, Z ω)) (s, Z ω) =
      ∑ ω', if S ω' = s ∧ Z ω' = Z ω then μ.mass ω' else 0 := by
    intro s
    unfold FiniteLaw.prob
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun ω' _ => ?_
    by_cases h : (S ω', Z ω') = (s, Z ω)
    · rw [if_pos h, if_pos (by simpa only [Prod.mk.injEq] using h)]
    · rw [if_neg h, if_neg (by simpa only [Prod.mk.injEq] using h)]
  simp only [key]
  rw [Finset.sum_comm]
  unfold FiniteLaw.prob
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun ω' _ => ?_
  by_cases hz : Z ω' = Z ω
  · rcases (μ.nonneg ω').lt_or_eq with hp | h0
    · have hm := mem_attained μ S hp
      simp [hz, hm]
    · rw [← h0]
      simp
  · simp [hz]

theorem prod_sum_eq {γ η : Type*} [Fintype γ] [Fintype η] (w : γ → ℝ) (f : γ → η → ℝ) :
    ∑ k : γ × η, w k.1 * f k.1 k.2 = ∑ c, w c * ∑ y, f c y := by
  rw [Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun c _ => by rw [Finset.mul_sum]

theorem excess_ge_separation {Ω ξ γ η ζ : Type*} [Fintype Ω] [Fintype γ] [Fintype η]
    (μ : FiniteLaw Ω) (X : Ω → ξ) (C : Ω → γ) (Y : Ω → η) (Z : Ω → ζ) (q : ζ → γ → η → ℝ)
    (S : Ω → γ → η → ℝ) (hSω : ∀ ω c, S ω c = trueLaw μ X C Y (X ω) c)
    (hadm : AdmissiblePrediction μ X C Y Z q) (hC : μ.Indep C (fun ω => (X ω, Z ω))) :
    separationSq μ C S / 2 * μ.expect (fun ω => 1 - ∑ s ∈ attainedClasses μ S,
      μ.condProb S Z s (Z ω) ^ 2) ≤ excessLoss μ X C Y Z q := by
  have h1 : μ.expect (fun ω => ∑ y, (trueLaw μ X C Y (X ω) (C ω) y - q (Z ω) (C ω) y) ^ 2) ≤
      excessLoss μ X C Y Z q := by
    refine μ.expect_mono _ _ fun ω hω => ?_
    obtain ⟨hq0, hq1, hqs⟩ := hadm ω hω
    obtain ⟨hp0, hp1⟩ := trueLaw_law μ X C Y hω
    exact sq_norm_sub_le_KL _ _ hp0 hq0 hqs hp1 hq1
  have h2 : μ.expect (fun ω => ∑ y, (trueLaw μ X C Y (X ω) (C ω) y - q (Z ω) (C ω) y) ^ 2) =
      μ.expect (fun ω => ∑ c, μ.prob C c * ∑ y, (S ω c y - q (Z ω) c y) ^ 2) := by
    have := μ.expect_indep (fun ω => (X ω, Z ω)) C hC
      (fun w c => ∑ y, (trueLaw μ X C Y w.1 c y - q w.2 c y) ^ 2)
    refine this.trans (μ.expect_congr_pos _ _ fun ω _ => ?_)
    simp only [hSω]
  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ : ζ → (γ → η → ℝ) → ℝ, ∀ z s,
      Ψ z s = ∑ c, μ.prob C c * ∑ y, (s c y - q z c y) ^ 2 := ⟨_, fun _ _ => rfl⟩
  have h3 : μ.expect (fun ω => ∑ c, μ.prob C c * ∑ y, (S ω c y - q (Z ω) c y) ^ 2) =
      μ.expect (fun ω => ∑ s ∈ attainedClasses μ S, μ.condProb S Z s (Z ω) * Ψ (Z ω) s) := by
    have := μ.expect_tower_finset (attainedClasses μ S) Z S
      (fun ω hω => mem_attained μ S hω) Ψ
    refine Eq.trans ?_ this
    exact μ.expect_congr_pos _ _ fun ω _ => (hΨ _ _).symm
  have h4 : ∀ ω, 0 < μ.mass ω → separationSq μ C S / 2 *
      (1 - ∑ s ∈ attainedClasses μ S, μ.condProb S Z s (Z ω) ^ 2) ≤
      ∑ s ∈ attainedClasses μ S, μ.condProb S Z s (Z ω) * Ψ (Z ω) s := by
    intro ω hω
    have := variance_lower (attainedClasses μ S) (fun s => μ.condProb S Z s (Z ω))
      (fun s => μ.condProb_nonneg _ _ _ _) (sum_attained μ S Z hω)
      (fun k : γ × η => μ.prob C k.1) (fun k => μ.prob_nonneg _ _) (fun s k => s k.1 k.2)
      (fun k => q (Z ω) k.1 k.2) (separationSq μ C S) ?_
    · refine le_of_le_of_eq this (Finset.sum_congr rfl fun s _ => ?_)
      rw [hΨ]
      exact congrArg _ (prod_sum_eq (fun c => μ.prob C c) (fun c y => (s c y - q (Z ω) c y) ^ 2))
    · intro s hs t ht hst
      refine le_of_le_of_eq (separationSq_le μ C S hs ht hst) ?_
      exact (prod_sum_eq (fun c => μ.prob C c) (fun c y => (s c y - t c y) ^ 2)).symm
  calc separationSq μ C S / 2 * μ.expect (fun ω => 1 - ∑ s ∈ attainedClasses μ S,
        μ.condProb S Z s (Z ω) ^ 2)
      = μ.expect (fun ω => separationSq μ C S / 2 * (1 - ∑ s ∈ attainedClasses μ S,
        μ.condProb S Z s (Z ω) ^ 2)) := (μ.expect_const_mul _ _).symm
    _ ≤ μ.expect (fun ω => ∑ s ∈ attainedClasses μ S, μ.condProb S Z s (Z ω) * Ψ (Z ω) s) :=
        μ.expect_mono _ _ h4
    _ = _ := h3.symm
    _ = _ := h2.symm
    _ ≤ _ := h1

theorem recovery_le {Ω σ ζ : Type*} [Fintype Ω] (μ : FiniteLaw Ω) (S : Ω → σ) (Z : Ω → ζ) :
    recoveryError μ S Z ≤ μ.expect (fun ω => 1 - ∑ s ∈ attainedClasses μ S,
      μ.condProb S Z s (Z ω) ^ 2) := by
  refine μ.expect_mono _ _ fun ω hω => ?_
  have hsum := sum_attained μ S Z hω
  have hb : BddAbove (Set.range fun s : attainedClasses μ S => μ.condProb S Z s.1 (Z ω)) :=
    (Set.finite_range _).bddAbove
  have hle : ∀ s ∈ attainedClasses μ S, μ.condProb S Z s (Z ω) ≤
      ⨆ s : attainedClasses μ S, μ.condProb S Z s.1 (Z ω) := fun s hs => le_ciSup hb ⟨s, hs⟩
  have h1 : ∑ s ∈ attainedClasses μ S, μ.condProb S Z s (Z ω) ^ 2 ≤
      ⨆ s : attainedClasses μ S, μ.condProb S Z s.1 (Z ω) := by
    calc ∑ s ∈ attainedClasses μ S, μ.condProb S Z s (Z ω) ^ 2
        ≤ ∑ s ∈ attainedClasses μ S, μ.condProb S Z s (Z ω) *
            ⨆ s : attainedClasses μ S, μ.condProb S Z s.1 (Z ω) :=
          Finset.sum_le_sum fun s hs => by
            rw [sq]
            exact mul_le_mul_of_nonneg_left (hle s hs) (μ.condProb_nonneg _ _ _ _)
      _ = _ := by rw [← Finset.sum_mul, hsum, one_mul]
  show 1 - ⨆ s : attainedClasses μ S, μ.condProb S Z s.1 (Z ω) ≤ _
  linarith

/-! #### Item 6 -/

theorem expect_const {Ω : Type*} [Fintype Ω] (μ : FiniteLaw Ω) (c : ℝ) :
    μ.expect (fun _ => c) = c := by
  unfold FiniteLaw.expect
  rw [← Finset.sum_mul, μ.sum_one, one_mul]

theorem fano_bound (fano : FanoInequality.{u}) {Ω γ η ζ ξ : Type u} [Fintype Ω]
    [Fintype γ] [Fintype η] (μ : FiniteLaw Ω) (X : Ω → ξ) (C : Ω → γ) (Y : Ω → η)
    (Z : Ω → ζ) (q : ζ → γ → η → ℝ) (S : Ω → γ → η → ℝ)
    (hSω : ∀ ω c, S ω c = trueLaw μ X C Y (X ω) c) (hadm : AdmissiblePrediction μ X C Y Z q)
    (hC : μ.Indep C (fun ω => (X ω, Z ω))) (hν : ∀ c, 0 < μ.prob C c)
    (hcard : 2 ≤ (attainedClasses μ S).card) :
    μ.condEntropy S Z ≤
      Real.binEntropy (min (2 * excessLoss μ X C Y Z q / separationSq μ C S)
          (1 - 1 / ((attainedClasses μ S).card : ℝ))) +
        min (2 * excessLoss μ X C Y Z q / separationSq μ C S)
          (1 - 1 / ((attainedClasses μ S).card : ℝ)) *
          Real.log ((attainedClasses μ S).card - 1) := by
  have hd2 := separationSq_pos μ C S hν hcard
  have hne : (attainedClasses μ S).Nonempty := Finset.card_pos.mp (by omega)
  have hex : ∀ z, ∃ s ∈ attainedClasses μ S, ∀ s' ∈ attainedClasses μ S,
      μ.condProb S Z s' z ≤ μ.condProb S Z s z := fun z =>
    Finset.exists_max_image (attainedClasses μ S) (fun s => μ.condProb S Z s z) hne
  choose est hest hmax using hex
  have hn : (2 : ℝ) ≤ ((attainedClasses μ S).card : ℝ) := by exact_mod_cast hcard
  have hnpos : (0 : ℝ) < ((attainedClasses μ S).card : ℝ) := by linarith
  have hΔ0 : 0 ≤ excessLoss μ X C Y Z q :=
    μ.expect_nonneg _ fun ω hω => finiteKL_nonneg' _ _
      (fun y => μ.condProb_nonneg _ _ _ _) (fun y => (hadm ω hω).1 y)
  -- the error probability of the maximum a posteriori estimator
  have hPe : μ.expect (fun ω => if est (Z ω) = S ω then (0 : ℝ) else 1) =
      μ.expect (fun ω => 1 - μ.condProb S Z (est (Z ω)) (Z ω)) := by
    have := μ.expect_tower_finset (attainedClasses μ S) Z S
      (fun ω hω => mem_attained μ S hω) (fun z s => if est z = s then (0 : ℝ) else 1)
    refine this.trans (μ.expect_congr_pos _ _ fun ω hω => ?_)
    have e : ∀ s, μ.condProb S Z s (Z ω) * (if est (Z ω) = s then (0 : ℝ) else 1) =
        μ.condProb S Z s (Z ω) - (if est (Z ω) = s then μ.condProb S Z s (Z ω) else 0) :=
      fun s => by split_ifs <;> ring
    simp only [e, Finset.sum_sub_distrib, sum_attained μ S Z hω, Finset.sum_ite_eq,
      if_pos (hest (Z ω))]
  have hmaxω : ∀ ω, ∀ s ∈ attainedClasses μ S,
      μ.condProb S Z s (Z ω) ≤ μ.condProb S Z (est (Z ω)) (Z ω) := fun ω s hs =>
    hmax (Z ω) s hs
  have hrec : recoveryError μ S Z =
      μ.expect (fun ω => 1 - μ.condProb S Z (est (Z ω)) (Z ω)) := by
    refine μ.expect_congr_pos _ _ fun ω hω => ?_
    have hb : BddAbove (Set.range fun s : attainedClasses μ S => μ.condProb S Z s.1 (Z ω)) :=
      (Set.finite_range _).bddAbove
    haveI : Nonempty (attainedClasses μ S) := ⟨⟨est (Z ω), hest _⟩⟩
    have : (⨆ s : attainedClasses μ S, μ.condProb S Z s.1 (Z ω)) =
        μ.condProb S Z (est (Z ω)) (Z ω) :=
      le_antisymm (ciSup_le fun s => hmaxω ω s.1 s.2) (le_ciSup hb ⟨est (Z ω), hest _⟩)
    rw [this]
  set Pe := μ.expect (fun ω => if est (Z ω) = S ω then (0 : ℝ) else 1) with hPedef
  have hPe1 : Pe ≤ μ.expect (fun ω => 1 - ∑ s ∈ attainedClasses μ S,
      μ.condProb S Z s (Z ω) ^ 2) := by
    refine hPe.trans_le ?_
    rw [← hrec]
    exact recovery_le μ S Z
  have hsep := excess_ge_separation μ X C Y Z q S hSω hadm hC
  have hPe2 : Pe ≤ 2 * excessLoss μ X C Y Z q / separationSq μ C S := by
    rw [le_div_iff₀ hd2]
    nlinarith [mul_le_mul_of_nonneg_left hPe1 (by linarith : 0 ≤ separationSq μ C S / 2)]
  have hPe3 : Pe ≤ 1 - 1 / ((attainedClasses μ S).card : ℝ) := by
    refine hPe.trans_le ?_
    calc μ.expect (fun ω => 1 - μ.condProb S Z (est (Z ω)) (Z ω))
        ≤ μ.expect (fun _ => 1 - 1 / ((attainedClasses μ S).card : ℝ)) := by
          refine μ.expect_mono _ _ fun ω hω => ?_
          have h1 : (1 : ℝ) ≤ ((attainedClasses μ S).card : ℝ) * μ.condProb S Z (est (Z ω)) (Z ω) := by
            have := Finset.sum_le_card_nsmul (attainedClasses μ S)
              (fun s => μ.condProb S Z s (Z ω)) (μ.condProb S Z (est (Z ω)) (Z ω))
              (hmaxω ω)
            rw [sum_attained μ S Z hω, nsmul_eq_mul] at this
            exact this
          have h2 : 1 / ((attainedClasses μ S).card : ℝ) ≤ μ.condProb S Z (est (Z ω)) (Z ω) := by
            rw [div_le_iff₀ hnpos]
            linarith
          linarith
      _ = _ := expect_const μ _
  have hPe0 : 0 ≤ Pe := by
    refine le_of_le_of_eq ?_ hPe.symm
    exact μ.expect_nonneg _ fun ω hω => by
      have := μ.condProb_le_one S Z (est (Z ω)) (Z ω)
      linarith
  have hF := fano Ω (γ → η → ℝ) ζ μ S Z est hest
  have hq : ∀ p : ℝ, Real.qaryEntropy (attainedClasses μ S).card p =
      Real.binEntropy p + p * Real.log ((attainedClasses μ S).card - 1) := by
    intro p
    unfold Real.qaryEntropy
    push_cast
    ring
  set e := min (2 * excessLoss μ X C Y Z q / separationSq μ C S)
    (1 - 1 / ((attainedClasses μ S).card : ℝ)) with he
  have he0 : 0 ≤ e := le_min (div_nonneg (by linarith) hd2.le) (by
    have : 1 / ((attainedClasses μ S).card : ℝ) ≤ 1 := by
      rw [div_le_one hnpos]
      linarith
    linarith)
  have he1 : e ≤ 1 - 1 / ((attainedClasses μ S).card : ℝ) := min_le_right _ _
  have hPee : Pe ≤ e := le_min hPe2 hPe3
  have hmono := (Real.qaryEntropy_strictMonoOn (q := (attainedClasses μ S).card) hcard).monotoneOn
    ⟨hPe0, hPe3⟩ ⟨he0, he1⟩ hPee
  rw [hq, hq] at hmono
  refine le_trans hF ?_
  convert hmono

/-! ### Helpers of Corollary 473 -/

section Transfer
variable {E₁ : Type*} {E₂ : Type*}
  [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
  {η B : Type*} [Fintype η]

theorem levelMass_differentiableAt (Q : E₂ → η → ℝ) (g : ℕ → η → B) (j : ℕ) (x : E₂) (b : B)
    (hdiff : ∀ y, DifferentiableAt ℝ (fun z' => Q z' y) x) :
    DifferentiableAt ℝ (fun z => levelMass Q g j z b) x := by
  unfold levelMass
  exact DifferentiableAt.sum fun y _ => hdiff y

theorem levelMass_pos (Q : E₂ → η → ℝ) (g : ℕ → η → B) (j : ℕ) (x : E₂) (y : η)
    (hpos : ∀ y, 0 < Q x y) : 0 < levelMass Q g j x (g j y) := by
  unfold levelMass
  exact Finset.sum_pos (fun y' _ => hpos y') ⟨y, by simp⟩

theorem levelCond_congr (Q₁ : E₁ → η → ℝ) (Q₂ : E₂ → η → ℝ) (g : ℕ → η → B) (j : ℕ) (z : E₁)
    (w : E₂) (y : η) (h : Q₁ z = Q₂ w) : levelCond Q₁ g j z y = levelCond Q₂ g j w y := by
  unfold levelCond levelMass
  rw [h]

theorem levelMass_congr (Q₁ : E₁ → η → ℝ) (Q₂ : E₂ → η → ℝ) (g : ℕ → η → B) (j : ℕ) (z : E₁)
    (w : E₂) (b : B) (h : Q₁ z = Q₂ w) : levelMass Q₁ g j z b = levelMass Q₂ g j w b := by
  unfold levelMass
  rw [h]

theorem levelMass_fderiv_transfer (Q₁ : E₁ → η → ℝ) (Q₂ : E₂ → η → ℝ) (F : E₁ → E₂) (z₀ : E₁)
    (g : ℕ → η → B) (j : ℕ) (b : B) (hF : DifferentiableAt ℝ F z₀)
    (hdiff : ∀ y, DifferentiableAt ℝ (fun z' => Q₂ z' y) (F z₀))
    (hQ : ∀ᶠ z in nhds z₀, Q₁ z = Q₂ (F z)) (v : E₁) :
    fderiv ℝ (fun z => levelMass Q₁ g j z b) z₀ v =
      fderiv ℝ (fun w => levelMass Q₂ g j w b) (F z₀) (fderiv ℝ F z₀ v) := by
  have e : (fun z => levelMass Q₁ g j z b) =ᶠ[nhds z₀] fun z => levelMass Q₂ g j (F z) b :=
    hQ.mono fun z hz => levelMass_congr Q₁ Q₂ g j z (F z) b hz
  rw [e.fderiv_eq]
  have := fderiv_comp z₀ (levelMass_differentiableAt Q₂ g j (F z₀) b hdiff) hF
  exact congrArg (fun L => L v) this

theorem levelScore_transfer (Q₁ : E₁ → η → ℝ) (Q₂ : E₂ → η → ℝ) (F : E₁ → E₂) (z₀ : E₁)
    (g : ℕ → η → B) (j : ℕ) (hF : DifferentiableAt ℝ F z₀) (hpos : ∀ y, 0 < Q₂ (F z₀) y)
    (hdiff : ∀ y, DifferentiableAt ℝ (fun z' => Q₂ z' y) (F z₀))
    (hQ : ∀ᶠ z in nhds z₀, Q₁ z = Q₂ (F z)) (v : E₁) (y : η) :
    levelScore Q₁ g j z₀ v y =
      levelScore Q₂ g j (F z₀) (fderiv ℝ F z₀ v) y := by
  have e : (fun z => Real.log (levelCond Q₁ g j z y)) =ᶠ[nhds z₀]
      fun z => Real.log (levelCond Q₂ g j (F z) y) :=
    hQ.mono fun z hz => by
      show Real.log _ = Real.log _
      rw [levelCond_congr Q₁ Q₂ g j z (F z) y hz]
  unfold levelScore
  rw [e.fderiv_eq]
  have hM1 := levelMass_pos Q₂ g j (F z₀) y hpos
  have hM2 := levelMass_pos Q₂ g (j - 1) (F z₀) y hpos
  have hd : DifferentiableAt ℝ (fun w => Real.log (levelCond Q₂ g j w y)) (F z₀) := by
    refine DifferentiableAt.log ?_ (div_pos hM1 hM2).ne'
    show DifferentiableAt ℝ (fun w => levelMass Q₂ g j w (g j y) /
      levelMass Q₂ g (j - 1) w (g (j - 1) y)) (F z₀)
    simp only [div_eq_mul_inv]
    exact (levelMass_differentiableAt Q₂ g j (F z₀) (g j y) hdiff).mul
      ((levelMass_differentiableAt Q₂ g (j - 1) (F z₀) (g (j - 1) y) hdiff).inv hM2.ne')
  have := fderiv_comp z₀ hd hF
  exact congrArg (fun L => L v) this

theorem levelFisherForm_transfer (Q₁ : E₁ → η → ℝ) (Q₂ : E₂ → η → ℝ) (F : E₁ → E₂) (z₀ : E₁)
    (g : ℕ → η → B) (j : ℕ) (hF : DifferentiableAt ℝ F z₀) (hpos : ∀ y, 0 < Q₂ (F z₀) y)
    (hdiff : ∀ y, DifferentiableAt ℝ (fun z' => Q₂ z' y) (F z₀))
    (hQ : ∀ᶠ z in nhds z₀, Q₁ z = Q₂ (F z)) (v w : E₁) :
    levelFisherForm Q₁ g j z₀ v w =
      levelFisherForm Q₂ g j (F z₀) (fderiv ℝ F z₀ v) (fderiv ℝ F z₀ w) := by
  have h0 : Q₁ z₀ = Q₂ (F z₀) := hQ.self_of_nhds
  unfold levelFisherForm
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [levelScore_transfer Q₁ Q₂ F z₀ g j hF hpos hdiff hQ v y,
    levelScore_transfer Q₁ Q₂ F z₀ g j hF hpos hdiff hQ w y, h0]

theorem levelKernel_transfer (Q₁ : E₁ → η → ℝ) (Q₂ : E₂ → η → ℝ) (F : E₁ → E₂) (z₀ : E₁)
    (g : ℕ → η → B) (j : ℕ) (hF : DifferentiableAt ℝ F z₀)
    (hdiff : ∀ y, DifferentiableAt ℝ (fun z' => Q₂ z' y) (F z₀))
    (hQ : ∀ᶠ z in nhds z₀, Q₁ z = Q₂ (F z)) :
    levelKernel Q₁ g j z₀ =
      (levelKernel Q₂ g j (F z₀)).comap (fderiv ℝ F z₀ : E₁ →L[ℝ] E₂).toLinearMap := by
  ext v
  simp only [levelKernel, Submodule.mem_iInf, Submodule.mem_comap, LinearMap.mem_ker,
    ContinuousLinearMap.coe_coe]
  refine forall_congr' fun b => ?_
  rw [levelMass_fderiv_transfer Q₁ Q₂ F z₀ g j b hF hdiff hQ v]

end Transfer

/-! ### Helpers of Proposition 472 -/

section Fisher
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {η B : Type*} [Fintype η]

theorem coarse_le (g : ℕ → η → B) (m : ℕ) (hg : IsObservationHierarchy m g) :
    ∀ d i, i + d ≤ m → ∀ y y', g (i + d) y = g (i + d) y' → g i y = g i y' := by
  intro d
  induction d with
  | zero => intro i _ y y' h; exact h
  | succ d ih =>
    intro i hi y y' h
    have h1 : g (i + d) y = g (i + d) y' := hg.coarser (i + d) (by omega) y y' h
    exact ih i (by omega) y y' h1

theorem coarse_of_le (g : ℕ → η → B) (m : ℕ) (hg : IsObservationHierarchy m g) {i k : ℕ}
    (hik : i ≤ k) (hk : k ≤ m) {y y' : η} (h : g k y = g k y') : g i y = g i y' := by
  have := coarse_le g m hg (k - i) i (by omega) y y'
  have e : i + (k - i) = k := by omega
  rw [e] at this
  exact this h

theorem levelProj_congr (Q : E → η → ℝ) (g : ℕ → η → B) (j : ℕ) (z : E) (φ : η → ℝ) {y y' : η}
    (h : g j y = g j y') : levelProj Q g j z φ y = levelProj Q g j z φ y' := by
  unfold levelProj
  rw [h]

/-- `Π_j` is self-adjoint on the functions that are constant on the cells of `C_j`. -/
theorem levelProj_cell_sum (Q : E → η → ℝ) (g : ℕ → η → B) (j : ℕ) (z : E)
    (hpos : ∀ y, 0 < Q z y) (a φ : η → ℝ) (ha : ∀ y y', g j y = g j y' → a y = a y') :
    ∑ y, Q z y * a y * levelProj Q g j z φ y = ∑ y, Q z y * a y * φ y := by
  have hM : ∀ y, 0 < levelMass Q g j z (g j y) := fun y => levelMass_pos Q g j z y hpos
  have h1 : ∀ y, Q z y * a y * levelProj Q g j z φ y =
      ∑ y', if g j y' = g j y then
        Q z y * a y / levelMass Q g j z (g j y) * (Q z y' * φ y') else 0 := by
    intro y
    unfold levelProj
    calc Q z y * a y * ((∑ y' ∈ univ.filter (fun y' => g j y' = g j y), Q z y' * φ y') /
          levelMass Q g j z (g j y))
        = (Q z y * a y / levelMass Q g j z (g j y)) *
            ∑ y' ∈ univ.filter (fun y' => g j y' = g j y), Q z y' * φ y' := by ring
      _ = (Q z y * a y / levelMass Q g j z (g j y)) *
            ∑ y', if g j y' = g j y then Q z y' * φ y' else 0 := by rw [Finset.sum_filter]
      _ = ∑ y', (Q z y * a y / levelMass Q g j z (g j y)) *
            (if g j y' = g j y then Q z y' * φ y' else 0) := Finset.mul_sum _ _ _
      _ = _ := Finset.sum_congr rfl fun y' _ => by rw [mul_ite, mul_zero]
  calc ∑ y, Q z y * a y * levelProj Q g j z φ y
      = ∑ y, ∑ y', if g j y' = g j y then
          Q z y * a y / levelMass Q g j z (g j y) * (Q z y' * φ y') else 0 :=
        Finset.sum_congr rfl fun y _ => h1 y
    _ = ∑ y', ∑ y, if g j y' = g j y then
          Q z y * a y / levelMass Q g j z (g j y) * (Q z y' * φ y') else 0 := Finset.sum_comm
    _ = ∑ y', Q z y' * a y' * φ y' := by
        refine Finset.sum_congr rfl fun y' _ => ?_
        have h2 : ∀ y, (if g j y' = g j y then
            Q z y * a y / levelMass Q g j z (g j y) * (Q z y' * φ y') else 0) =
            (if g j y = g j y' then Q z y else 0) *
              (a y' / levelMass Q g j z (g j y') * (Q z y' * φ y')) := by
          intro y
          by_cases h : g j y = g j y'
          · rw [if_pos h.symm, if_pos h, ha y y' h, h]
            ring
          · rw [if_neg (fun h' => h h'.symm), if_neg h]
            ring
        rw [Finset.sum_congr rfl fun y _ => h2 y, ← Finset.sum_mul, ← Finset.sum_filter]
        have e : ∑ y ∈ univ.filter (fun y => g j y = g j y'), Q z y =
            levelMass Q g j z (g j y') := rfl
        rw [e]
        have hne := (hM y').ne'
        have key : levelMass Q g j z (g j y') *
            (a y' / levelMass Q g j z (g j y') * (Q z y' * φ y')) = a y' * (Q z y' * φ y') := by
          rw [div_mul_eq_mul_div, mul_div_assoc', mul_div_cancel_left₀ _ hne]
        rw [key]
        ring

theorem fiber_sum_proj (Q : E → η → ℝ) (g : ℕ → η → B) (i j : ℕ) (z : E)
    (hpos : ∀ y, 0 < Q z y) (φ : η → ℝ) (hij : ∀ y y', g j y = g j y' → g i y = g i y')
    (y : η) :
    ∑ y' ∈ univ.filter (fun y' => g i y' = g i y), Q z y' * levelProj Q g j z φ y' =
      ∑ y' ∈ univ.filter (fun y' => g i y' = g i y), Q z y' * φ y' := by
  have h := levelProj_cell_sum Q g j z hpos (fun y' => if g i y' = g i y then (1 : ℝ) else 0) φ
    (fun y1 y2 h => by
      have h' := hij y1 y2 h
      simp only [h'])
  rw [Finset.sum_filter, Finset.sum_filter]
  calc _ = ∑ y', Q z y' * (if g i y' = g i y then (1 : ℝ) else 0) *
        levelProj Q g j z φ y' := Finset.sum_congr rfl fun y' _ => by split_ifs <;> simp
    _ = ∑ y', Q z y' * (if g i y' = g i y then (1 : ℝ) else 0) * φ y' := h
    _ = _ := Finset.sum_congr rfl fun y' _ => by split_ifs <;> simp

theorem levelProj_tower (Q : E → η → ℝ) (g : ℕ → η → B) (j : ℕ) (z : E)
    (hpos : ∀ y, 0 < Q z y) (φ : η → ℝ)
    (hj : ∀ y y', g j y = g j y' → g (j - 1) y = g (j - 1) y') (y : η) :
    levelProj Q g (j - 1) z (levelProj Q g j z φ) y = levelProj Q g (j - 1) z φ y := by
  have h := fiber_sum_proj Q g (j - 1) j z hpos φ hj y
  unfold levelProj at h ⊢
  rw [h]

theorem levelProj_cross (Q : E → η → ℝ) (g : ℕ → η → B) (j : ℕ) (z : E)
    (hpos : ∀ y, 0 < Q z y) (φ ψ : η → ℝ)
    (hco : ∀ y y', g j y = g j y' → g (j - 1) y = g (j - 1) y') :
    ∑ y, Q z y * levelProj Q g j z φ y * levelProj Q g (j - 1) z ψ y =
      ∑ y, Q z y * levelProj Q g (j - 1) z φ y * levelProj Q g (j - 1) z ψ y := by
  have e1 : ∑ y, Q z y * levelProj Q g j z φ y * levelProj Q g (j - 1) z ψ y =
      ∑ y, Q z y * levelProj Q g (j - 1) z ψ y * φ y := by
    calc _ = ∑ y, Q z y * levelProj Q g (j - 1) z ψ y * levelProj Q g j z φ y :=
          Finset.sum_congr rfl fun y _ => by ring
      _ = _ := levelProj_cell_sum Q g j z hpos (fun y => levelProj Q g (j - 1) z ψ y) φ
          (fun y y' h => levelProj_congr Q g (j - 1) z ψ (hco y y' h))
  have e2 : ∑ y, Q z y * levelProj Q g (j - 1) z φ y * levelProj Q g (j - 1) z ψ y =
      ∑ y, Q z y * levelProj Q g (j - 1) z ψ y * φ y := by
    calc _ = ∑ y, Q z y * levelProj Q g (j - 1) z ψ y * levelProj Q g (j - 1) z φ y :=
          Finset.sum_congr rfl fun y _ => by ring
      _ = _ := levelProj_cell_sum Q g (j - 1) z hpos (fun y => levelProj Q g (j - 1) z ψ y) φ
          (fun y y' h => levelProj_congr Q g (j - 1) z ψ h)
  rw [e1, e2]

theorem levelProj_last (Q : E → η → ℝ) (g : ℕ → η → B) (m : ℕ) (hg : IsObservationHierarchy m g)
    (z : E) (hpos : ∀ y, 0 < Q z y) (φ : η → ℝ) (y : η) : levelProj Q g m z φ y = φ y := by
  have hs : univ.filter (fun y' => g m y' = g m y) = {y} := by
    ext y'
    simp [hg.injective_last.eq_iff]
  unfold levelProj levelMass
  rw [hs, Finset.sum_singleton, Finset.sum_singleton]
  exact mul_div_cancel_left₀ _ (hpos y).ne'

theorem sum_fderiv_zero (Q : E → η → ℝ) (U : Set E) (hU : IsOpen U) (z₀ : E) (hz₀ : z₀ ∈ U)
    (hsum : ∀ z ∈ U, ∑ y, Q z y = 1) (hdiff : ∀ y, DifferentiableOn ℝ (fun z => Q z y) U)
    (v : E) : ∑ y, fderiv ℝ (fun z => Q z y) z₀ v = 0 := by
  have hd : ∀ y, DifferentiableAt ℝ (fun z => Q z y) z₀ := fun y =>
    (hdiff y).differentiableAt (hU.mem_nhds hz₀)
  have h1 : HasFDerivAt (fun z => ∑ y, Q z y) (∑ y, fderiv ℝ (fun z => Q z y) z₀) z₀ :=
    HasFDerivAt.sum fun y _ => (hd y).hasFDerivAt
  have h2 : (fun z => ∑ y, Q z y) =ᶠ[nhds z₀] fun _ => (1 : ℝ) :=
    Filter.mem_of_superset (hU.mem_nhds hz₀) fun z hz => hsum z hz
  have h3 := h1.fderiv
  rw [h2.fderiv_eq, fderiv_const_apply] at h3
  have h4 := congrArg (fun L => L v) h3
  simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.zero_apply] at h4
  exact h4.symm

theorem score_mul (Q : E → η → ℝ) (z₀ v : E) (y : η)
    (hd : DifferentiableAt ℝ (fun z => Q z y) z₀) (hne : Q z₀ y ≠ 0) :
    Q z₀ y * score Q z₀ v y = fderiv ℝ (fun z => Q z y) z₀ v := by
  unfold score
  rw [(hd.hasFDerivAt.log hne).fderiv]
  simp only [ContinuousLinearMap.smul_apply, smul_eq_mul]
  rw [← mul_assoc, mul_inv_cancel₀ hne, one_mul]

theorem levelMass_hasFDerivAt (Q : E → η → ℝ) (g : ℕ → η → B) (j : ℕ) (z₀ : E) (b : B)
    (hd : ∀ y, DifferentiableAt ℝ (fun z => Q z y) z₀) :
    HasFDerivAt (fun z => levelMass Q g j z b)
      (∑ y ∈ univ.filter (fun y => g j y = b), fderiv ℝ (fun z => Q z y) z₀) z₀ :=
  HasFDerivAt.sum fun y _ => (hd y).hasFDerivAt

theorem levelMass_fderiv_apply (Q : E → η → ℝ) (g : ℕ → η → B) (j : ℕ) (z₀ : E) (b : B) (v : E)
    (hd : ∀ y, DifferentiableAt ℝ (fun z => Q z y) z₀) :
    fderiv ℝ (fun z => levelMass Q g j z b) z₀ v =
      ∑ y ∈ univ.filter (fun y => g j y = b), fderiv ℝ (fun z => Q z y) z₀ v := by
  rw [(levelMass_hasFDerivAt Q g j z₀ b hd).fderiv, ContinuousLinearMap.sum_apply]

theorem levelProj_score (Q : E → η → ℝ) (g : ℕ → η → B) (j : ℕ) (z₀ v : E) (y : η)
    (hd : ∀ y, DifferentiableAt ℝ (fun z => Q z y) z₀) (hne : ∀ y, Q z₀ y ≠ 0) :
    levelProj Q g j z₀ (score Q z₀ v) y =
      fderiv ℝ (fun z => levelMass Q g j z (g j y)) z₀ v / levelMass Q g j z₀ (g j y) := by
  rw [levelMass_fderiv_apply Q g j z₀ _ v hd]
  unfold levelProj
  congr 1
  exact Finset.sum_congr rfl fun y' _ => score_mul Q z₀ v y' (hd y') (hne y')

theorem levelScore_eq (Q : E → η → ℝ) (U : Set E) (hU : IsOpen U) (z₀ : E) (hz₀ : z₀ ∈ U)
    (hpos : ∀ z ∈ U, ∀ y, 0 < Q z y) (hdiff : ∀ y, DifferentiableOn ℝ (fun z => Q z y) U)
    (g : ℕ → η → B) (j : ℕ) (v : E) (y : η) :
    levelScore Q g j z₀ v y = levelIncrement Q g j z₀ (score Q z₀ v) y := by
  have hd : ∀ y, DifferentiableAt ℝ (fun z => Q z y) z₀ := fun y =>
    (hdiff y).differentiableAt (hU.mem_nhds hz₀)
  have hne : ∀ y, Q z₀ y ≠ 0 := fun y => (hpos z₀ hz₀ y).ne'
  have hM1 := levelMass_pos Q g j z₀ y (hpos z₀ hz₀)
  have hM2 := levelMass_pos Q g (j - 1) z₀ y (hpos z₀ hz₀)
  have hd1 := levelMass_differentiableAt Q g j z₀ (g j y) hd
  have hd2 := levelMass_differentiableAt Q g (j - 1) z₀ (g (j - 1) y) hd
  have e : (fun z => Real.log (levelCond Q g j z y)) =ᶠ[nhds z₀]
      fun z => Real.log (levelMass Q g j z (g j y)) -
        Real.log (levelMass Q g (j - 1) z (g (j - 1) y)) := by
    refine Filter.mem_of_superset (hU.mem_nhds hz₀) fun z hz => ?_
    show Real.log (levelCond Q g j z y) = _
    unfold levelCond
    rw [Real.log_div (levelMass_pos Q g j z y (hpos z hz)).ne'
      (levelMass_pos Q g (j - 1) z y (hpos z hz)).ne']
  unfold levelScore
  rw [e.fderiv_eq]
  have h1 := hd1.hasFDerivAt.log hM1.ne'
  have h2 := hd2.hasFDerivAt.log hM2.ne'
  rw [(h1.sub h2).fderiv]
  unfold levelIncrement
  rw [levelProj_score Q g j z₀ v y hd hne, levelProj_score Q g (j - 1) z₀ v y hd hne]
  simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply, smul_eq_mul,
    inv_mul_eq_div]

theorem levelProj_zero (Q : E → η → ℝ) (U : Set E) (hU : IsOpen U) (z₀ : E) (hz₀ : z₀ ∈ U)
    (hsum : ∀ z ∈ U, ∑ y, Q z y = 1) (hpos : ∀ z ∈ U, ∀ y, 0 < Q z y)
    (hdiff : ∀ y, DifferentiableOn ℝ (fun z => Q z y) U) (g : ℕ → η → B) (m : ℕ)
    (hg : IsObservationHierarchy m g) (v : E) (y : η) :
    levelProj Q g 0 z₀ (score Q z₀ v) y = 0 := by
  have hd : ∀ y, DifferentiableAt ℝ (fun z => Q z y) z₀ := fun y =>
    (hdiff y).differentiableAt (hU.mem_nhds hz₀)
  have hne : ∀ y, Q z₀ y ≠ 0 := fun y => (hpos z₀ hz₀ y).ne'
  rw [levelProj_score Q g 0 z₀ v y hd hne, levelMass_fderiv_apply Q g 0 z₀ _ v hd,
    Finset.filter_true_of_mem (fun y' _ => hg.const_zero y' y),
    sum_fderiv_zero Q U hU z₀ hz₀ hsum hdiff v, zero_div]

theorem mem_levelKernel_iff (Q : E → η → ℝ) (U : Set E) (hU : IsOpen U) (z₀ : E) (hz₀ : z₀ ∈ U)
    (hpos : ∀ z ∈ U, ∀ y, 0 < Q z y) (hdiff : ∀ y, DifferentiableOn ℝ (fun z => Q z y) U)
    (g : ℕ → η → B) (j : ℕ) (v : E) :
    v ∈ levelKernel Q g j z₀ ↔ ∀ y, levelProj Q g j z₀ (score Q z₀ v) y = 0 := by
  have hd : ∀ y, DifferentiableAt ℝ (fun z => Q z y) z₀ := fun y =>
    (hdiff y).differentiableAt (hU.mem_nhds hz₀)
  have hne : ∀ y, Q z₀ y ≠ 0 := fun y => (hpos z₀ hz₀ y).ne'
  unfold levelKernel
  simp only [Submodule.mem_iInf, LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
  constructor
  · intro h y
    rw [levelProj_score Q g j z₀ v y hd hne, h (g j y), zero_div]
  · intro h b
    by_cases hb : ∃ y, g j y = b
    · obtain ⟨y, rfl⟩ := hb
      have h' := h y
      rw [levelProj_score Q g j z₀ v y hd hne] at h'
      exact (div_eq_zero_iff.mp h').resolve_right (levelMass_pos Q g j z₀ y (hpos z₀ hz₀)).ne'
    · push_neg at hb
      have h0 : (fun z => levelMass Q g j z b) = fun _ => (0 : ℝ) := by
        funext z
        unfold levelMass
        rw [Finset.filter_false_of_mem (fun y _ => hb y)]
        simp
      rw [h0]
      simp [fderiv_const_apply]

theorem kernel_step (Q : E → η → ℝ) (U : Set E) (hU : IsOpen U) (z₀ : E) (hz₀ : z₀ ∈ U)
    (hpos : ∀ z ∈ U, ∀ y, 0 < Q z y) (hdiff : ∀ y, DifferentiableOn ℝ (fun z => Q z y) U)
    (g : ℕ → η → B) (m : ℕ) (hg : IsObservationHierarchy m g) {j : ℕ} (hj1 : 1 ≤ j)
    (hjm : j ≤ m) : levelKernel Q g j z₀ ≤ levelKernel Q g (j - 1) z₀ := by
  intro v hv
  rw [mem_levelKernel_iff Q U hU z₀ hz₀ hpos hdiff] at hv ⊢
  intro y
  have hco : ∀ y y', g j y = g j y' → g (j - 1) y = g (j - 1) y' := fun y y' h =>
    coarse_of_le g m hg (i := j - 1) (k := j) (by omega) hjm h
  have h1 := levelProj_tower Q g j z₀ (hpos z₀ hz₀) (score Q z₀ v) hco y
  have h2 : levelProj Q g j z₀ (score Q z₀ v) = fun _ => 0 := funext hv
  rw [← h1, h2]
  simp [levelProj]

theorem kernel_anti (Q : E → η → ℝ) (U : Set E) (hU : IsOpen U) (z₀ : E) (hz₀ : z₀ ∈ U)
    (hpos : ∀ z ∈ U, ∀ y, 0 < Q z y) (hdiff : ∀ y, DifferentiableOn ℝ (fun z => Q z y) U)
    (g : ℕ → η → B) (m : ℕ) (hg : IsObservationHierarchy m g) :
    ∀ d i, i + d ≤ m → levelKernel Q g (i + d) z₀ ≤ levelKernel Q g i z₀ := by
  intro d
  induction d with
  | zero => intro i _; exact le_rfl
  | succ d ih =>
    intro i hi
    have h1 := kernel_step Q U hU z₀ hz₀ hpos hdiff g m hg (j := i + (d + 1)) (by omega) hi
    have e : i + (d + 1) - 1 = i + d := by omega
    rw [e] at h1
    exact h1.trans (ih i (by omega))

theorem levelFisherForm_eq (Q : E → η → ℝ) (U : Set E) (hU : IsOpen U) (z₀ : E) (hz₀ : z₀ ∈ U)
    (hpos : ∀ z ∈ U, ∀ y, 0 < Q z y) (hdiff : ∀ y, DifferentiableOn ℝ (fun z => Q z y) U)
    (g : ℕ → η → B) (m : ℕ) (hg : IsObservationHierarchy m g) {j : ℕ} (hj1 : 1 ≤ j)
    (hjm : j ≤ m) (v w : E) :
    levelFisherForm Q g j z₀ v w =
      (∑ y, Q z₀ y * levelProj Q g j z₀ (score Q z₀ v) y *
          levelProj Q g j z₀ (score Q z₀ w) y) -
        ∑ y, Q z₀ y * levelProj Q g (j - 1) z₀ (score Q z₀ v) y *
          levelProj Q g (j - 1) z₀ (score Q z₀ w) y := by
  have hp0 := hpos z₀ hz₀
  have hco : ∀ y y', g j y = g j y' → g (j - 1) y = g (j - 1) y' := fun y y' h =>
    coarse_of_le g m hg (i := j - 1) (k := j) (by omega) hjm h
  have hx : ∀ y, Q z₀ y * levelScore Q g j z₀ v y * levelScore Q g j z₀ w y =
      Q z₀ y * levelProj Q g j z₀ (score Q z₀ v) y * levelProj Q g j z₀ (score Q z₀ w) y -
      Q z₀ y * levelProj Q g j z₀ (score Q z₀ v) y *
        levelProj Q g (j - 1) z₀ (score Q z₀ w) y -
      Q z₀ y * levelProj Q g (j - 1) z₀ (score Q z₀ v) y *
        levelProj Q g j z₀ (score Q z₀ w) y +
      Q z₀ y * levelProj Q g (j - 1) z₀ (score Q z₀ v) y *
        levelProj Q g (j - 1) z₀ (score Q z₀ w) y := by
    intro y
    rw [levelScore_eq Q U hU z₀ hz₀ hpos hdiff g j v y,
      levelScore_eq Q U hU z₀ hz₀ hpos hdiff g j w y]
    unfold levelIncrement
    ring
  have c1 := levelProj_cross Q g j z₀ hp0 (score Q z₀ v) (score Q z₀ w) hco
  have c2 := levelProj_cross Q g j z₀ hp0 (score Q z₀ w) (score Q z₀ v) hco
  have c3 : ∑ y, Q z₀ y * levelProj Q g (j - 1) z₀ (score Q z₀ v) y *
        levelProj Q g j z₀ (score Q z₀ w) y =
      ∑ y, Q z₀ y * levelProj Q g (j - 1) z₀ (score Q z₀ v) y *
        levelProj Q g (j - 1) z₀ (score Q z₀ w) y := by
    calc _ = ∑ y, Q z₀ y * levelProj Q g j z₀ (score Q z₀ w) y *
          levelProj Q g (j - 1) z₀ (score Q z₀ v) y :=
          Finset.sum_congr rfl fun y _ => by ring
      _ = ∑ y, Q z₀ y * levelProj Q g (j - 1) z₀ (score Q z₀ w) y *
          levelProj Q g (j - 1) z₀ (score Q z₀ v) y := c2
      _ = _ := Finset.sum_congr rfl fun y _ => by ring
  unfold levelFisherForm
  rw [Finset.sum_congr rfl fun y _ => hx y, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_sub_distrib]
  linarith

theorem score_eq_sum (Q : E → η → ℝ) (U : Set E) (hU : IsOpen U) (z₀ : E) (hz₀ : z₀ ∈ U)
    (hsum : ∀ z ∈ U, ∑ y, Q z y = 1) (hpos : ∀ z ∈ U, ∀ y, 0 < Q z y)
    (hdiff : ∀ y, DifferentiableOn ℝ (fun z => Q z y) U) (g : ℕ → η → B) (m : ℕ)
    (hg : IsObservationHierarchy m g) (v : E) (y : η) :
    score Q z₀ v y = ∑ j ∈ Icc 1 m, levelScore Q g j z₀ v y := by
  have h := sum_Icc_telescope (fun i => levelProj Q g i z₀ (score Q z₀ v) y) m
  rw [Finset.sum_congr rfl fun j _ => levelScore_eq Q U hU z₀ hz₀ hpos hdiff g j v y]
  unfold levelIncrement
  rw [h, levelProj_last Q g m hg z₀ (hpos z₀ hz₀), levelProj_zero Q U hU z₀ hz₀ hsum hpos hdiff g m
    hg v y, sub_zero]

theorem levelScore_zero_of_fisher (Q : E → η → ℝ) (z₀ : E) (hp0 : ∀ y, 0 < Q z₀ y)
    (g : ℕ → η → B) (j : ℕ) (v : E) (h : levelFisherForm Q g j z₀ v v = 0) (y : η) :
    levelScore Q g j z₀ v y = 0 := by
  unfold levelFisherForm at h
  have h0 := (Finset.sum_eq_zero_iff_of_nonneg (fun y _ => by
    rw [mul_assoc]
    exact mul_nonneg (hp0 y).le (mul_self_nonneg _))).mp h y (mem_univ y)
  rcases mul_eq_zero.mp h0 with h1 | h1
  · rcases mul_eq_zero.mp h1 with h2 | h2
    · exact absurd h2 (hp0 y).ne'
    · exact h2
  · exact h1

theorem levelFisherForm_self_nonneg (Q : E → η → ℝ) (z₀ : E) (hp0 : ∀ y, 0 < Q z₀ y)
    (g : ℕ → η → B) (j : ℕ) (v : E) : 0 ≤ levelFisherForm Q g j z₀ v v := by
  unfold levelFisherForm
  exact Finset.sum_nonneg fun y _ => by
    rw [mul_assoc]
    exact mul_nonneg (hp0 y).le (mul_self_nonneg _)

/-! #### Item 4 -/

theorem hasFDerivAt_div' {N M : E → ℝ} {N' M' : E →L[ℝ] ℝ} {x : E}
    (hN : HasFDerivAt N N' x) (hM : HasFDerivAt M M' x) (h : M x ≠ 0) :
    HasFDerivAt (fun z => N z / M z) ((M x)⁻¹ • N' - (N x / M x ^ 2) • M') x := by
  have hinv : HasFDerivAt (fun z => (M z)⁻¹) ((-((M x) ^ 2)⁻¹) • M') x :=
    (hasDerivAt_inv h).comp_hasFDerivAt x hM
  have h2 := hN.mul hinv
  have e : (fun z => N z / M z) = fun z => N z * (M z)⁻¹ := by
    funext z
    rw [div_eq_mul_inv]
  rw [e]
  convert h2 using 1
  ext u
  simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply, smul_eq_mul, div_eq_mul_inv]
  ring

theorem fiber_total (Q : E → η → ℝ) (g : ℕ → η → B) (i : ℕ) (z : E) (hpos : ∀ y, 0 < Q z y)
    (H : η → ℝ) :
    ∑ y, Q z y * ((∑ y' ∈ univ.filter (fun y' => g i y' = g i y), H y') /
      levelMass Q g i z (g i y)) = ∑ y, H y := by
  have h := levelProj_cell_sum Q g i z hpos (fun _ => (1 : ℝ)) (fun y' => H y' / Q z y')
    (fun _ _ _ => rfl)
  have e1 : ∀ y, levelProj Q g i z (fun y' => H y' / Q z y') y =
      (∑ y' ∈ univ.filter (fun y' => g i y' = g i y), H y') / levelMass Q g i z (g i y) := by
    intro y
    unfold levelProj
    congr 1
    exact Finset.sum_congr rfl fun y' _ => by
      rw [mul_div_assoc', mul_div_cancel_left₀ _ (hpos y').ne']
  have e2 : ∀ y, Q z y * 1 * (H y / Q z y) = H y := fun y => by
    rw [mul_one, mul_div_assoc', mul_div_cancel_left₀ _ (hpos y).ne']
  calc _ = ∑ y, Q z y * 1 * levelProj Q g i z (fun y' => H y' / Q z y') y :=
        Finset.sum_congr rfl fun y _ => by rw [e1, mul_one]
    _ = ∑ y, Q z y * 1 * (H y / Q z y) := h
    _ = _ := Finset.sum_congr rfl fun y _ => e2 y

theorem fderiv_levelRisk_apply (Q : E → η → ℝ) (U : Set E) (hU : IsOpen U)
    (hpos : ∀ z ∈ U, ∀ y, 0 < Q z y) (hdiff : ∀ y, DifferentiableOn ℝ (fun z => Q z y) U)
    (g : ℕ → η → B) (j : ℕ) (P : η → ℝ) (v : E) {z : E} (hz : z ∈ U) :
    fderiv ℝ (levelRisk P Q g j) z v =
      ∑ y, P y * ((∑ y' ∈ univ.filter (fun y' => g (j - 1) y' = g (j - 1) y),
          fderiv ℝ (fun z => Q z y') z v) / levelMass Q g (j - 1) z (g (j - 1) y) -
        (∑ y' ∈ univ.filter (fun y' => g j y' = g j y), fderiv ℝ (fun z => Q z y') z v) /
          levelMass Q g j z (g j y)) := by
  have hd : ∀ y, DifferentiableAt ℝ (fun z => Q z y) z := fun y =>
    (hdiff y).differentiableAt (hU.mem_nhds hz)
  have e : levelRisk P Q g j =ᶠ[nhds z] fun z' => ∑ y, P y *
      (Real.log (levelMass Q g (j - 1) z' (g (j - 1) y)) -
        Real.log (levelMass Q g j z' (g j y))) := by
    refine Filter.mem_of_superset (hU.mem_nhds hz) fun z' hz' => ?_
    show levelRisk P Q g j z' = _
    unfold levelRisk levelCond
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Real.log_div (levelMass_pos Q g j z' y (hpos z' hz')).ne'
      (levelMass_pos Q g (j - 1) z' y (hpos z' hz')).ne']
    ring
  have h1 : ∀ y, HasFDerivAt (fun z' => Real.log (levelMass Q g j z' (g j y)))
      ((levelMass Q g j z (g j y))⁻¹ • fderiv ℝ (fun z' => levelMass Q g j z' (g j y)) z) z :=
    fun y => (levelMass_differentiableAt Q g j z (g j y) hd).hasFDerivAt.log
      (levelMass_pos Q g j z y (hpos z hz)).ne'
  have h2 : ∀ y, HasFDerivAt (fun z' => Real.log (levelMass Q g (j - 1) z' (g (j - 1) y)))
      ((levelMass Q g (j - 1) z (g (j - 1) y))⁻¹ •
        fderiv ℝ (fun z' => levelMass Q g (j - 1) z' (g (j - 1) y)) z) z :=
    fun y => (levelMass_differentiableAt Q g (j - 1) z (g (j - 1) y) hd).hasFDerivAt.log
      (levelMass_pos Q g (j - 1) z y (hpos z hz)).ne'
  have h3 := HasFDerivAt.sum (u := (univ : Finset η)) fun y _ =>
    ((h2 y).sub (h1 y)).const_mul (P y)
  rw [e.fderiv_eq, h3.fderiv, ContinuousLinearMap.sum_apply]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.sub_apply, smul_eq_mul]
  rw [levelMass_fderiv_apply Q g j z _ v hd, levelMass_fderiv_apply Q g (j - 1) z _ v hd,
    inv_mul_eq_div, inv_mul_eq_div]

theorem level_term (Q : E → η → ℝ) (z₀ : E) (g : ℕ → η → B) (i : ℕ) (y : η) (v w : E)
    (hd : ∀ y, DifferentiableAt ℝ (fun z => Q z y) z₀) (hp0 : ∀ y, 0 < Q z₀ y)
    (hDv : ∀ y', DifferentiableAt ℝ (fun z => fderiv ℝ (fun z => Q z y') z v) z₀) :
    ∃ L : E →L[ℝ] ℝ, HasFDerivAt (fun z => (∑ y' ∈ univ.filter (fun y' => g i y' = g i y),
        fderiv ℝ (fun z => Q z y') z v) / levelMass Q g i z (g i y)) L z₀ ∧
      L w = (∑ y' ∈ univ.filter (fun y' => g i y' = g i y),
          fderiv ℝ (fun z => fderiv ℝ (fun z => Q z y') z v) z₀ w) / levelMass Q g i z₀ (g i y) -
        levelProj Q g i z₀ (score Q z₀ v) y * levelProj Q g i z₀ (score Q z₀ w) y := by
  have hM := levelMass_hasFDerivAt Q g i z₀ (g i y) hd
  have hN : HasFDerivAt (fun z => ∑ y' ∈ univ.filter (fun y' => g i y' = g i y),
      fderiv ℝ (fun z => Q z y') z v)
      (∑ y' ∈ univ.filter (fun y' => g i y' = g i y),
        fderiv ℝ (fun z => fderiv ℝ (fun z => Q z y') z v) z₀) z₀ :=
    HasFDerivAt.sum fun y' _ => (hDv y').hasFDerivAt
  have hne : ∀ y, Q z₀ y ≠ 0 := fun y => (hp0 y).ne'
  refine ⟨_, hasFDerivAt_div' hN hM (levelMass_pos Q g i z₀ y hp0).ne', ?_⟩
  simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply, smul_eq_mul,
    ContinuousLinearMap.sum_apply]
  rw [levelProj_score Q g i z₀ v y hd hne, levelProj_score Q g i z₀ w y hd hne,
    levelMass_fderiv_apply Q g i z₀ _ v hd, levelMass_fderiv_apply Q g i z₀ _ w hd]
  simp only [div_eq_mul_inv]
  ring

theorem fderiv_fderiv_levelRisk (Q : E → η → ℝ) (U : Set E) (hU : IsOpen U) (z₀ : E)
    (hz₀ : z₀ ∈ U) (hpos : ∀ z ∈ U, ∀ y, 0 < Q z y)
    (hdiff : ∀ y, DifferentiableOn ℝ (fun z => Q z y) U)
    (hC : ∀ y, ContDiffOn ℝ 2 (fun z => Q z y) U) (g : ℕ → η → B) (m : ℕ)
    (hg : IsObservationHierarchy m g) {j : ℕ} (hj1 : 1 ≤ j) (hjm : j ≤ m) (v w : E) :
    fderiv ℝ (fun z => fderiv ℝ (levelRisk (Q z₀) Q g j) z v) z₀ w =
      levelFisherForm Q g j z₀ v w := by
  have hd : ∀ y, DifferentiableAt ℝ (fun z => Q z y) z₀ := fun y =>
    (hdiff y).differentiableAt (hU.mem_nhds hz₀)
  have hp0 : ∀ y, 0 < Q z₀ y := hpos z₀ hz₀
  have hDv : ∀ y', DifferentiableAt ℝ (fun z => fderiv ℝ (fun z => Q z y') z v) z₀ := by
    intro y'
    have h1 : ContDiffAt ℝ 2 (fun z => Q z y') z₀ := (hC y').contDiffAt (hU.mem_nhds hz₀)
    have h2 : ContDiffAt ℝ 1 (fderiv ℝ (fun z => Q z y')) z₀ :=
      h1.fderiv_right (by first | exact one_add_one_eq_two.le | norm_num)
    exact (h2.differentiableAt le_rfl).clm_apply (differentiableAt_const v)
  have e : (fun z => fderiv ℝ (levelRisk (Q z₀) Q g j) z v) =ᶠ[nhds z₀]
      fun z => ∑ y, Q z₀ y * ((∑ y' ∈ univ.filter (fun y' => g (j - 1) y' = g (j - 1) y),
          fderiv ℝ (fun z => Q z y') z v) / levelMass Q g (j - 1) z (g (j - 1) y) -
        (∑ y' ∈ univ.filter (fun y' => g j y' = g j y), fderiv ℝ (fun z => Q z y') z v) /
          levelMass Q g j z (g j y)) :=
    Filter.mem_of_superset (hU.mem_nhds hz₀) fun z hz =>
      fderiv_levelRisk_apply Q U hU hpos hdiff g j (Q z₀) v hz
  rw [e.fderiv_eq]
  choose L hL1 hL2 using fun i y => level_term Q z₀ g i y v w hd hp0 hDv
  have hGf := HasFDerivAt.sum (u := (univ : Finset η)) fun y _ =>
    ((hL1 (j - 1) y).sub (hL1 j y)).const_mul (Q z₀ y)
  rw [hGf.fderiv, ContinuousLinearMap.sum_apply]
  simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.sub_apply, smul_eq_mul]
  have h1 : ∑ y, Q z₀ y * (L (j - 1) y w - L j y w) =
      (∑ y, Q z₀ y * L (j - 1) y w) - ∑ y, Q z₀ y * L j y w := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun y _ => by ring
  have h2 : ∀ i, ∑ y, Q z₀ y * L i y w =
      (∑ y, fderiv ℝ (fun z => fderiv ℝ (fun z => Q z y) z v) z₀ w) -
        ∑ y, Q z₀ y * levelProj Q g i z₀ (score Q z₀ v) y *
          levelProj Q g i z₀ (score Q z₀ w) y := by
    intro i
    have h3 := fiber_total Q g i z₀ hp0
      (fun y' => fderiv ℝ (fun z => fderiv ℝ (fun z => Q z y') z v) z₀ w)
    calc ∑ y, Q z₀ y * L i y w
        = ∑ y, (Q z₀ y * ((∑ y' ∈ univ.filter (fun y' => g i y' = g i y),
            fderiv ℝ (fun z => fderiv ℝ (fun z => Q z y') z v) z₀ w) /
              levelMass Q g i z₀ (g i y)) -
          Q z₀ y * levelProj Q g i z₀ (score Q z₀ v) y *
            levelProj Q g i z₀ (score Q z₀ w) y) :=
          Finset.sum_congr rfl fun y _ => by rw [hL2 i y]; ring
      _ = _ := by rw [Finset.sum_sub_distrib, h3]
  rw [h1, h2 (j - 1), h2 j,
    levelFisherForm_eq Q U hU z₀ hz₀ hpos hdiff g m hg hj1 hjm v w]
  ring

end Fisher
end
end LTIntRelease.LTInt.Ch5
