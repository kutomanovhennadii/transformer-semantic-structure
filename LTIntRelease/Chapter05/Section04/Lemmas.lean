/- Helper lemmas of Section 5.4 of the paper. -/
import LTIntRelease.Chapter05.Section04.Definitions
import LTIntRelease.Chapter05.Core.Transfer
import LTIntRelease.Chapter05.Section03.Lemmas

namespace LTIntRelease.LTInt.Ch5
open Finset P04 P01
noncomputable section
universe u v w t x y

/-! ### Total variation -/

/-- The total variation distance is symmetric. -/
theorem tv_comm {W : Type*} [Fintype W] (p q : W → ℝ) :
    totalVariation p q = totalVariation q p := by
  unfold totalVariation
  simp_rw [abs_sub_comm (p _) (q _)]

/-- The total variation distance vanishes exactly on equal laws. -/
theorem tv_eq_zero_iff {W : Type*} [Fintype W] (p q : W → ℝ) :
    totalVariation p q = 0 ↔ p = q := by
  unfold totalVariation
  constructor
  · intro h
    have h0 : ∑ w, |p w - q w| = 0 := by linarith
    funext w
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun w _ => abs_nonneg (p w - q w))).1 h0 w
      (Finset.mem_univ w)
    exact sub_eq_zero.1 (abs_eq_zero.1 this)
  · rintro rfl
    simp

/-- The total variation distance does not increase under an observation of the continuation. -/
theorem tv_pushLaw_le {Y Ob : Type*} [Fintype Y] [Fintype Ob] (obs : Y → Ob) (p q : Y → ℝ) :
    totalVariation (pushLaw obs p) (pushLaw obs q) ≤ totalVariation p q := by
  classical
  unfold totalVariation pushLaw
  have h1 : ∀ o, |(∑ y, if obs y = o then p y else 0) - ∑ y, if obs y = o then q y else 0| ≤
      ∑ y, if obs y = o then |p y - q y| else 0 := by
    intro o
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y _ => ?_)
    split_ifs <;> simp
  have h2 : ∑ o, ∑ y, (if obs y = o then |p y - q y| else 0) = ∑ y, |p y - q y| := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp
  have h3 := Finset.sum_le_sum fun o (_ : o ∈ Finset.univ) => h1 o
  linarith [h2]

/-- The triangle inequality for the total variation distance. -/
theorem tv_triangle {W : Type*} [Fintype W] (p q r : W → ℝ) :
    totalVariation p r ≤ totalVariation p q + totalVariation q r := by
  unfold totalVariation
  have : ∑ w, |p w - r w| ≤ ∑ w, |p w - q w| + ∑ w, |q w - r w| := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun w _ => abs_sub_le (p w) (q w) (r w)
  linarith

/-- The distance between two pairs of laws changes by at most the distances of the corresponding
laws. -/
theorem tv_abs_sub_le {W : Type*} [Fintype W] (p p' q q' : W → ℝ) :
    |totalVariation p p' - totalVariation q q'| ≤ totalVariation p q + totalVariation p' q' := by
  rw [abs_le]
  have h1 := tv_triangle p q p'
  have h2 := tv_triangle q q' p'
  have h3 := tv_triangle q p q'
  have h4 := tv_triangle p p' q'
  have c1 := tv_comm q' p'
  have c2 := tv_comm q p
  constructor <;> linarith

/-! ### The excess risk of an observation -/

/-- The observation errors of two configurations are bounded by the excess risk through the
weighted Cauchy-Schwarz inequality. -/
theorem port_error_bound (D : PortDomain) (a b : D.A) (hab : a ≠ b) :
    totalVariation (D.pj a) (D.qj a) + totalVariation (D.pj b) (D.qj b) ≤
      Real.sqrt (D.excess / 2 * (1 / D.μ a + 1 / D.μ b)) := by
  classical
  have hu0 := totalVariation_nonneg (D.pj a) (D.qj a)
  have hv0 := totalVariation_nonneg (D.pj b) (D.qj b)
  have hua : totalVariation (D.pj a) (D.qj a) ≤ totalVariation (D.P a) (D.Q a) :=
    tv_pushLaw_le D.obs (D.P a) (D.Q a)
  have hvb : totalVariation (D.pj b) (D.qj b) ≤ totalVariation (D.P b) (D.Q b) :=
    tv_pushLaw_le D.obs (D.P b) (D.Q b)
  have hpa := finite_pinsker (D.P a) (D.Q a) (D.P_nonneg a) (D.Q_pos a) (D.P_sum a) (D.Q_sum a)
  have hpb := finite_pinsker (D.P b) (D.Q b) (D.P_nonneg b) (D.Q_pos b) (D.P_sum b) (D.Q_sum b)
  have hsum : D.μ a * finiteKL (D.P a) (D.Q a) + D.μ b * finiteKL (D.P b) (D.Q b) ≤ D.excess := by
    unfold PortDomain.excess
    refine le_trans (le_of_eq (Finset.sum_pair (f := fun c => D.μ c * finiteKL (D.P c) (D.Q c)) hab).symm) ?_
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun c _ _ =>
      mul_nonneg (D.μ_pos c).le (finiteKL_nonneg' _ _ (D.P_nonneg c) fun y => (D.Q_pos c y).le)
  set u := totalVariation (D.pj a) (D.qj a)
  set v := totalVariation (D.pj b) (D.qj b)
  have hu2 : 2 * u ^ 2 ≤ finiteKL (D.P a) (D.Q a) := by
    have : u ^ 2 ≤ totalVariation (D.P a) (D.Q a) ^ 2 := pow_le_pow_left₀ hu0 hua 2
    linarith
  have hv2 : 2 * v ^ 2 ≤ finiteKL (D.P b) (D.Q b) := by
    have : v ^ 2 ≤ totalVariation (D.P b) (D.Q b) ^ 2 := pow_le_pow_left₀ hv0 hvb 2
    linarith
  have hA := D.μ_pos a
  have hB := D.μ_pos b
  have hmain : D.μ a * u ^ 2 + D.μ b * v ^ 2 ≤ D.excess / 2 := by
    nlinarith [mul_le_mul_of_nonneg_left hu2 hA.le, mul_le_mul_of_nonneg_left hv2 hB.le]
  have hcs : (u + v) ^ 2 ≤ D.excess / 2 * (1 / D.μ a + 1 / D.μ b) := by
    have h1 : (u + v) ^ 2 * (D.μ a * D.μ b) ≤
        (D.μ a * u ^ 2 + D.μ b * v ^ 2) * (D.μ a + D.μ b) := by
      nlinarith [sq_nonneg (D.μ a * u - D.μ b * v)]
    have h2 : (D.μ a * u ^ 2 + D.μ b * v ^ 2) * (D.μ a + D.μ b) ≤
        D.excess / 2 * (D.μ a + D.μ b) :=
      mul_le_mul_of_nonneg_right hmain (add_pos hA hB).le
    have h3 : 1 / D.μ a + 1 / D.μ b = (D.μ a + D.μ b) / (D.μ a * D.μ b) := by
      rw [div_add_div _ _ hA.ne' hB.ne']
      ring
    have h4 : D.excess / 2 * (1 / D.μ a + 1 / D.μ b) =
        D.excess / 2 * (D.μ a + D.μ b) / (D.μ a * D.μ b) := by
      rw [h3]
      ring
    rw [h4, le_div_iff₀ (mul_pos hA hB)]
    linarith
  exact (le_abs_self _).trans (Real.abs_le_sqrt hcs)

/-! ### The classes of a separating system of contexts -/

/-- Recovery of the classes by the threshold `m/2`. -/
theorem threshold_recovery {A Cx Ou K : Type*} [Fintype A] [Fintype Cx] [Nonempty Cx] [Fintype Ou]
    (cls : A → K) (pc qc : Cx → A → Ou → ℝ) (m ε : ℝ)
    (hd : ∀ a b, (univ.sup' univ_nonempty fun c => totalVariation (pc c a) (pc c b)) = 0 ↔
      cls a = cls b)
    (hm : IsLeast {r | ∃ a b, 0 < (univ.sup' univ_nonempty fun c => totalVariation (pc c a) (pc c b)) ∧
      r = univ.sup' univ_nonempty fun c => totalVariation (pc c a) (pc c b)} m)
    (hε : ∀ c a, totalVariation (pc c a) (qc c a) ≤ ε) (hεm : ε < m / 4) :
    ∀ a b, cls a = cls b ↔
      (univ.sup' univ_nonempty fun c => totalVariation (qc c a) (qc c b)) < m / 2 := by
  intro a b
  have key : ∀ c, |totalVariation (qc c a) (qc c b) - totalVariation (pc c a) (pc c b)| ≤ 2 * ε := by
    intro c
    have h := tv_abs_sub_le (qc c a) (qc c b) (pc c a) (pc c b)
    rw [tv_comm (qc c a) (pc c a), tv_comm (qc c b) (pc c b)] at h
    linarith [hε c a, hε c b]
  have h1 : (univ.sup' univ_nonempty fun c => totalVariation (qc c a) (qc c b)) ≤
      (univ.sup' univ_nonempty fun c => totalVariation (pc c a) (pc c b)) + 2 * ε := by
    refine Finset.sup'_le _ _ fun c _ => ?_
    have h2 : totalVariation (pc c a) (pc c b) ≤
        univ.sup' univ_nonempty fun c => totalVariation (pc c a) (pc c b) :=
      Finset.le_sup' (fun c => totalVariation (pc c a) (pc c b)) (Finset.mem_univ c)
    linarith [(abs_le.1 (key c)).2]
  have h2 : (univ.sup' univ_nonempty fun c => totalVariation (pc c a) (pc c b)) ≤
      (univ.sup' univ_nonempty fun c => totalVariation (qc c a) (qc c b)) + 2 * ε := by
    refine Finset.sup'_le _ _ fun c _ => ?_
    have h3 : totalVariation (qc c a) (qc c b) ≤
        univ.sup' univ_nonempty fun c => totalVariation (qc c a) (qc c b) :=
      Finset.le_sup' (fun c => totalVariation (qc c a) (qc c b)) (Finset.mem_univ c)
    linarith [(abs_le.1 (key c)).1]
  have hd0 : 0 ≤ univ.sup' univ_nonempty fun c => totalVariation (pc c a) (pc c b) :=
    (totalVariation_nonneg (pc (Classical.arbitrary Cx) a) (pc (Classical.arbitrary Cx) b)).trans
      (Finset.le_sup' (fun c => totalVariation (pc c a) (pc c b))
        (Finset.mem_univ (Classical.arbitrary Cx)))
  constructor
  · intro h
    have h0 := (hd a b).2 h
    rw [h0] at h1
    linarith
  · intro h
    by_contra hne
    have hdne := fun h0 => hne ((hd a b).1 h0)
    have hpos := lt_of_le_of_ne hd0 (Ne.symm hdne)
    have hm' := hm.2 ⟨a, b, hpos, rfl⟩
    linarith

/-! ### The merging cost -/

section Merging
open Classical

theorem pushLaw_eq {Y Ob : Type*} [Fintype Y] (obs : Y → Ob) (p : Y → ℝ) (o : Ob) :
    pushLaw obs p o = ∑ y ∈ univ.filter (fun y => obs y = o), p y := by
  refine Eq.trans ?_ (Finset.sum_filter _ _).symm
  unfold pushLaw
  exact Finset.sum_congr rfl fun y _ => by by_cases h : obs y = o <;> simp [h]

theorem pushLaw_sum {Y Ob : Type*} [Fintype Y] [Fintype Ob] (obs : Y → Ob) (p : Y → ℝ) :
    ∑ o, pushLaw obs p o = ∑ y, p y := by
  simp only [pushLaw_eq]
  exact Finset.sum_fiberwise univ obs p

theorem pushLaw_nonneg {Y Ob : Type*} [Fintype Y] (obs : Y → Ob) (p : Y → ℝ) (hp : ∀ y, 0 ≤ p y)
    (o : Ob) : 0 ≤ pushLaw obs p o := by
  rw [pushLaw_eq]
  exact Finset.sum_nonneg fun y _ => hp y

theorem pushLaw_pos {Y Ob : Type*} [Fintype Y] (obs : Y → Ob) (p : Y → ℝ) (hp : ∀ y, 0 ≤ p y)
    (y : Y) (hy : 0 < p y) : 0 < pushLaw obs p (obs y) := by
  rw [pushLaw_eq]
  exact lt_of_lt_of_le hy (Finset.single_le_sum (f := p) (fun i _ => hp i)
    (Finset.mem_filter.2 ⟨Finset.mem_univ y, rfl⟩))

/-- The mixture is the best common response of two laws. -/
theorem mergingCost_le {W : Type*} [Fintype W] (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (p p' r : W → ℝ)
    (hp : ∀ w, 0 ≤ p w) (hp' : ∀ w, 0 ≤ p' w) (hr : ∀ w, 0 ≤ r w) (h1 : ∑ w, p w = 1)
    (h1' : ∑ w, p' w = 1) (hr1 : ∑ w, r w = 1) (hs : ∀ w, 0 < p w → 0 < r w)
    (hs' : ∀ w, 0 < p' w → 0 < r w) :
    mergingCost a b p p' ≤ a * finiteKL p r + b * finiteKL p' r := by
  have hab : 0 < a + b := add_pos ha hb
  obtain ⟨M, hM⟩ : ∃ M : W → ℝ, ∀ w, M w = (a * p w + b * p' w) / (a + b) := ⟨_, fun _ => rfl⟩
  have hMeq : (fun w => (a * p w + b * p' w) / (a + b)) = M := funext fun w => (hM w).symm
  have hMmul : ∀ w, (a + b) * M w = a * p w + b * p' w := fun w => by
    rw [hM, mul_div_cancel₀ _ hab.ne']
  have hM0 : ∀ w, 0 ≤ M w := fun w => by
    rw [hM]
    exact div_nonneg (add_nonneg (mul_nonneg ha.le (hp w)) (mul_nonneg hb.le (hp' w))) hab.le
  have hM1 : ∑ w, M w = 1 := by
    simp only [hM]
    rw [← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, h1, h1',
      mul_one, mul_one, div_self hab.ne']
  have hsM : ∀ w, 0 < p w → 0 < M w := fun w h => by
    rw [hM]
    exact div_pos (add_pos_of_pos_of_nonneg (mul_pos ha h) (mul_nonneg hb.le (hp' w))) hab
  have hsM' : ∀ w, 0 < p' w → 0 < M w := fun w h => by
    rw [hM]
    exact div_pos (add_pos_of_nonneg_of_pos (mul_nonneg ha.le (hp w)) (mul_pos hb h)) hab
  have hMr : ∀ w, 0 < M w → 0 < r w := by
    intro w h
    by_contra hne
    have e1 : p w = 0 := le_antisymm (not_lt.1 fun h' => hne (hs w h')) (hp w)
    have e2 : p' w = 0 := le_antisymm (not_lt.1 fun h' => hne (hs' w h')) (hp' w)
    rw [hM, e1, e2, mul_zero, mul_zero, add_zero, zero_div] at h
    exact lt_irrefl _ h
  have hKL := finiteKL_nonneg' M r hM0 hr
  unfold mergingCost
  rw [hMeq, finiteKL_eq_sum_log p M hp hsM (h1.trans hM1.symm),
    finiteKL_eq_sum_log p' M hp' hsM' (h1'.trans hM1.symm),
    finiteKL_eq_sum_log p r hp hs (h1.trans hr1.symm),
    finiteKL_eq_sum_log p' r hp' hs' (h1'.trans hr1.symm)]
  rw [finiteKL_eq_sum_log M r hM0 hMr (hM1.trans hr1.symm)] at hKL
  have key : a * ∑ w, p w * (Real.log (p w) - Real.log (r w)) +
      b * ∑ w, p' w * (Real.log (p' w) - Real.log (r w)) =
      a * ∑ w, p w * (Real.log (p w) - Real.log (M w)) +
        b * ∑ w, p' w * (Real.log (p' w) - Real.log (M w)) +
        (a + b) * ∑ w, M w * (Real.log (M w) - Real.log (r w)) := by
    simp only [Finset.mul_sum]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w _ => ?_
    have h := hMmul w
    have e : (a + b) * (M w * (Real.log (M w) - Real.log (r w))) =
        (a * p w + b * p' w) * (Real.log (M w) - Real.log (r w)) := by rw [← h]; ring
    rw [e]
    ring
  rw [key]
  have := mul_nonneg hab.le hKL
  linarith

/-- The replacement of the response changes the divergence by at most the change of the logarithms. -/
theorem finiteKL_shift {W : Type*} [Fintype W] (p r r' : W → ℝ) (K : ℝ) (hp : ∀ w, 0 ≤ p w)
    (h1 : ∑ w, p w = 1) (hr1 : ∑ w, r w = 1) (hr1' : ∑ w, r' w = 1) (hs : ∀ w, 0 < p w → 0 < r w)
    (hs' : ∀ w, 0 < p w → 0 < r' w)
    (hK : ∀ w, 0 < p w → |Real.log (r w) - Real.log (r' w)| ≤ K) :
    finiteKL p r ≤ finiteKL p r' + K := by
  rw [finiteKL_eq_sum_log p r hp hs (h1.trans hr1.symm),
    finiteKL_eq_sum_log p r' hp hs' (h1.trans hr1'.symm)]
  have e : K = ∑ w, p w * K := by rw [← Finset.sum_mul, h1, one_mul]
  rw [e, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun w _ => ?_
  rcases (hp w).eq_or_lt with h0 | h0
  · rw [← h0]
    simp
  · have h2 := (abs_le.1 (hK w h0)).1
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (by linarith) h0.le

theorem FiniteLaw.two_values_le {Ω ξ : Type*} [Fintype Ω] (μ : FiniteLaw Ω) (X : Ω → ξ) (G : ξ → ℝ)
    (x x' : ξ) (hne : x ≠ x') (h0 : ∀ ω, 0 < μ.mass ω → 0 ≤ G (X ω)) :
    μ.prob X x * G x + μ.prob X x' * G x' ≤ μ.expect fun ω => G (X ω) := by
  unfold FiniteLaw.prob FiniteLaw.expect
  rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_filter, Finset.sum_filter,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun ω _ => ?_
  rcases (μ.nonneg ω).eq_or_lt with hz | hp
  · rw [← hz]
    simp
  · by_cases h1 : X ω = x
    · have h2 : X ω ≠ x' := fun e => hne (h1.symm.trans e)
      rw [if_pos h1, if_neg h2, add_zero]
      show μ.mass ω * G x ≤ μ.mass ω * G (X ω)
      rw [h1]
    · by_cases h2 : X ω = x'
      · rw [if_neg h1, if_pos h2, zero_add]
        show μ.mass ω * G x' ≤ μ.mass ω * G (X ω)
        rw [h2]
      · rw [if_neg h1, if_neg h2, add_zero]
        exact mul_nonneg hp.le (h0 ω hp)

section Levels
variable {Ω ξ γ η ζ B : Type*} [Fintype Ω] [Fintype η] [Fintype B] (μ : FiniteLaw Ω) (X : Ω → ξ)
  (C : Ω → γ) (Y : Ω → η) (Z : Ω → ζ) (q : ζ → γ → η → ℝ) (c₀ : γ) (f : ξ → ζ) (m : ℕ)
  (g : ℕ → η → B) (hC : ∀ ω, C ω = c₀) (hZ : ∀ ω, Z ω = f (X ω)) (hg : IsObservationHierarchy m g)
  (hadm : AdmissiblePrediction μ X C Y Z q) {j : ℕ}

include hC hZ hadm in
/-- The properties of the actual law of the observation at an attained prefix. -/
theorem attained_reading (x : ξ) (hx : 0 < μ.prob X x) :
    (∀ o, 0 ≤ pushLaw (g j) (q (f x) c₀) o) ∧ ∑ o, pushLaw (g j) (q (f x) c₀) o = 1 ∧
      ∀ o, 0 < μ.condProb (fun ω => g j (Y ω)) X o x → 0 < pushLaw (g j) (q (f x) c₀) o := by
  have hqr := reading_of_prediction μ X C Y Z q c₀ hC hadm
  have hat : ∀ ω, 0 < μ.mass ω → X ω = x → (∀ y, 0 ≤ q (f x) c₀ y) ∧ ∑ y, q (f x) c₀ y = 1 ∧
      0 < q (f x) c₀ (Y ω) := by
    intro ω hω hX
    obtain ⟨h0, h1, h2⟩ := hqr ω hω
    have h3 := h2 (Y ω) (μ.condProb_pos Y X hω)
    rw [hZ ω, hX] at h0 h1 h3
    exact ⟨h0, h1, h3⟩
  obtain ⟨ω, hX, hω⟩ := μ.exists_mass_pos X x hx
  obtain ⟨h0, h1, -⟩ := hat ω hω hX
  refine ⟨pushLaw_nonneg _ _ h0, (pushLaw_sum _ _).trans h1, fun o ho => ?_⟩
  have h2 := mul_pos ho hx
  rw [μ.condProb_mul_prob] at h2
  obtain ⟨ω', e, hω'⟩ := μ.exists_mass_pos _ _ h2
  obtain ⟨e1, e2⟩ := Prod.mk.inj e
  rw [← e1]
  exact pushLaw_pos _ _ h0 (Y ω') (hat ω' hω' e2).2.2

include hC hZ hg hadm in
/-- The excess loss of the levels `1, …, j` is the mean divergence of the observation `C_j`. -/
theorem levels_eq (hj : j ≤ m) : ∑ i ∈ Icc 1 j, levelExcess μ X Y Z (fun z => q z c₀) g i =
    μ.expect fun ω => finiteKL (fun o => μ.condProb (fun ω => g j (Y ω)) X o (X ω))
      (pushLaw (g j) (q (f (X ω)) c₀)) := by
  have hqr := reading_of_prediction μ X C Y Z q c₀ hC hadm
  have h := μ.expect_finiteKL X (fun ω => g j (Y ω)) (fun x => pushLaw (g j) (q (f x) c₀))
    fun ω hω => attained_reading μ X C Y Z q c₀ f g hC hZ hadm (X ω) (μ.prob_pos_of_mass_pos X hω)
  refine Eq.trans ?_ h.symm
  unfold levelExcess
  rw [← μ.expect_sum]
  refine μ.expect_congr_pos _ _ fun ω hω => ?_
  rw [← log_chain_upto μ X Y Z (fun z => q z c₀) g m hg hqr hω j hj, hZ ω]
  refine congrArg (fun t => Real.log (μ.condProb (fun ω => g j (Y ω)) X (g j (Y ω)) (X ω)) - Real.log t) ?_
  exact Eq.trans (Finset.sum_congr (by ext y; simp only [Finset.mem_filter]) fun _ _ => rfl)
    (pushLaw_eq (g j) (q (f (X ω)) c₀) (g j (Y ω))).symm

include hC hZ hg hadm in
theorem levels_le_excess (hj : j ≤ m) :
    ∑ i ∈ Icc 1 j, levelExcess μ X Y Z (fun z => q z c₀) g i ≤ excessLoss μ X C Y Z q := by
  have hqr := reading_of_prediction μ X C Y Z q c₀ hC hadm
  rw [excess_sum_levels μ X C Y Z q c₀ f m g hC hZ hg hadm]
  refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hj) fun i _ _ => ?_
  rw [levelExcess_split μ X Y Z (fun z => q z c₀) g i f hZ hqr]
  exact add_nonneg (μ.condMutualInfo_nonneg _ _ _) (levelReadingError_nonneg μ X Y Z _ g i hqr)

include hC hZ hg hadm in
/-- The price of two prefixes is a part of the excess loss of the levels `1, …, j`. -/
theorem pair_price_le (hj : j ≤ m) (x x' : ξ) (hne : x ≠ x') :
    μ.prob X x * finiteKL (fun o => μ.condProb (fun ω => g j (Y ω)) X o x)
        (pushLaw (g j) (q (f x) c₀)) +
      μ.prob X x' * finiteKL (fun o => μ.condProb (fun ω => g j (Y ω)) X o x')
        (pushLaw (g j) (q (f x') c₀)) ≤
      ∑ i ∈ Icc 1 j, levelExcess μ X Y Z (fun z => q z c₀) g i := by
  rw [levels_eq μ X C Y Z q c₀ f m g hC hZ hg hadm hj]
  refine μ.two_values_le X (fun x => finiteKL (fun o => μ.condProb (fun ω => g j (Y ω)) X o x)
    (pushLaw (g j) (q (f x) c₀))) x x' hne fun ω hω => ?_
  exact finiteKL_nonneg' _ _ (fun o => μ.condProb_nonneg _ _ _ _)
    (attained_reading μ X C Y Z q c₀ f g hC hZ hadm (X ω) (μ.prob_pos_of_mass_pos X hω)).1

end Levels

end Merging

end
end LTIntRelease.LTInt.Ch5
