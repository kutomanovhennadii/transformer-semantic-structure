/- Helper lemmas of Proposition 793: the price of a full bypass is at least `√2` times the size of the response, the
price of an available reading is almost this size, and both are attained in one profile with any natural predictions. -/
import LTIntRelease.Chapter08.Section12.Definitions
import LTIntRelease.Chapter08.Section06.Lemmas
import LTIntRelease.Chapter08.Section11.Definitions
import LTIntRelease.Chapter08.Core.Asymptotic
import Mathlib.Tactic.Module

namespace LTIntRelease.LTInt.Ch8.Bypass
open Finset Ch5 P04 Filter Topology
open LTIntRelease.LTabs.A11.ParameterProfile (Theta)
noncomputable section

/-! ### The norm over the two questions -/

section Norm
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The root-mean-square norm over the two equiprobable questions. -/
def qNorm (g : Bool → E) : ℝ := Real.sqrt (∑ w, 1 / 2 * ‖g w‖ ^ 2)

/-- The table of the two responses as one vector with the norm `qNorm`. -/
def qVec (g : Bool → E) : PiLp 2 fun _ : Bool => E := (WithLp.equiv 2 _).symm fun w => Real.sqrt (1 / 2) • g w

theorem qNorm_eq (g : Bool → E) : qNorm g = ‖qVec g‖ := by
  rw [PiLp.norm_eq_of_L2]
  refine congrArg Real.sqrt (sum_congr rfl fun w _ => ?_)
  show _ = ‖Real.sqrt (1 / 2) • g w‖ ^ 2
  rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (by norm_num)]

theorem qNorm_nonneg (g : Bool → E) : 0 ≤ qNorm g := Real.sqrt_nonneg _

theorem qNorm_add_le (g h : Bool → E) : qNorm (g + h) ≤ qNorm g + qNorm h := by
  rw [qNorm_eq, qNorm_eq, qNorm_eq]
  refine le_of_eq_of_le (congrArg norm ?_) (norm_add_le _ _)
  funext w
  exact smul_add _ _ _

theorem qNorm_smul (c : ℝ) (g : Bool → E) : qNorm (c • g) = |c| * qNorm g := by
  rw [qNorm_eq, qNorm_eq, ← Real.norm_eq_abs, ← norm_smul]
  refine congrArg norm ?_
  funext w
  exact smul_comm _ _ _

theorem qNorm_zero : qNorm (0 : Bool → E) = 0 := by simp [qNorm]

theorem qNorm_continuous {X : Type} [TopologicalSpace X] {f : X → Bool → E} (h : ∀ w, Continuous fun x => f x w) :
    Continuous fun x => qNorm (f x) :=
  Real.continuous_sqrt.comp (continuous_finset_sum _ fun w _ => continuous_const.mul ((h w).norm.pow 2))

end Norm

/-! ### The two prices -/

section Prices
variable {K E : Type} [NormedAddCommGroup K] [InnerProductSpace ℝ K] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (Z : Bool × Bool → K) (G : K → Bool → E)

/-- The response to the record with the coefficient `c` and the residual of the prefix `s`. -/
def mix (s : Bool × Bool) (c : ℝ) (w : Bool) : E := G (mean Z + c • recMean Z + res Z s) w

theorem chi_cases (s : Bool × Bool) : chi s = 1 ∨ chi s = -1 := by
  rcases s with ⟨_ | _, _ | _⟩ <;> norm_num [chi, sg]

theorem chi_coef (s : Bool × Bool) : IsCoef (chi s) := Or.inr (chi_cases s)

theorem J_eq (s : Bool × Bool) : (signState Z G).J () s = chi s • recMean Z := by
  show ∑ _j : Fin 1, chi s • ∑ y, ((1 / 4 : ℝ) * chi y) • Z y = _
  rw [Fin.sum_univ_one]
  rfl

theorem R_eq (s : Bool × Bool) : (signState Z G).R () s = res Z s := by
  show Z s - mean Z - (signState Z G).J () s = _
  rw [J_eq]
  rfl

theorem records_eq (s : Bool × Bool) : (signState Z G).records s = fun _ => chi s • recMean Z :=
  funext fun _ => J_eq Z G s

theorem residuals_eq (s : Bool × Bool) : (signState Z G).residuals s = fun _ => res Z s :=
  funext fun _ => R_eq Z G s

theorem swap_eq (s s' : Bool × Bool) :
    (signState Z G).G ((signState Z G).records s') ((signState Z G).residuals s) = mix Z G s (chi s') := by
  rw [records_eq, residuals_eq]
  rfl

theorem Y_eq (s : Bool × Bool) : (signState Z G).Y s = mix Z G s (chi s) := swap_eq Z G s s

theorem Yneg_eq (s : Bool × Bool) : (signState Z G).Yneg s = mix Z G s 0 := by
  show (signState Z G).G 0 ((signState Z G).residuals s) = _
  rw [residuals_eq]
  funext w
  show G (mean Z + 0 + res Z s) w = G (mean Z + (0 : ℝ) • recMean Z + res Z s) w
  rw [zero_smul]

theorem res_opposite : res Z (false, false) = -res Z (true, true) ∧ res Z (false, true) = -res Z (true, false) := by
  constructor <;>
  · unfold res mean recMean
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, chi, sg, if_true, Bool.false_eq_true, if_false]
    module

/-- The component of the response along `χ`. -/
def signal (Y : Bool × Bool → Bool → E) (w : Bool) : E := ∑ s, (1 / 4 * chi s) • Y s w

/-- The price of a full bypass is at least `√2` times the component of its natural response along `χ`. -/
theorem bypass_cost (h : FullBypass Z G) (T : Ch6.PortPrice (Bool × Bool) Bool Unit (fun _ => K) E)
    (hT : T.toPortState = signState Z G) :
    Real.sqrt 2 * qNorm (signal (signState Z G).Y) ≤ T.cost := by
  obtain ⟨S, LJ, LR, hLJ, hLR, h1, h2, h3⟩ := T
  have hT' : S = signState Z G := hT
  subst hT'
  obtain ⟨y, hy⟩ : ∃ y : Bool × Bool → Bool → E, y = (signState Z G).Y := ⟨_, rfl⟩
  have hy0 : ∀ s, y s = mix Z G s 0 := fun s => by rw [hy, ← h, Yneg_eq]
  have hb : ∀ s s', qNorm (y s - y s') ≤ LR () * ‖res Z s - res Z s'‖ := by
    intro s s'
    have h4 := h3 (fun _ => (0 : ℝ) • recMean Z) (fun _ => res Z s) (fun _ => res Z s') ()
      ⟨⟨0, Or.inl rfl, rfl⟩, s, rfl⟩ ⟨⟨0, Or.inl rfl, rfl⟩, s', rfl⟩ fun k hk => absurd (Subsingleton.elim k ()) hk
    rw [hy0, hy0]
    exact h4
  obtain ⟨e1, e2⟩ := res_opposite Z
  obtain ⟨a, ha⟩ : ∃ a, a = qNorm (signal y) := ⟨_, rfl⟩
  have ha0 : 0 ≤ a := ha ▸ qNorm_nonneg _
  have hL := hLR ()
  have p1 : a ≤ 1 / 2 * LR () * ‖res Z (true, true) - res Z (true, false)‖ := by
    have h4 : signal y = (1 / 4 : ℝ) • (y (true, true) - y (true, false)) +
        (1 / 4 : ℝ) • (y (false, false) - y (false, true)) := by
      funext w
      show ∑ s, (1 / 4 * chi s) • y s w = (1 / 4 : ℝ) • (y (true, true) w - y (true, false) w) +
        (1 / 4 : ℝ) • (y (false, false) w - y (false, true) w)
      simp only [Fintype.sum_prod_type, Fintype.sum_bool, chi, sg, if_true, Bool.false_eq_true, if_false]
      module
    have h5 := qNorm_add_le ((1 / 4 : ℝ) • (y (true, true) - y (true, false)))
      ((1 / 4 : ℝ) • (y (false, false) - y (false, true)))
    rw [← h4, ← ha, qNorm_smul, qNorm_smul, abs_of_nonneg (by norm_num)] at h5
    have h6 := hb (true, true) (true, false)
    have h7 := hb (false, false) (false, true)
    rw [e1, e2, neg_sub_neg, norm_sub_rev] at h7
    linarith
  have p2 : a ≤ 1 / 2 * LR () * ‖res Z (true, true) + res Z (true, false)‖ := by
    have h4 : signal y = (1 / 4 : ℝ) • (y (true, true) - y (false, true)) +
        (1 / 4 : ℝ) • (y (false, false) - y (true, false)) := by
      funext w
      show ∑ s, (1 / 4 * chi s) • y s w = (1 / 4 : ℝ) • (y (true, true) w - y (false, true) w) +
        (1 / 4 : ℝ) • (y (false, false) w - y (true, false) w)
      simp only [Fintype.sum_prod_type, Fintype.sum_bool, chi, sg, if_true, Bool.false_eq_true, if_false]
      module
    have h5 := qNorm_add_le ((1 / 4 : ℝ) • (y (true, true) - y (false, true)))
      ((1 / 4 : ℝ) • (y (false, false) - y (true, false)))
    rw [← h4, ← ha, qNorm_smul, qNorm_smul, abs_of_nonneg (by norm_num)] at h5
    have h6 := hb (true, true) (false, true)
    have h7 := hb (false, false) (true, false)
    rw [e2, sub_neg_eq_add] at h6
    rw [e1, ← neg_add', norm_neg] at h7
    linarith
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = Ch6.rowNorm (signState Z G).μ ((signState Z G).R ()) := ⟨_, rfl⟩
  have hρ0 : 0 ≤ ρ := hρ ▸ Real.sqrt_nonneg _
  have hρ2 : ρ ^ 2 = 1 / 2 * (‖res Z (true, true)‖ ^ 2 + ‖res Z (true, false)‖ ^ 2) := by
    have h4 : ρ = Real.sqrt (∑ s, 1 / 4 * ‖res Z s‖ ^ 2) := by
      rw [hρ]
      exact congrArg Real.sqrt (sum_congr rfl fun s _ => by rw [R_eq]; rfl)
    rw [h4, Real.sq_sqrt (sum_nonneg fun s _ => by positivity), Fintype.sum_prod_type, Fintype.sum_bool,
      Fintype.sum_bool, Fintype.sum_bool, e1, e2, norm_neg, norm_neg]
    ring
  have hpar := parallelogram_law_with_norm ℝ (res Z (true, true)) (res Z (true, false))
  have hcost : LR () * ρ ≤ (⟨signState Z G, LJ, LR, hLJ, hLR, h1, h2, h3⟩ :
      Ch6.PortPrice (Bool × Bool) Bool Unit (fun _ => K) E).cost := by
    show _ ≤ ∑ i : Unit, LJ i * Ch6.rowNorm _ _ + ∑ i : Unit, LR i * Ch6.rowNorm _ ((signState Z G).R i)
    rw [Fintype.sum_unique (fun i : Unit => LR i * Ch6.rowNorm _ ((signState Z G).R i)), hρ]
    exact le_add_of_nonneg_left (sum_nonneg fun i _ => mul_nonneg (hLJ i) (Real.sqrt_nonneg _))
  refine le_trans ?_ hcost
  rw [← hy, ← ha]
  refine le_of_not_lt fun hlt => ?_
  have h4 := pow_lt_pow_left₀ hlt (mul_nonneg hL hρ0) two_ne_zero
  rw [mul_pow, mul_pow, Real.sq_sqrt zero_le_two, hρ2] at h4
  have h5 := pow_le_pow_left₀ ha0 p1 2
  have h6 := pow_le_pow_left₀ ha0 p2 2
  rw [mul_pow] at h5 h6
  nlinarith

/-- The Lipschitz constant of the part `B` of the response in the residuals `R`. -/
def lipSum (R : Bool × Bool → K) (B : Bool × Bool → Bool → E) : ℝ :=
  ∑ s, ∑ s', qNorm (B s - B s') / ‖R s - R s'‖

theorem lipSum_nonneg (R : Bool × Bool → K) (B : Bool × Bool → Bool → E) : 0 ≤ lipSum R B :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => div_nonneg (qNorm_nonneg _) (norm_nonneg _)

theorem le_lipSum (R : Bool × Bool → K) (B : Bool × Bool → Bool → E) (s s' : Bool × Bool)
    (h : R s = R s' → B s = B s') : qNorm (B s - B s') ≤ lipSum R B * ‖R s - R s'‖ := by
  by_cases hs : R s = R s'
  · rw [h hs, sub_self, qNorm_zero, hs, sub_self, norm_zero, mul_zero]
  · have h0 : 0 < ‖R s - R s'‖ := norm_pos_iff.2 (sub_ne_zero.2 hs)
    rw [← div_le_iff₀ h0]
    refine le_trans ?_ (single_le_sum (f := fun s => ∑ s', qNorm (B s - B s') / ‖R s - R s'‖)
      (fun _ _ => sum_nonneg fun _ _ => div_nonneg (qNorm_nonneg _) (norm_nonneg _)) (mem_univ s))
    exact single_le_sum (f := fun s' => qNorm (B s - B s') / ‖R s - R s'‖)
      (fun _ _ => div_nonneg (qNorm_nonneg _) (norm_nonneg _)) (mem_univ s')

/-- The upper bound of the price of the response `c A + B(s)`, linear in the record. -/
def linearCost (R : Bool × Bool → K) (A : Bool → E) (B : Bool × Bool → Bool → E) : ℝ :=
  qNorm A + lipSum R B * Real.sqrt (∑ s, 1 / 4 * ‖R s‖ ^ 2)

/-- If the response to the record with the coefficient `c` is `c A + B(s)`, a price of Definition 650 exists and is at
most `linearCost`. -/
theorem linear_cost (A : Bool → E) (B : Bool × Bool → Bool → E)
    (h : ∀ s c, IsCoef c → ∀ w, mix Z G s c w = c • A w + B s w) :
    ∃ T : Ch6.PortPrice (Bool × Bool) Bool Unit (fun _ => K) E, T.toPortState = signState Z G ∧
      T.cost ≤ linearCost (res Z) A B := by
  have hBeq : ∀ s s', res Z s = res Z s' → B s = B s' := fun s s' he => by
    funext w
    have h1 := h s 0 (Or.inl rfl) w
    have h2 := h s' 0 (Or.inl rfl) w
    rw [zero_smul, zero_add] at h1 h2
    rw [← h1, ← h2, mix, mix, he]
  refine ⟨⟨signState Z G, fun _ => qNorm A / ‖recMean Z‖, fun _ => lipSum (res Z) B,
    fun _ => div_nonneg (qNorm_nonneg _) (norm_nonneg _), fun _ => lipSum_nonneg _ _, fun s => ?_, ?_, ?_⟩, rfl, ?_⟩
  · exact ⟨⟨chi s, chi_coef s, records_eq Z G s⟩, s, residuals_eq Z G s⟩
  · rintro j j' r i ⟨⟨c, hc, hj⟩, s, hr⟩ ⟨⟨c', hc', hj'⟩, -⟩ -
    have hj1 : j = fun _ => c • recMean Z := hj
    have hj2 : j' = fun _ => c' • recMean Z := hj'
    have hr1 : r = fun _ => res Z s := hr
    subst hj1 hj2 hr1
    show qNorm (mix Z G s c - mix Z G s c') ≤ qNorm A / ‖recMean Z‖ * ‖c • recMean Z - c' • recMean Z‖
    by_cases hu : recMean Z = 0
    · have h1 : mix Z G s c = mix Z G s c' := by
        funext w
        rw [mix, mix, hu, smul_zero, smul_zero]
      rw [h1, sub_self, qNorm_zero]
      exact mul_nonneg (div_nonneg (qNorm_nonneg _) (norm_nonneg _)) (norm_nonneg _)
    · have h1 : mix Z G s c - mix Z G s c' = (c - c') • A := by
        funext w
        show mix Z G s c w - mix Z G s c' w = (c - c') • A w
        rw [h s c hc w, h s c' hc' w]
        module
      rw [h1, qNorm_smul, ← sub_smul, norm_smul, Real.norm_eq_abs, mul_left_comm,
        div_mul_cancel₀ _ (norm_ne_zero_iff.2 hu)]
  · rintro j r r' i ⟨⟨c, hc, hj⟩, s, hr⟩ ⟨-, s', hr'⟩ -
    have hj1 : j = fun _ => c • recMean Z := hj
    have hr1 : r = fun _ => res Z s := hr
    have hr2 : r' = fun _ => res Z s' := hr'
    subst hj1 hr1 hr2
    show qNorm (mix Z G s c - mix Z G s' c) ≤ lipSum (res Z) B * ‖res Z s - res Z s'‖
    have h1 : mix Z G s c - mix Z G s' c = B s - B s' := by
      funext w
      show mix Z G s c w - mix Z G s' c w = B s w - B s' w
      rw [h s c hc w, h s' c hc w, add_sub_add_left_eq_sub]
    rw [h1]
    exact le_lipSum _ _ s s' (hBeq s s')
  · show ∑ i : Unit, qNorm A / ‖recMean Z‖ * Ch6.rowNorm _ ((signState Z G).J i) +
      ∑ i : Unit, lipSum (res Z) B * Ch6.rowNorm _ ((signState Z G).R i) ≤ _
    rw [Fintype.sum_unique, Fintype.sum_unique]
    have h1 : Ch6.rowNorm (signState Z G).μ ((signState Z G).J ()) = ‖recMean Z‖ := by
      have h2 : ∀ s, (signState Z G).μ s * ‖(signState Z G).J () s‖ ^ 2 = 1 / 4 * ‖recMean Z‖ ^ 2 := fun s => by
        rw [J_eq, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, sq (chi s), chi_sq, one_mul]
        rfl
      unfold Ch6.rowNorm
      rw [sum_congr rfl fun s _ => h2 s, sum_const, card_univ, show Fintype.card (Bool × Bool) = 4 from rfl,
        show (4 • (1 / 4 * ‖recMean Z‖ ^ 2) : ℝ) = ‖recMean Z‖ ^ 2 by rw [nsmul_eq_mul]; push_cast; ring,
        Real.sqrt_sq (norm_nonneg _)]
    have h2 : Ch6.rowNorm (signState Z G).μ ((signState Z G).R ()) = Real.sqrt (∑ s, 1 / 4 * ‖res Z s‖ ^ 2) :=
      congrArg Real.sqrt (sum_congr rfl fun s _ => by rw [R_eq]; rfl)
    refine add_le_add ?_ (le_of_eq (congrArg _ h2))
    refine (le_of_eq (congrArg _ h1)).trans ?_
    by_cases hu : ‖recMean Z‖ = 0
    · rw [hu, mul_zero]
      exact qNorm_nonneg _
    · rw [div_mul_cancel₀ _ hu]

theorem price_nonneg (T : Ch6.PortPrice (Bool × Bool) Bool Unit (fun _ => K) E) : 0 ≤ T.cost :=
  add_nonneg (sum_nonneg fun i _ => mul_nonneg (T.LJ_nonneg i) (Real.sqrt_nonneg _))
    (sum_nonneg fun i _ => mul_nonneg (T.LR_nonneg i) (Real.sqrt_nonneg _))

end Prices

/-! ### Centered logits -/

section Centered
variable {O : Type} [Fintype O]

/-- The sum of the coordinates. -/
def total : EuclideanSpace ℝ O →ₗ[ℝ] ℝ where
  toFun v := ∑ o, v o
  map_add' _ _ := sum_add_distrib
  map_smul' c v := (mul_sum univ (fun o => v o) c).symm

theorem centered_apply (l : O → ℝ) (o : O) : centered l o = l o - (∑ o', l o') / Fintype.card O := rfl

theorem centered_of_total {l : O → ℝ} (h : ∑ o, l o = 0) : centered l = (WithLp.equiv 2 _).symm l := by
  funext o
  rw [centered_apply, h, zero_div, sub_zero]
  rfl

variable [Nonempty O]

theorem total_centered (l : O → ℝ) : total (centered l) = 0 := by
  show ∑ o, (l o - (∑ o', l o') / Fintype.card O) = 0
  have h : (Fintype.card O : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, mul_div_cancel₀ _ h, sub_self]

theorem centered_shift (l : O → ℝ) (c : ℝ) : centered (fun o => l o + c) = centered l := by
  have h : (Fintype.card O : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  funext o
  rw [centered_apply, centered_apply, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, add_div,
    mul_div_cancel_left₀ _ h]
  ring

/-- Equal predictions have equal centered logits. -/
theorem centered_eq {l l' : O → ℝ} (h : softmax l = softmax l') : centered l = centered l' := by
  have h1 : ∀ l : O → ℝ, centered (fun o => Real.log (softmax l o)) = centered l := by
    intro l
    have h2 : (fun o => Real.log (softmax l o)) = fun o => l o + -Real.log (∑ b, Real.exp (l b)) := by
      funext o
      have h3 : 0 < ∑ b, Real.exp (l b) := sum_pos (fun b _ => Real.exp_pos _) univ_nonempty
      show Real.log (Real.exp (l o) / _) = _
      rw [Real.log_div (Real.exp_pos _).ne' h3.ne', Real.log_exp, sub_eq_add_neg]
    rw [h2, centered_shift]
  rw [← h1 l, ← h1 l', h]

omit [Nonempty O] in
theorem centered_continuous {X : Type} [TopologicalSpace X] {f : X → O → ℝ} (h : ∀ o, Continuous fun x => f x o) :
    Continuous fun x => centered (f x) :=
  (PiLp.continuous_equiv_symm 2 _).comp (continuous_pi fun o =>
    (h o).sub ((continuous_finset_sum _ fun o' _ => h o').div_const _))

end Centered

/-! ### The boundary of the transformer -/

section Model
variable {A O : Type} [Fintype O] {d L : ℕ} {w : Fin L → ℕ} {ε : ℝ} {ℒ : TwoPrefixes A}

theorem recMean_apply {ι : Type} [Fintype ι] (Z : Bool × Bool → EuclideanSpace ℝ ι) (i : ι) :
    recMean Z i = 1 / 4 * ∑ s, chi s * Z s i := by
  have h : (EuclideanSpace.proj (𝕜 := ℝ) i) (recMean Z) =
      ∑ y, (EuclideanSpace.proj (𝕜 := ℝ) i) ((1 / 4 * chi y) • Z y) := map_sum _ _ _
  refine h.trans ?_
  rw [mul_sum]
  refine sum_congr rfl fun y _ => ?_
  show 1 / 4 * chi y * Z y i = _
  ring

/-- The response of the model to a replaced record is the response at the replaced component of the messages. -/
theorem mix_model (θ : Theta A O d L w) (s : Bool × Bool) (c : ℝ) (w' : Bool) :
    mix (boundary ε ℒ θ) (reader ε ℒ θ) s c w' = centered ((transformer ε θ).readMix ℒ s c (ℒ.t w')) := by
  refine congrArg (fun x => centered ((transformer ε θ).readout x)) ?_
  refine (transformer ε θ).cont_congr (K := L) (fun k hk j hj => ?_) L le_rfl _
  have e : mean (boundary ε ℒ θ) + c • recMean (boundary ε ℒ θ) + res (boundary ε ℒ θ) s =
      boundary ε ℒ θ s + (c - chi s) • recMean (boundary ε ℒ θ) := by
    unfold res
    module
  rw [e]
  funext i
  rw [mixCache_apply]
  refine (dif_pos ⟨hk, hj⟩).trans ?_
  show boundary ε ℒ θ s (⟨k, hk⟩, ⟨j, hj⟩, i) + (c - chi s) * recMean (boundary ε ℒ θ) (⟨k, hk⟩, ⟨j, hj⟩, i) = _
  rw [recMean_apply]
  rfl

/-- The natural responses to the two questions as centered logits. -/
def natural (ℒ : TwoPrefixes A) (T : List A → O → ℝ) (s : Bool × Bool) (w' : Bool) : EuclideanSpace ℝ O :=
  centered (T (ℒ.x₂ (s, w')))

theorem Y_model (θ : Theta A O d L w) :
    (modelState ε ℒ θ).Y = natural ℒ fun p => (transformer ε θ).response p := by
  funext s w'
  rw [Y_eq, mix_model]
  exact congrArg centered ((transformer ε θ).readMix_self ℒ (s, w'))

/-- The part of the natural responses that is not given by the common component along `χ`. -/
def rest (Y : Bool × Bool → Bool → EuclideanSpace ℝ O) (s : Bool × Bool) (w' : Bool) : EuclideanSpace ℝ O :=
  Y s w' - chi s • signal Y w'

variable [Nonempty O]

theorem total_signal (T : List A → O → ℝ) (w' : Bool) : total (signal (natural ℒ T) w') = 0 := by
  unfold signal
  rw [map_sum]
  refine sum_eq_zero fun s _ => ?_
  rw [map_smul, natural, total_centered, smul_zero]

theorem total_rest (T : List A → O → ℝ) (s : Bool × Bool) (w' : Bool) : total (rest (natural ℒ T) s w') = 0 := by
  unfold rest
  rw [map_sub, map_smul, total_signal, smul_zero, sub_zero, natural, total_centered]

theorem coef_side (s : Bool × Bool) {c : ℝ} (hc : IsCoef c) : c = chi s ∨ ∃ b, c = side s b := by
  rcases hc with rfl | hc
  · exact Or.inr ⟨false, rfl⟩
  · have h : c = chi s ∨ c = -chi s := by
      rcases hc with rfl | rfl <;> rcases chi_cases s with h | h <;> rw [h] <;> norm_num
    exact h.imp id fun h => ⟨true, h⟩

variable [Fintype A]

/-- One profile realizes any natural predictions together with any response linear in the record. -/
theorem realize {P : Finset (List A)} {θ₀ : Theta A O d L w} (hθ : Ch5.Realizes ℒ P ε θ₀) (hx : ∀ s, ℒ.x₂ s ∈ P)
    (T : List A → O → ℝ) (a : Bool → EuclideanSpace ℝ O) (b : Bool × Bool → Bool → EuclideanSpace ℝ O)
    (ha : ∀ w', total (a w') = 0) (hb : ∀ s w', total (b s w') = 0)
    (hT : ∀ s w', natural ℒ T s w' = chi s • a w' + b s w') :
    ∃ U, (∀ p ∈ P, (transformer ε (withOutput θ₀ U)).response p = T p) ∧ ∀ s c, IsCoef c → ∀ w',
      mix (boundary ε ℒ (withOutput θ₀ U)) (reader ε ℒ (withOutput θ₀ U)) s c w' = c • a w' + b s w' := by
  obtain ⟨U, h1, h2⟩ := hθ.mixed T fun s i o => side s.1 i * a s.2 o + b s.1 s.2 o
  refine ⟨U, h1, fun s c hc w' => ?_⟩
  rw [mix_model]
  rcases coef_side s hc with rfl | ⟨i, rfl⟩
  · rw [← hT]
    refine congrArg centered (((transformer ε (withOutput θ₀ U)).readMix_self ℒ (s, w')).trans ?_)
    exact h1 _ (hx _)
  · rw [h2 (s, w') i]
    have h3 : total (side s i • a w' + b s w') = 0 := by rw [map_add, map_smul, ha, hb, smul_zero, add_zero]
    exact centered_of_total h3

omit [Nonempty O] in
/-- The natural states of the boundary do not depend on the output matrix. -/
theorem boundary_withOutput (θ₀ : Theta A O d L w) (U : O → Fin (d + 1) → ℝ) :
    boundary ε ℒ (withOutput θ₀ U) = boundary ε ℒ (withOutput θ₀ 0) := by
  funext s
  refine congrArg (WithLp.equiv 2 _).symm (funext fun z => ?_)
  show ((transformer ε (withOutput θ₀ U)).layer z.1).message ((transformer ε (withOutput θ₀ U)).state z.1 _) z.2.2 = _
  rw [state_withOutput ε θ₀ U 0]
  rfl

/-- The lower bound of the saving at execution for the natural table `Y`; `R` are the residuals of the boundary. -/
def savingBound {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℝ K] (R : Bool × Bool → K)
    (Y : Bool × Bool → Bool → EuclideanSpace ℝ O) : ℝ :=
  Real.sqrt 2 * qNorm (signal Y) - linearCost R (signal Y) (rest Y)

/-- The saving of Definition 771 for the current natural predictions of the model `θ`. -/
theorem saving_ge {P : Finset (List A)} {θ₀ : Theta A O d L w} (hθ : Ch5.Realizes ℒ P ε θ₀) (hx : ∀ s, ℒ.x₂ s ∈ P)
    (θ : ParSpace A O d L w)
    (htol : ∀ s s' w', ‖rest (natural ℒ fun p => (transformer ε (asTheta θ)).response p) s w' -
      rest (natural ℒ fun p => (transformer ε (asTheta θ)).response p) s' w'‖ ≤ 1 / 2) :
    savingBound (res (boundary ε ℒ (withOutput θ₀ 0)))
      (natural ℒ fun p => (transformer ε (asTheta θ)).response p) ≤ (ways ε P ℒ θ).saving := by
  obtain ⟨T, hT⟩ : ∃ T : List A → O → ℝ, T = fun p => (transformer ε (asTheta θ)).response p := ⟨_, rfl⟩
  rw [← hT] at htol ⊢
  have hbdd : ∀ S : Set (ways ε P ℒ θ).Way, BddBelow ((ways ε P ℒ θ).cost '' S) := fun S => by
    refine ⟨0, ?_⟩
    rintro _ ⟨x, -, rfl⟩
    show 0 ≤ 0 + 0 + x.2.1.cost + 0 + 0
    rw [zero_add, zero_add, add_zero, add_zero]
    exact price_nonneg _
  have hcost : ∀ x : (ways ε P ℒ θ).Way, (ways ε P ℒ θ).cost x = x.2.1.cost := fun x => by
    show 0 + 0 + x.2.1.cost + 0 + 0 = _
    rw [zero_add, zero_add, add_zero, add_zero]
  have hreq : ∀ U, (∀ p ∈ P, (transformer ε (withOutput θ₀ U)).response p = T p) →
      ∀ pr, (ways ε P ℒ θ).Admissible ⟨toPar (withOutput θ₀ U), pr⟩ := fun U hU pr =>
    ⟨congrArg ULift.up (funext fun p => (congrArg softmax (hU p.1 p.2)).trans (by rw [hT])), Set.mem_univ _⟩
  -- the available reading
  obtain ⟨U₁, h1, h1'⟩ := realize hθ hx T (signal (natural ℒ T)) (rest (natural ℒ T)) (total_signal T) (total_rest T)
    fun s w' => by
      unfold rest
      rw [add_sub_cancel]
  obtain ⟨T₁, hT₁, hc₁⟩ := linear_cost _ _ _ _ h1'
  rw [boundary_withOutput] at hc₁
  have hread : (⟨toPar (withOutput θ₀ U₁), T₁, hT₁⟩ : (ways ε P ℒ θ).Way) ∈ (ways ε P ℒ θ).readWays := by
    refine ⟨hreq U₁ h1 _, fun s s' w' => ?_⟩
    show ‖(modelState ε ℒ (withOutput θ₀ U₁)).G ((modelState ε ℒ (withOutput θ₀ U₁)).records s')
      ((modelState ε ℒ (withOutput θ₀ U₁)).residuals s) w' - (modelState ε ℒ (withOutput θ₀ U₁)).Y s' w'‖ ≤ 1 / 2
    rw [swap_eq, Y_eq, h1' s _ (chi_coef s'), h1' s' _ (chi_coef s'), add_sub_add_left_eq_sub]
    exact htol s s' w'
  -- the available bypass
  obtain ⟨U₂, h2, h2'⟩ := realize hθ hx T (fun _ => 0) (natural ℒ T) (fun _ => map_zero _)
    (fun s w' => total_centered _) fun s w' => by rw [smul_zero, zero_add]
  obtain ⟨T₂, hT₂, -⟩ := linear_cost _ _ _ _ h2'
  have hnew : (⟨toPar (withOutput θ₀ U₂), T₂, hT₂⟩ : (ways ε P ℒ θ).Way) ∈ (ways ε P ℒ θ).newWays := by
    refine ⟨hreq U₂ h2 _, ?_⟩
    show (modelState ε ℒ (withOutput θ₀ U₂)).Yneg = (modelState ε ℒ (withOutput θ₀ U₂)).Y
    funext s w'
    rw [Yneg_eq, Y_eq, h2' s _ (chi_coef s), h2' s 0 (Or.inl rfl), smul_zero, smul_zero]
  unfold ExecutionWays.saving
  rw [if_pos ⟨⟨_, hread⟩, ⟨_, hnew⟩, hbdd _, hbdd _⟩]
  refine le_max_of_le_left (sub_le_sub ?_ ?_)
  · refine le_csInf ⟨_, Set.mem_image_of_mem _ hnew⟩ ?_
    rintro _ ⟨x, ⟨⟨hx1, -⟩, hx2⟩, rfl⟩
    rw [hcost]
    have h3 : natural ℒ T = (modelState ε ℒ (asTheta x.1)).Y := by
      rw [Y_model]
      funext s w'
      have h4 : (⟨fun p => softmax ((transformer ε (asTheta x.1)).response p.1)⟩ : ULift.{1} (P → O → ℝ)) =
        ⟨fun p => softmax ((transformer ε (asTheta θ)).response p.1)⟩ := hx1
      have h5 := congrFun (congrArg ULift.down h4) ⟨ℒ.x₂ (s, w'), hx _⟩
      rw [hT]
      exact (centered_eq h5).symm
    rw [h3]
    exact bypass_cost _ _ hx2 x.2.1 x.2.2
  · refine (csInf_le (hbdd _) (Set.mem_image_of_mem _ hread)).trans ?_
    rw [hcost]
    exact hc₁

/-! ### Continuity in the parameters -/

omit [Nonempty O] in
theorem natural_continuous [DecidableEq O] (hε : 0 < ε) (s : Bool × Bool) (w' : Bool) : Continuous fun θ : ParSpace A O d L w =>
    natural ℒ (fun p => (transformer ε (asTheta θ)).response p) s w' :=
  centered_continuous fun o => (response_contDiff (n := 0) hε coord_contDiff _ o).continuous

omit [Fintype A] [Nonempty O] in
theorem signal_continuous {X : Type} [TopologicalSpace X] {Y : X → Bool × Bool → Bool → EuclideanSpace ℝ O}
    (h : ∀ s w', Continuous fun x => Y x s w') (w' : Bool) : Continuous fun x => signal (Y x) w' :=
  continuous_finset_sum _ fun s _ => (h s w').const_smul (1 / 4 * chi s)

omit [Fintype A] [Nonempty O] in
theorem rest_continuous {X : Type} [TopologicalSpace X] {Y : X → Bool × Bool → Bool → EuclideanSpace ℝ O}
    (h : ∀ s w', Continuous fun x => Y x s w') (s : Bool × Bool) (w' : Bool) :
    Continuous fun x => rest (Y x) s w' :=
  (h s w').sub ((signal_continuous h w').const_smul (chi s))

omit [Fintype A] [Nonempty O] in
theorem savingBound_continuous {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℝ K] (R : Bool × Bool → K)
    {X : Type} [TopologicalSpace X] {Y : X → Bool × Bool → Bool → EuclideanSpace ℝ O}
    (h : ∀ s w', Continuous fun x => Y x s w') : Continuous fun x => savingBound R (Y x) := by
  have h1 := qNorm_continuous (signal_continuous h)
  refine (continuous_const.mul h1).sub (h1.add (Continuous.mul ?_ continuous_const))
  refine continuous_finset_sum _ fun s _ => continuous_finset_sum _ fun s' _ => Continuous.div_const ?_ _
  exact qNorm_continuous fun w' => (rest_continuous h s w').sub (rest_continuous h s' w')

variable {q : List A → O → ℝ} (hq : ∀ p, IsLaw (q p))

/-- The error of the required transfer: the mean over the trials of half the squared distance of the laws. -/
theorem error_eq (θ : ParSpace A O d L w) : (execution ε ℒ q hq).e θ () =
    ∑ i : (Bool × Bool) × (Bool × Bool) × Bool, 1 / 32 * ((∑ o, (softmax ((transformer ε (asTheta θ)).readMix ℒ i.1
      (chi i.2.1) (ℒ.t i.2.2)) o - q (ℒ.x₂ (i.2.1, i.2.2)) o) ^ 2) / 2) := by
  refine sum_congr rfl fun i _ => congrArg ((1 / 32 : ℝ) * ·) ?_
  have h : (execution (d := d) (w := w) ε ℒ q hq).accounted θ ⟨(), i⟩ =
      (execution (d := d) (w := w) ε ℒ q hq).result θ ⟨(), i⟩ := if_neg (Set.not_mem_empty _)
  unfold CatalogExecution.y
  rw [h]
  exact lawVector_norm_sq _ _

theorem error_continuous [DecidableEq O] (hε : 0 < ε) :
    Continuous fun θ : ParSpace A O d L w => (execution ε ℒ q hq).e θ () := by
  simp only [error_eq]
  refine continuous_finset_sum _ fun i _ => continuous_const.mul (Continuous.div_const ?_ 2)
  refine continuous_finset_sum _ fun o _ => Continuous.pow (Continuous.sub ?_ continuous_const) 2
  have h : ∀ o, Continuous fun θ : ParSpace A O d L w =>
      (transformer ε (asTheta θ)).readMix ℒ i.1 (chi i.2.1) (ℒ.t i.2.2) o := fun o =>
    (readMix_contDiff (n := 0) hε coord_contDiff ℒ _ _ _ o).continuous
  exact (Real.continuous_exp.comp (h o)).div (continuous_finset_sum _ fun b _ => Real.continuous_exp.comp (h b))
    fun θ => (sum_pos (fun b _ => Real.exp_pos _) univ_nonempty).ne'

theorem error_nonneg (θ : ParSpace A O d L w) : 0 ≤ (execution ε ℒ q hq).e θ () := by
  rw [error_eq]
  exact sum_nonneg fun i _ => mul_nonneg (by norm_num) (div_nonneg (sum_nonneg fun o _ => sq_nonneg _) zero_le_two)

theorem complement_eq (θ : ParSpace A O d L w) :
    (execution ε ℒ q hq).complement θ = 1 - (execution ε ℒ q hq).e θ () := by
  show ∑ _h : Unit, (1 : ℝ) * _ = _
  rw [Fintype.sum_unique, one_mul]
  rfl

theorem savingError_eq (W : ℕ → trials.History → ExecutionWays.{1}) (θ : ℕ → ParSpace A O d L w) (t : ℕ) :
    savingError (execution ε ℒ q hq) W θ t = (W t ()).saving * (execution ε ℒ q hq).e (θ t) () := by
  show ∑ _h : Unit, (1 : ℝ) * _ * _ = _
  rw [Fintype.sum_unique, one_mul]

theorem saving_nonneg (W : ExecutionWays.{1}) : 0 ≤ W.saving := by
  unfold ExecutionWays.saving
  split_ifs
  · exact le_max_right _ _
  · exact le_rfl

/-- A trajectory with a limit at which the bound of the saving and the error are positive does not satisfy the directed
estimate. -/
theorem not_directed [DecidableEq O] (hε : 0 < ε) {P : Finset (List A)} {θ₀ : Theta A O d L w} (hθ : Ch5.Realizes ℒ P ε θ₀)
    (hx : ∀ s, ℒ.x₂ s ∈ P) (θ : ℕ → ParSpace A O d L w) {θs : ParSpace A O d L w} (hlim : Tendsto θ atTop (𝓝 θs))
    (hrest : ∀ s w', rest (natural ℒ fun p => (transformer ε (asTheta θs)).response p) s w' = 0)
    {g : ℝ} (hg : 0 < g) (hsave : g < savingBound (res (boundary ε ℒ (withOutput θ₀ 0)))
      (natural ℒ fun p => (transformer ε (asTheta θs)).response p))
    {c : ℝ} (hc : 0 < c) (herr : c < (execution ε ℒ q hq).e θs ()) :
    (∀ᶠ t in atTop, g ≤ (ways ε P ℒ (θ t)).saving) ∧
      ∀ a r, ¬ DirectedDecrease (execution ε ℒ q hq) (fun t _ => ways ε P ℒ (θ t)) θ a r := by
  have hY := fun s w' => natural_continuous (A := A) (O := O) (d := d) (w := w) (ℒ := ℒ) hε s w'
  have h1 : ∀ᶠ t in atTop, g ≤ (ways ε P ℒ (θ t)).saving := by
    have h2 := hlim.eventually ((isOpen_lt continuous_const (savingBound_continuous
      (res (boundary ε ℒ (withOutput θ₀ 0))) hY)).mem_nhds hsave)
    have h3 : ∀ s s' w', ∀ᶠ t in atTop,
        ‖rest (natural ℒ fun p => (transformer ε (asTheta (θ t))).response p) s w' -
          rest (natural ℒ fun p => (transformer ε (asTheta (θ t))).response p) s' w'‖ < 1 / 2 := by
      intro s s' w'
      refine hlim.eventually ((isOpen_lt ((rest_continuous hY s w').sub (rest_continuous hY s' w')).norm
        continuous_const).mem_nhds ?_)
      show ‖_ - _‖ < (1 / 2 : ℝ)
      rw [hrest, hrest, sub_zero, norm_zero]
      norm_num
    have h4 := eventually_all.2 fun s => eventually_all.2 fun s' => eventually_all.2 fun w' => h3 s s' w'
    filter_upwards [h2, h4] with t ht ht'
    exact (le_of_lt ht).trans (saving_ge hθ hx (θ t) fun s s' w' => (ht' s s' w').le)
  refine ⟨h1, fun a r hd => ?_⟩
  have h5 : ∀ᶠ t in atTop, c < (execution ε ℒ q hq).e (θ t) () :=
    hlim.eventually ((isOpen_lt continuous_const (error_continuous hq hε)).mem_nhds herr)
  refine P07.Asymptotic.persistent_error_obstruction (fun t => (execution ε ℒ q hq).complement (θ t))
    (savingError (execution ε ℒ q hq) (fun t _ => ways ε P ℒ (θ t)) θ) r a (g * c) hd.a_pos (mul_pos hg hc)
    (fun t => ?_) (fun t => ?_) hd.r_nonneg hd.r_summable ?_ hd.step
  · show (execution ε ℒ q hq).complement (θ t) ≤ 1
    rw [complement_eq]
    linarith [error_nonneg (ε := ε) (ℒ := ℒ) hq (θ t)]
  · rw [savingError_eq]
    exact mul_nonneg (saving_nonneg _) (error_nonneg hq _)
  · filter_upwards [h1, h5] with t ht ht'
    rw [savingError_eq]
    exact mul_le_mul ht ht'.le hc.le (saving_nonneg _)

end Model

/-! ### The language -/

theorem mem_prefixes {p : List (Option Bool)} :
    p ∈ textPrefixes ↔ ∃ l : List Bool, l.length < 5 ∧ p = none :: l.map some := by
  unfold textPrefixes
  rw [mem_biUnion]
  constructor
  · rintro ⟨n, hn, h⟩
    obtain ⟨f, -, rfl⟩ := mem_image.1 h
    exact ⟨List.ofFn f, by rw [List.length_ofFn]; exact mem_range.1 hn, rfl⟩
  · rintro ⟨l, hl, rfl⟩
    exact ⟨l.length, mem_range.2 hl, mem_image.2 ⟨l.get, mem_univ _, by rw [List.ofFn_get]⟩⟩

theorem prefixes_admissible {p : List (Option Bool)} (h : p ∈ textPrefixes) : Admissible uses.bos p := by
  obtain ⟨l, -, rfl⟩ := mem_prefixes.1 h
  exact ⟨l.map some, rfl, fun h => by
    obtain ⟨a, -, ha⟩ := List.mem_map.1 h
    exact Option.some_ne_none a ha⟩

theorem uses_mem (s : (Bool × Bool) × Bool) : uses.x₂ s ∈ textPrefixes :=
  mem_prefixes.2 ⟨[s.1.1, s.1.2, true, s.2], by simp, rfl⟩

theorem mass_pos (p : List (Option Bool)) : 0 < mass p :=
  prod_pos fun _ _ => (softmax_isLaw _).2 _

theorem law_pos (p : List (Option Bool)) (a : Bool) : 0 < law p a := (softmax_isLaw _).2 a

/-- The centered logits `w (e_true - e_false)` of the answer to the question `w` at `χ = 1`. -/
def answer (w' : Bool) : EuclideanSpace ℝ Bool := (WithLp.equiv 2 _).symm fun a => sg w' * sg a

theorem natural_logits (s : Bool × Bool) (w' : Bool) :
    natural uses (fun p => logits (symbols p)) s w' = chi s • answer w' := by
  have h : ∑ a : Bool, chi s * sg w' * sg a = 0 := by
    rw [Fintype.sum_bool]
    simp [sg]
  refine (centered_of_total (l := fun a => chi s * sg w' * sg a) h).trans ?_
  funext a
  exact mul_assoc _ _ _

theorem natural_exact {d L : ℕ} {w : Fin L → ℕ} {ε : ℝ} {θ : ParSpace (Option Bool) Bool d L w}
    (h : IsExact ε textPrefixes law θ) (s : Bool × Bool) (w' : Bool) :
    natural uses (fun p => (transformer ε (asTheta θ)).response p) s w' = chi s • answer w' := by
  rw [← natural_logits]
  exact centered_eq (h _ (uses_mem (s, w')))

theorem signal_of {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {Y : Bool × Bool → Bool → E}
    {a : Bool → E} (h : ∀ s w', Y s w' = chi s • a w') : signal Y = a := by
  funext w'
  unfold signal
  simp only [h, smul_smul, Fintype.sum_prod_type, Fintype.sum_bool, chi, sg, if_true, Bool.false_eq_true, if_false]
  module

theorem rest_of {O : Type} [Fintype O] {Y : Bool × Bool → Bool → EuclideanSpace ℝ O}
    {a : Bool → EuclideanSpace ℝ O} (h : ∀ s w', Y s w' = chi s • a w') (s : Bool × Bool) (w' : Bool) :
    rest Y s w' = 0 := by
  unfold rest
  rw [signal_of h, h, sub_self]

theorem answer_ne : answer true ≠ 0 := fun h => by
  have h1 := congrFun h true
  have h2 : (1 : ℝ) * 1 = 0 := h1
  norm_num at h2

theorem answer_pos : 0 < qNorm answer := by
  refine Real.sqrt_pos.2 (sum_pos' (fun w' _ => by positivity) ⟨true, mem_univ _, ?_⟩)
  have := norm_pos_iff.2 answer_ne
  positivity

/-- For exact predictions the bound of the saving is `(√2 - 1)` times the size of the answers. -/
theorem savingBound_exact {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℝ K] (R : Bool × Bool → K)
    {Y : Bool × Bool → Bool → EuclideanSpace ℝ Bool} (h : ∀ s w', Y s w' = chi s • answer w') :
    linearCost R (signal Y) (rest Y) = qNorm answer ∧ savingBound R Y = (Real.sqrt 2 - 1) * qNorm answer := by
  have h1 : lipSum R (rest Y) = 0 := by
    refine sum_eq_zero fun s _ => sum_eq_zero fun s' _ => ?_
    have h2 : rest Y s - rest Y s' = 0 := by
      funext w'
      show rest Y s w' - rest Y s' w' = 0
      rw [rest_of h, rest_of h, sub_zero]
    rw [h2, qNorm_zero, zero_div]
  have h2 : linearCost R (signal Y) (rest Y) = qNorm answer := by
    unfold linearCost
    rw [h1, zero_mul, add_zero, signal_of h]
  refine ⟨h2, ?_⟩
  unfold savingBound
  rw [h2, signal_of h]
  ring

theorem one_lt_sqrt_two : 1 < Real.sqrt 2 := Real.lt_sqrt_of_sq_lt (by norm_num)

end
end LTIntRelease.LTInt.Ch8.Bypass
