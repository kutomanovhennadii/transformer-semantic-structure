/- Auxiliary lemmas for Section 5.5 of the paper: the natural catalog of Definition 497, the conditional
relevance and the pair of conditionally independent rows (Theorems 498, 499, Proposition 501). -/
import LTIntRelease.Chapter05.Section05.Definitions
import LTIntRelease.Chapter05.Section03.Lemmas

namespace LTIntRelease.LTInt.Ch5
open Finset Classical
noncomputable section

/-! ### Conditional mutual information without finiteness of the sets of values -/

namespace FiniteLaw
variable {Ω : Type*} [Fintype Ω] (μ : FiniteLaw Ω)

theorem condMutualInfo_symm {α β γ : Type*} (U : Ω → α) (V : Ω → β) (W : Ω → γ) :
    μ.condMutualInfo U V W = μ.condMutualInfo V U W := by
  unfold condMutualInfo
  refine congrArg μ.expect (funext fun ω => ?_)
  have h : μ.prob (fun ω' => ((U ω', V ω'), W ω')) ((U ω, V ω), W ω) =
      μ.prob (fun ω' => ((V ω', U ω'), W ω')) ((V ω, U ω), W ω) :=
    μ.prob_congr fun ω' => by simp only [Prod.mk.injEq]; tauto
  simp only [condProb, h]
  rw [mul_comm]

theorem condMutualInfo_nonneg' {α β γ : Type*} (U : Ω → α) (V : Ω → β) (W : Ω → γ) :
    0 ≤ μ.condMutualInfo U V W := by
  haveI : Fintype (Set.range U) := Fintype.ofFinite _
  have h : μ.condMutualInfo U V W =
      μ.condMutualInfo (fun ω => (⟨U ω, ω, rfl⟩ : Set.range U)) V W := by
    unfold condMutualInfo
    refine congrArg μ.expect (funext fun ω => ?_)
    have h1 : μ.prob (fun ω' => ((U ω', V ω'), W ω')) ((U ω, V ω), W ω) =
        μ.prob (fun ω' => (((⟨U ω', ω', rfl⟩ : Set.range U), V ω'), W ω'))
          (((⟨U ω, ω, rfl⟩ : Set.range U), V ω), W ω) :=
      μ.prob_congr fun ω' => by simp only [Prod.mk.injEq, Subtype.mk.injEq]
    have h2 : μ.prob (fun ω' => (U ω', W ω')) (U ω, W ω) =
        μ.prob (fun ω' => ((⟨U ω', ω', rfl⟩ : Set.range U), W ω'))
          ((⟨U ω, ω, rfl⟩ : Set.range U), W ω) :=
      μ.prob_congr fun ω' => by simp only [Prod.mk.injEq, Subtype.mk.injEq]
    simp only [condProb, h1, h2]
  rw [h]
  exact μ.condMutualInfo_nonneg _ V W

end FiniteLaw

/-- The triangle inequality for weighted sums of squares. -/
theorem weighted_triangle {J : Type*} [Fintype J] (ω a b : J → ℝ) (hω : ∀ j, 0 ≤ ω j) :
    Real.sqrt (∑ j, ω j * (a j - b j) ^ 2) ≤
      Real.sqrt (∑ j, ω j * a j ^ 2) + Real.sqrt (∑ j, ω j * b j ^ 2) := by
  have key : ∀ f : J → ℝ, Real.sqrt (∑ j, ω j * f j ^ 2) =
      ‖((WithLp.equiv 2 (J → ℝ)).symm fun j => Real.sqrt (ω j) * f j : EuclideanSpace ℝ J)‖ := by
    intro f
    rw [EuclideanSpace.norm_eq]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    show _ = ‖Real.sqrt (ω j) * f j‖ ^ 2
    rw [Real.norm_eq_abs, sq_abs, mul_pow, Real.sq_sqrt (hω j)]
  rw [key a, key b, key fun j => a j - b j]
  have e : ((WithLp.equiv 2 (J → ℝ)).symm fun j => Real.sqrt (ω j) * (a j - b j) :
      EuclideanSpace ℝ J) = (WithLp.equiv 2 (J → ℝ)).symm (fun j => Real.sqrt (ω j) * a j) -
        (WithLp.equiv 2 (J → ℝ)).symm fun j => Real.sqrt (ω j) * b j := by
    refine PiLp.ext fun j => ?_
    show Real.sqrt (ω j) * (a j - b j) = Real.sqrt (ω j) * a j - Real.sqrt (ω j) * b j
    ring
  rw [e]
  exact norm_sub_le _ _

namespace NaturalCatalog
variable {Row Sv Uv TA TB Out : Type*} [Fintype Row] [Fintype Out]
  (c : NaturalCatalog Row Sv Uv TA TB Out)

/-! ### The joint law of a row and the outcome -/

theorem law_expect (f : Row × Out → ℝ) :
    c.law.expect f = ∑ x, c.w.mass x * ∑ y, c.p x y * f (x, y) := by
  unfold FiniteLaw.expect
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  show c.w.mass x * c.p x y * f (x, y) = _
  ring

theorem law_expect_row (f : Row → ℝ) :
    c.law.expect (fun ω => f ω.1) = ∑ x, c.w.mass x * f x := by
  rw [c.law_expect]
  refine Finset.sum_congr rfl fun x _ => ?_
  show _ * ∑ y, c.p x y * f x = _
  rw [← Finset.sum_mul, c.p_sum, one_mul]

theorem pos_of_mass {ω : Row × Out} (h : 0 < c.law.mass ω) :
    0 < c.w.mass ω.1 ∧ 0 < c.p ω.1 ω.2 := by
  have h' : 0 < c.w.mass ω.1 * c.p ω.1 ω.2 := h
  refine ⟨lt_of_le_of_ne (c.w.nonneg _) fun e => ?_, lt_of_le_of_ne (c.p_nonneg _ _) fun e => ?_⟩
  · rw [← e, zero_mul] at h'
    exact lt_irrefl _ h'
  · rw [← e, mul_zero] at h'
    exact lt_irrefl _ h'

theorem prob_row {τ : Type*} (W : Row → τ) (v : τ) : c.law.prob (fun ω => W ω.1) v =
    ∑ x ∈ Finset.univ.filter (fun x => W x = v), c.w.mass x := by
  unfold FiniteLaw.prob
  rw [Finset.sum_filter, Finset.sum_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases h : W x = v
  · have e : ∀ y ∈ (Finset.univ : Finset Out),
        (if W (x, y).1 = v then c.law.mass (x, y) else 0) = c.w.mass x * c.p x y :=
      fun y _ => if_pos h
    rw [if_pos h, Finset.sum_congr rfl e, ← Finset.mul_sum, c.p_sum, mul_one]
  · rw [if_neg h]
    exact Finset.sum_eq_zero fun y _ => if_neg h

theorem prob_out {τ : Type*} (W : Row → τ) (y : Out) (v : τ) :
    c.law.prob (fun ω => (c.Yr ω, W ω.1)) (y, v) =
      ∑ x ∈ Finset.univ.filter (fun x => W x = v), c.w.mass x * c.p x y := by
  unfold FiniteLaw.prob
  rw [Finset.sum_filter, Finset.sum_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases h : W x = v
  · rw [if_pos h, Finset.sum_eq_single y]
    · exact if_pos (show (c.Yr (x, y), W (x, y).1) = (y, v) from Prod.ext rfl h)
    · intro y' _ hy
      exact if_neg fun e => hy (Prod.mk.inj e).1
    · intro hn
      exact absurd (Finset.mem_univ y) hn
  · rw [if_neg h]
    exact Finset.sum_eq_zero fun y' _ => if_neg fun e => h (Prod.mk.inj e).2

theorem prob_row_pos {τ : Type*} (W : Row → τ) (x : Row) (hx : 0 < c.w.mass x) :
    0 < c.law.prob (fun ω => W ω.1) (W x) := by
  rw [c.prob_row]
  exact lt_of_lt_of_le hx (Finset.single_le_sum (f := c.w.mass) (fun i _ => c.w.nonneg i)
    (Finset.mem_filter.2 ⟨Finset.mem_univ x, rfl⟩))

theorem prob_out_const {τ : Type*} (W : Row → τ) (y : Out) (v : τ) (r : ℝ)
    (h : ∀ x, W x = v → c.p x y = r) :
    c.law.prob (fun ω => (c.Yr ω, W ω.1)) (y, v) = r * c.law.prob (fun ω => W ω.1) v := by
  rw [c.prob_out, c.prob_row, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [h x (Finset.mem_filter.1 hx).2, mul_comm]

/-- If a function of the row determines the true law, conditioning on it gives the true law. -/
theorem condProb_out {τ : Type*} (W : Row → τ) (x : Row) (y : Out) (hx : 0 < c.w.mass x)
    (h : ∀ x', W x' = W x → c.p x' = c.p x) :
    c.law.condProb c.Yr (fun ω => W ω.1) y (W x) = c.p x y := by
  have h1 := c.prob_out_const W y (W x) (c.p x y) fun x' e => by rw [h x' e]
  have h2 := c.prob_row_pos W x hx
  show c.law.prob (fun ω => (c.Yr ω, W ω.1)) (y, W x) / c.law.prob (fun ω => W ω.1) (W x) = _
  rw [h1, mul_div_cancel_right₀ _ h2.ne']

/-! ### The conditional mean of the true laws -/

theorem mZ_eq (x : Row) (y : Out) :
    c.mZ x y = c.law.condProb c.Yr (fun ω => c.Zc ω.1) y (c.Zc x) := by
  show _ = c.law.prob (fun ω => (c.Yr ω, c.Zc ω.1)) (y, c.Zc x) /
    c.law.prob (fun ω => c.Zc ω.1) (c.Zc x)
  rw [c.prob_out, c.prob_row]
  unfold mZ wZ
  congr 1 <;> exact Finset.sum_congr (by ext x'; simp only [Finset.mem_filter]) fun _ _ => rfl

theorem mZ_nonneg (x : Row) (y : Out) : 0 ≤ c.mZ x y := by
  rw [c.mZ_eq]
  exact c.law.condProb_nonneg _ _ _ _

theorem mZ_sum (x : Row) (hx : 0 < c.w.mass x) : ∑ y, c.mZ x y = 1 := by
  simp only [c.mZ_eq]
  exact c.law.sum_condProb c.Yr (fun ω => c.Zc ω.1) (c.Zc x) (c.prob_row_pos c.Zc x hx)

theorem mZ_pos (x : Row) (y : Out) (hx : 0 < c.w.mass x) (hy : 0 < c.p x y) : 0 < c.mZ x y := by
  rw [c.mZ_eq]
  exact c.law.condProb_pos c.Yr (fun ω => c.Zc ω.1) (ω := (x, y)) (mul_pos hx hy)

/-- The deviation from the conditional mean is orthogonal to the functions of `Z`. -/
theorem cond_zero (F : TB × Uv → Out → ℝ) :
    ∑ x, c.w.mass x * ∑ y, (c.p x y - c.mZ x y) * F (c.Zc x) y = 0 := by
  have h : c.law.expect (fun ω => F (c.Zc ω.1) (c.Yr ω)) =
      c.law.expect (fun ω => ∑ y, c.law.condProb c.Yr (fun ω => c.Zc ω.1) y (c.Zc ω.1) *
        F (c.Zc ω.1) y) := c.law.expect_tower (fun ω => c.Zc ω.1) c.Yr F
  have h1 : c.law.expect (fun ω => F (c.Zc ω.1) (c.Yr ω)) =
      ∑ x, c.w.mass x * ∑ y, c.p x y * F (c.Zc x) y := c.law_expect _
  have h2 : c.law.expect (fun ω => ∑ y, c.law.condProb c.Yr (fun ω => c.Zc ω.1) y (c.Zc ω.1) *
      F (c.Zc ω.1) y) = ∑ x, c.w.mass x * ∑ y, c.mZ x y * F (c.Zc x) y := by
    simp only [c.mZ_eq]
    exact c.law_expect_row fun x => ∑ y, c.law.condProb c.Yr (fun ω => c.Zc ω.1) y (c.Zc x) *
      F (c.Zc x) y
  rw [h1, h2] at h
  simp only [sub_mul, Finset.sum_sub_distrib, mul_sub]
  rw [h, sub_self]

/-- `log m_Z` as a function of `Z`. -/
theorem cond_zero_log :
    ∑ x, c.w.mass x * ∑ y, (c.p x y - c.mZ x y) * Real.log (c.mZ x y) = 0 := by
  have h := c.cond_zero fun z y => Real.log (c.law.condProb c.Yr (fun ω => c.Zc ω.1) y z)
  simp only [← c.mZ_eq] at h
  exact h

/-! ### The remaining relevance `K_A` -/

theorem KA_eq : c.KA =
    ∑ x, c.w.mass x * ∑ y, c.p x y * (Real.log (c.p x y) - Real.log (c.mZ x y)) := by
  unfold KA
  rw [FiniteLaw.condMutualInfo_symm, FiniteLaw.condMutualInfo_eq, c.law_expect]
  refine Finset.sum_congr rfl fun x _ => ?_
  rcases (c.w.nonneg x).eq_or_lt with h0 | hx
  · rw [← h0, zero_mul, zero_mul]
  · refine congrArg (fun s => c.w.mass x * s) (Finset.sum_congr rfl fun y _ => ?_)
    have e1 := c.condProb_out (fun x => (c.S x, (c.B x, c.U x))) x y hx fun x' e =>
      c.suff x' x (Prod.mk.inj e).1 (Prod.mk.inj (Prod.mk.inj e).2).2
    exact congrArg₂ (fun a b => c.p x y * (Real.log a - Real.log b)) e1 (c.mZ_eq x y).symm

theorem q_pos' (x : Row) (y : Out) : 0 < c.q x y := c.q_pos x y

theorem q_sum' (x : Row) : ∑ y, c.q x y = 1 := c.q_sum x

/-- Item 1 of Proposition 501, the decomposition of the natural risk. -/
theorem L_eq : c.L = c.KA + ∑ x, c.w.mass x * relEntropy (c.mZ x) (c.q x) -
    ∑ x, c.w.mass x * ∑ y, (c.p x y - c.mZ x y) * Real.log (c.q x y) := by
  have key : c.L = c.KA + ∑ x, c.w.mass x * relEntropy (c.mZ x) (c.q x) -
      ∑ x, c.w.mass x * ∑ y, (c.p x y - c.mZ x y) * Real.log (c.q x y) +
      ∑ x, c.w.mass x * ∑ y, (c.p x y - c.mZ x y) * Real.log (c.mZ x y) := by
    rw [c.KA_eq]
    unfold L
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rcases (c.w.nonneg x).eq_or_lt with h0 | hx
    · rw [← h0]
      ring
    · have e1 : relEntropy (c.p x) (c.q x) =
          ∑ y, c.p x y * (Real.log (c.p x y) - Real.log (c.q x y)) :=
        finiteKL_eq_sum_log _ _ (c.p_nonneg x) (fun y _ => c.q_pos' x y)
          ((c.p_sum x).trans (c.q_sum' x).symm)
      have e2 : relEntropy (c.mZ x) (c.q x) =
          ∑ y, c.mZ x y * (Real.log (c.mZ x y) - Real.log (c.q x y)) :=
        finiteKL_eq_sum_log _ _ (c.mZ_nonneg x) (fun y _ => c.q_pos' x y)
          ((c.mZ_sum x hx).trans (c.q_sum' x).symm)
      rw [e1, e2, ← mul_add, ← mul_sub, ← mul_add]
      congr 1
      rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun y _ => ?_
      ring
  rw [key, c.cond_zero_log, add_zero]

theorem mean_kl_nonneg : 0 ≤ ∑ x, c.w.mass x * relEntropy (c.mZ x) (c.q x) :=
  Finset.sum_nonneg fun x _ => mul_nonneg (c.w.nonneg x)
    (finiteKL_nonneg' _ _ (c.mZ_nonneg x) fun y => (c.q_pos' x y).le)

/-! ### Theorem 498 -/

theorem KA_eq_sub : c.KA = c.K - c.law.condMutualInfo c.Br c.Yr c.Ur := by
  have a1 : c.KA = c.law.expect fun ω => Real.log (c.p ω.1 ω.2) -
      Real.log (c.law.condProb c.Yr (fun ω => (c.Br ω, c.Ur ω)) (c.Yr ω) (c.Br ω, c.Ur ω)) := by
    unfold KA
    rw [FiniteLaw.condMutualInfo_symm, FiniteLaw.condMutualInfo_eq]
    refine c.law.expect_congr_pos _ _ fun ω hω => ?_
    have e1 := c.condProb_out (fun x => (c.S x, (c.B x, c.U x))) ω.1 ω.2 (c.pos_of_mass hω).1
      fun x' e => c.suff x' ω.1 (Prod.mk.inj e).1 (Prod.mk.inj (Prod.mk.inj e).2).2
    exact congrArg (fun a => Real.log a - _) e1
  have a2 : c.K = c.law.expect fun ω => Real.log (c.p ω.1 ω.2) -
      Real.log (c.law.condProb c.Yr c.Ur (c.Yr ω) (c.Ur ω)) := by
    unfold K
    rw [FiniteLaw.condMutualInfo_symm, FiniteLaw.condMutualInfo_eq]
    refine c.law.expect_congr_pos _ _ fun ω hω => ?_
    have e1 := c.condProb_out (fun x => (c.S x, c.U x)) ω.1 ω.2 (c.pos_of_mass hω).1
      fun x' e => c.suff x' ω.1 (Prod.mk.inj e).1 (Prod.mk.inj e).2
    exact congrArg (fun a => Real.log a - _) e1
  rw [a1, a2, FiniteLaw.condMutualInfo_symm, FiniteLaw.condMutualInfo_eq,
    ← FiniteLaw.expect_sub]
  refine congrArg c.law.expect (funext fun ω => ?_)
  ring

/-- Data processing: `I(B; Y | U) ≤ I(S; B | U)`. -/
theorem data_processing :
    c.law.condMutualInfo c.Br c.Yr c.Ur ≤ c.law.condMutualInfo c.Sr c.Br c.Ur := by
  have h0 := c.law.condMutualInfo_nonneg' c.Br c.Sr fun ω => (c.Yr ω, c.Ur ω)
  have e : c.law.condMutualInfo c.Br c.Sr (fun ω => (c.Yr ω, c.Ur ω)) =
      c.law.condMutualInfo c.Sr c.Br c.Ur - c.law.condMutualInfo c.Br c.Yr c.Ur := by
    rw [c.law.condMutualInfo_symm c.Sr c.Br c.Ur, c.law.condMutualInfo_eq c.Br c.Sr c.Ur,
      c.law.condMutualInfo_eq c.Br c.Yr c.Ur,
      c.law.condMutualInfo_eq c.Br c.Sr fun ω => (c.Yr ω, c.Ur ω), ← FiniteLaw.expect_sub]
    refine c.law.expect_congr_pos _ _ fun ω hω => ?_
    obtain ⟨hx, hy⟩ := c.pos_of_mass hω
    have n1 : c.law.prob (fun ω' => (c.Br ω', (c.Sr ω', (c.Yr ω', c.Ur ω'))))
        (c.Br ω, (c.Sr ω, (c.Yr ω, c.Ur ω))) = c.p ω.1 ω.2 *
          c.law.prob (fun ω' => (c.Br ω', (c.Sr ω', c.Ur ω'))) (c.Br ω, (c.Sr ω, c.Ur ω)) := by
      rw [show c.law.prob (fun ω' => (c.Br ω', (c.Sr ω', (c.Yr ω', c.Ur ω'))))
          (c.Br ω, (c.Sr ω, (c.Yr ω, c.Ur ω))) =
        c.law.prob (fun ω' => (c.Yr ω', (fun x => (c.B x, (c.S x, c.U x))) ω'.1))
          (ω.2, (c.B ω.1, (c.S ω.1, c.U ω.1))) from
          c.law.prob_congr fun ω' => by
            simp only [Prod.mk.injEq, Br, Sr, Ur, Yr]
            tauto]
      exact c.prob_out_const (fun x => (c.B x, (c.S x, c.U x))) ω.2 _ _ fun x' e' => by
        rw [c.suff x' ω.1 (Prod.mk.inj (Prod.mk.inj e').2).1 (Prod.mk.inj (Prod.mk.inj e').2).2]
    have n2 : c.law.prob (fun ω' => (c.Sr ω', (c.Yr ω', c.Ur ω'))) (c.Sr ω, (c.Yr ω, c.Ur ω)) =
        c.p ω.1 ω.2 * c.law.prob (fun ω' => (c.Sr ω', c.Ur ω')) (c.Sr ω, c.Ur ω) := by
      rw [show c.law.prob (fun ω' => (c.Sr ω', (c.Yr ω', c.Ur ω')))
          (c.Sr ω, (c.Yr ω, c.Ur ω)) =
        c.law.prob (fun ω' => (c.Yr ω', (fun x => (c.S x, c.U x)) ω'.1))
          (ω.2, (c.S ω.1, c.U ω.1)) from
          c.law.prob_congr fun ω' => by
            simp only [Prod.mk.injEq, Sr, Ur, Yr]
            tauto]
      exact c.prob_out_const (fun x => (c.S x, c.U x)) ω.2 _ _ fun x' e' => by
        rw [c.suff x' ω.1 (Prod.mk.inj e').1 (Prod.mk.inj e').2]
    have n3 : c.law.condProb c.Br (fun ω => (c.Sr ω, (c.Yr ω, c.Ur ω))) (c.Br ω)
        (c.Sr ω, (c.Yr ω, c.Ur ω)) =
        c.law.condProb c.Br (fun ω => (c.Sr ω, c.Ur ω)) (c.Br ω) (c.Sr ω, c.Ur ω) := by
      unfold FiniteLaw.condProb
      rw [n1, n2]
      exact mul_div_mul_left _ _ hy.ne'
    rw [n3]
    ring
  rw [e] at h0
  linarith

theorem KA_lower :
    max (c.K - c.law.condMutualInfo c.Sr c.Br c.Ur) 0 ≤ c.KA := by
  refine max_le ?_ (c.law.condMutualInfo_nonneg' _ _ _)
  have h := c.data_processing
  rw [c.KA_eq_sub]
  linarith

theorem L_insensitive (q0 : TB → Uv → Out → ℝ)
    (h : ∀ x, 0 < c.w.mass x → ∀ y, c.q x y = q0 (c.B x) (c.U x) y) :
    c.L = c.KA + readingLoss c.law c.Ur c.Yr c.Br q0 ∧ c.KA ≤ c.L := by
  have hr : readingLoss c.law c.Ur c.Yr c.Br q0 =
      ∑ x, c.w.mass x * relEntropy (c.mZ x) (c.q x) := by
    have e : readingLoss c.law c.Ur c.Yr c.Br q0 = c.law.expect fun ω =>
        (fun x => relEntropy (fun y => c.law.condProb c.Yr (fun ω => c.Zc ω.1) y (c.Zc x))
          (q0 (c.B x) (c.U x))) ω.1 := rfl
    rw [e]
    refine (c.law_expect_row fun x => relEntropy (fun y => c.law.condProb c.Yr (fun ω => c.Zc ω.1) y (c.Zc x))
      (q0 (c.B x) (c.U x))).trans ?_
    refine Finset.sum_congr rfl fun x _ => ?_
    rcases (c.w.nonneg x).eq_or_lt with h0 | hx
    · rw [← h0, zero_mul, zero_mul]
    · have h1 : c.mZ x = fun y => c.law.condProb c.Yr (fun ω => c.Zc ω.1) y (c.Zc x) :=
        funext fun y => c.mZ_eq x y
      have h2 : c.q x = q0 (c.B x) (c.U x) := funext fun y => h x hx y
      rw [h1, h2]
  have hz : ∑ x, c.w.mass x * ∑ y, (c.p x y - c.mZ x y) * Real.log (c.q x y) = 0 := by
    have h1 := c.cond_zero fun z y => Real.log (q0 z.1 z.2 y)
    rw [← h1]
    refine Finset.sum_congr rfl fun x _ => ?_
    rcases (c.w.nonneg x).eq_or_lt with h0 | hx
    · rw [← h0, zero_mul, zero_mul]
    · exact congrArg (fun s => c.w.mass x * s)
        (Finset.sum_congr rfl fun y _ => by rw [h x hx y]; rfl)
  have hL := c.L_eq
  rw [hz, sub_zero] at hL
  have h0 := c.mean_kl_nonneg
  exact ⟨by rw [hr, hL], by linarith⟩

/-! ### The pair of conditionally independent rows -/

theorem wZ_nonneg (x : Row) : 0 ≤ c.wZ x := Finset.sum_nonneg fun x' _ => c.w.nonneg x'

theorem wZ_pos (x : Row) (hx : 0 < c.w.mass x) : 0 < c.wZ x :=
  lt_of_lt_of_le hx (Finset.single_le_sum (f := c.w.mass) (fun i _ => c.w.nonneg i)
    (Finset.mem_filter.2 ⟨Finset.mem_univ x, rfl⟩))

theorem wZ_le_one (x : Row) : c.wZ x ≤ 1 := by
  rw [← c.w.sum_one]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun i _ _ => c.w.nonneg i

theorem wZ_congr {x x' : Row} (h : c.Zc x = c.Zc x') : c.wZ x = c.wZ x' := by
  unfold wZ
  rw [h]

theorem pairMass_nonneg (x x' : Row) : 0 ≤ c.pairMass x x' := by
  unfold pairMass
  split_ifs
  · exact div_nonneg (mul_nonneg (c.w.nonneg _) (c.w.nonneg _)) (c.wZ_nonneg x)
  · exact le_rfl

theorem pairMass_symm (x x' : Row) : c.pairMass x x' = c.pairMass x' x := by
  unfold pairMass
  by_cases h : c.Zc x = c.Zc x'
  · rw [if_pos h, if_pos h.symm, c.wZ_congr h, mul_comm (c.w.mass x)]
  · rw [if_neg h, if_neg fun e => h e.symm]

theorem pairMass_sum (x : Row) (g : Row → ℝ) : ∑ x', c.pairMass x x' * g x' =
    c.w.mass x / c.wZ x *
      ∑ x' ∈ Finset.univ.filter (fun x' => c.Zc x' = c.Zc x), c.w.mass x' * g x' := by
  rw [Finset.sum_filter, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x' _ => ?_
  unfold pairMass
  by_cases h : c.Zc x = c.Zc x'
  · rw [if_pos h, if_pos h.symm]
    ring
  · rw [if_neg h, if_neg fun e => h e.symm]
    ring

theorem pairMass_marginal (x : Row) : ∑ x', c.pairMass x x' = c.w.mass x := by
  have h := c.pairMass_sum x fun _ => 1
  simp only [mul_one] at h
  rw [h]
  rcases (c.w.nonneg x).eq_or_lt with h0 | hx
  · rw [← h0, zero_div, zero_mul]
  · exact div_mul_cancel₀ _ (c.wZ_pos x hx).ne'

theorem pairMass_mean (x : Row) (y : Out) :
    ∑ x', c.pairMass x x' * c.p x' y = c.w.mass x * c.mZ x y := by
  rw [c.pairMass_sum x fun x' => c.p x' y]
  unfold mZ
  ring

theorem pairExpect_swap (f : Row → Row → ℝ) :
    c.pairExpect (fun x x' => f x' x) = c.pairExpect f := by
  unfold pairExpect
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun x' _ => by
    rw [c.pairMass_symm x' x]

theorem pairExpect_fst (f : Row → ℝ) :
    c.pairExpect (fun x _ => f x) = ∑ x, c.w.mass x * f x := by
  unfold pairExpect
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.sum_mul, c.pairMass_marginal]

theorem pairExpect_snd (f : Row → ℝ) :
    c.pairExpect (fun _ x' => f x') = ∑ x, c.w.mass x * f x :=
  (c.pairExpect_swap fun x _ => f x).trans (c.pairExpect_fst f)

theorem pairExpect_add (f g : Row → Row → ℝ) :
    c.pairExpect (fun x x' => f x x' + g x x') = c.pairExpect f + c.pairExpect g := by
  unfold pairExpect
  simp only [mul_add, Finset.sum_add_distrib]

theorem pairExpect_sub (f g : Row → Row → ℝ) :
    c.pairExpect (fun x x' => f x x' - g x x') = c.pairExpect f - c.pairExpect g := by
  unfold pairExpect
  simp only [mul_sub, Finset.sum_sub_distrib]

theorem pairExpect_const_mul (a : ℝ) (f : Row → Row → ℝ) :
    c.pairExpect (fun x x' => a * f x x') = a * c.pairExpect f := by
  unfold pairExpect
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun x' _ => by ring

theorem pairExpect_mono (f g : Row → Row → ℝ) (h : ∀ x x', f x x' ≤ g x x') :
    c.pairExpect f ≤ c.pairExpect g :=
  Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun x' _ =>
    mul_le_mul_of_nonneg_left (h x x') (c.pairMass_nonneg x x')

/-- The mean product of the contrast of the true laws and the contrast of any function of the row. -/
theorem pair_cov (g : Row → Out → ℝ) :
    c.pairExpect (fun x x' => ∑ y, (c.p x y - c.p x' y) * (g x y - g x' y)) =
      2 * ∑ x, c.w.mass x * ∑ y, (c.p x y - c.mZ x y) * g x y := by
  have hcross : c.pairExpect (fun x x' => ∑ y, c.p x' y * g x y) =
      ∑ x, c.w.mass x * ∑ y, c.mZ x y * g x y := by
    unfold pairExpect
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    have h := c.pairMass_mean x y
    calc ∑ x', c.pairMass x x' * (c.p x' y * g x y)
        = (∑ x', c.pairMass x x' * c.p x' y) * g x y := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun x' _ => by ring
      _ = c.w.mass x * (c.mZ x y * g x y) := by rw [h]; ring
  have hcross' : c.pairExpect (fun x x' => ∑ y, c.p x y * g x' y) =
      ∑ x, c.w.mass x * ∑ y, c.mZ x y * g x y :=
    (c.pairExpect_swap fun x x' => ∑ y, c.p x' y * g x y).trans hcross
  have e : (fun x x' => ∑ y, (c.p x y - c.p x' y) * (g x y - g x' y)) =
      fun x x' => (∑ y, c.p x y * g x y + ∑ y, c.p x' y * g x' y) -
        (∑ y, c.p x' y * g x y + ∑ y, c.p x y * g x' y) := by
    funext x x'
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun y _ => by ring
  rw [e, c.pairExpect_sub (fun x x' => ∑ y, c.p x y * g x y + ∑ y, c.p x' y * g x' y)
      (fun x x' => ∑ y, c.p x' y * g x y + ∑ y, c.p x y * g x' y),
    c.pairExpect_add (fun x _ => ∑ y, c.p x y * g x y) (fun _ x' => ∑ y, c.p x' y * g x' y),
    c.pairExpect_add (fun x x' => ∑ y, c.p x' y * g x y) (fun x x' => ∑ y, c.p x y * g x' y),
    c.pairExpect_fst fun x => ∑ y, c.p x y * g x y, c.pairExpect_snd fun x => ∑ y, c.p x y * g x y,
    hcross, hcross']
  simp only [sub_mul, Finset.sum_sub_distrib, mul_sub]
  ring

/-! ### Theorem 499 -/

theorem pair_dp : c.pairExpect (fun x x' => sqDist (c.p x) (c.p x')) = 2 * c.Vp := by
  have e : (fun x x' => sqDist (c.p x) (c.p x')) =
      fun x x' => ∑ y, (c.p x y - c.p x' y) * (c.p x y - c.p x' y) := by
    funext x x'
    unfold sqDist
    exact Finset.sum_congr rfl fun y _ => by ring
  have hz : ∑ x, c.w.mass x * ∑ y, (c.p x y - c.mZ x y) * c.mZ x y = 0 := by
    have h := c.cond_zero fun z y => c.law.condProb c.Yr (fun ω => c.Zc ω.1) y z
    simp only [← c.mZ_eq] at h
    exact h
  have hV : c.Vp = ∑ x, c.w.mass x * ∑ y, (c.p x y - c.mZ x y) * c.p x y := by
    rw [← sub_zero (∑ x, c.w.mass x * ∑ y, (c.p x y - c.mZ x y) * c.p x y), ← hz,
      ← Finset.sum_sub_distrib]
    unfold Vp sqDist
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    exact congrArg (fun s => c.w.mass x * s) (Finset.sum_congr rfl fun y _ => by ring)
  rw [e, c.pair_cov c.p, ← hV]

theorem pair_error :
    c.pairExpect (fun x x' => ∑ y, ((c.q x y - c.q x' y) - (c.p x y - c.p x' y)) ^ 2) ≤ 4 * c.L := by
  have h1 : c.pairExpect (fun x x' => ∑ y, ((c.q x y - c.q x' y) - (c.p x y - c.p x' y)) ^ 2) ≤
      c.pairExpect (fun x x' => 2 * sqDist (c.p x) (c.q x) + 2 * sqDist (c.p x') (c.q x')) := by
    refine c.pairExpect_mono _ _ fun x x' => ?_
    unfold sqDist
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun y _ => ?_
    nlinarith [sq_nonneg ((c.p x y - c.q x y) + (c.p x' y - c.q x' y))]
  have h2 : ∑ x, c.w.mass x * (2 * sqDist (c.p x) (c.q x)) ≤ 2 * c.L := by
    unfold L
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    have h := sq_norm_sub_le_KL (c.p x) (c.q x) (c.p_nonneg x) (fun y => (c.q_pos' x y).le)
      (fun y _ => c.q_pos' x y) (c.p_sum x) (c.q_sum' x)
    have h' : sqDist (c.p x) (c.q x) ≤ relEntropy (c.p x) (c.q x) := h
    have := mul_le_mul_of_nonneg_left h' (c.w.nonneg x)
    linarith
  rw [c.pairExpect_add (fun x _ => 2 * sqDist (c.p x) (c.q x))
      (fun _ x' => 2 * sqDist (c.p x') (c.q x')),
    c.pairExpect_fst fun x => 2 * sqDist (c.p x) (c.q x),
    c.pairExpect_snd fun x => 2 * sqDist (c.p x) (c.q x)] at h1
  linarith

theorem pairExpect_triple (f : Row → Row → Out → ℝ) :
    c.pairExpect (fun x x' => ∑ y, f x x' y ^ 2) =
      ∑ j : Row × Row × Out, c.pairMass j.1 j.2.1 * f j.1 j.2.1 j.2.2 ^ 2 := by
  unfold pairExpect
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun x' _ => Finset.mul_sum _ _ _

theorem pair_dq_lower : Real.sqrt (2 * c.Vp) - 2 * Real.sqrt c.L ≤
    Real.sqrt (c.pairExpect (fun x x' => sqDist (c.q x) (c.q x'))) := by
  have t := weighted_triangle (J := Row × Row × Out) (fun j => c.pairMass j.1 j.2.1)
    (fun j => c.q j.1 j.2.2 - c.q j.2.1 j.2.2)
    (fun j => (c.q j.1 j.2.2 - c.q j.2.1 j.2.2) - (c.p j.1 j.2.2 - c.p j.2.1 j.2.2))
    fun j => c.pairMass_nonneg _ _
  have e1 : ∑ j : Row × Row × Out, c.pairMass j.1 j.2.1 * ((c.q j.1 j.2.2 - c.q j.2.1 j.2.2) -
      ((c.q j.1 j.2.2 - c.q j.2.1 j.2.2) - (c.p j.1 j.2.2 - c.p j.2.1 j.2.2))) ^ 2 = 2 * c.Vp := by
    rw [← c.pair_dp]
    refine Eq.trans ?_ (c.pairExpect_triple fun x x' y => c.p x y - c.p x' y).symm
    exact Finset.sum_congr rfl fun j _ => by rw [sub_sub_cancel]
  have e2 := c.pairExpect_triple fun x x' y => c.q x y - c.q x' y
  have e3 := c.pairExpect_triple fun x x' y => (c.q x y - c.q x' y) - (c.p x y - c.p x' y)
  rw [e1, ← e2, ← e3] at t
  have h4 : Real.sqrt (c.pairExpect (fun x x' =>
      ∑ y, ((c.q x y - c.q x' y) - (c.p x y - c.p x' y)) ^ 2)) ≤ 2 * Real.sqrt c.L := by
    refine (Real.sqrt_le_sqrt c.pair_error).trans (le_of_eq ?_)
    rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have t' : Real.sqrt (2 * c.Vp) ≤ Real.sqrt (c.pairExpect (fun x x' => sqDist (c.q x) (c.q x'))) +
      Real.sqrt (c.pairExpect (fun x x' =>
        ∑ y, ((c.q x y - c.q x' y) - (c.p x y - c.p x' y)) ^ 2)) := t
  linarith

theorem Vp_lower (α : ℝ) (hα : 0 < α) (h : ∀ x y, 0 < c.mZ x y → α ≤ c.mZ x y) :
    α * c.KA ≤ c.Vp := by
  rw [c.KA_eq]
  unfold Vp sqDist
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  rcases (c.w.nonneg x).eq_or_lt with h0 | hx
  · rw [← h0, zero_mul, zero_mul, mul_zero]
  · have hs : ∑ y, (c.p x y - c.mZ x y) = 0 := by
      rw [Finset.sum_sub_distrib, c.p_sum, c.mZ_sum x hx, sub_self]
    have hy : ∀ y, α * (c.p x y * (Real.log (c.p x y) - Real.log (c.mZ x y))) ≤
        (c.p x y - c.mZ x y) ^ 2 + α * (c.p x y - c.mZ x y) := by
      intro y
      rcases (c.p_nonneg x y).eq_or_lt with hp0 | hp
      · rw [← hp0]
        have hm := c.mZ_nonneg x y
        rcases hm.eq_or_lt with hm0 | hm'
        · rw [← hm0]
          simp
        · have := h x y hm'
          nlinarith
      · have hm := c.mZ_pos x y hx hp
        have hαm := h x y hm
        have hl := Real.log_le_sub_one_of_pos (div_pos hp hm)
        rw [Real.log_div hp.ne' hm.ne'] at hl
        have h1 : c.p x y * (Real.log (c.p x y) - Real.log (c.mZ x y)) ≤
            (c.p x y - c.mZ x y) ^ 2 / c.mZ x y + (c.p x y - c.mZ x y) := by
          refine (mul_le_mul_of_nonneg_left hl hp.le).trans (le_of_eq ?_)
          field_simp
          ring
        have h2 : α * ((c.p x y - c.mZ x y) ^ 2 / c.mZ x y) ≤ (c.p x y - c.mZ x y) ^ 2 := by
          rw [← mul_div_assoc, div_le_iff₀ hm]
          nlinarith [mul_le_mul_of_nonneg_right hαm (sq_nonneg (c.p x y - c.mZ x y))]
        have h3 := mul_le_mul_of_nonneg_left h1 hα.le
        rw [mul_add] at h3
        linarith
    have hsum : α * ∑ y, c.p x y * (Real.log (c.p x y) - Real.log (c.mZ x y)) ≤
        ∑ y, (c.p x y - c.mZ x y) ^ 2 := by
      rw [Finset.mul_sum]
      refine (Finset.sum_le_sum fun y _ => hy y).trans (le_of_eq ?_)
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, hs, mul_zero, add_zero]
    calc α * (c.w.mass x * ∑ y, c.p x y * (Real.log (c.p x y) - Real.log (c.mZ x y)))
        = c.w.mass x * (α * ∑ y, c.p x y * (Real.log (c.p x y) - Real.log (c.mZ x y))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hsum hx.le

theorem mZ_lower (wmin pmin : ℝ) (hw0 : 0 < wmin) (hp0 : 0 < pmin)
    (hw : ∀ x, 0 < c.w.mass x → wmin ≤ c.w.mass x)
    (hp : ∀ x y, 0 < c.w.mass x → 0 < c.p x y → pmin ≤ c.p x y) (x : Row) (y : Out)
    (hm : 0 < c.mZ x y) : wmin * pmin ≤ c.mZ x y := by
  have hZ0 : 0 < c.wZ x := by
    rcases (c.wZ_nonneg x).eq_or_lt with h0 | h0
    · unfold mZ at hm
      rw [← h0, div_zero] at hm
      exact absurd hm (lt_irrefl _)
    · exact h0
  have hnum : 0 < ∑ x' ∈ Finset.univ.filter (fun x' => c.Zc x' = c.Zc x), c.w.mass x' * c.p x' y := by
    have h := mul_pos hm hZ0
    unfold mZ at h
    rwa [div_mul_cancel₀ _ hZ0.ne'] at h
  obtain ⟨x', hx', hpos⟩ : ∃ x' ∈ Finset.univ.filter (fun x' => c.Zc x' = c.Zc x),
      0 < c.w.mass x' * c.p x' y := by
    by_contra hne
    push_neg at hne
    exact absurd hnum (not_lt.2 (Finset.sum_nonpos hne))
  obtain ⟨h1, h2⟩ := c.pos_of_mass (ω := (x', y)) hpos
  have h3 : wmin * pmin ≤ c.w.mass x' * c.p x' y :=
    mul_le_mul (hw x' h1) (hp x' y h1 h2) hp0.le h1.le
  have h4 : c.w.mass x' * c.p x' y ≤
      ∑ x' ∈ Finset.univ.filter (fun x' => c.Zc x' = c.Zc x), c.w.mass x' * c.p x' y :=
    Finset.single_le_sum (f := fun x' => c.w.mass x' * c.p x' y)
      (fun i _ => mul_nonneg (c.w.nonneg i) (c.p_nonneg i y)) hx'
  unfold mZ
  rw [le_div_iff₀ hZ0]
  have h5 : 0 ≤ wmin * pmin := (mul_pos hw0 hp0).le
  nlinarith [mul_le_mul_of_nonneg_left (c.wZ_le_one x) h5]

theorem opposite_contrast (τ : ℝ) (hτ : 0 < τ) :
    c.pairExpect (fun x x' =>
      if τ ≤ Real.sqrt (sqDist (c.p x) (c.p x')) ∧
          ∑ y, (c.q x y - c.q x' y) * (c.p x y - c.p x' y) ≤ 0 then 1 else 0) ≤
      4 * c.L / τ ^ 2 := by
  rw [le_div_iff₀ (pow_pos hτ 2), mul_comm, ← c.pairExpect_const_mul]
  refine (c.pairExpect_mono _ _ fun x x' => ?_).trans c.pair_error
  split_ifs with h
  · obtain ⟨h1, h2⟩ := h
    have hs0 : 0 ≤ sqDist (c.p x) (c.p x') := Finset.sum_nonneg fun y _ => sq_nonneg _
    have h3 : τ ^ 2 ≤ sqDist (c.p x) (c.p x') := by
      have := pow_le_pow_left₀ hτ.le h1 2
      rwa [Real.sq_sqrt hs0] at this
    have e : ∑ y, ((c.q x y - c.q x' y) - (c.p x y - c.p x' y)) ^ 2 =
        ∑ y, (c.q x y - c.q x' y) ^ 2 - 2 * ∑ y, (c.q x y - c.q x' y) * (c.p x y - c.p x' y) +
          sqDist (c.p x) (c.p x') := by
      unfold sqDist
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun y _ => by ring
    have h4 : 0 ≤ ∑ y, (c.q x y - c.q x' y) ^ 2 := Finset.sum_nonneg fun y _ => sq_nonneg _
    rw [e, mul_one]
    linarith
  · rw [mul_zero]
    exact Finset.sum_nonneg fun y _ => sq_nonneg _

/-! ### Proposition 501 -/

theorem log_contrast : 2 * (c.KA - c.L) ≤ c.pairExpect (fun x x' =>
    ∑ y, (c.p x y - c.p x' y) * (Real.log (c.q x y) - Real.log (c.q x' y))) := by
  rw [c.pair_cov fun x y => Real.log (c.q x y)]
  have h1 := c.L_eq
  have h2 := c.mean_kl_nonneg
  linarith

theorem centered_logits (l : Row → Out → ℝ)
    (hl : ∀ x y, c.q x y = Real.exp (l x y) / ∑ y', Real.exp (l x y')) (x x' : Row) :
    ∑ y, (c.p x y - c.p x' y) * ((l x y - (∑ y', l x y') / Fintype.card Out) -
        (l x' y - (∑ y', l x' y') / Fintype.card Out)) =
      ∑ y, (c.p x y - c.p x' y) * (Real.log (c.q x y) - Real.log (c.q x' y)) := by
  have hlog : ∀ x y, Real.log (c.q x y) = l x y - Real.log (∑ y', Real.exp (l x y')) := by
    intro x y
    have hS : 0 < ∑ y', Real.exp (l x y') :=
      Finset.sum_pos (fun y' _ => Real.exp_pos _) ⟨y, Finset.mem_univ y⟩
    rw [hl, Real.log_div (Real.exp_pos _).ne' hS.ne', Real.log_exp]
  obtain ⟨k, hk⟩ : ∃ k, k = (Real.log (∑ y', Real.exp (l x y')) -
      (∑ y', l x y') / Fintype.card Out) - (Real.log (∑ y', Real.exp (l x' y')) -
      (∑ y', l x' y') / Fintype.card Out) := ⟨_, rfl⟩
  have h0 : ∑ y, (c.p x y - c.p x' y) * k = 0 := by
    rw [← Finset.sum_mul, Finset.sum_sub_distrib, c.p_sum, c.p_sum, sub_self, zero_mul]
  rw [← add_zero (∑ y, (c.p x y - c.p x' y) * (Real.log (c.q x y) - Real.log (c.q x' y))), ← h0,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [hlog x y, hlog x' y, hk]
  ring

end NaturalCatalog

end
end LTIntRelease.LTInt.Ch5
