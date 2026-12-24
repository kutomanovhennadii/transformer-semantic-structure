/- Helper lemmas of Theorems 545 and 547: the contrast of a sign through pairs of points of opposite classes. -/
import LTIntRelease.Chapter05.Section09.Definitions
import LTIntRelease.Chapter05.Core.Resource
import LTIntRelease.Chapter05.Section05.Lemmas.Projectors

namespace LTIntRelease.LTInt.Ch5
open scoped InnerProductSpace
open Finset P04 Filter Topology
noncomputable section

section Pairs
variable {X : Type*} [Fintype X] {m : FinWeight X} {χ : X → ℝ}

theorem IsSign.mul_self (h : IsSign m χ) (x : X) : χ x * χ x = 1 := by
  rcases h.sq x with e | e <;> rw [e] <;> norm_num

/-- The weight of an ordered pair of points of opposite classes. -/
def pairWeight (m : FinWeight X) (χ : X → ℝ) (p : X × X) : ℝ :=
  m.mass p.1 * m.mass p.2 * (1 - χ p.1 * χ p.2)

theorem pairWeight_nonneg (h : IsSign m χ) (p : X × X) : 0 ≤ pairWeight m χ p := by
  refine mul_nonneg (mul_pos (m.pos _) (m.pos _)).le ?_
  rcases h.sq p.1 with e | e <;> rcases h.sq p.2 with e' | e' <;> rw [e, e'] <;> norm_num

/-- The sum over pairs of a function with separated variables. -/
theorem sum_pair_sep (a b : X → ℝ) : ∑ p : X × X, a p.1 * b p.2 = (∑ x, a x) * ∑ x, b x := by
  rw [Fintype.sum_prod_type, Finset.sum_mul_sum]

theorem pairWeight_sum (h : IsSign m χ) : ∑ p, pairWeight m χ p = 1 := by
  have e : ∀ p : X × X, pairWeight m χ p =
      m.mass p.1 * m.mass p.2 - (m.mass p.1 * χ p.1) * (m.mass p.2 * χ p.2) := fun p => by
    unfold pairWeight
    ring
  rw [Finset.sum_congr rfl fun p _ => e p, Finset.sum_sub_distrib, sum_pair_sep m.mass m.mass,
    sum_pair_sep (fun x => m.mass x * χ x) (fun x => m.mass x * χ x), h.mean, m.sum_one]
  ring

theorem pair_contrast (h : IsSign m χ) (f : X → ℝ) :
    ∑ p, pairWeight m χ p * (χ p.1 * (f p.1 - f p.2)) = 2 * ∑ x, m.mass x * χ x * f x := by
  have e : ∀ p : X × X, pairWeight m χ p * (χ p.1 * (f p.1 - f p.2)) =
      (m.mass p.1 * χ p.1 * f p.1) * m.mass p.2 - (m.mass p.1 * χ p.1) * (m.mass p.2 * f p.2) -
        (m.mass p.1 * f p.1) * (m.mass p.2 * χ p.2) + m.mass p.1 * (m.mass p.2 * χ p.2 * f p.2) := by
    intro p
    have e1 := h.mul_self p.1
    unfold pairWeight
    linear_combination (m.mass p.1 * m.mass p.2 * χ p.2 * (f p.2 - f p.1)) * e1
  rw [Finset.sum_congr rfl fun p _ => e p, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_sub_distrib, sum_pair_sep (fun x => m.mass x * χ x * f x) m.mass,
    sum_pair_sep (fun x => m.mass x * χ x) (fun x => m.mass x * f x),
    sum_pair_sep (fun x => m.mass x * f x) (fun x => m.mass x * χ x),
    sum_pair_sep m.mass (fun x => m.mass x * χ x * f x), h.mean, m.sum_one]
  ring

/-- The square of a mean is at most the mean of the squares. -/
theorem sq_mean_le {ι : Type*} [Fintype ι] (c y : ι → ℝ) (hc : ∀ i, 0 ≤ c i) (h1 : ∑ i, c i = 1) :
    (∑ i, c i * y i) ^ 2 ≤ ∑ i, c i * y i ^ 2 := by
  obtain ⟨t, ht⟩ : ∃ t, t = ∑ i, c i * y i := ⟨_, rfl⟩
  have h : 0 ≤ ∑ i, c i * (y i - t) ^ 2 :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hc i) (sq_nonneg _)
  have e : ∑ i, c i * (y i - t) ^ 2 =
      ∑ i, c i * y i ^ 2 - 2 * t * ∑ i, c i * y i + t ^ 2 * ∑ i, c i := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [e, h1, ← ht] at h
  rw [← ht]
  nlinarith

/-- The contrast of a function bounded through the pairs of points of opposite classes. -/
theorem contrast_sq_le (h : IsSign m χ) (f : X → ℝ) (D : X × X → ℝ)
    (hD : ∀ p, |f p.1 - f p.2| ≤ D p) :
    (∑ x, m.mass x * χ x * f x) ^ 2 ≤ (∑ p, pairWeight m χ p * D p ^ 2) / 4 := by
  have h1 := sq_mean_le (pairWeight m χ) (fun p => χ p.1 * (f p.1 - f p.2)) (pairWeight_nonneg h)
    (pairWeight_sum h)
  rw [pair_contrast h] at h1
  have h2 : ∑ p, pairWeight m χ p * (χ p.1 * (f p.1 - f p.2)) ^ 2 ≤ ∑ p, pairWeight m χ p * D p ^ 2 := by
    refine Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_left ?_ (pairWeight_nonneg h p)
    rw [mul_pow, pow_two (χ p.1), h.mul_self, one_mul, ← sq_abs (f p.1 - f p.2)]
    exact pow_le_pow_left₀ (abs_nonneg _) (hD p) 2
  linarith

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The variance of the state. -/
def varOf (m : FinWeight X) (W : X → H) : ℝ := ∑ x, m.mass x * ‖W x - meanOf m W‖ ^ 2

theorem varOf_nonneg (W : X → H) : 0 ≤ varOf m W :=
  Finset.sum_nonneg fun x _ => mul_nonneg (m.pos x).le (sq_nonneg _)

theorem varOf_eq (W : X → H) : varOf m W = ∑ x, m.mass x * ‖W x‖ ^ 2 - ‖meanOf m W‖ ^ 2 := by
  have h1 : ∑ x, m.mass x * ⟪W x, meanOf m W⟫_ℝ = ‖meanOf m W‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    conv_rhs => rw [meanOf, sum_inner]
    exact Finset.sum_congr rfl fun x _ => by rw [real_inner_smul_left]; rfl
  have e : ∀ x, m.mass x * ‖W x - meanOf m W‖ ^ 2 =
      m.mass x * ‖W x‖ ^ 2 - 2 * (m.mass x * ⟪W x, meanOf m W⟫_ℝ) + m.mass x * ‖meanOf m W‖ ^ 2 := by
    intro x
    rw [norm_sub_sq_real]
    ring
  unfold varOf
  rw [Finset.sum_congr rfl fun x _ => e x, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, h1, ← Finset.sum_mul, m.sum_one]
  ring

theorem sum_pair_inner (a b : X → ℝ) (W : X → H) :
    ∑ p : X × X, a p.1 * b p.2 * ⟪W p.1, W p.2⟫_ℝ = ⟪∑ x, a x • W x, ∑ x, b x • W x⟫_ℝ := by
  rw [Fintype.sum_prod_type, sum_inner]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [inner_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [real_inner_smul_left, real_inner_smul_right]
  ring

/-- The mean squared distance between independent points of opposite classes. -/
theorem pair_dist (h : IsSign m χ) (W : X → H) : ∑ p, pairWeight m χ p * ‖W p.1 - W p.2‖ ^ 2 =
    2 * varOf m W + 2 * ‖coeffOf m χ W‖ ^ 2 := by
  have e : ∀ p : X × X, pairWeight m χ p * ‖W p.1 - W p.2‖ ^ 2 =
      (m.mass p.1 * ‖W p.1‖ ^ 2) * m.mass p.2 + m.mass p.1 * (m.mass p.2 * ‖W p.2‖ ^ 2) -
        (m.mass p.1 * χ p.1 * ‖W p.1‖ ^ 2) * (m.mass p.2 * χ p.2) -
        (m.mass p.1 * χ p.1) * (m.mass p.2 * χ p.2 * ‖W p.2‖ ^ 2) -
        2 * (m.mass p.1 * m.mass p.2 * ⟪W p.1, W p.2⟫_ℝ) +
        2 * ((m.mass p.1 * χ p.1) * (m.mass p.2 * χ p.2) * ⟪W p.1, W p.2⟫_ℝ) := by
    intro p
    rw [norm_sub_sq_real]
    unfold pairWeight
    ring
  rw [Finset.sum_congr rfl fun p _ => e p, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum, sum_pair_sep (fun x => m.mass x * ‖W x‖ ^ 2) m.mass,
    sum_pair_sep m.mass (fun x => m.mass x * ‖W x‖ ^ 2),
    sum_pair_sep (fun x => m.mass x * χ x * ‖W x‖ ^ 2) (fun x => m.mass x * χ x),
    sum_pair_sep (fun x => m.mass x * χ x) (fun x => m.mass x * χ x * ‖W x‖ ^ 2),
    sum_pair_inner m.mass m.mass W, sum_pair_inner (fun x => m.mass x * χ x) (fun x => m.mass x * χ x) W,
    h.mean, m.sum_one, varOf_eq]
  show _ = 2 * (_ - ‖∑ x, m.mass x • W x‖ ^ 2) + 2 * ‖∑ x, (m.mass x * χ x) • W x‖ ^ 2
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  ring

end Pairs

/-! ### The state after the removal -/

section Removal
variable {X : Type*} [Fintype X] {m : FinWeight X} {χ : X → ℝ}

theorem coeffOf_removed {S : Type*} [AddCommGroup S] [Module ℝ S] (h : IsSign m χ) (W : X → S) :
    coeffOf m χ (removed m χ W) = 0 := by
  have e : ∀ x, (m.mass x * χ x) • removed m χ W x =
      (m.mass x * χ x) • W x - m.mass x • coeffOf m χ W := by
    intro x
    unfold removed
    rw [smul_sub, smul_smul, mul_assoc, h.mul_self, mul_one]
  unfold coeffOf at e ⊢
  rw [Finset.sum_congr rfl fun x _ => e x, Finset.sum_sub_distrib, ← Finset.sum_smul, m.sum_one, one_smul,
    sub_self]

theorem meanOf_removed {S : Type*} [AddCommGroup S] [Module ℝ S] (h : IsSign m χ) (W : X → S) :
    meanOf m (removed m χ W) = meanOf m W := by
  have e : ∀ x, m.mass x • removed m χ W x = m.mass x • W x - (m.mass x * χ x) • coeffOf m χ W := by
    intro x
    unfold removed
    rw [smul_sub, smul_smul]
  unfold meanOf
  rw [Finset.sum_congr rfl fun x _ => e x, Finset.sum_sub_distrib, ← Finset.sum_smul, h.mean, zero_smul,
    sub_zero]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem varOf_removed (h : IsSign m χ) (W : X → H) :
    varOf m (removed m χ W) = varOf m W - ‖coeffOf m χ W‖ ^ 2 := by
  have h1 : ∑ x, m.mass x * χ x * ⟪W x, coeffOf m χ W⟫_ℝ = ‖coeffOf m χ W‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    conv_rhs => rw [coeffOf, sum_inner]
    exact Finset.sum_congr rfl fun x _ => by rw [real_inner_smul_left]; rfl
  have e : ∀ x, m.mass x * ‖removed m χ W x‖ ^ 2 = m.mass x * ‖W x‖ ^ 2 -
      2 * (m.mass x * χ x * ⟪W x, coeffOf m χ W⟫_ℝ) + m.mass x * ‖coeffOf m χ W‖ ^ 2 := by
    intro x
    unfold removed
    rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
      pow_two (χ x), h.mul_self]
    ring
  rw [varOf_eq, varOf_eq, meanOf_removed h, Finset.sum_congr rfl fun x _ => e x, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, ← Finset.mul_sum, h1, ← Finset.sum_mul, m.sum_one]
  ring

/-- `E[W | χ] = E W + χ q`. -/
theorem classMeanOf_eq (h : IsSign m χ) (W : X → H) (x : X) :
    classMeanOf m χ W x = meanOf m W + χ x • coeffOf m χ W := by
  classical
  have h1 : ∀ x', (if χ x' = χ x then (1 : ℝ) else 0) = (1 + χ x * χ x') / 2 := by
    intro x'
    rcases h.sq x with e | e <;> rcases h.sq x' with e' | e' <;> rw [e, e'] <;> norm_num
  have h2 : ∑ x', (if χ x' = χ x then m.mass x' else 0) = 1 / 2 := by
    have e : ∀ x', (if χ x' = χ x then m.mass x' else 0) =
        m.mass x' / 2 + χ x / 2 * (m.mass x' * χ x') := by
      intro x'
      rw [← mul_boole, h1]
      ring
    rw [Finset.sum_congr rfl fun x' _ => e x', Finset.sum_add_distrib, ← Finset.sum_div, m.sum_one,
      ← Finset.mul_sum, h.mean]
    ring
  have h3 : ∑ x', (if χ x' = χ x then m.mass x' • W x' else 0) =
      (1 / 2 : ℝ) • (meanOf m W + χ x • coeffOf m χ W) := by
    have e : ∀ x', (if χ x' = χ x then m.mass x' • W x' else 0) =
        (1 / 2 : ℝ) • (m.mass x' • W x' + χ x • (m.mass x' * χ x') • W x') := by
      intro x'
      have e1 : (if χ x' = χ x then m.mass x' • W x' else 0) =
          (if χ x' = χ x then (1 : ℝ) else 0) • m.mass x' • W x' := by
        split_ifs
        · rw [one_smul]
        · rw [zero_smul]
      rw [e1, h1, smul_smul, smul_smul, ← add_smul, smul_smul]
      congr 1
      ring
    rw [Finset.sum_congr rfl fun x' _ => e x', ← Finset.smul_sum, Finset.sum_add_distrib,
      ← Finset.smul_sum]
    rfl
  unfold classMeanOf
  rw [h2, h3, smul_smul]
  norm_num

/-- The variation within the classes is `Var W - ‖q‖²`. -/
theorem within_eq (h : IsSign m χ) (W : X → H) :
    ∑ x, m.mass x * ‖W x - classMeanOf m χ W x‖ ^ 2 = varOf m W - ‖coeffOf m χ W‖ ^ 2 := by
  rw [← varOf_removed h, varOf, meanOf_removed h]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [classMeanOf_eq h]
  unfold removed
  congr 3
  abel

end Removal

/-! ### The optimal weights of the ports -/

theorem ports_limit {ι : Type*} [Fintype ι] (c R : ι → ℝ) (hc : ∀ i, 0 ≤ c i) (hR : ∀ i, 0 ≤ R i)
    (A : ℝ) (h : ∀ a : ι → ℝ, (∀ i, 0 < a i) → A ≤ (∑ i, c i ^ 2 / a i) * ∑ i, a i * R i ^ 2) :
    A ≤ (∑ i, c i * R i) ^ 2 := by
  have h1 : ∀ ε : ℝ, 0 < ε → A ≤ (∑ i, c i * (R i + ε)) * ∑ i, (c i + ε) * R i := by
    intro ε hε
    have hcε : ∀ i, 0 < c i + ε := fun i => add_pos_of_nonneg_of_pos (hc i) hε
    have hRε : ∀ i, 0 < R i + ε := fun i => add_pos_of_nonneg_of_pos (hR i) hε
    refine (h (fun i => (c i + ε) / (R i + ε)) fun i => div_pos (hcε i) (hRε i)).trans ?_
    refine mul_le_mul (Finset.sum_le_sum fun i _ => ?_) (Finset.sum_le_sum fun i _ => ?_)
      (Finset.sum_nonneg fun i _ => mul_nonneg (div_pos (hcε i) (hRε i)).le (sq_nonneg _))
      (Finset.sum_nonneg fun i _ => mul_nonneg (hc i) (hRε i).le)
    · rw [div_div_eq_mul_div, div_le_iff₀ (hcε i)]
      nlinarith [mul_nonneg (mul_nonneg (hc i) (hRε i).le) hε.le]
    · rw [div_mul_eq_mul_div, div_le_iff₀ (hRε i)]
      nlinarith [mul_nonneg (mul_nonneg (hcε i).le (hR i)) hε.le]
  have h2 : Tendsto (fun ε : ℝ => (∑ i, c i * (R i + ε)) * ∑ i, (c i + ε) * R i) (𝓝[>] 0)
      (𝓝 ((∑ i, c i * R i) ^ 2)) := by
    have h3 : Continuous fun ε : ℝ => (∑ i, c i * (R i + ε)) * ∑ i, (c i + ε) * R i := by fun_prop
    have h4 := (h3.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    simp only [add_zero] at h4
    rw [pow_two]
    exact h4
  exact ge_of_tendsto h2 (eventually_nhdsWithin_of_forall fun ε hε => h1 ε hε)

end
end LTIntRelease.LTInt.Ch5
