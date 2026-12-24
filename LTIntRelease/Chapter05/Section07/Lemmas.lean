/- Helper lemmas of Section 5.7 of the paper, used by Theorem 519 and Propositions 527, 528
(`Work/s07_results.lean`). -/
import LTIntRelease.Chapter05.Section07.Definitions

namespace LTIntRelease.LTInt.Ch5
open Finset P04 Support
noncomputable section
universe u

/-! ### Proposition 527. Second moments -/

section Moments
open MeasureTheory
open scoped InnerProductSpace
variable {Ω : Type*} [MeasurableSpace Ω] {κ : Type*} [Fintype κ]

/-- The inner product of two square integrable functions is integrable. -/
theorem integrable_inner_memLp {μ : Measure Ω} {f g : Ω → EuclideanSpace ℝ κ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) : Integrable (fun ω => ⟪f ω, g ω⟫_ℝ) μ := by
  have h1 := (memLp_two_iff_integrable_sq_norm hf.1).1 hf
  have h2 := (memLp_two_iff_integrable_sq_norm hg.1).1 hg
  refine Integrable.mono' (h1.add h2) (hf.1.inner hg.1) (Filter.Eventually.of_forall fun ω => ?_)
  calc ‖⟪f ω, g ω⟫_ℝ‖ ≤ ‖f ω‖ * ‖g ω‖ := norm_inner_le_norm _ _
    _ ≤ ‖f ω‖ ^ 2 + ‖g ω‖ ^ 2 := by
      nlinarith [sq_nonneg (‖f ω‖ - ‖g ω‖), norm_nonneg (f ω), norm_nonneg (g ω)]

/-- The integral of a sum of three integrable functions. -/
theorem integral_add3 {μ : Measure Ω} {f g h : Ω → ℝ} (hf : Integrable f μ)
    (hg : Integrable g μ) (hh : Integrable h μ) :
    ∫ ω, (f ω + g ω + h ω) ∂μ = ∫ ω, f ω ∂μ + ∫ ω, g ω ∂μ + ∫ ω, h ω ∂μ := by
  have h1 : ∫ ω, (f ω + g ω + h ω) ∂μ = ∫ ω, (f ω + g ω) ∂μ + ∫ ω, h ω ∂μ :=
    integral_add (hf.add hg) hh
  have h2 : ∫ ω, (f ω + g ω) ∂μ = ∫ ω, f ω ∂μ + ∫ ω, g ω ∂μ := integral_add hf hg
  rw [h1, h2]

/-- The second moment is the squared norm of the mean plus the variance. -/
theorem second_moment_split {μ : Measure Ω} [IsProbabilityMeasure μ]
    {U : Ω → EuclideanSpace ℝ κ} (hU : MemLp U 2 μ) :
    ∫ ω, ‖U ω‖ ^ 2 ∂μ = ‖∫ ω, U ω ∂μ‖ ^ 2 + ∫ ω, ‖U ω - ∫ ω', U ω' ∂μ‖ ^ 2 ∂μ := by
  set u := ∫ ω, U ω ∂μ with hu
  have hU1 : Integrable U μ := hU.integrable one_le_two
  have ha : MemLp (fun ω => U ω - u) 2 μ := hU.sub (memLp_const u)
  have ha1 : Integrable (fun ω => U ω - u) μ := ha.integrable one_le_two
  have hI1 : Integrable (fun ω => ‖U ω - u‖ ^ 2) μ := (memLp_two_iff_integrable_sq_norm ha.1).1 ha
  have hI2 : Integrable (fun ω => 2 * ⟪u, U ω - u⟫_ℝ) μ :=
    (ha1.const_inner u).const_mul 2
  have hpt : ∀ ω, ‖U ω‖ ^ 2 = ‖U ω - u‖ ^ 2 + 2 * ⟪u, U ω - u⟫_ℝ + ‖u‖ ^ 2 := by
    intro ω
    have h : U ω = (U ω - u) + u := by abel
    conv_lhs => rw [h]
    rw [norm_add_sq_real, real_inner_comm]
  have hA : ∫ ω, (U ω - u) ∂μ = 0 := by
    rw [integral_sub hU1 (integrable_const u)]
    simp [hu]
  have hC : ∫ ω, (⟪u, U ω - u⟫_ℝ) ∂μ = 0 := by
    rw [integral_inner ha1 u, hA, inner_zero_right]
  calc ∫ ω, ‖U ω‖ ^ 2 ∂μ
      = ∫ ω, (‖U ω - u‖ ^ 2 + 2 * ⟪u, U ω - u⟫_ℝ + ‖u‖ ^ 2) ∂μ := by
        refine integral_congr_ae (Filter.Eventually.of_forall hpt)
    _ = ∫ ω, ‖U ω - u‖ ^ 2 ∂μ + ∫ ω, 2 * (⟪u, U ω - u⟫_ℝ) ∂μ + ∫ _ : Ω, ‖u‖ ^ 2 ∂μ :=
        integral_add3 hI1 hI2 (integrable_const _)
    _ = ‖u‖ ^ 2 + ∫ ω, ‖U ω - u‖ ^ 2 ∂μ := by
        rw [integral_const_mul, hC]
        simp
        ring

/-- The second moment of a sum. -/
theorem second_moment_add {μ : Measure Ω} {f g : Ω → EuclideanSpace ℝ κ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ∫ ω, ‖f ω + g ω‖ ^ 2 ∂μ =
      ∫ ω, ‖f ω‖ ^ 2 ∂μ + 2 * ∫ ω, (⟪f ω, g ω⟫_ℝ) ∂μ + ∫ ω, ‖g ω‖ ^ 2 ∂μ := by
  have h1 := (memLp_two_iff_integrable_sq_norm hf.1).1 hf
  have h2 := (memLp_two_iff_integrable_sq_norm hg.1).1 hg
  have h3 := (integrable_inner_memLp hf hg).const_mul 2
  calc ∫ ω, ‖f ω + g ω‖ ^ 2 ∂μ
      = ∫ ω, (‖f ω‖ ^ 2 + 2 * ⟪f ω, g ω⟫_ℝ + ‖g ω‖ ^ 2) ∂μ := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
        exact norm_add_sq_real _ _
    _ = ∫ ω, ‖f ω‖ ^ 2 ∂μ + ∫ ω, 2 * (⟪f ω, g ω⟫_ℝ) ∂μ + ∫ ω, ‖g ω‖ ^ 2 ∂μ :=
        integral_add3 h1 h3 h2
    _ = _ := by rw [integral_const_mul]

/-- Proposition 527, item 1: the error of the response through the moments of the contributions. -/
theorem responseError_eq {μ : Measure Ω} [IsProbabilityMeasure μ] (X Z : Ω → EuclideanSpace ℝ κ)
    (hX : MemLp X 2 μ) (hZ : MemLp Z 2 μ) (b₀ ℓ : EuclideanSpace ℝ κ) :
    responseError μ X Z b₀ ℓ =
      ‖contribMean μ X + contribMean μ Z + b₀ - ℓ‖ ^ 2 + contribVar μ X + contribVar μ Z +
        2 * contribCov μ X Z := by
  have hSum : MemLp (fun ω => X ω + Z ω) 2 μ := hX.add hZ
  have ha : MemLp (fun ω => X ω - contribMean μ X) 2 μ := hX.sub (memLp_const _)
  have hb : MemLp (fun ω => Z ω - contribMean μ Z) 2 μ := hZ.sub (memLp_const _)
  have hU : MemLp (fun ω => X ω + Z ω + b₀ - ℓ) 2 μ :=
    (hSum.add (memLp_const b₀)).sub (memLp_const ℓ)
  have hmean : ∫ ω, (X ω + Z ω + b₀ - ℓ) ∂μ = contribMean μ X + contribMean μ Z + b₀ - ℓ := by
    have e1 : ∫ ω, (X ω + Z ω + b₀ - ℓ) ∂μ = ∫ ω, (X ω + Z ω + b₀) ∂μ - ∫ _ω, ℓ ∂μ :=
      integral_sub ((hSum.add (memLp_const b₀)).integrable one_le_two) (integrable_const ℓ)
    have e2 : ∫ ω, (X ω + Z ω + b₀) ∂μ = ∫ ω, (X ω + Z ω) ∂μ + ∫ _ω, b₀ ∂μ :=
      integral_add (hSum.integrable one_le_two) (integrable_const b₀)
    have e3 : ∫ ω, (X ω + Z ω) ∂μ = ∫ ω, X ω ∂μ + ∫ ω, Z ω ∂μ :=
      integral_add (hX.integrable one_le_two) (hZ.integrable one_le_two)
    rw [e1, e2, e3]
    simp [contribMean]
  have hcenter : ∀ ω, X ω + Z ω + b₀ - ℓ - (contribMean μ X + contribMean μ Z + b₀ - ℓ) =
      (X ω - contribMean μ X) + (Z ω - contribMean μ Z) := fun ω => by abel
  unfold responseError
  rw [second_moment_split hU, hmean]
  simp_rw [hcenter]
  rw [second_moment_add ha hb]
  unfold contribVar contribCov
  ring

/-- The mean of a contribution depends only on its law. -/
theorem contribMean_eq_of_map {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : Measure Ω} {μ' : Measure Ω'} {X : Ω → EuclideanSpace ℝ κ} {X' : Ω' → EuclideanSpace ℝ κ}
    (hX : AEMeasurable X μ) (hX' : AEMeasurable X' μ') (h : μ'.map X' = μ.map X) :
    contribMean μ' X' = contribMean μ X := by
  unfold contribMean
  have h1 : ∫ y, y ∂(μ'.map X') = ∫ ω, X' ω ∂μ' := integral_map hX' aestronglyMeasurable_id
  have h2 : ∫ y, y ∂(μ.map X) = ∫ ω, X ω ∂μ := integral_map hX aestronglyMeasurable_id
  rw [← h1, h, h2]

/-- The variance of a contribution depends only on its law. -/
theorem contribVar_eq_of_map {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : Measure Ω} {μ' : Measure Ω'} {X : Ω → EuclideanSpace ℝ κ} {X' : Ω' → EuclideanSpace ℝ κ}
    (hX : AEMeasurable X μ) (hX' : AEMeasurable X' μ') (h : μ'.map X' = μ.map X) :
    contribVar μ' X' = contribVar μ X := by
  unfold contribVar
  rw [contribMean_eq_of_map hX hX' h]
  have hc : Continuous fun y : EuclideanSpace ℝ κ => ‖y - contribMean μ X‖ ^ 2 := by fun_prop
  have h1 := integral_map hX' hc.aestronglyMeasurable
  have h2 := integral_map hX hc.aestronglyMeasurable
  rw [← h1, h, h2]

end Moments

/-! ### Proposition 528. Lifting of couplings through a map of the remainders -/

section Transport
variable {D R E : Type*} [Fintype D] [Fintype R] [DecidableEq R]

/-- The mass of the fibre of `φ` over `v` under the weights `q`. -/
def fiberMass (φ : D → R) (q : D → ℝ) (v : R) : ℝ := ∑ d, if φ d = v then q d else 0

/-- Regrouping of a sum over the fibres of `φ`. -/
theorem fiber_sum (φ : D → R) (F : R → ℝ) (h : D → ℝ) :
    ∑ d, F (φ d) * h d = ∑ v, F v * ∑ d, if φ d = v then h d else 0 := by
  calc ∑ d, F (φ d) * h d = ∑ d, ∑ v, if φ d = v then F v * h d else 0 := by
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [Finset.sum_ite_eq]
        simp
    _ = ∑ v, ∑ d, if φ d = v then F v * h d else 0 := Finset.sum_comm
    _ = _ := by
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun d _ => ?_
        split_ifs <;> simp

theorem fiberMass_nonneg (φ : D → R) {q : D → ℝ} (hq : ∀ d, 0 ≤ q d) (v : R) :
    0 ≤ fiberMass φ q v :=
  Finset.sum_nonneg fun d _ => by split_ifs <;> simp [hq d]

theorem le_fiberMass (φ : D → R) {q : D → ℝ} (hq : ∀ d, 0 ≤ q d) (d : D) :
    q d ≤ fiberMass φ q (φ d) := by
  unfold fiberMass
  calc q d = if φ d = φ d then q d else 0 := by simp
    _ ≤ _ := Finset.single_le_sum (f := fun d' => if φ d' = φ d then q d' else 0)
        (fun d' _ => by dsimp only; split_ifs <;> simp [hq d']) (Finset.mem_univ d)

/-- The push-forward of a coupling along `φ`. -/
def pushCoupling (φ : D → R) {q r : D → ℝ} (k : P05.FiniteCoupling q r) :
    P05.FiniteCoupling (fiberMass φ q) (fiberMass φ r) where
  mass v w := ∑ d, if φ d = v then ∑ d', if φ d' = w then k.mass d d' else 0 else 0
  nonneg v w := Finset.sum_nonneg fun d _ => by
    split_ifs
    · exact Finset.sum_nonneg fun d' _ => by split_ifs <;> simp [k.nonneg d d']
    · exact le_rfl
  left v := by
    unfold fiberMass
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ => ?_
    split_ifs with h
    · rw [Finset.sum_comm]
      simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]
      exact k.left d
    · simp
  right w := by
    unfold fiberMass
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d' _ => ?_
    by_cases h : φ d' = w
    · simp only [if_pos h]
      exact k.right d'
    · simp only [if_neg h, Finset.sum_const_zero]

/-- The squared cost of the push-forward of a coupling equals the cost of the coupling. -/
theorem pushCoupling_cost (φ : D → R) [PseudoMetricSpace E] (ι : R → E) {q r : D → ℝ}
    (k : P05.FiniteCoupling q r) :
    P05.couplingSquaredCost (pushCoupling φ k) ι = P05.couplingSquaredCost k (ι ∘ φ) := by
  unfold P05.couplingSquaredCost
  simp only [Function.comp_apply]
  have h1 : ∀ d, ∑ d', k.mass d d' * dist (ι (φ d)) (ι (φ d')) ^ 2 =
      ∑ w, dist (ι (φ d)) (ι w) ^ 2 * ∑ d', if φ d' = w then k.mass d d' else 0 := by
    intro d
    rw [← fiber_sum φ (fun w => dist (ι (φ d)) (ι w) ^ 2) (fun d' => k.mass d d')]
    exact Finset.sum_congr rfl fun d' _ => mul_comm _ _
  simp_rw [h1]
  have h3 : ∀ w, ∑ d, dist (ι (φ d)) (ι w) ^ 2 * ∑ d', (if φ d' = w then k.mass d d' else 0) =
      ∑ v, dist (ι v) (ι w) ^ 2 *
        ∑ d, if φ d = v then ∑ d', (if φ d' = w then k.mass d d' else 0) else 0 :=
    fun w => fiber_sum φ (fun v => dist (ι v) (ι w) ^ 2)
      (fun d => ∑ d', if φ d' = w then k.mass d d' else 0)
  have h4 : ∑ d, ∑ w, dist (ι (φ d)) (ι w) ^ 2 * ∑ d', (if φ d' = w then k.mass d d' else 0) =
      ∑ v, ∑ w, dist (ι v) (ι w) ^ 2 *
        ∑ d, if φ d = v then ∑ d', (if φ d' = w then k.mass d d' else 0) else 0 :=
    Finset.sum_comm.trans ((Finset.sum_congr rfl fun w _ => h3 w).trans Finset.sum_comm)
  rw [h4]
  exact Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun w _ => mul_comm _ _

variable {φ : D → R} {q r : D → ℝ}

/-- The sum over the fibres with the weights `r_d / r_{φ d}`. -/
theorem fiber_div_sum (hr : ∀ d, 0 ≤ r d) (H : R → ℝ) (hH : ∀ w, fiberMass φ r w = 0 → H w = 0) :
    ∑ d, r d / fiberMass φ r (φ d) * H (φ d) = ∑ w, H w := by
  have h1 : ∀ d, r d / fiberMass φ r (φ d) * H (φ d) = (H (φ d) / fiberMass φ r (φ d)) * r d := by
    intro d; ring
  simp_rw [h1]
  rw [fiber_sum φ (fun w => H w / fiberMass φ r w) r]
  refine Finset.sum_congr rfl fun w _ => ?_
  show H w / fiberMass φ r w * fiberMass φ r w = H w
  by_cases h : fiberMass φ r w = 0
  · rw [hH w h]; simp
  · exact div_mul_cancel₀ _ h

theorem coupling_left_zero {k : P05.FiniteCoupling (fiberMass φ q) (fiberMass φ r)}
    (hq : ∀ d, 0 ≤ q d) {v : R} (hv : fiberMass φ q v = 0) (w : R) : k.mass v w = 0 := by
  have := (Finset.sum_eq_zero_iff_of_nonneg (fun w _ => k.nonneg v w)).1 ((k.left v).trans hv) w
    (Finset.mem_univ w)
  exact this

theorem coupling_right_zero {k : P05.FiniteCoupling (fiberMass φ q) (fiberMass φ r)}
    {w : R} (hw : fiberMass φ r w = 0) (v : R) : k.mass v w = 0 := by
  have := (Finset.sum_eq_zero_iff_of_nonneg (fun v _ => k.nonneg v w)).1 ((k.right w).trans hw) v
    (Finset.mem_univ v)
  exact this

/-- The lift of a coupling of the push-forwards: conditional sampling inside the fibres. -/
def liftCoupling (hq : ∀ d, 0 ≤ q d) (hr : ∀ d, 0 ≤ r d)
    (k : P05.FiniteCoupling (fiberMass φ q) (fiberMass φ r)) : P05.FiniteCoupling q r where
  mass d d' := q d / fiberMass φ q (φ d) * (r d' / fiberMass φ r (φ d')) * k.mass (φ d) (φ d')
  nonneg d d' := mul_nonneg (mul_nonneg (div_nonneg (hq d) (fiberMass_nonneg φ hq _))
    (div_nonneg (hr d') (fiberMass_nonneg φ hr _))) (k.nonneg _ _)
  left d := by
    have h1 : ∀ d', q d / fiberMass φ q (φ d) * (r d' / fiberMass φ r (φ d')) * k.mass (φ d) (φ d')
        = q d / fiberMass φ q (φ d) * (r d' / fiberMass φ r (φ d') * k.mass (φ d) (φ d')) :=
      fun d' => by ring
    simp_rw [h1]
    rw [← Finset.mul_sum, fiber_div_sum hr (fun w => k.mass (φ d) w)
      (fun w hw => coupling_right_zero hw _), k.left]
    by_cases h : fiberMass φ q (φ d) = 0
    · have := le_fiberMass φ hq d
      have h0 : q d = 0 := le_antisymm (h ▸ this) (hq d)
      rw [h0, h]; simp
    · exact div_mul_cancel₀ _ h
  right d' := by
    have h1 : ∀ d, q d / fiberMass φ q (φ d) * (r d' / fiberMass φ r (φ d')) * k.mass (φ d) (φ d')
        = r d' / fiberMass φ r (φ d') * (q d / fiberMass φ q (φ d) * k.mass (φ d) (φ d')) :=
      fun d => by ring
    simp_rw [h1]
    rw [← Finset.mul_sum, fiber_div_sum hq (fun v => k.mass v (φ d'))
      (fun v hv => coupling_left_zero hq hv _), k.right]
    by_cases h : fiberMass φ r (φ d') = 0
    · have := le_fiberMass φ hr d'
      have h0 : r d' = 0 := le_antisymm (h ▸ this) (hr d')
      rw [h0, h]; simp
    · exact div_mul_cancel₀ _ h

/-- The squared cost of the lift equals the squared cost of the coupling of the push-forwards. -/
theorem liftCoupling_cost [PseudoMetricSpace E] (ι : R → E) (hq : ∀ d, 0 ≤ q d)
    (hr : ∀ d, 0 ≤ r d) (k : P05.FiniteCoupling (fiberMass φ q) (fiberMass φ r)) :
    P05.couplingSquaredCost (liftCoupling hq hr k) (ι ∘ φ) = P05.couplingSquaredCost k ι := by
  unfold P05.couplingSquaredCost liftCoupling
  simp only [Function.comp_apply]
  have h1 : ∀ d, ∑ d', q d / fiberMass φ q (φ d) * (r d' / fiberMass φ r (φ d')) *
      k.mass (φ d) (φ d') * dist (ι (φ d)) (ι (φ d')) ^ 2 =
      q d / fiberMass φ q (φ d) * ∑ d', r d' / fiberMass φ r (φ d') *
        (k.mass (φ d) (φ d') * dist (ι (φ d)) (ι (φ d')) ^ 2) := by
    intro d
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun d' _ => by ring
  simp_rw [h1]
  have h2 : ∀ d, ∑ d', r d' / fiberMass φ r (φ d') *
      (k.mass (φ d) (φ d') * dist (ι (φ d)) (ι (φ d')) ^ 2) =
      ∑ w, k.mass (φ d) w * dist (ι (φ d)) (ι w) ^ 2 := fun d =>
    fiber_div_sum hr (fun w => k.mass (φ d) w * dist (ι (φ d)) (ι w) ^ 2) fun w hw => by
      show k.mass (φ d) w * dist (ι (φ d)) (ι w) ^ 2 = 0
      rw [coupling_right_zero hw (φ d), zero_mul]
  simp_rw [h2]
  exact fiber_div_sum hq (fun v => ∑ w, k.mass v w * dist (ι v) (ι w) ^ 2) fun v hv => by
    simp [coupling_left_zero hq hv]

/-- Proposition 528, item 2: the squared transport distance between the laws of the remainders
read through `e = ι ∘ φ` equals the squared transport distance of the images. -/
theorem finiteW2Sq_comp [PseudoMetricSpace E] (ι : R → E) (hq : ∀ d, 0 ≤ q d) (hr : ∀ d, 0 ≤ r d)
    (hq1 : ∑ d, q d = 1) (hr1 : ∑ d, r d = 1) :
    P05.finiteW2Sq q r (ι ∘ φ) = P05.finiteW2Sq (fiberMass φ q) (fiberMass φ r) ι := by
  have hne : (Set.range fun k : P05.FiniteCoupling q r =>
      P05.couplingSquaredCost k (ι ∘ φ)).Nonempty :=
    ⟨_, ⟨P05.productCoupling q r hq hr hq1 hr1, rfl⟩⟩
  have hne' : (Set.range fun k : P05.FiniteCoupling (fiberMass φ q) (fiberMass φ r) =>
      P05.couplingSquaredCost k ι).Nonempty :=
    ⟨_, ⟨pushCoupling φ (P05.productCoupling q r hq hr hq1 hr1), rfl⟩⟩
  apply le_antisymm
  · refine le_csInf hne' ?_
    rintro _ ⟨k, rfl⟩
    show _ ≤ P05.couplingSquaredCost k ι
    rw [← liftCoupling_cost ι hq hr k]
    exact P05.finiteW2Sq_le_cost _ _ _ _
  · refine le_csInf hne ?_
    rintro _ ⟨k, rfl⟩
    show _ ≤ P05.couplingSquaredCost k (ι ∘ φ)
    rw [← pushCoupling_cost φ ι k]
    exact P05.finiteW2Sq_le_cost _ _ _ _

end Transport

/-- Proposition 528, item 3: the squared Euclidean distance of two finite laws is bounded by twice
the divergence. -/
theorem sq_sum_le_two_kl {W : Type*} [Fintype W] (p q : W → ℝ) (hp : ∀ w, 0 ≤ p w)
    (hq : ∀ w, 0 < q w) (hp1 : ∑ w, p w = 1) (hq1 : ∑ w, q w = 1) :
    ∑ w, (q w - p w) ^ 2 ≤ 2 * finiteKL p q := by
  have hP := finite_pinsker p q hp hq hp1 hq1
  unfold totalVariation at hP
  have h1 := Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ) (f := fun w => |p w - q w|)
    (fun w _ => abs_nonneg _)
  have h2 : ∑ w, (q w - p w) ^ 2 = ∑ w, |p w - q w| ^ 2 :=
    Finset.sum_congr rfl fun w _ => by rw [sq_abs, ← neg_sub, neg_sq]
  rw [h2]
  nlinarith [h1]

/-- Proposition 528, item 3: Minkowski's inequality for weighted sums of squares. -/
theorem sqrt_sum_sq_add_le {ι : Type*} [Fintype ι] (w u v : ι → ℝ) (hw : ∀ i, 0 ≤ w i) :
    Real.sqrt (∑ i, w i * (u i + v i) ^ 2) ≤
      Real.sqrt (∑ i, w i * u i ^ 2) + Real.sqrt (∑ i, w i * v i ^ 2) := by
  have hA : 0 ≤ ∑ i, w i * u i ^ 2 := Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (sq_nonneg _)
  have hB : 0 ≤ ∑ i, w i * v i ^ 2 := Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (sq_nonneg _)
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => Real.sqrt (w i) * u i)
    fun i => Real.sqrt (w i) * v i
  have e1 : ∀ i, (Real.sqrt (w i) * u i) * (Real.sqrt (w i) * v i) = w i * (u i * v i) := fun i => by
    calc _ = (Real.sqrt (w i) * Real.sqrt (w i)) * (u i * v i) := by ring
      _ = _ := by rw [Real.mul_self_sqrt (hw i)]
  have e2 : ∀ (f : ι → ℝ) i, (Real.sqrt (w i) * f i) ^ 2 = w i * f i ^ 2 := fun f i => by
    rw [mul_pow, Real.sq_sqrt (hw i)]
  simp_rw [e1, e2] at hCS
  have hexp : ∑ i, w i * (u i + v i) ^ 2 =
      ∑ i, w i * u i ^ 2 + 2 * ∑ i, w i * (u i * v i) + ∑ i, w i * v i ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hC := (le_abs_self _).trans (Real.abs_le_sqrt hCS)
  rw [Real.sqrt_mul hA] at hC
  rw [hexp, Real.sqrt_le_iff]
  refine ⟨add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _), ?_⟩
  nlinarith [Real.sq_sqrt hA, Real.sq_sqrt hB]

end
end LTIntRelease.LTInt.Ch5
