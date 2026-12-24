/- Auxiliary lemmas for the proofs of Section 8.10 of the paper. They are not statements of the paper;
the statements are in `Section10.lean`. -/
import LTIntRelease.Chapter08.Section10.Definitions

namespace LTIntRelease.LTInt.Ch8
open Finset P04 Ch5 Ch6 Support Filter Topology MeasureTheory
noncomputable section
universe u v w

/-! ### Corollary 780. Probabilistic estimate of the decrease of the defect -/

section Starts
variable {Ω : Type u} [Fintype Ω] {A : Type u} [Fintype A] [DecidableEq A]
  {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Markov's inequality for a nonnegative integrable function, in the extended reals. -/
theorem probdec_markov {S : Type w} [MeasurableSpace S] (ν : Measure S) [IsProbabilityMeasure ν]
    (f : S → ℝ) (hf : Integrable f ν) (hnn : ∀ s, 0 ≤ f s) (m ε : ℝ) (hε : 0 < ε)
    (hm : ∫ s, f s ∂ν ≤ m) : ν {s | ε ≤ f s} ≤ ENNReal.ofReal (m / ε) := by
  have h := mul_meas_ge_le_integral_of_nonneg (Filter.Eventually.of_forall hnn) hf ε
  have h2 : ν.real {s | ε ≤ f s} ≤ m / ε := by
    rw [le_div_iff₀ hε]
    calc ν.real {s | ε ≤ f s} * ε = ε * ν.real {s | ε ≤ f s} := mul_comm _ _
      _ ≤ m := h.trans hm
  calc ν {s | ε ≤ f s} = ENNReal.ofReal (ν.real {s | ε ≤ f s}) := by
        rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top ν _)]
    _ ≤ ENNReal.ofReal (m / ε) := ENNReal.ofReal_le_ofReal h2

/-- If the complement of `T` lies in a set of measure at most `δ < 1`, then `T` has measure at
least `1 - δ`; no measurability is needed. -/
theorem probdec_measure_ge {S : Type w} [MeasurableSpace S] (ν : Measure S)
    [IsProbabilityMeasure ν] (T U : Set S) (δ : ℝ) (hT : Tᶜ ⊆ U) (hU : ν U ≤ ENNReal.ofReal δ)
    (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) : ENNReal.ofReal (1 - δ) ≤ ν T := by
  have h1 : 1 ≤ ν T + ν Tᶜ := by
    calc (1 : ENNReal) = ν Set.univ := measure_univ.symm
      _ = ν (T ∪ Tᶜ) := by rw [Set.union_compl_self]
      _ ≤ ν T + ν Tᶜ := measure_union_le _ _
  have h2 : 1 ≤ ν T + ENNReal.ofReal δ :=
    h1.trans (add_le_add (le_refl _) ((measure_mono hT).trans hU))
  have h3 : ENNReal.ofReal (1 - δ) + ENNReal.ofReal δ = 1 := by
    rw [← ENNReal.ofReal_add (by linarith) hδ0]
    simp
  exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).1 (h3.le.trans h2)

end Starts

/-! ### Proposition 782. Direct contract for a mosaic -/

section Mosaic
variable {X : Type u} [Fintype X] [DecidableEq X] {Block : Type u} [Fintype Block]
  {V : Block → Type v} [∀ e, NormedAddCommGroup (V e)] [∀ e, InnerProductSpace ℝ (V e)]
  {C : Type u} [Fintype C] {W : Type w} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

/-- Minkowski's inequality for weighted sums of squares of real sequences. -/
theorem mosaic_minkowski {ι : Type u} [Fintype ι] (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (a b c : ι → ℝ) (hc0 : ∀ i, 0 ≤ c i) (hc : ∀ i, c i ≤ a i + b i) :
    Real.sqrt (∑ i, w i * c i ^ 2) ≤
      Real.sqrt (∑ i, w i * a i ^ 2) + Real.sqrt (∑ i, w i * b i ^ 2) := by
  have hA : 0 ≤ ∑ i, w i * a i ^ 2 := sum_nonneg fun i _ => mul_nonneg (hw i) (sq_nonneg _)
  have hB : 0 ≤ ∑ i, w i * b i ^ 2 := sum_nonneg fun i _ => mul_nonneg (hw i) (sq_nonneg _)
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq univ (fun i => Real.sqrt (w i) * a i)
    (fun i => Real.sqrt (w i) * b i)
  have e1 : ∀ i, Real.sqrt (w i) * a i * (Real.sqrt (w i) * b i) = w i * (a i * b i) := fun i => by
    rw [show Real.sqrt (w i) * a i * (Real.sqrt (w i) * b i) =
      (Real.sqrt (w i) * Real.sqrt (w i)) * (a i * b i) by ring, Real.mul_self_sqrt (hw i)]
  have e2 : ∀ (f : ι → ℝ) i, (Real.sqrt (w i) * f i) ^ 2 = w i * f i ^ 2 := fun f i => by
    rw [mul_pow, Real.sq_sqrt (hw i)]
  simp only [e1, e2] at hCS
  have hM : ∑ i, w i * (a i * b i) ≤
      Real.sqrt (∑ i, w i * a i ^ 2) * Real.sqrt (∑ i, w i * b i ^ 2) :=
    (le_abs_self _).trans ((Real.abs_le_sqrt hCS).trans_eq (Real.sqrt_mul hA _))
  have hexp : ∑ i, w i * (a i + b i) ^ 2 =
      ∑ i, w i * a i ^ 2 + 2 * ∑ i, w i * (a i * b i) + ∑ i, w i * b i ^ 2 := by
    calc ∑ i, w i * (a i + b i) ^ 2
        = ∑ i, (w i * a i ^ 2 + 2 * (w i * (a i * b i)) + w i * b i ^ 2) :=
          sum_congr rfl fun i _ => by ring
      _ = _ := by rw [sum_add_distrib, sum_add_distrib, ← mul_sum]
  calc Real.sqrt (∑ i, w i * c i ^ 2) ≤ Real.sqrt (∑ i, w i * (a i + b i) ^ 2) :=
        Real.sqrt_le_sqrt (sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hc0 i) (hc i) 2) (hw i))
    _ ≤ _ := by
        refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
        rw [hexp]
        nlinarith [Real.sq_sqrt hA, Real.sq_sqrt hB, hM]

/-- A joint state carries a price: the pairwise bounds hold with some finite constants. -/
theorem mosaic_exists_price (T : JointState X C (PiLp 2 V) W) :
    ∃ P : JointPrice X C (PiLp 2 V) W, P.toJointState = T := by
  have hnn : ∀ g : C → W, 0 ≤ T.ctxNorm g := fun g => Real.sqrt_nonneg _
  have h0 : T.ctxNorm 0 = 0 := by simp [JointState.ctxNorm]
  obtain ⟨LJ, hLJ0, hLJ⟩ : ∃ LJ : ℝ, 0 ≤ LJ ∧
      ∀ x, T.ctxNorm (T.Y x - T.Yneg x) ≤ LJ * ‖T.J x‖ := by
    have hs : 0 ≤ ∑ x, T.ctxNorm (T.Y x - T.Yneg x) / ‖T.J x‖ :=
      sum_nonneg fun x _ => div_nonneg (hnn _) (norm_nonneg _)
    refine ⟨_, hs, fun x => ?_⟩
    by_cases hJ : T.J x = 0
    · have : T.Y x - T.Yneg x = 0 := by
        unfold JointState.Y JointState.Yneg
        rw [hJ, sub_self]
      rw [this, h0]
      exact mul_nonneg hs (norm_nonneg _)
    · have hpos : 0 < ‖T.J x‖ := norm_pos_iff.2 hJ
      have h1 := single_le_sum
        (f := fun x => T.ctxNorm (T.Y x - T.Yneg x) / ‖T.J x‖)
        (fun i _ => div_nonneg (hnn _) (norm_nonneg _)) (mem_univ x)
      exact (div_le_iff₀ hpos).1 h1
  obtain ⟨LR, hLR0, hLR⟩ : ∃ LR : ℝ, 0 ≤ LR ∧
      ∀ x y, T.ctxNorm (T.Yneg x - T.Yneg y) ≤ LR * ‖T.R x - T.R y‖ := by
    have hs : 0 ≤ ∑ x, ∑ y, T.ctxNorm (T.Yneg x - T.Yneg y) / ‖T.R x - T.R y‖ :=
      sum_nonneg fun x _ => sum_nonneg fun y _ => div_nonneg (hnn _) (norm_nonneg _)
    refine ⟨_, hs, fun x y => ?_⟩
    by_cases hR : T.R x = T.R y
    · have : T.Yneg x - T.Yneg y = 0 := by
        unfold JointState.Yneg
        rw [hR, sub_self]
      rw [this, h0]
      exact mul_nonneg hs (norm_nonneg _)
    · have hpos : 0 < ‖T.R x - T.R y‖ := norm_pos_iff.2 (sub_ne_zero.2 hR)
      have h1 := single_le_sum
        (f := fun y => T.ctxNorm (T.Yneg x - T.Yneg y) / ‖T.R x - T.R y‖)
        (fun i _ => div_nonneg (hnn _) (norm_nonneg _)) (mem_univ y)
      have h2 := single_le_sum
        (f := fun x => ∑ y, T.ctxNorm (T.Yneg x - T.Yneg y) / ‖T.R x - T.R y‖)
        (fun i _ => sum_nonneg fun y _ => div_nonneg (hnn _) (norm_nonneg _)) (mem_univ x)
      exact (div_le_iff₀ hpos).1 (h1.trans h2)
  exact ⟨{ toJointState := T, LJ := LJ, LR := LR, LJ_nonneg := hLJ0, LR_nonneg := hLR0,
           read_bound := hLJ, residual_bound := hLR }, rfl⟩

/-- The spectral estimate of the residual donor pairs of an assembly, for a joint state (item 1 of
Proposition 667 does not use the price). -/
theorem mosaic_assembly_quadratic (T : JointState X C (PiLp 2 V) W) (A : Assembly X Block) :
    ∑ h, A.weight h * ‖A.residual T h - T.R (A.donor h)‖ ^ 2 ≤
      A.spectralConstant T.H * rowNorm T.μ T.R ^ 2 := by
  obtain ⟨P, rfl⟩ := mosaic_exists_price T
  exact (assembly_from_donors P A).1.1

/-- Item 1 of Proposition 782: the estimate of the actual full response of a mosaic. -/
theorem mosaic_estimate (A : Assembly X Block) (src : A.Idx → Block → X)
    (T : JointState X C (PiLp 2 V) W) (LJ LR : ℝ) (j : A.Idx → ℝ)
    (hc : MosaicContract A src T LJ LR j) :
    Real.sqrt (∑ h, A.weight h * mosaicDeviation A src T h ^ 2) ≤
      LJ * recordDeviation A src T +
        LR * Real.sqrt (A.spectralConstant T.H) * rowNorm T.μ T.R +
        Real.sqrt (∑ h, A.weight h * j h ^ 2) := by
  have hκ0 : 0 ≤ A.spectralConstant T.H := Real.iSup_nonneg fun e => norm_nonneg _
  have hrow0 : 0 ≤ rowNorm T.μ T.R := Real.sqrt_nonneg _
  have hdev0 : ∀ h, 0 ≤ mosaicDeviation A src T h := fun h => Real.sqrt_nonneg _
  have hscale : ∀ k : ℝ, 0 ≤ k → ∀ f : A.Idx → ℝ,
      Real.sqrt (∑ h, A.weight h * (k * f h) ^ 2) =
        k * Real.sqrt (∑ h, A.weight h * f h ^ 2) := by
    intro k hk f
    have : ∑ h, A.weight h * (k * f h) ^ 2 = k ^ 2 * ∑ h, A.weight h * f h ^ 2 := by
      rw [mul_sum]
      exact sum_congr rfl fun h _ => by ring
    rw [this, Real.sqrt_mul (sq_nonneg k), Real.sqrt_sq hk]
  have hmin1 := mosaic_minkowski A.weight A.weight_nonneg
    (fun h => LJ * ‖mosaicRecord A src T h - T.J (A.donor h)‖ +
      LR * ‖A.residual T h - T.R (A.donor h)‖)
    (fun h => j h) (fun h => mosaicDeviation A src T h) hdev0 (fun h => hc.contract h)
  have hmin2 := mosaic_minkowski A.weight A.weight_nonneg
    (fun h => LJ * ‖mosaicRecord A src T h - T.J (A.donor h)‖)
    (fun h => LR * ‖A.residual T h - T.R (A.donor h)‖)
    (fun h => LJ * ‖mosaicRecord A src T h - T.J (A.donor h)‖ +
      LR * ‖A.residual T h - T.R (A.donor h)‖)
    (fun h => add_nonneg (mul_nonneg hc.LJ_nonneg (norm_nonneg _))
      (mul_nonneg hc.LR_nonneg (norm_nonneg _)))
    (fun h => le_refl _)
  have e1 : Real.sqrt (∑ h, A.weight h *
      (LJ * ‖mosaicRecord A src T h - T.J (A.donor h)‖) ^ 2) = LJ * recordDeviation A src T := by
    unfold recordDeviation
    exact hscale LJ hc.LJ_nonneg (fun h => ‖mosaicRecord A src T h - T.J (A.donor h)‖)
  have e2 : Real.sqrt (∑ h, A.weight h * (LR * ‖A.residual T h - T.R (A.donor h)‖) ^ 2) =
      LR * Real.sqrt (∑ h, A.weight h * ‖A.residual T h - T.R (A.donor h)‖ ^ 2) :=
    hscale LR hc.LR_nonneg (fun h => ‖A.residual T h - T.R (A.donor h)‖)
  have h3 : Real.sqrt (∑ h, A.weight h * ‖A.residual T h - T.R (A.donor h)‖ ^ 2) ≤
      Real.sqrt (A.spectralConstant T.H) * rowNorm T.μ T.R :=
    (Real.sqrt_le_sqrt (mosaic_assembly_quadratic T A)).trans_eq
      (by rw [Real.sqrt_mul hκ0, Real.sqrt_sq hrow0])
  have h4 := mul_le_mul_of_nonneg_left h3 hc.LR_nonneg
  linarith

/-- The estimate of the full response through the cost with the same constants. -/
theorem mosaic_estimate_cost (A : Assembly X Block) (src : A.Idx → Block → X)
    (T : JointPrice X C (PiLp 2 V) W) (j : A.Idx → ℝ)
    (hc : MosaicContract A src T.toJointState T.LJ T.LR j) :
    Real.sqrt (∑ h, A.weight h * mosaicDeviation A src T.toJointState h ^ 2) ≤
      T.LJ * recordDeviation A src T.toJointState +
        Real.sqrt (A.spectralConstant T.H) * ((T.cost - T.a) / (1 - T.H.α)) +
        Real.sqrt (∑ h, A.weight h * j h ^ 2) := by
  refine (mosaic_estimate A src T.toJointState T.LJ T.LR j hc).trans ?_
  have hgap := (joint_economic_gap T).2.2.2
  have hs := Real.sqrt_nonneg (A.spectralConstant T.H)
  have h5 := mul_le_mul_of_nonneg_left hgap hs
  have hB : T.B = T.LR * rowNorm T.μ T.R := rfl
  rw [hB] at h5
  linarith

end Mosaic

/-! ### Theorem 783. General quantitative bound of the functional error -/

/-- A vector of zero sum has a squared Euclidean norm at most half of the squared sum of the
absolute values. -/
theorem functional_error_bound_sq_of_sum_zero {B : Type u} [Fintype B] (v : B → ℝ)
    (hsum : ∑ a, v a = 0) : ∑ a, v a ^ 2 ≤ (∑ a, |v a|) ^ 2 / 2 := by
  classical
  obtain ⟨S, hS⟩ : ∃ S, S = ∑ a, |v a| := ⟨_, rfl⟩
  have hmax : ∀ i, 2 * |v i| ≤ S := by
    intro i
    have h1 : |v i| + ∑ j ∈ univ.erase i, |v j| = S := by
      rw [hS]; exact add_sum_erase univ (fun j => |v j|) (mem_univ i)
    have h2 : v i + ∑ j ∈ univ.erase i, v j = 0 := by
      rw [add_sum_erase univ v (mem_univ i)]; exact hsum
    have h3 : |v i| ≤ ∑ j ∈ univ.erase i, |v j| := by
      have : v i = -∑ j ∈ univ.erase i, v j := by linarith
      rw [this, abs_neg]; exact abs_sum_le_sum_abs _ _
    linarith
  rw [← hS]
  calc ∑ a, v a ^ 2 = ∑ a, |v a| * |v a| := sum_congr rfl fun a _ => by rw [← sq, sq_abs]
    _ ≤ ∑ a, (S / 2) * |v a| := sum_le_sum fun a _ =>
        mul_le_mul_of_nonneg_right (by linarith [hmax a]) (abs_nonneg _)
    _ = S ^ 2 / 2 := by rw [← mul_sum, ← hS]; ring

/-- The Euclidean norm of a finite vector is nonnegative. -/
theorem functional_error_bound_lawDist_nonneg {B : Type u} [Fintype B] (q p : B → ℝ) :
    0 ≤ lawDist q p := Real.sqrt_nonneg _

/-- The Euclidean distance of two laws is symmetric. -/
theorem functional_error_bound_lawDist_comm {B : Type u} [Fintype B] (q p : B → ℝ) :
    lawDist q p = lawDist p q := by
  unfold lawDist euclidNorm
  congr 1
  exact sum_congr rfl fun a _ => by ring

/-- The Euclidean norm of a finite vector as the norm of the Euclidean space. -/
theorem functional_error_bound_euclidNorm_eq {B : Type u} [Fintype B] (v : B → ℝ) :
    euclidNorm v = ‖(WithLp.equiv 2 (B → ℝ)).symm v‖ := by
  rw [EuclideanSpace.norm_eq]
  simp [euclidNorm]

/-- The triangle inequality for the Euclidean norm of finite vectors. -/
theorem functional_error_bound_euclidNorm_add_le {B : Type u} [Fintype B] (x y : B → ℝ) :
    euclidNorm (fun a => x a + y a) ≤ euclidNorm x + euclidNorm y := by
  rw [functional_error_bound_euclidNorm_eq, functional_error_bound_euclidNorm_eq,
    functional_error_bound_euclidNorm_eq]
  have e : (WithLp.equiv 2 (B → ℝ)).symm (fun a => x a + y a) =
      (WithLp.equiv 2 (B → ℝ)).symm x + (WithLp.equiv 2 (B → ℝ)).symm y := by
    rfl
  rw [e]
  exact norm_add_le _ _

/-- The triangle inequality for the distance of laws with two intermediate points. -/
theorem functional_error_bound_lawDist_tri {B : Type u} [Fintype B] (x y z w : B → ℝ) :
    lawDist x w ≤ lawDist x y + lawDist y z + lawDist z w := by
  have h1 : lawDist x w ≤ lawDist x z + lawDist z w := by
    have e : (fun a => x a - w a) = fun a => (x a - z a) + (z a - w a) := by
      funext a; ring
    unfold lawDist
    rw [e]
    exact functional_error_bound_euclidNorm_add_le (fun a => x a - z a) (fun a => z a - w a)
  have h2 : lawDist x z ≤ lawDist x y + lawDist y z := by
    have e : (fun a => x a - z a) = fun a => (x a - y a) + (y a - z a) := by
      funext a; ring
    unfold lawDist
    rw [e]
    exact functional_error_bound_euclidNorm_add_le (fun a => x a - y a) (fun a => y a - z a)
  linarith

/-- The squared distance of two dominated laws is at most the divergence. -/
theorem functional_error_bound_lawDist_sq {B : Type u} [Fintype B] {q p : B → ℝ}
    (hq : IsLaw q) (hp : IsLaw p) (hd : Dominated p q) :
    lawDist q p ^ 2 ≤ finiteKL p q := by
  have h := functional_error_bound_sq_of_sum_zero (fun a => q a - p a)
    (by rw [sum_sub_distrib, hq.total, hp.total]; ring)
  have hk := pinsker_of_dominated hp hq hd
  have hTV : totalVariation p q = (∑ a, |q a - p a|) / 2 := by
    unfold totalVariation
    congr 1
    exact sum_congr rfl fun a _ => abs_sub_comm _ _
  unfold lawDist euclidNorm
  rw [Real.sq_sqrt (sum_nonneg fun a _ => sq_nonneg _)]
  have e : (∑ a, |q a - p a|) ^ 2 / 2 = 2 * totalVariation p q ^ 2 := by rw [hTV]; ring
  linarith

/-- Two laws are at the distance at most `√2`. -/
theorem functional_error_bound_lawDist_le {B : Type u} [Fintype B] {q p : B → ℝ}
    (hq : IsLaw q) (hp : IsLaw p) : lawDist q p ≤ Real.sqrt 2 := by
  have h := functional_error_bound_sq_of_sum_zero (fun a => q a - p a)
    (by rw [sum_sub_distrib, hq.total, hp.total]; ring)
  have hS : ∑ a, |q a - p a| ≤ 2 := by
    calc ∑ a, |q a - p a| ≤ ∑ a, (q a + p a) := sum_le_sum fun a _ =>
          abs_le.2 ⟨by linarith [hq.nonneg a, hp.nonneg a], by linarith [hq.nonneg a, hp.nonneg a]⟩
      _ = 2 := by rw [sum_add_distrib, hq.total, hp.total]; ring
  have hS0 : 0 ≤ ∑ a, |q a - p a| := sum_nonneg fun a _ => abs_nonneg _
  unfold lawDist euclidNorm
  exact Real.sqrt_le_sqrt (h.trans (by nlinarith))

/-- The squared distances of the supports are covered by the natural weights. -/
theorem functional_error_bound_cover (Γ : ComparableGroup.{u}) (f : Γ.Natural → ℝ)
    (hf : ∀ n, 0 ≤ f n) :
    ∑ h, Γ.ω h * f (Γ.support h) ≤ Γ.c * ∑ n, Γ.w n * f n := by
  calc ∑ h, Γ.ω h * f (Γ.support h)
      = ∑ n, ∑ h ∈ univ.filter (fun h => Γ.support h = n), Γ.ω h * f (Γ.support h) :=
        (sum_fiberwise univ Γ.support _).symm
    _ = ∑ n, (∑ h ∈ univ.filter (fun h => Γ.support h = n), Γ.ω h) * f n := by
        refine sum_congr rfl fun n _ => ?_
        rw [sum_mul]
        refine sum_congr rfl fun h hh => ?_
        rw [(mem_filter.1 hh).2]
    _ ≤ ∑ n, (Γ.c * Γ.w n) * f n :=
        sum_le_sum fun n _ => mul_le_mul_of_nonneg_right (Γ.cover n) (hf n)
    _ = Γ.c * ∑ n, Γ.w n * f n := by
        rw [mul_sum]; exact sum_congr rfl fun n _ => by ring

/-- The natural defect is at most the risk. -/
theorem functional_error_bound_naturalDefect_le (Γ : ComparableGroup.{u}) :
    Γ.naturalDefect ≤ Γ.risk :=
  sum_le_sum fun n _ => mul_le_mul_of_nonneg_left
    (functional_error_bound_lawDist_sq (Γ.law_Q n) (Γ.law_P n) (Γ.dominated n)) (Γ.w_nonneg n)

/-- The covered natural defect is at most twice the risk. -/
theorem functional_error_bound_natural_le (Γ : ComparableGroup.{u}) :
    Γ.c * Γ.naturalDefect ≤ 2 * Γ.c * Γ.risk := by
  have h0 : 0 ≤ Γ.naturalDefect := sum_nonneg fun n _ =>
    mul_nonneg (Γ.w_nonneg n) (sq_nonneg _)
  have h1 := functional_error_bound_naturalDefect_le Γ
  have hc := Γ.c_nonneg
  nlinarith

/-- The derivative of the softmax along a line. -/
theorem functional_error_bound_softmax_hasDerivAt {A : Type u} [Fintype A] [Nonempty A]
    (l d : A → ℝ) (b : A) (t : ℝ) :
    HasDerivAt (fun s : ℝ => softmax (fun a => l a + s * d a) b)
      (softmax (fun a => l a + t * d a) b *
        (d b - ∑ c, softmax (fun a => l a + t * d a) c * d c)) t := by
  have hE : ∀ c, HasDerivAt (fun s : ℝ => Real.exp (l c + s * d c))
      (Real.exp (l c + t * d c) * d c) t := by
    intro c
    have h1 : HasDerivAt (fun s : ℝ => l c + s * d c) (d c) t := by
      simpa using ((hasDerivAt_id t).mul_const (d c)).const_add (l c)
    exact h1.exp
  have hZ : HasDerivAt (fun s : ℝ => ∑ c, Real.exp (l c + s * d c))
      (∑ c, Real.exp (l c + t * d c) * d c) t :=
    HasDerivAt.sum (fun c _ => hE c)
  have hZpos : 0 < ∑ c, Real.exp (l c + t * d c) :=
    sum_pos (fun c _ => Real.exp_pos _) univ_nonempty
  have hdiv := (hE b).div hZ hZpos.ne'
  refine hdiv.congr_deriv ?_
  simp only [softmax]
  have hS : ∑ c, Real.exp (l c + t * d c) / (∑ c', Real.exp (l c' + t * d c')) * d c =
      (∑ c, Real.exp (l c + t * d c) * d c) / ∑ c', Real.exp (l c' + t * d c') := by
    rw [sum_div]
    exact sum_congr rfl fun c _ => by ring
  rw [hS]
  field_simp
  try ring

/-- The Jacobian of the softmax does not increase the Euclidean norm. -/
theorem functional_error_bound_softmax_dir {A : Type u} [Fintype A] (s d : A → ℝ)
    (hs : IsLaw s) :
    ∑ a, (s a * (d a - ∑ c, s c * d c)) ^ 2 ≤ ∑ a, d a ^ 2 := by
  obtain ⟨m, hm⟩ : ∃ m, m = ∑ c, s c * d c := ⟨_, rfl⟩
  rw [← hm]
  have hs1 : ∀ a, s a ≤ 1 := fun a => by
    have := single_le_sum (f := s) (fun b _ => hs.nonneg b) (mem_univ a)
    rwa [hs.total] at this
  have h1 : ∀ a, (s a * (d a - m)) ^ 2 ≤ s a * (d a - m) ^ 2 := fun a => by
    have h0 := hs.nonneg a
    have h1 := hs1 a
    nlinarith [mul_nonneg (mul_nonneg h0 (sub_nonneg.2 h1)) (sq_nonneg (d a - m))]
  have h2 : ∑ a, s a * (d a - m) ^ 2 = ∑ a, s a * d a ^ 2 - m ^ 2 := by
    have e : ∀ a, s a * (d a - m) ^ 2 =
        s a * d a ^ 2 - 2 * m * (s a * d a) + m ^ 2 * s a := fun a => by ring
    simp only [e, sum_add_distrib, sum_sub_distrib, ← mul_sum, hs.total, ← hm]
    ring
  have h3 : ∑ a, s a * d a ^ 2 ≤ ∑ a, d a ^ 2 := sum_le_sum fun a _ => by
    have h0 := hs.nonneg a
    have h1 := hs1 a
    nlinarith [mul_nonneg (sub_nonneg.2 h1) (sq_nonneg (d a))]
  calc ∑ a, (s a * (d a - m)) ^ 2 ≤ ∑ a, s a * (d a - m) ^ 2 := sum_le_sum fun a _ => h1 a
    _ = ∑ a, s a * d a ^ 2 - m ^ 2 := h2
    _ ≤ ∑ a, s a * d a ^ 2 := by nlinarith [sq_nonneg m]
    _ ≤ ∑ a, d a ^ 2 := h3

/-- The softmax is 1-Lipschitz in the Euclidean norm. -/
theorem functional_error_bound_softmax_lip {A : Type u} [Fintype A] [Nonempty A]
    (l l' : A → ℝ) :
    euclidNorm (fun a => softmax l' a - softmax l a) ≤ euclidNorm (fun a => l' a - l a) := by
  obtain ⟨d, hd⟩ : ∃ d : A → ℝ, ∀ a, d a = l' a - l a := ⟨_, fun _ => rfl⟩
  obtain ⟨u, hu⟩ : ∃ u : A → ℝ, ∀ a, u a = softmax l' a - softmax l a := ⟨_, fun _ => rfl⟩
  have hz0 : (fun a => l a + 0 * d a) = l := by funext a; simp
  have hz1 : (fun a => l a + 1 * d a) = l' := by funext a; rw [hd]; ring
  obtain ⟨g, hgdef⟩ : ∃ g : ℝ → ℝ, ∀ t, g t = ∑ b, u b * softmax (fun a => l a + t * d a) b :=
    ⟨_, fun _ => rfl⟩
  have hg : ∀ t, HasDerivAt g (∑ b, u b * (softmax (fun a => l a + t * d a) b *
      (d b - ∑ c, softmax (fun a => l a + t * d a) c * d c))) t := fun t => by
    have : g = fun t => ∑ b, u b * softmax (fun a => l a + t * d a) b := funext hgdef
    rw [this]
    exact HasDerivAt.sum (fun b _ =>
      (functional_error_bound_softmax_hasDerivAt l d b t).const_mul (u b))
  obtain ⟨ξ, -, hξ⟩ := exists_hasDerivAt_eq_slope g
    (fun t => ∑ b, u b * (softmax (fun a => l a + t * d a) b *
      (d b - ∑ c, softmax (fun a => l a + t * d a) c * d c))) zero_lt_one
    (fun t _ => (hg t).continuousAt.continuousWithinAt) (fun t _ => hg t)
  have hU : g 1 - g 0 = ∑ b, u b ^ 2 := by
    rw [hgdef, hgdef, hz1, hz0, ← sum_sub_distrib]
    exact sum_congr rfl fun b _ => by rw [hu b]; ring
  have hlaw : IsLaw (softmax (fun a => l a + ξ * d a)) :=
    (softmax_isLaw _).1
  have hCS : (∑ b, u b * (softmax (fun a => l a + ξ * d a) b *
      (d b - ∑ c, softmax (fun a => l a + ξ * d a) c * d c))) ^ 2 ≤
      (∑ b, u b ^ 2) * ∑ b, (softmax (fun a => l a + ξ * d a) b *
        (d b - ∑ c, softmax (fun a => l a + ξ * d a) c * d c)) ^ 2 :=
    Finset.sum_mul_sq_le_sq_mul_sq univ u _
  have hdir := functional_error_bound_softmax_dir (softmax (fun a => l a + ξ * d a)) d hlaw
  have hU0 : 0 ≤ ∑ b, u b ^ 2 := sum_nonneg fun b _ => sq_nonneg _
  have hD0 : 0 ≤ ∑ b, d b ^ 2 := sum_nonneg fun b _ => sq_nonneg _
  have hξ' : (∑ b, u b * (softmax (fun a => l a + ξ * d a) b *
      (d b - ∑ c, softmax (fun a => l a + ξ * d a) c * d c))) = ∑ b, u b ^ 2 := by
    have h : (∑ b, u b * (softmax (fun a => l a + ξ * d a) b *
      (d b - ∑ c, softmax (fun a => l a + ξ * d a) c * d c))) = (g 1 - g 0) / (1 - 0) := hξ
    rw [h, hU]; ring
  rw [hξ'] at hCS
  have hle : ∑ b, u b ^ 2 ≤ ∑ b, d b ^ 2 := by
    by_cases h0 : ∑ b, u b ^ 2 = 0
    · rw [h0]; exact hD0
    · have hpos : 0 < ∑ b, u b ^ 2 := lt_of_le_of_ne hU0 (Ne.symm h0)
      have : (∑ b, u b ^ 2) * (∑ b, u b ^ 2) ≤ (∑ b, u b ^ 2) * ∑ b, d b ^ 2 := by
        nlinarith [mul_le_mul_of_nonneg_left hdir hU0]
      exact le_of_mul_le_mul_left this hpos
  unfold euclidNorm
  apply Real.sqrt_le_sqrt
  calc ∑ a, (softmax l' a - softmax l a) ^ 2 = ∑ b, u b ^ 2 :=
        sum_congr rfl fun a _ => by rw [hu a]
    _ ≤ ∑ b, d b ^ 2 := hle
    _ = ∑ a, (l' a - l a) ^ 2 := sum_congr rfl fun a _ => by rw [hd a]

/-- The operator norm bounds the Euclidean norm of a matrix-vector product. -/
theorem functional_error_bound_opNorm {A F : Type u} [Fintype A] [Fintype F] [DecidableEq F]
    (W : Matrix A F ℝ) (v : F → ℝ) :
    euclidNorm (W.mulVec v) ≤ opNorm W * euclidNorm v := by
  have h := ContinuousLinearMap.le_opNorm
    (LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin W))
    ((WithLp.equiv 2 (F → ℝ)).symm v)
  have h2 : (LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin W))
      ((WithLp.equiv 2 (F → ℝ)).symm v) = (WithLp.equiv 2 (A → ℝ)).symm (W.mulVec v) :=
    Matrix.toEuclideanLin_apply_piLp_equiv_symm W v
  rw [h2] at h
  rw [functional_error_bound_euclidNorm_eq, functional_error_bound_euclidNorm_eq]
  exact h

/-- Minkowski's inequality for weighted sums of squares of nonnegative sequences. -/
theorem functional_error_bound_minkowski {ι : Type u} [Fintype ι] (w : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (a b c : ι → ℝ) (hc0 : ∀ i, 0 ≤ c i) (hc : ∀ i, c i ≤ a i + b i) :
    Real.sqrt (∑ i, w i * c i ^ 2) ≤
      Real.sqrt (∑ i, w i * a i ^ 2) + Real.sqrt (∑ i, w i * b i ^ 2) := by
  have hr : ∀ p : ι → ℝ, euclidNorm (fun i => Real.sqrt (w i) * p i) =
      Real.sqrt (∑ i, w i * p i ^ 2) := fun p => by
    unfold euclidNorm
    congr 1
    exact sum_congr rfl fun i _ => by rw [mul_pow, Real.sq_sqrt (hw i)]
  calc Real.sqrt (∑ i, w i * c i ^ 2)
      ≤ Real.sqrt (∑ i, w i * (a i + b i) ^ 2) :=
        Real.sqrt_le_sqrt (sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hc0 i) (hc i) 2) (hw i))
    _ = euclidNorm (fun i => Real.sqrt (w i) * (a i + b i)) := (hr _).symm
    _ = euclidNorm (fun i => Real.sqrt (w i) * a i + Real.sqrt (w i) * b i) := by
        congr 1; funext i; ring
    _ ≤ euclidNorm (fun i => Real.sqrt (w i) * a i) + euclidNorm (fun i => Real.sqrt (w i) * b i) :=
        functional_error_bound_euclidNorm_add_le _ _
    _ = Real.sqrt (∑ i, w i * a i ^ 2) + Real.sqrt (∑ i, w i * b i ^ 2) := by rw [hr, hr]

/-- The bound for proved bounds of the differences of the full responses. -/
theorem functional_error_bound_item1 (Γ : ComparableGroup.{u}) (r : Γ.Hist → ℝ)
    (hr : ∀ h, Γ.responseGap h ≤ r h) :
    Real.sqrt Γ.rawDefect ≤ Real.sqrt (2 * Γ.c * Γ.risk) +
      Real.sqrt (∑ h, Γ.ω h * r h ^ 2) + Real.sqrt (∑ h, Γ.ω h * Γ.targetGap h ^ 2) := by
  have hnat := functional_error_bound_natural_le Γ
  have hcov : ∑ h, Γ.ω h * lawDist (Γ.Q (Γ.support h)) (Γ.P (Γ.support h)) ^ 2 ≤
      Γ.c * Γ.naturalDefect :=
    functional_error_bound_cover Γ (fun n => lawDist (Γ.Q n) (Γ.P n) ^ 2) (fun n => sq_nonneg _)
  have h1 : Real.sqrt (∑ h, Γ.ω h * lawDist (Γ.q h) (Γ.p h) ^ 2) ≤
      Real.sqrt (∑ h, Γ.ω h * (r h + lawDist (Γ.Q (Γ.support h)) (Γ.P (Γ.support h))) ^ 2) +
        Real.sqrt (∑ h, Γ.ω h * Γ.targetGap h ^ 2) :=
    functional_error_bound_minkowski Γ.ω Γ.ω_nonneg
      (fun h => r h + lawDist (Γ.Q (Γ.support h)) (Γ.P (Γ.support h))) Γ.targetGap
      (fun h => lawDist (Γ.q h) (Γ.p h)) (fun h => functional_error_bound_lawDist_nonneg _ _)
      (fun h => by
        show lawDist (Γ.q h) (Γ.p h) ≤
          (r h + lawDist (Γ.Q (Γ.support h)) (Γ.P (Γ.support h))) + Γ.targetGap h
        have t := functional_error_bound_lawDist_tri (Γ.q h) (Γ.Q (Γ.support h))
          (Γ.P (Γ.support h)) (Γ.p h)
        have c := functional_error_bound_lawDist_comm (Γ.P (Γ.support h)) (Γ.p h)
        have g := hr h
        unfold ComparableGroup.responseGap at g
        unfold ComparableGroup.targetGap
        linarith)
  have h2 : Real.sqrt (∑ h, Γ.ω h * (r h +
      lawDist (Γ.Q (Γ.support h)) (Γ.P (Γ.support h))) ^ 2) ≤
      Real.sqrt (∑ h, Γ.ω h * r h ^ 2) +
        Real.sqrt (∑ h, Γ.ω h * lawDist (Γ.Q (Γ.support h)) (Γ.P (Γ.support h)) ^ 2) :=
    functional_error_bound_minkowski Γ.ω Γ.ω_nonneg r (fun h => lawDist (Γ.Q (Γ.support h)) (Γ.P (Γ.support h)))
      (fun h => r h + lawDist (Γ.Q (Γ.support h)) (Γ.P (Γ.support h)))
      (fun h => add_nonneg ((functional_error_bound_lawDist_nonneg _ _).trans (hr h))
        (functional_error_bound_lawDist_nonneg _ _))
      (fun h => le_rfl)
  have h3 : Real.sqrt (∑ h, Γ.ω h * lawDist (Γ.Q (Γ.support h)) (Γ.P (Γ.support h)) ^ 2) ≤
      Real.sqrt (2 * Γ.c * Γ.risk) := Real.sqrt_le_sqrt (hcov.trans hnat)
  unfold ComparableGroup.rawDefect
  linarith

/-! ### Proposition 784. Summary bound by groups of the catalog -/

/-- A vector of zero sum has a squared Euclidean norm at most half of the squared sum of the
absolute values. -/
theorem summary_bound_sq_of_sum_zero {B : Type u} [Fintype B] (v : B → ℝ)
    (hsum : ∑ a, v a = 0) : ∑ a, v a ^ 2 ≤ (∑ a, |v a|) ^ 2 / 2 := by
  classical
  obtain ⟨S, hS⟩ : ∃ S, S = ∑ a, |v a| := ⟨_, rfl⟩
  have hmax : ∀ i, 2 * |v i| ≤ S := by
    intro i
    have h1 : |v i| + ∑ j ∈ univ.erase i, |v j| = S := by
      rw [hS]; exact add_sum_erase univ (fun j => |v j|) (mem_univ i)
    have h2 : v i + ∑ j ∈ univ.erase i, v j = 0 := by
      rw [add_sum_erase univ v (mem_univ i)]; exact hsum
    have h3 : |v i| ≤ ∑ j ∈ univ.erase i, |v j| := by
      have : v i = -∑ j ∈ univ.erase i, v j := by linarith
      rw [this, abs_neg]; exact abs_sum_le_sum_abs _ _
    linarith
  rw [← hS]
  calc ∑ a, v a ^ 2 = ∑ a, |v a| * |v a| := sum_congr rfl fun a _ => by rw [← sq, sq_abs]
    _ ≤ ∑ a, (S / 2) * |v a| := sum_le_sum fun a _ =>
        mul_le_mul_of_nonneg_right (by linarith [hmax a]) (abs_nonneg _)
    _ = S ^ 2 / 2 := by rw [← mul_sum, ← hS]; ring

/-- The squared distance of two dominated laws is at most the divergence. -/
theorem summary_bound_lawDist_sq {B : Type u} [Fintype B] {q p : B → ℝ}
    (hq : IsLaw q) (hp : IsLaw p) (hd : Dominated p q) :
    lawDist q p ^ 2 ≤ finiteKL p q := by
  have h := summary_bound_sq_of_sum_zero (fun a => q a - p a)
    (by rw [sum_sub_distrib, hq.total, hp.total]; ring)
  have hk := pinsker_of_dominated hp hq hd
  have hTV : totalVariation p q = (∑ a, |q a - p a|) / 2 := by
    unfold totalVariation
    congr 1
    exact sum_congr rfl fun a _ => abs_sub_comm _ _
  unfold lawDist euclidNorm
  rw [Real.sq_sqrt (sum_nonneg fun a _ => sq_nonneg _)]
  have e : (∑ a, |q a - p a|) ^ 2 / 2 = 2 * totalVariation p q ^ 2 := by rw [hTV]; ring
  linarith

/-- The squared distances of the supports are covered by the natural weights. -/
theorem summary_bound_cover (Γ : ComparableGroup.{u}) (f : Γ.Natural → ℝ)
    (hf : ∀ n, 0 ≤ f n) :
    ∑ h, Γ.ω h * f (Γ.support h) ≤ Γ.c * ∑ n, Γ.w n * f n := by
  calc ∑ h, Γ.ω h * f (Γ.support h)
      = ∑ n, ∑ h ∈ univ.filter (fun h => Γ.support h = n), Γ.ω h * f (Γ.support h) :=
        (sum_fiberwise univ Γ.support _).symm
    _ = ∑ n, (∑ h ∈ univ.filter (fun h => Γ.support h = n), Γ.ω h) * f n := by
        refine sum_congr rfl fun n _ => ?_
        rw [sum_mul]
        refine sum_congr rfl fun h hh => ?_
        rw [(mem_filter.1 hh).2]
    _ ≤ ∑ n, (Γ.c * Γ.w n) * f n :=
        sum_le_sum fun n _ => mul_le_mul_of_nonneg_right (Γ.cover n) (hf n)
    _ = Γ.c * ∑ n, Γ.w n * f n := by
        rw [mul_sum]; exact sum_congr rfl fun n _ => by ring

/-- The natural defect is at most the risk. -/
theorem summary_bound_naturalDefect_le (Γ : ComparableGroup.{u}) :
    Γ.naturalDefect ≤ Γ.risk :=
  sum_le_sum fun n _ => mul_le_mul_of_nonneg_left
    (summary_bound_lawDist_sq (Γ.law_Q n) (Γ.law_P n) (Γ.dominated n)) (Γ.w_nonneg n)

/-- The covered natural defect is at most twice the risk. -/
theorem summary_bound_natural_le (Γ : ComparableGroup.{u}) :
    Γ.c * Γ.naturalDefect ≤ 2 * Γ.c * Γ.risk := by
  have h0 : 0 ≤ Γ.naturalDefect := sum_nonneg fun n _ =>
    mul_nonneg (Γ.w_nonneg n) (sq_nonneg _)
  have h1 := summary_bound_naturalDefect_le Γ
  have hc := Γ.c_nonneg
  nlinarith

/-- The squared Euclidean norm as a sum of squares. -/
theorem summary_bound_norm_sq {ι : Type*} [Fintype ι] (x : EuclideanSpace ℝ ι) :
    ‖x‖ ^ 2 = ∑ i, x i ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)]
  simp [Real.norm_eq_abs, sq_abs]

/-- The partition function is positive. -/
theorem summary_bound_Z_pos {A : Type*} [Fintype A] [Nonempty A] (l : A → ℝ) :
    0 < ∑ β, Real.exp (l β) :=
  Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty

/-- The softmax probabilities are positive. -/
theorem summary_bound_softmax_pos {A : Type*} [Fintype A] [Nonempty A] (l : A → ℝ) (α : A) :
    0 < softmax l α :=
  div_pos (Real.exp_pos _) (summary_bound_Z_pos l)

/-- The softmax probabilities sum to one. -/
theorem summary_bound_sum_softmax {A : Type*} [Fintype A] [Nonempty A] (l : A → ℝ) :
    ∑ α, softmax l α = 1 := by
  unfold softmax
  rw [← Finset.sum_div]
  exact div_self (summary_bound_Z_pos l).ne'

/-- The logarithm of the softmax. -/
theorem summary_bound_log_softmax {A : Type*} [Fintype A] [Nonempty A] (l : A → ℝ) (α : A) :
    Real.log (softmax l α) = l α - Real.log (∑ β, Real.exp (l β)) := by
  unfold softmax
  rw [Real.log_div (Real.exp_pos _).ne' (summary_bound_Z_pos l).ne', Real.log_exp]

/-- The centered logarithms sum to zero. -/
theorem summary_bound_centeredLog_sum {A : Type*} [Fintype A] [Nonempty A] (p : A → ℝ) :
    ∑ α, centeredLog p α = 0 := by
  unfold centeredLog
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hc : (Fintype.card A : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have : (Fintype.card A : ℝ) * ((∑ β, Real.log (p β)) / Fintype.card A) = ∑ β, Real.log (p β) := by
    field_simp
  rw [this, sub_self]

/-- The softmax of the centered logarithms of a positive law is the law. -/
theorem summary_bound_softmax_centeredLog {A : Type*} [Fintype A] [Nonempty A] (p : A → ℝ)
    (hp : ∀ α, 0 < p α) (h1 : ∑ α, p α = 1) (α : A) : softmax (centeredLog p) α = p α := by
  have hE : ∀ β, Real.exp (centeredLog p β) =
      p β / Real.exp ((∑ γ, Real.log (p γ)) / Fintype.card A) := by
    intro β
    unfold centeredLog
    rw [Real.exp_sub, Real.exp_log (hp β)]
  unfold softmax
  simp_rw [hE]
  rw [← Finset.sum_div, h1]
  have := Real.exp_pos ((∑ γ, Real.log (p γ)) / Fintype.card A)
  field_simp

/-- The derivative of one exponential along a line. -/
theorem summary_bound_hasDerivAt_exp {A : Type*} (l v : A → ℝ) (α : A) (t : ℝ) :
    HasDerivAt (fun s => Real.exp (l α + s * v α)) (Real.exp (l α + t * v α) * v α) t := by
  have h : HasDerivAt (fun s : ℝ => l α + s * v α) (v α) t := by
    simpa using ((hasDerivAt_id' t).mul_const (v α)).const_add (l α)
  simpa using h.exp

/-- The derivative of the partition function along a line. -/
theorem summary_bound_hasDerivAt_Z {A : Type*} [Fintype A] (l v : A → ℝ) (t : ℝ) :
    HasDerivAt (fun s => ∑ β, Real.exp (l β + s * v β)) (∑ β, Real.exp (l β + t * v β) * v β) t :=
  HasDerivAt.sum (fun β _ => summary_bound_hasDerivAt_exp l v β t)

/-- The derivative of a softmax probability along a line. -/
theorem summary_bound_hasDerivAt_softmax {A : Type*} [Fintype A] [Nonempty A] (l v : A → ℝ) (α : A)
    (t : ℝ) :
    HasDerivAt (fun s => softmax (fun β => l β + s * v β) α)
      (softmax (fun β => l β + t * v β) α *
        (v α - ∑ β, softmax (fun γ => l γ + t * v γ) β * v β)) t := by
  have hZ := summary_bound_Z_pos (fun β => l β + t * v β)
  have h := (summary_bound_hasDerivAt_exp l v α t).div (summary_bound_hasDerivAt_Z l v t) hZ.ne'
  refine h.congr_deriv ?_
  have hs : ∑ β, softmax (fun γ => l γ + t * v γ) β * v β =
      (∑ β, Real.exp (l β + t * v β) * v β) / ∑ γ, Real.exp (l γ + t * v γ) := by
    unfold softmax
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl (fun β _ => by ring)
  rw [hs]
  unfold softmax
  field_simp
  ring

/-- The derivative of `log ∑ exp` along a line. -/
theorem summary_bound_hasDerivAt_lse {A : Type*} [Fintype A] [Nonempty A] (l v : A → ℝ) (t : ℝ) :
    HasDerivAt (fun s => Real.log (∑ β, Real.exp (l β + s * v β)))
      (∑ α, softmax (fun β => l β + t * v β) α * v α) t := by
  have hZ := summary_bound_Z_pos (fun β => l β + t * v β)
  refine ((summary_bound_hasDerivAt_Z l v t).log hZ.ne').congr_deriv ?_
  unfold softmax
  rw [Finset.sum_div]
  exact Finset.sum_congr rfl (fun β _ => by ring)

/-- The variance identity for a weight function. -/
theorem summary_bound_var_identity {A : Type*} [Fintype A] (q v : A → ℝ) :
    ∑ α, q α * (v α - ∑ β, q β * v β) * v α = ∑ α, q α * v α ^ 2 - (∑ α, q α * v α) ^ 2 := by
  obtain ⟨m, hm⟩ : ∃ m, m = ∑ β, q β * v β := ⟨_, rfl⟩
  rw [← hm]
  have e : ∀ α, q α * (v α - m) * v α = q α * v α ^ 2 - m * (q α * v α) := fun α => by ring
  simp_rw [e]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← hm]
  ring

/-- The derivative of the first derivative: the Hessian quadratic form. -/
theorem summary_bound_hasDerivAt_grad {A : Type*} [Fintype A] [Nonempty A] (l v : A → ℝ) (t : ℝ) :
    HasDerivAt (fun s => ∑ α, softmax (fun β => l β + s * v β) α * v α)
      (logsumexpHessian (fun β => l β + t * v β) v) t := by
  have h := HasDerivAt.sum (u := (Finset.univ : Finset A))
    (fun α _ => (summary_bound_hasDerivAt_softmax l v α t).mul_const (v α))
  refine h.congr_deriv ?_
  exact summary_bound_var_identity (fun α => softmax (fun β => l β + t * v β) α) v

/-- A function with nonnegative derivative on `[0,1]` is monotone there. -/
theorem summary_bound_monotoneOn (f f' : ℝ → ℝ) (hf : ∀ t, HasDerivAt f (f' t) t)
    (hnn : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ f' t) : MonotoneOn f (Set.Icc 0 1) := by
  refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
    (fun t _ => (hf t).continuousAt.continuousWithinAt)
    (fun t _ => (hf t).differentiableAt.differentiableWithinAt) (fun t ht => ?_)
  rw [(hf t).deriv]
  exact hnn t (interior_subset ht)

/-- Taylor's inequality for `log ∑ exp` along a line with a Hessian lower bound. -/
theorem summary_bound_lse_taylor_aux {A : Type*} [Fintype A] [Nonempty A] (μ : ℝ) (l v : A → ℝ)
    (hH : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      μ * ∑ α, v α ^ 2 ≤ logsumexpHessian (fun β => l β + t * v β) v) :
    μ / 2 * ∑ α, v α ^ 2 ≤ Real.log (∑ α, Real.exp (l α + v α)) -
      Real.log (∑ α, Real.exp (l α)) - ∑ α, softmax l α * v α := by
  have hk : MonotoneOn (fun s => (∑ α, softmax (fun β => l β + s * v β) α * v α) -
      μ * (∑ α, v α ^ 2) * s) (Set.Icc 0 1) := by
    refine summary_bound_monotoneOn _
      (fun s => logsumexpHessian (fun β => l β + s * v β) v - μ * ∑ α, v α ^ 2) (fun t => ?_)
      (fun t ht => ?_)
    · refine ((summary_bound_hasDerivAt_grad l v t).sub
        ((hasDerivAt_id' t).const_mul (μ * ∑ α, v α ^ 2))).congr_deriv ?_
      ring
    · have := hH t ht
      beta_reduce
      linarith
  have hψ : MonotoneOn (fun s => Real.log (∑ β, Real.exp (l β + s * v β)) -
      s * (∑ α, softmax (fun β => l β + 0 * v β) α * v α) -
      μ * (∑ α, v α ^ 2) * (s * s) / 2) (Set.Icc 0 1) := by
    refine summary_bound_monotoneOn _
      (fun s => (∑ α, softmax (fun β => l β + s * v β) α * v α) -
        (∑ α, softmax (fun β => l β + 0 * v β) α * v α) - μ * (∑ α, v α ^ 2) * s)
      (fun t => ?_) (fun t ht => ?_)
    · have h1 := (summary_bound_hasDerivAt_lse l v t).sub
        ((hasDerivAt_id' t).mul_const (∑ α, softmax (fun β => l β + 0 * v β) α * v α))
      have h2 := ((((hasDerivAt_id' t).mul (hasDerivAt_id' t))).const_mul
        (μ * ∑ α, v α ^ 2)).div_const 2
      refine (h1.sub h2).congr_deriv ?_
      ring
    · have h0 := hk (show (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 from ⟨le_refl _, zero_le_one⟩) ht ht.1
      beta_reduce at h0
      beta_reduce
      linarith
  have h01 := hψ (show (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 from ⟨le_refl _, zero_le_one⟩)
    (show (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 from ⟨zero_le_one, le_refl _⟩) zero_le_one
  beta_reduce at h01
  have eG : (∑ α, softmax (fun β => l β + 0 * v β) α * v α) = ∑ α, softmax l α * v α := by simp
  have e0 : Real.log (∑ β, Real.exp (l β + 0 * v β)) = Real.log (∑ α, Real.exp (l α)) := by simp
  have e1 : Real.log (∑ β, Real.exp (l β + 1 * v β)) = Real.log (∑ α, Real.exp (l α + v α)) := by
    simp
  rw [eG, e0, e1] at h01
  linarith

/-- Taylor's inequality for `log ∑ exp` between two centered logit tables. -/
theorem summary_bound_lse_taylor {A : Type*} [Fintype A] [Nonempty A] (μ : ℝ) (l l' : A → ℝ)
    (hv : ∑ α, (l' α - l α) = 0) (hH : HessianBound μ l l') :
    μ / 2 * ∑ α, (l' α - l α) ^ 2 ≤ Real.log (∑ α, Real.exp (l' α)) -
      Real.log (∑ α, Real.exp (l α)) - ∑ α, softmax l α * (l' α - l α) := by
  have h := summary_bound_lse_taylor_aux μ l (fun α => l' α - l α)
    (fun t ht => hH t ht (fun α => l' α - l α) hv)
  have e : ∀ α, l α + (l' α - l α) = l' α := fun α => by ring
  simpa only [e] using h

/-- The divergence from a law to a softmax in terms of `log ∑ exp`. -/
theorem summary_bound_kl_form {A : Type*} [Fintype A] [Nonempty A] (p l : A → ℝ)
    (h1 : ∑ α, p α = 1) :
    finiteKL p (softmax l) = ∑ α, p α * Real.log (p α) - ∑ α, p α * l α +
      Real.log (∑ α, Real.exp (l α)) := by
  rw [finiteKL_eq_log p (softmax l) (summary_bound_softmax_pos l)
    (by rw [h1, summary_bound_sum_softmax])]
  have e : ∀ α, p α * (Real.log (p α) - Real.log (softmax l α)) =
      p α * Real.log (p α) - p α * l α + p α * Real.log (∑ β, Real.exp (l β)) := by
    intro α
    rw [summary_bound_log_softmax]
    ring
  simp_rw [e]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, h1, one_mul]

/-- The divergence between two softmax laws is a Bregman divergence of `log ∑ exp`. -/
theorem summary_bound_kl_softmax {A : Type*} [Fintype A] [Nonempty A] (l₀ l : A → ℝ) :
    finiteKL (softmax l₀) (softmax l) = Real.log (∑ α, Real.exp (l α)) -
      Real.log (∑ α, Real.exp (l₀ α)) - ∑ α, softmax l₀ α * (l α - l₀ α) := by
  rw [summary_bound_kl_form _ _ (summary_bound_sum_softmax l₀)]
  have e : ∀ α, softmax l₀ α * Real.log (softmax l₀ α) =
      softmax l₀ α * l₀ α - softmax l₀ α * Real.log (∑ β, Real.exp (l₀ β)) := fun α => by
    rw [summary_bound_log_softmax]
    ring
  simp_rw [e, mul_sub]
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, summary_bound_sum_softmax]
  ring

/-- The quadratic lower bound of the divergence from a positive law. -/
theorem summary_bound_kl_lower {A : Type*} [Fintype A] [Nonempty A] (μ : ℝ) (p l : A → ℝ)
    (hp : ∀ α, 0 < p α) (h1 : ∑ α, p α = 1) (hl : ∑ α, l α = 0)
    (hH : HessianBound μ (centeredLog p) l) :
    μ / 2 * ∑ α, (l α - centeredLog p α) ^ 2 ≤ finiteKL p (softmax l) := by
  have hpf : softmax (centeredLog p) = p := funext (summary_bound_softmax_centeredLog p hp h1)
  have hv : ∑ α, (l α - centeredLog p α) = 0 := by
    rw [Finset.sum_sub_distrib, hl, summary_bound_centeredLog_sum, sub_zero]
  have h := summary_bound_lse_taylor μ (centeredLog p) l hv hH
  rw [← summary_bound_kl_softmax, hpf] at h
  exact h

/-- A centered matrix sends every vector to a centered vector. -/
theorem summary_bound_mulVec_centered {A F : Type*} [Fintype A] [Fintype F] (W : Matrix A F ℝ)
    (hW : ∀ f, ∑ α, W α f = 0) (y : F → ℝ) : ∑ α, W.mulVec y α = 0 := by
  calc ∑ α, W.mulVec y α = ∑ α, ∑ f, W α f * y f := rfl
    _ = ∑ f, ∑ α, W α f * y f := Finset.sum_comm
    _ = ∑ f, (∑ α, W α f) * y f := by
        refine Finset.sum_congr rfl (fun f _ => ?_)
        rw [Finset.sum_mul]
    _ = 0 := by simp [hW]

/-- The Frobenius norm of the zero matrix. -/
theorem summary_bound_frobNorm_zero {m n : Type*} [Fintype m] [Fintype n] :
    frobNorm (0 : Matrix m n ℝ) = 0 := by
  unfold frobNorm
  simp

/-- The square of the Frobenius norm is the sum of the squares of the entries. -/
theorem summary_bound_frobNorm_sq {m n : Type*} [Fintype m] [Fintype n] (M : Matrix m n ℝ) :
    frobNorm M ^ 2 = ∑ i, ∑ j, M i j ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-- The softmax Jacobian does not increase the Euclidean norm. -/
theorem summary_bound_jac_bound {A : Type*} [Fintype A] (q d : A → ℝ) (hq0 : ∀ α, 0 ≤ q α)
    (hq1 : ∑ α, q α = 1) : ∑ α, (q α * (d α - ∑ β, q β * d β)) ^ 2 ≤ ∑ α, d α ^ 2 := by
  obtain ⟨m, hm⟩ : ∃ m, m = ∑ β, q β * d β := ⟨_, rfl⟩
  rw [← hm]
  have hle : ∀ α, q α ≤ 1 := fun α => by
    calc q α ≤ ∑ γ, q γ := Finset.single_le_sum (fun γ _ => hq0 γ) (Finset.mem_univ α)
      _ = 1 := hq1
  have h1 : ∀ α, (q α * (d α - m)) ^ 2 ≤ q α * (d α - m) ^ 2 := fun α => by
    have h : q α * q α ≤ q α := mul_le_of_le_one_left (hq0 α) (hle α)
    calc (q α * (d α - m)) ^ 2 = (q α * q α) * (d α - m) ^ 2 := by ring
      _ ≤ q α * (d α - m) ^ 2 := mul_le_mul_of_nonneg_right h (sq_nonneg _)
  have h2 : ∑ α, q α * (d α - m) ^ 2 = ∑ α, q α * d α ^ 2 - m ^ 2 := by
    have e : ∀ α, q α * (d α - m) ^ 2 =
        q α * d α ^ 2 - 2 * m * (q α * d α) + m ^ 2 * q α := fun α => by ring
    simp_rw [e]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← hm,
      hq1]
    ring
  have h3 : ∑ α, q α * d α ^ 2 ≤ ∑ α, d α ^ 2 :=
    Finset.sum_le_sum (fun α _ => mul_le_of_le_one_left (sq_nonneg _) (hle α))
  calc ∑ α, (q α * (d α - m)) ^ 2 ≤ ∑ α, q α * (d α - m) ^ 2 :=
        Finset.sum_le_sum (fun α _ => h1 α)
    _ = ∑ α, q α * d α ^ 2 - m ^ 2 := h2
    _ ≤ ∑ α, d α ^ 2 := by nlinarith [sq_nonneg m]

/-- The softmax is nonexpansive for the Euclidean norm (along a direction). -/
theorem summary_bound_softmax_lipschitz_aux {A : Type*} [Fintype A] [Nonempty A] (l' d : A → ℝ) :
    ∑ α, (softmax (fun β => l' β + d β) α - softmax l' α) ^ 2 ≤ ∑ α, d α ^ 2 := by
  obtain ⟨u, hu⟩ : ∃ u : A → ℝ, ∀ α, u α = softmax (fun β => l' β + d β) α - softmax l' α :=
    ⟨_, fun _ => rfl⟩
  simp_rw [← hu]
  have hderiv : ∀ s : ℝ, HasDerivAt (fun s => ∑ α, u α * softmax (fun β => l' β + s * d β) α)
      (∑ α, u α * (softmax (fun β => l' β + s * d β) α *
        (d α - ∑ β, softmax (fun γ => l' γ + s * d γ) β * d β))) s :=
    fun s => HasDerivAt.sum (fun α _ => (summary_bound_hasDerivAt_softmax l' d α s).const_mul (u α))
  obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope
    (fun s => ∑ α, u α * softmax (fun β => l' β + s * d β) α)
    (fun s => ∑ α, u α * (softmax (fun β => l' β + s * d β) α *
        (d α - ∑ β, softmax (fun γ => l' γ + s * d γ) β * d β)))
    zero_lt_one (fun s _ => (hderiv s).continuousAt.continuousWithinAt) (fun s _ => hderiv s)
  have h1 : (∑ α, u α * softmax (fun β => l' β + 1 * d β) α) -
      (∑ α, u α * softmax (fun β => l' β + 0 * d β) α) = ∑ α, u α ^ 2 := by
    have e1 : (fun β => l' β + 1 * d β) = fun β => l' β + d β := funext fun β => by ring
    have e0 : (fun β => l' β + 0 * d β) = l' := funext fun β => by ring
    rw [e1, e0, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun α _ => ?_)
    have := hu α
    calc u α * softmax (fun β => l' β + d β) α - u α * softmax l' α
        = u α * (softmax (fun β => l' β + d β) α - softmax l' α) := by ring
      _ = u α ^ 2 := by rw [← this]; ring
  rw [h1, sub_zero, div_one] at hc
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u
    (fun α => softmax (fun β => l' β + c * d β) α *
      (d α - ∑ β, softmax (fun γ => l' γ + c * d γ) β * d β))
  have hjac := summary_bound_jac_bound (fun α => softmax (fun β => l' β + c * d β) α) d
    (fun α => (summary_bound_softmax_pos _ α).le) (summary_bound_sum_softmax _)
  beta_reduce at hCS hjac
  rw [hc] at hCS
  have hS0 : 0 ≤ ∑ α, u α ^ 2 := Finset.sum_nonneg (fun α _ => sq_nonneg _)
  have h3 : (∑ α, u α ^ 2) ^ 2 ≤ (∑ α, u α ^ 2) * ∑ α, d α ^ 2 :=
    hCS.trans (mul_le_mul_of_nonneg_left hjac hS0)
  rcases eq_or_lt_of_le hS0 with h0 | hpos
  · rw [← h0]
    exact Finset.sum_nonneg (fun α _ => sq_nonneg _)
  · refine le_of_mul_le_mul_left ?_ hpos
    calc (∑ α, u α ^ 2) * ∑ α, u α ^ 2 = (∑ α, u α ^ 2) ^ 2 := (sq _).symm
      _ ≤ (∑ α, u α ^ 2) * ∑ α, d α ^ 2 := h3

/-- The softmax is nonexpansive for the Euclidean norm. -/
theorem summary_bound_softmax_lipschitz {A : Type*} [Fintype A] [Nonempty A] (l l' : A → ℝ) :
    ∑ α, (softmax l α - softmax l' α) ^ 2 ≤ ∑ α, (l α - l' α) ^ 2 := by
  have h := summary_bound_softmax_lipschitz_aux l' (fun α => l α - l' α)
  have e : (fun β => l' β + (l β - l' β)) = l := funext fun β => by ring
  simpa only [e] using h

theorem summary_bound_split {F R K : Type*} [Fintype F] [DecidableEq F] [Fintype R] [Fintype K]
    (X : Matrix F R ℝ) (D : Matrix F K ℝ) :
    X * (pinv X * D) + (1 - X * pinv X) * D = D := by
  rw [Matrix.sub_mul, Matrix.one_mul, ← Matrix.mul_assoc]
  abel

theorem summary_bound_logits_sum (T : AffineTables.{u}) (y : T.Feature → ℝ) : ∑ α, T.logits y α = 0 := by
  unfold AffineTables.logits
  rw [Finset.sum_add_distrib, summary_bound_mulVec_centered _ T.W_centered, T.b_centered, add_zero]

/-- The entries of the table `W D`. -/
theorem summary_bound_WD_apply (T : AffineTables.{u}) (α : T.A) (h : T.Hist) :
    (T.W * T.D) α h =
      Real.sqrt (T.μ h) * (T.logits (T.aH h) α - T.logits (T.a (T.base h)) α) := by
  simp only [AffineTables.D, AffineTables.logits, Matrix.mul_apply, Matrix.of_apply,
    Matrix.mulVec, dotProduct]
  rw [add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun f _ => by ring)

/-- The response of the trials is bounded by the Frobenius norm of `W D`. -/
theorem summary_bound_Bact_le (T : AffineTables.{u}) : T.Bact ≤ frobNorm (T.W * T.D) ^ 2 := by
  rw [summary_bound_frobNorm_sq, Finset.sum_comm]
  unfold AffineTables.Bact
  refine Finset.sum_le_sum (fun h _ => ?_)
  have hμ := T.μ_nonneg h
  have e : ∀ α, ((T.W * T.D) α h) ^ 2 =
      T.μ h * (T.logits (T.aH h) α - T.logits (T.a (T.base h)) α) ^ 2 := by
    intro α
    rw [summary_bound_WD_apply, mul_pow, Real.sq_sqrt hμ]
  simp_rw [e]
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (summary_bound_softmax_lipschitz _ _) hμ

/-- The entries of the table `W H` for a reading without bias. -/
theorem summary_bound_WH_apply (T : AffineTables.{u}) (hb : T.b = 0) (α : T.A) (x : T.Row) :
    (T.W * T.H) α x = Real.sqrt (T.w x) * T.logits (T.a x) α := by
  have hb' : T.b α = 0 := by simp [hb]
  simp only [AffineTables.H, AffineTables.logits, Matrix.mul_apply, Matrix.of_apply,
    Matrix.mulVec, dotProduct, hb', add_zero]
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun f _ => by ring)

/-- The deviation of `W H` from the target table is bounded by the natural excess risk. -/
theorem summary_bound_frob_WH_sub_Lstar (T : AffineTables.{u}) (hb : T.b = 0)
    (hp : ∀ x α, 0 < T.p x α) (μ : ℝ) (hμ : 0 < μ)
    (hH : ∀ x, HessianBound μ (centeredLog (T.p x)) (T.logits (T.a x))) :
    frobNorm (T.W * T.H - T.Lstar) ≤ Real.sqrt (2 * T.LN / μ) := by
  unfold frobNorm
  apply Real.sqrt_le_sqrt
  rw [Finset.sum_comm]
  unfold AffineTables.LN
  rw [Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_le_sum (fun x _ => ?_)
  have hk := summary_bound_kl_lower μ (T.p x) (T.logits (T.a x)) (hp x) (T.p_sum x)
    (summary_bound_logits_sum T _) (hH x)
  have hw := T.w_pos x
  have hsq : ∀ α, ((T.W * T.H - T.Lstar) α x) ^ 2 =
      T.w x * (T.logits (T.a x) α - centeredLog (T.p x) α) ^ 2 := by
    intro α
    have hL : T.Lstar α x = Real.sqrt (T.w x) * centeredLog (T.p x) α := rfl
    rw [Matrix.sub_apply, summary_bound_WH_apply T hb, hL, ← mul_sub, mul_pow, Real.sq_sqrt hw.le]
  simp_rw [hsq]
  rw [← Finset.mul_sum]
  calc T.w x * ∑ α, (T.logits (T.a x) α - centeredLog (T.p x) α) ^ 2
      ≤ T.w x * (2 * finiteKL (T.p x) (softmax (T.logits (T.a x))) / μ) := by
        refine mul_le_mul_of_nonneg_left ?_ hw.le
        rw [le_div_iff₀ hμ]
        linarith
    _ = 2 * (T.w x * finiteKL (T.p x) (softmax (T.logits (T.a x)))) / μ := by ring

/-- The distance of a vector to itself is zero. -/
theorem summary_bound_lawDist_self {B : Type u} [Fintype B] (q : B → ℝ) : lawDist q q = 0 := by
  unfold lawDist euclidNorm
  simp

/-- The risk of a group is nonnegative. -/
theorem summary_bound_risk_nonneg (Γ : ComparableGroup.{u}) : 0 ≤ Γ.risk := by
  have h0 : 0 ≤ Γ.naturalDefect := sum_nonneg fun n _ =>
    mul_nonneg (Γ.w_nonneg n) (sq_nonneg _)
  exact h0.trans (summary_bound_naturalDefect_le Γ)

/-- The bound of Theorem 783 for a group whose independent targets are the natural targets. -/
theorem summary_bound_sqrt_le_covered (Γ : ComparableGroup.{u})
    (hp : ∀ h, Γ.p h = Γ.P (Γ.support h)) :
    Real.sqrt Γ.rawDefect ≤ Real.sqrt (2 * Γ.c * Γ.risk) +
      Real.sqrt (∑ h, Γ.ω h * Γ.responseGap h ^ 2) := by
  have h := functional_error_bound_item1 Γ Γ.responseGap (fun h => le_rfl)
  have h0 : ∑ h, Γ.ω h * Γ.targetGap h ^ 2 = 0 := sum_eq_zero fun h _ => by
    have : Γ.targetGap h = 0 := by
      unfold ComparableGroup.targetGap
      rw [hp h]
      exact summary_bound_lawDist_self _
    rw [this]
    ring
  rw [h0, Real.sqrt_zero, add_zero] at h
  exact h

/-- A bound of the sum of squares by `κ Y²` gives a bound of its root. -/
theorem summary_bound_sqrt_of_sq_le (κ Y S : ℝ) (hκ : 0 ≤ κ) (hY : 0 ≤ Y)
    (h : S ≤ κ * Y ^ 2) : Real.sqrt S ≤ Real.sqrt κ * Y := by
  calc Real.sqrt S ≤ Real.sqrt (κ * Y ^ 2) := Real.sqrt_le_sqrt h
    _ = Real.sqrt κ * Y := by rw [Real.sqrt_mul hκ, Real.sqrt_sq hY]

/-- The raw defect from the bound of the response gaps by the risk coefficient. -/
theorem summary_bound_raw_of (Γ : ComparableGroup.{u}) (hp : ∀ h, Γ.p h = Γ.P (Γ.support h))
    (μ : ℝ) (hμ : 0 < μ) (N : ℝ)
    (hr : Real.sqrt (∑ h, Γ.ω h * Γ.responseGap h ^ 2) ≤ Real.sqrt (2 * Γ.risk / μ) * N) :
    Γ.rawDefect ≤ (Real.sqrt (2 * Γ.c) + Real.sqrt (2 / μ) * N) ^ 2 * Γ.risk := by
  have h1 := summary_bound_sqrt_le_covered Γ hp
  have hrisk := summary_bound_risk_nonneg Γ
  have hc := Γ.c_nonneg
  have e1 : Real.sqrt (2 * Γ.c * Γ.risk) = Real.sqrt (2 * Γ.c) * Real.sqrt Γ.risk :=
    Real.sqrt_mul (by linarith) _
  have e2 : Real.sqrt (2 * Γ.risk / μ) = Real.sqrt (2 / μ) * Real.sqrt Γ.risk := by
    rw [← Real.sqrt_mul (div_nonneg (by norm_num) hμ.le)]
    congr 1
    ring
  rw [e2] at hr
  rw [e1] at h1
  have h2 : Real.sqrt Γ.rawDefect ≤
      (Real.sqrt (2 * Γ.c) + Real.sqrt (2 / μ) * N) * Real.sqrt Γ.risk := by
    nlinarith [h1, hr]
  have h3 := (Real.sqrt_le_iff.1 h2).2
  rw [mul_pow, Real.sq_sqrt hrisk] at h3
  exact h3

/-- Item 1 of Proposition 784. -/
theorem summary_bound_item1 (Γ : ComparableGroup.{u}) (h : Γ.NaturallyCovered) :
    Γ.rawDefect ≤ Γ.c * Γ.naturalDefect ∧ Γ.c * Γ.naturalDefect ≤ 2 * Γ.c * Γ.risk := by
  refine ⟨?_, summary_bound_natural_le Γ⟩
  have hcov := summary_bound_cover Γ (fun n => lawDist (Γ.Q n) (Γ.P n) ^ 2)
    (fun n => sq_nonneg _)
  refine le_trans (le_of_eq ?_) hcov
  unfold ComparableGroup.rawDefect
  refine sum_congr rfl fun k _ => ?_
  rw [(h k).1, (h k).2]

/-- The weighted sum of the squared response gaps of a contrastively covered group. -/
theorem summary_bound_contrast_sum (T : AffineTables.{u}) (c : ℝ) (hc : 0 ≤ c)
    (hcover : ∀ x, ∑ h ∈ univ.filter (fun h => T.base h = x), T.μ h ≤ c * T.w x) :
    ∑ h, (contrastGroup T c hc hcover).ω h * (contrastGroup T c hc hcover).responseGap h ^ 2 =
      T.Bact := by
  unfold AffineTables.Bact
  refine sum_congr rfl fun h _ => ?_
  show T.μ h * lawDist (softmax (T.logits (T.aH h))) (softmax (T.logits (T.a (T.base h)))) ^ 2 = _
  unfold lawDist euclidNorm
  rw [Real.sq_sqrt (sum_nonneg fun α _ => sq_nonneg _)]

/-- Item 2 of Proposition 784 for the coverage by the intraclass differences. -/
theorem summary_bound_contrast_2a (T : AffineTables.{u}) (c : ℝ) (hc : 0 ≤ c)
    (hcover : ∀ x, ∑ h ∈ univ.filter (fun h => T.base h = x), T.μ h ≤ c * T.w x)
    (μ : ℝ) (hμ : 0 < μ)
    (hcov : LinearMap.range T.D.mulVecLin ≤ LinearMap.range T.X.mulVecLin)
    (hH : ∀ x, HessianBound μ (T.logits (T.mean x)) (T.logits (T.a x))) :
    Real.sqrt (∑ h, (contrastGroup T c hc hcover).ω h *
        (contrastGroup T c hc hcover).responseGap h ^ 2) ≤
      Real.sqrt (2 * (contrastGroup T c hc hcover).risk / μ) * opNorm (pinv T.X * T.D) ∧
    (contrastGroup T c hc hcover).rawDefect ≤
      (Real.sqrt (2 * c) + Real.sqrt (2 / μ) * opNorm (pinv T.X * T.D)) ^ 2 *
        (contrastGroup T c hc hcover).risk := by
  obtain ⟨-, -, h3, -⟩ := natural_contrast_coverage T
  have h4 := h3 hcov μ hμ hH
  have hB := h4.1.trans h4.2
  have hsum := summary_bound_contrast_sum T c hc hcover
  have hrisk : (contrastGroup T c hc hcover).risk = T.LN := rfl
  have h0 : 0 ≤ T.LN := summary_bound_risk_nonneg (contrastGroup T c hc hcover)
  have hr : Real.sqrt (∑ h, (contrastGroup T c hc hcover).ω h *
        (contrastGroup T c hc hcover).responseGap h ^ 2) ≤
      Real.sqrt (2 * (contrastGroup T c hc hcover).risk / μ) * opNorm (pinv T.X * T.D) := by
    rw [hsum, hrisk]
    refine Real.sqrt_le_iff.2 ⟨mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _), ?_⟩
    rw [mul_pow, Real.sq_sqrt (div_nonneg (by linarith) hμ.le)]
    exact hB.trans (le_of_eq (by ring))
  exact ⟨hr, summary_bound_raw_of _ (fun _ => rfl) μ hμ _ hr⟩

/-- The decomposition of the response and its bound by the natural excess risk (the proof of
Theorem 525 does not use the unit coordinate for these two items). -/
theorem summary_bound_mixed_bound (T : AffineTables.{u}) (hb : T.b = 0)
    (hp : ∀ x α, 0 < T.p x α) (μ : ℝ) (hμ : 0 < μ)
    (hH : ∀ x, HessianBound μ (centeredLog (T.p x)) (T.logits (T.a x))) :
    Real.sqrt T.Bact ≤ Real.sqrt (2 * T.LN / μ) * opNorm (pinv T.H * T.D) +
      frobNorm (T.Lstar * (pinv T.H * T.D) + T.W * ((1 - T.H * pinv T.H) * T.D)) := by
  have hWD1 : T.W * T.D = (T.W * T.H - T.Lstar) * (pinv T.H * T.D) +
      T.Lstar * (pinv T.H * T.D) + T.W * ((1 - T.H * pinv T.H) * T.D) := by
    have hs := Matrix.sub_mul (T.W * T.H) T.Lstar (pinv T.H * T.D)
    calc T.W * T.D = T.W * (T.H * (pinv T.H * T.D) + (1 - T.H * pinv T.H) * T.D) := by
          rw [summary_bound_split T.H T.D]
      _ = _ := by
          rw [Matrix.mul_add, ← Matrix.mul_assoc T.W T.H (pinv T.H * T.D), hs]
          abel
  have hop : 0 ≤ opNorm (pinv T.H * T.D) := norm_nonneg _
  have h1 : Real.sqrt T.Bact ≤ frobNorm (T.W * T.D) := by
    calc Real.sqrt T.Bact ≤ Real.sqrt (frobNorm (T.W * T.D) ^ 2) :=
          Real.sqrt_le_sqrt (summary_bound_Bact_le T)
      _ = frobNorm (T.W * T.D) := Real.sqrt_sq (frobNorm_nonneg _)
  rw [hWD1, add_assoc] at h1
  have h2 := frobNorm_add_le ((T.W * T.H - T.Lstar) * (pinv T.H * T.D))
    (T.Lstar * (pinv T.H * T.D) + T.W * ((1 - T.H * pinv T.H) * T.D))
  have h3 := frobNorm_mul_le (T.W * T.H - T.Lstar) (pinv T.H * T.D)
  have h4 := mul_le_mul_of_nonneg_right (summary_bound_frob_WH_sub_Lstar T hb hp μ hμ hH) hop
  linarith

/-- Item 2 of Proposition 784 for the coverage by the whole natural table. -/
theorem summary_bound_contrast_2b (T : AffineTables.{u}) (c : ℝ) (hc : 0 ≤ c)
    (hcover : ∀ x, ∑ h ∈ univ.filter (fun h => T.base h = x), T.μ h ≤ c * T.w x)
    (μ : ℝ) (hμ : 0 < μ) (hb : T.b = 0) (hp : ∀ x α, 0 < T.p x α)
    (hH : ∀ x, HessianBound μ (centeredLog (T.p x)) (T.logits (T.a x))) :
    Real.sqrt (∑ h, (contrastGroup T c hc hcover).ω h *
        (contrastGroup T c hc hcover).responseGap h ^ 2) ≤
      Real.sqrt (2 * (contrastGroup T c hc hcover).risk / μ) * opNorm (pinv T.H * T.D) +
        frobNorm (T.Lstar * (pinv T.H * T.D) + T.W * ((1 - T.H * pinv T.H) * T.D)) ∧
    (T.Lstar * (pinv T.H * T.D) + T.W * ((1 - T.H * pinv T.H) * T.D) = 0 →
      (contrastGroup T c hc hcover).rawDefect ≤
        (Real.sqrt (2 * c) + Real.sqrt (2 / μ) * opNorm (pinv T.H * T.D)) ^ 2 *
          (contrastGroup T c hc hcover).risk) := by
  have hb' := summary_bound_mixed_bound T hb hp μ hμ hH
  have hsum := summary_bound_contrast_sum T c hc hcover
  have hrisk : (contrastGroup T c hc hcover).risk = T.LN := rfl
  have hmain : Real.sqrt (∑ h, (contrastGroup T c hc hcover).ω h *
        (contrastGroup T c hc hcover).responseGap h ^ 2) ≤
      Real.sqrt (2 * (contrastGroup T c hc hcover).risk / μ) * opNorm (pinv T.H * T.D) +
        frobNorm (T.Lstar * (pinv T.H * T.D) + T.W * ((1 - T.H * pinv T.H) * T.D)) := by
    rw [hsum, hrisk]
    exact hb'
  refine ⟨hmain, fun hz => ?_⟩
  rw [hz, summary_bound_frobNorm_zero, add_zero] at hmain
  exact summary_bound_raw_of _ (fun _ => rfl) μ hμ _ hmain

/-- The squared response gaps of the comparisons of a trial with its donor, as a sum over trials. -/
theorem summary_bound_resp_sum {X : Type u} [Fintype X] [DecidableEq X] {C : Type u} [Fintype C]
    {V : Type v} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {A : Type u} [Fintype A]
    {T : JointState X C V (EuclideanSpace ℝ A)} {I : Type u} [Fintype I] {weight : I → ℝ}
    {donor : I → X} (M : ResponseComparisons T I weight donor) :
    ∑ k, M.group.ω k * M.group.responseGap k ^ 2 =
      ∑ h, weight h * T.ctxNorm (M.act h - T.Y (donor h)) ^ 2 := by
  have e1 : ∀ (h : I) (c : C), lawDist (fun a => M.act h c a) (fun a => T.Y (donor h) c a) ^ 2 =
      ‖M.act h c - T.Y (donor h) c‖ ^ 2 := by
    intro h c
    rw [summary_bound_norm_sq]
    unfold lawDist euclidNorm
    rw [Real.sq_sqrt (sum_nonneg fun a _ => sq_nonneg _)]
    exact sum_congr rfl fun a _ => rfl
  show ∑ k : I × C, (weight k.1 * T.ν k.2) *
    lawDist (fun a => M.act k.1 k.2 a) (fun a => T.Y (donor k.1) k.2 a) ^ 2 = _
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun h _ => ?_
  have hc : T.ctxNorm (M.act h - T.Y (donor h)) ^ 2 =
      ∑ c, T.ν c * ‖M.act h c - T.Y (donor h) c‖ ^ 2 :=
    Real.sq_sqrt (sum_nonneg fun c _ => mul_nonneg (T.ν_pos c).le (sq_nonneg _))
  rw [hc, mul_sum]
  refine sum_congr rfl fun c _ => ?_
  rw [e1]
  ring

/-- The squared response gaps of the pairs of recipients and donors. -/
theorem summary_bound_pair_sum {X : Type u} [Fintype X] [DecidableEq X] {C : Type u} [Fintype C]
    {V : Type v} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {A : Type u} [Fintype A]
    (T : JointState X C V (EuclideanSpace ℝ A)) (lam : X → X → ℝ)
    (M : ResponseComparisons T (X × X) (fun k => lam k.1 k.2) Prod.snd)
    (hact : ∀ k : X × X, M.act k = T.G (T.J k.2) (T.R k.1)) :
    ∑ k, M.group.ω k * M.group.responseGap k ^ 2 =
      ∑ x, ∑ y, lam x y * T.ctxNorm (T.G (T.J y) (T.R x) - T.G (T.J y) (T.R y)) ^ 2 := by
  rw [summary_bound_resp_sum M, Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  rw [hact (x, y)]
  rfl

/-- Item 3 of Proposition 784 for a group with a price. -/
theorem summary_bound_price (G : PriceGroup.{u, v}) :
    Real.sqrt G.M.group.rawDefect ≤ Real.sqrt (2 * G.M.c * G.M.group.risk) + G.priceTerm := by
  have h1 : Real.sqrt G.M.group.rawDefect ≤ Real.sqrt (2 * G.M.c * G.M.group.risk) +
      Real.sqrt (∑ k, G.M.group.ω k * G.M.group.responseGap k ^ 2) :=
    summary_bound_sqrt_le_covered G.M.group (fun _ => rfl)
  have hlam : ∀ x y, 0 ≤ G.lam x y := fun x y => G.M.weight_nonneg (x, y)
  have hsum := summary_bound_pair_sum G.T.toJointState G.lam G.M G.act_eq
  have hsb := (spectral_budget G.T G.lam hlam).2 G.pairwise
  have hgap := (joint_economic_gap G.T).2.2.2
  have hB0 : 0 ≤ G.T.B := mul_nonneg G.T.LR_nonneg (Real.sqrt_nonneg _)
  have hκ : 0 ≤ spectralConstant G.T.H G.lam := norm_nonneg _
  have h2 : Real.sqrt (∑ k, G.M.group.ω k * G.M.group.responseGap k ^ 2) ≤
      Real.sqrt (spectralConstant G.T.H G.lam) * ((G.T.cost - G.T.a) / (1 - G.T.H.α)) := by
    rw [hsum]
    exact summary_bound_sqrt_of_sq_le _ _ _ hκ (hB0.trans hgap) (hsb.1.trans hsb.2)
  have e : G.priceTerm = Real.sqrt (spectralConstant G.T.H G.lam) *
      ((G.T.cost - G.T.a) / (1 - G.T.H.α)) := by
    unfold PriceGroup.priceTerm
    ring
  rw [e]
  linarith

/-- The first estimate of the terms of a mosaic. -/
theorem summary_bound_mosaic_i {X : Type u} [Fintype X] [DecidableEq X] {Block : Type u}
    [Fintype Block] {V : Block → Type v} [∀ e, NormedAddCommGroup (V e)]
    [∀ e, InnerProductSpace ℝ (V e)] {C : Type u} [Fintype C] {A₀ : Type u} [Fintype A₀]
    (T : JointPrice X C (PiLp 2 V) (EuclideanSpace ℝ A₀)) (A : Assembly X Block)
    (M : ResponseComparisons T.toJointState A.Idx A.weight A.donor)
    (Jh : A.Idx → PiLp 2 V) (hact : ∀ h, M.act h = T.G (Jh h) (A.residual T.toJointState h))
    (hLR : ∀ h, T.ctxNorm (T.G (T.J (A.donor h)) (A.residual T.toJointState h) -
      T.Y (A.donor h)) ≤ T.LR * ‖A.residual T.toJointState h - T.R (A.donor h)‖) :
    Real.sqrt M.group.rawDefect ≤ Real.sqrt (2 * M.c * M.group.risk) +
      Real.sqrt (∑ h, A.weight h * T.ctxNorm (T.G (Jh h) (A.residual T.toJointState h) -
        T.G (T.J (A.donor h)) (A.residual T.toJointState h)) ^ 2) +
      Real.sqrt (A.spectralConstant T.H) * T.B := by
  have h1 : Real.sqrt M.group.rawDefect ≤ Real.sqrt (2 * M.c * M.group.risk) +
      Real.sqrt (∑ k, M.group.ω k * M.group.responseGap k ^ 2) :=
    summary_bound_sqrt_le_covered M.group (fun _ => rfl)
  have hs : ∑ k, M.group.ω k * M.group.responseGap k ^ 2 =
      ∑ h, A.weight h * T.ctxNorm (T.G (Jh h) (A.residual T.toJointState h) -
        T.Y (A.donor h)) ^ 2 := by
    rw [summary_bound_resp_sum M]
    exact sum_congr rfl fun h _ => by rw [hact h]
  have h2 := (assembly_from_donors T A).2 Jh hLR
  rw [hs] at h1
  linarith

/-- The second estimate of the terms of a mosaic. -/
theorem summary_bound_mosaic_ii {X : Type u} [Fintype X] [DecidableEq X] {Block : Type u}
    [Fintype Block] {V : Block → Type v} [∀ e, NormedAddCommGroup (V e)]
    [∀ e, InnerProductSpace ℝ (V e)] {C : Type u} [Fintype C] {A₀ : Type u} [Fintype A₀]
    (T : JointPrice X C (PiLp 2 V) (EuclideanSpace ℝ A₀)) (A : Assembly X Block)
    (M : ResponseComparisons T.toJointState A.Idx A.weight A.donor)
    (src : A.Idx → Block → X) (j : A.Idx → ℝ)
    (hact : ∀ h, M.act h = T.G (mosaicRecord A src T.toJointState h)
      (A.residual T.toJointState h))
    (hcon : MosaicContract A src T.toJointState T.LJ T.LR j) :
    Real.sqrt M.group.rawDefect ≤ Real.sqrt (2 * M.c * M.group.risk) +
      T.LJ * recordDeviation A src T.toJointState +
      Real.sqrt (A.spectralConstant T.H) * ((T.cost - T.a) / (1 - T.H.α)) +
      Real.sqrt (∑ h, A.weight h * j h ^ 2) := by
  have h1 : Real.sqrt M.group.rawDefect ≤ Real.sqrt (2 * M.c * M.group.risk) +
      Real.sqrt (∑ k, M.group.ω k * M.group.responseGap k ^ 2) :=
    summary_bound_sqrt_le_covered M.group (fun _ => rfl)
  have hs : ∑ k, M.group.ω k * M.group.responseGap k ^ 2 =
      ∑ h, A.weight h * mosaicDeviation A src T.toJointState h ^ 2 := by
    rw [summary_bound_resp_sum M]
    refine sum_congr rfl fun h _ => ?_
    have e : T.ctxNorm (M.act h - T.Y (A.donor h)) = mosaicDeviation A src T.toJointState h := by
      unfold mosaicDeviation
      rw [hact h]
    rw [e]
  have h2 := mosaic_estimate_cost A src T j hcon
  rw [hs] at h1
  linarith

/-- A joint state carries a price: the pairwise bounds hold with some finite constants. -/
theorem summary_bound_exists_price {X : Type u} [Fintype X] {C : Type u} [Fintype C]
    {V : Type v} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {W : Type w} [NormedAddCommGroup W] [InnerProductSpace ℝ W] (T : JointState X C V W) :
    ∃ P : JointPrice X C V W, P.toJointState = T := by
  have hnn : ∀ g : C → W, 0 ≤ T.ctxNorm g := fun g => Real.sqrt_nonneg _
  have h0 : T.ctxNorm 0 = 0 := by simp [JointState.ctxNorm]
  obtain ⟨LJ, hLJ0, hLJ⟩ : ∃ LJ : ℝ, 0 ≤ LJ ∧
      ∀ x, T.ctxNorm (T.Y x - T.Yneg x) ≤ LJ * ‖T.J x‖ := by
    have hs : 0 ≤ ∑ x, T.ctxNorm (T.Y x - T.Yneg x) / ‖T.J x‖ :=
      sum_nonneg fun x _ => div_nonneg (hnn _) (norm_nonneg _)
    refine ⟨_, hs, fun x => ?_⟩
    by_cases hJ : T.J x = 0
    · have : T.Y x - T.Yneg x = 0 := by
        unfold JointState.Y JointState.Yneg
        rw [hJ, sub_self]
      rw [this, h0]
      exact mul_nonneg hs (norm_nonneg _)
    · have hpos : 0 < ‖T.J x‖ := norm_pos_iff.2 hJ
      have h1 := single_le_sum
        (f := fun x => T.ctxNorm (T.Y x - T.Yneg x) / ‖T.J x‖)
        (fun i _ => div_nonneg (hnn _) (norm_nonneg _)) (mem_univ x)
      exact (div_le_iff₀ hpos).1 h1
  obtain ⟨LR, hLR0, hLR⟩ : ∃ LR : ℝ, 0 ≤ LR ∧
      ∀ x y, T.ctxNorm (T.Yneg x - T.Yneg y) ≤ LR * ‖T.R x - T.R y‖ := by
    have hs : 0 ≤ ∑ x, ∑ y, T.ctxNorm (T.Yneg x - T.Yneg y) / ‖T.R x - T.R y‖ :=
      sum_nonneg fun x _ => sum_nonneg fun y _ => div_nonneg (hnn _) (norm_nonneg _)
    refine ⟨_, hs, fun x y => ?_⟩
    by_cases hR : T.R x = T.R y
    · have : T.Yneg x - T.Yneg y = 0 := by
        unfold JointState.Yneg
        rw [hR, sub_self]
      rw [this, h0]
      exact mul_nonneg hs (norm_nonneg _)
    · have hpos : 0 < ‖T.R x - T.R y‖ := norm_pos_iff.2 (sub_ne_zero.2 hR)
      have h1 := single_le_sum
        (f := fun y => T.ctxNorm (T.Yneg x - T.Yneg y) / ‖T.R x - T.R y‖)
        (fun i _ => div_nonneg (hnn _) (norm_nonneg _)) (mem_univ y)
      have h2 := single_le_sum
        (f := fun x => ∑ y, T.ctxNorm (T.Yneg x - T.Yneg y) / ‖T.R x - T.R y‖)
        (fun i _ => sum_nonneg fun y _ => div_nonneg (hnn _) (norm_nonneg _)) (mem_univ x)
      exact (div_le_iff₀ hpos).1 (h1.trans h2)
  exact ⟨{ toJointState := T, LJ := LJ, LR := LR, LJ_nonneg := hLJ0, LR_nonneg := hLR0,
           read_bound := hLJ, residual_bound := hLR }, rfl⟩

/-- Item 3 of Proposition 784 without neutral deletion. -/
theorem summary_bound_neutral {X : Type u} [Fintype X] [DecidableEq X] {C : Type u} [Fintype C]
    {V : Type v} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {A : Type u} [Fintype A]
    (T : JointState X C V (EuclideanSpace ℝ A)) (LJ LR : ℝ) (hJ : 0 ≤ LJ) (hR : 0 ≤ LR)
    (hread : ∀ x t, T.ctxNorm (T.G (T.J x) (T.R x) - T.G (T.J t) (T.R x)) ≤
      LJ * ‖T.J x - T.J t‖)
    (hres : ∀ t x x', T.ctxNorm (T.G (T.J t) (T.R x) - T.G (T.J t) (T.R x')) ≤
      LR * ‖T.R x - T.R x'‖)
    (lam : X → X → ℝ) (M : ResponseComparisons T (X × X) (fun k => lam k.1 k.2) Prod.snd)
    (hact : ∀ k : X × X, M.act k = T.G (T.J k.2) (T.R k.1)) :
    Real.sqrt M.group.rawDefect ≤ Real.sqrt (2 * M.c * M.group.risk) +
      Real.sqrt (spectralConstant T.H lam) * ((Real.sqrt 2 * (LJ * rowNorm T.μ T.J) +
        LR * rowNorm T.μ T.R - T.a) / (1 - T.H.α)) := by
  have hlam : ∀ x y, 0 ≤ lam x y := fun x y => M.weight_nonneg (x, y)
  obtain ⟨-, hBY2⟩ := budget_without_neutral_deletion T LJ LR hJ hR hread hres
  have hsum := summary_bound_pair_sum T lam M hact
  have h1 : Real.sqrt M.group.rawDefect ≤ Real.sqrt (2 * M.c * M.group.risk) +
      Real.sqrt (∑ k, M.group.ω k * M.group.responseGap k ^ 2) :=
    summary_bound_sqrt_le_covered M.group (fun _ => rfl)
  rw [hsum] at h1
  obtain ⟨P, rfl⟩ := summary_bound_exists_price T
  have hq : ∑ x, ∑ y, lam x y * ‖P.R x - P.R y‖ ^ 2 ≤
      spectralConstant P.H lam * rowNorm P.μ P.R ^ 2 := (spectral_budget P lam hlam).1
  have hS : ∑ x, ∑ y, lam x y * P.ctxNorm (P.G (P.J y) (P.R x) - P.G (P.J y) (P.R y)) ^ 2 ≤
      spectralConstant P.H lam * (LR * rowNorm P.μ P.R) ^ 2 := by
    calc ∑ x, ∑ y, lam x y * P.ctxNorm (P.G (P.J y) (P.R x) - P.G (P.J y) (P.R y)) ^ 2
        ≤ ∑ x, ∑ y, LR ^ 2 * (lam x y * ‖P.R x - P.R y‖ ^ 2) := by
          refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
          have h := pow_le_pow_left₀ (Real.sqrt_nonneg _) (hres y x y) 2
          rw [mul_pow] at h
          calc lam x y * P.ctxNorm (P.G (P.J y) (P.R x) - P.G (P.J y) (P.R y)) ^ 2
              ≤ lam x y * (LR ^ 2 * ‖P.R x - P.R y‖ ^ 2) :=
                mul_le_mul_of_nonneg_left h (hlam x y)
            _ = LR ^ 2 * (lam x y * ‖P.R x - P.R y‖ ^ 2) := by ring
      _ = LR ^ 2 * ∑ x, ∑ y, lam x y * ‖P.R x - P.R y‖ ^ 2 := by
          simp only [mul_sum]
      _ ≤ LR ^ 2 * (spectralConstant P.H lam * rowNorm P.μ P.R ^ 2) :=
          mul_le_mul_of_nonneg_left hq (sq_nonneg _)
      _ = spectralConstant P.H lam * (LR * rowNorm P.μ P.R) ^ 2 := by ring
  have hB0 : 0 ≤ LR * rowNorm P.μ P.R := mul_nonneg hR (Real.sqrt_nonneg _)
  have hκ : 0 ≤ spectralConstant P.H lam := norm_nonneg _
  have h2 := summary_bound_sqrt_of_sq_le _ _ _ hκ (hB0.trans hBY2)
    (hS.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hB0 hBY2 2) hκ))
  linarith

/-- The triangle inequality with one intermediate point. -/
theorem summary_bound_tri3 {E : Type*} [SeminormedAddCommGroup E] (p0 p1 p2 : E) :
    ‖p0 - p2‖ ≤ ‖p0 - p1‖ + ‖p1 - p2‖ := by
  have h := dist_triangle p0 p1 p2
  simpa only [dist_eq_norm] using h

/-- The triangle inequality with two intermediate points. -/
theorem summary_bound_tri4 {E : Type*} [SeminormedAddCommGroup E] (p0 p1 p2 p3 : E) :
    ‖p0 - p3‖ ≤ ‖p0 - p1‖ + ‖p1 - p2‖ + ‖p2 - p3‖ := by
  have h := dist_triangle4 p0 p1 p2 p3
  simpa only [dist_eq_norm] using h

/-- The triangle inequality with three intermediate points. -/
theorem summary_bound_tri5 {E : Type*} [SeminormedAddCommGroup E] (p0 p1 p2 p3 p4 : E) :
    ‖p0 - p4‖ ≤ ‖p0 - p1‖ + ‖p1 - p2‖ + ‖p2 - p3‖ + ‖p3 - p4‖ := by
  have h1 := dist_triangle4 p0 p1 p2 p3
  have h2 := dist_triangle p0 p3 p4
  simp only [dist_eq_norm] at h1 h2
  linarith

/-- The divergence of a row of the sample is nonnegative and bounds the squared distance. -/
theorem summary_bound_phys_kl (G : PhysicalGroup.{u, v}) (x : G.X) (c : G.Ctx) :
    lawDist (fun o => G.F (G.a x) (G.r x) (c, o)) (G.P (G.cls x) c) ^ 2 ≤
      finiteKL (G.P (G.cls x) c) (fun o => G.F (G.a x) (G.r x) (c, o)) :=
  summary_bound_lawDist_sq (G.Q_law x c) (G.P_law _ _) (G.dominated x c)

/-- The expected risk on the sample is nonnegative. -/
theorem summary_bound_phys_sampleRisk_nonneg (G : PhysicalGroup.{u, v}) : 0 ≤ G.sampleRisk :=
  sum_nonneg fun x _ => sum_nonneg fun c _ =>
    mul_nonneg (G.wmin_pos.le.trans (G.w_ge x c))
      (le_trans (sq_nonneg _) (summary_bound_phys_kl G x c))

/-- The distance of the response of a natural row from the signature of its class. -/
theorem summary_bound_phys_sig (G : PhysicalGroup.{u, v}) (x : G.X) :
    ‖G.F (G.a x) (G.r x) - G.signature (G.cls x)‖ ≤ G.B₀ * Real.sqrt G.sampleRisk := by
  have hsq : ‖G.F (G.a x) (G.r x) - G.signature (G.cls x)‖ ^ 2 =
      ∑ c, lawDist (fun o => G.F (G.a x) (G.r x) (c, o)) (G.P (G.cls x) c) ^ 2 := by
    rw [summary_bound_norm_sq, Fintype.sum_prod_type]
    refine sum_congr rfl fun c _ => ?_
    unfold lawDist euclidNorm
    rw [Real.sq_sqrt (sum_nonneg fun o _ => sq_nonneg _)]
    exact sum_congr rfl fun o _ => rfl
  have hKL0 : ∀ x' c, 0 ≤ finiteKL (G.P (G.cls x') c) (fun o => G.F (G.a x') (G.r x') (c, o)) :=
    fun x' c => le_trans (sq_nonneg _) (summary_bound_phys_kl G x' c)
  have hs0 := summary_bound_phys_sampleRisk_nonneg G
  have h1 : ‖G.F (G.a x) (G.r x) - G.signature (G.cls x)‖ ^ 2 ≤
      ∑ c, finiteKL (G.P (G.cls x) c) (fun o => G.F (G.a x) (G.r x) (c, o)) := by
    rw [hsq]
    exact sum_le_sum fun c _ => summary_bound_phys_kl G x c
  have h2 : G.wmin * ∑ c, finiteKL (G.P (G.cls x) c) (fun o => G.F (G.a x) (G.r x) (c, o)) ≤
      ∑ c, G.w x c * finiteKL (G.P (G.cls x) c) (fun o => G.F (G.a x) (G.r x) (c, o)) := by
    rw [mul_sum]
    exact sum_le_sum fun c _ => mul_le_mul_of_nonneg_right (G.w_ge x c) (hKL0 x c)
  have h3 : ∑ c, G.w x c * finiteKL (G.P (G.cls x) c) (fun o => G.F (G.a x) (G.r x) (c, o)) ≤
      G.sampleRisk :=
    single_le_sum (f := fun x' => ∑ c, G.w x' c *
        finiteKL (G.P (G.cls x') c) (fun o => G.F (G.a x') (G.r x') (c, o)))
      (fun x' _ => sum_nonneg fun c _ =>
        mul_nonneg (G.wmin_pos.le.trans (G.w_ge x' c)) (hKL0 x' c))
      (mem_univ x)
  have h4 : G.wmin * ‖G.F (G.a x) (G.r x) - G.signature (G.cls x)‖ ^ 2 ≤ G.sampleRisk :=
    le_trans (mul_le_mul_of_nonneg_left h1 G.wmin_pos.le) (h2.trans h3)
  have hmain : ‖G.F (G.a x) (G.r x) - G.signature (G.cls x)‖ ^ 2 ≤ G.B₀ ^ 2 * G.sampleRisk := by
    by_cases hC : Nonempty G.Ctx
    · have hk : (1 : ℝ) ≤ (G.k : ℝ) := by
        have h0 : 0 < Fintype.card G.Ctx := Fintype.card_pos
        exact_mod_cast h0.trans_le G.card_le
      have hB : G.B₀ ^ 2 = 2 * (G.k : ℝ) / G.wmin := by
        unfold PhysicalGroup.B₀
        exact Real.sq_sqrt (div_nonneg (by positivity) G.wmin_pos.le)
      rw [hB, div_mul_eq_mul_div, le_div_iff₀ G.wmin_pos]
      nlinarith [h4, hs0, mul_nonneg (sub_nonneg.2 hk) hs0]
    · haveI : IsEmpty G.Ctx := not_nonempty_iff.1 hC
      rw [hsq, Finset.univ_eq_empty, Finset.sum_empty]
      exact mul_nonneg (sq_nonneg _) hs0
  have hB0 : 0 ≤ G.B₀ := Real.sqrt_nonneg _
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hB0 (Real.sqrt_nonneg _))).1 ?_
  rw [mul_pow, Real.sq_sqrt hs0]
  exact hmain

/-- Remark 728, first estimate: the formed groups of one class are close. -/
theorem summary_bound_phys_radius (G : PhysicalGroup.{u, v}) (x x' : G.X)
    (hxx : G.allowed x x') (hc : G.cls x = G.cls x') : ‖G.a x - G.a x'‖ ≤ G.groupRadius := by
  have hs := G.separation x x' hxx
  have h1 := summary_bound_phys_sig G x
  have h2 := summary_bound_phys_sig G x'
  rw [← hc] at h2
  have h3 := G.sensitivity_r x x' hxx
  have h4 := G.remainder x x' hxx
  have h5 := mul_le_mul_of_nonneg_left h4 G.Lr_nonneg
  have h6 := summary_bound_tri4 (G.F (G.a x) (G.r x)) (G.signature (G.cls x))
    (G.F (G.a x') (G.r x')) (G.F (G.a x') (G.r x))
  have h7 : ‖G.signature (G.cls x) - G.F (G.a x') (G.r x')‖ ≤ G.B₀ * Real.sqrt G.sampleRisk := by
    rw [norm_sub_rev]
    exact h2
  have h8 : ‖G.F (G.a x') (G.r x') - G.F (G.a x') (G.r x)‖ ≤ G.Lr * G.δ := by
    rw [norm_sub_rev]
    exact h3.trans h5
  unfold PhysicalGroup.groupRadius
  rw [le_div_iff₀ G.γ_pos]
  nlinarith [hs, h1, h6, h7, h8]

/-- Remark 728, second estimate: a lower bound of the distance of the formed groups. -/
theorem summary_bound_phys_lower (G : PhysicalGroup.{u, v}) (x x' : G.X)
    (hxx : G.allowed x x') (Δ : ℝ)
    (hΔ : Δ ≤ ‖G.signature (G.cls x) - G.signature (G.cls x')‖) (hLa : 0 < G.La) :
    (Δ - 2 * G.B₀ * Real.sqrt G.sampleRisk - G.Lr * G.δ) / G.La ≤ ‖G.a x - G.a x'‖ := by
  have h1 : ‖G.signature (G.cls x) - G.F (G.a x) (G.r x)‖ ≤ G.B₀ * Real.sqrt G.sampleRisk := by
    rw [norm_sub_rev]
    exact summary_bound_phys_sig G x
  have h2 := G.sensitivity_a x x' hxx x (Or.inl rfl)
  have h3 := G.sensitivity_r x x' hxx
  have h4 := G.remainder x x' hxx
  have h5 := mul_le_mul_of_nonneg_left h4 G.Lr_nonneg
  have h6 := summary_bound_phys_sig G x'
  have h7 := summary_bound_tri5 (G.signature (G.cls x)) (G.F (G.a x) (G.r x))
    (G.F (G.a x') (G.r x)) (G.F (G.a x') (G.r x')) (G.signature (G.cls x'))
  rw [div_le_iff₀ hLa]
  nlinarith [hΔ, h1, h2, h3, h5, h6, h7]

/-- The distance of an actual response of a trial from the response of its support. -/
theorem summary_bound_phys_act (G : PhysicalGroup.{u, v}) (h : G.I) :
    ‖G.act h - G.F (G.a (G.n h)) (G.r (G.n h))‖ ≤ G.La * G.groupRadius + G.E h := by
  have h1 := G.act_bound h
  have h2 := G.sensitivity_a (G.d h) (G.n h) (G.allowed_trial h) (G.n h) (Or.inr rfl)
  have h3 := summary_bound_phys_radius G (G.d h) (G.n h) (G.allowed_trial h) (G.same_class h)
  have h4 := mul_le_mul_of_nonneg_left h3 G.La_nonneg
  have h5 := summary_bound_tri3 (G.act h) (G.F (G.a (G.d h)) (G.r (G.n h)))
    (G.F (G.a (G.n h)) (G.r (G.n h)))
  linarith

/-- The squared response gaps of the rows of a physically covered group. -/
theorem summary_bound_phys_sum (G : PhysicalGroup.{u, v}) :
    ∑ k, G.group.ω k * G.group.responseGap k ^ 2 =
      ∑ h, G.weight h * ‖G.act h - G.F (G.a (G.n h)) (G.r (G.n h))‖ ^ 2 := by
  show ∑ k : G.I × G.Ctx, G.weight k.1 * lawDist (fun o => G.act k.1 (k.2, o))
    (fun o => G.F (G.a (G.n k.1)) (G.r (G.n k.1)) (k.2, o)) ^ 2 = _
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun h _ => ?_
  rw [summary_bound_norm_sq, Fintype.sum_prod_type, mul_sum]
  refine sum_congr rfl fun c _ => ?_
  congr 1
  unfold lawDist euclidNorm
  rw [Real.sq_sqrt (sum_nonneg fun o _ => sq_nonneg _)]
  exact sum_congr rfl fun o _ => rfl

/-- Item 4 of Proposition 784: the bound of the group. -/
theorem summary_bound_phys_bound (G : PhysicalGroup.{u, v}) :
    Real.sqrt G.group.rawDefect ≤ Real.sqrt (2 * G.c * G.group.risk) + G.remainderTerm := by
  have h1 : Real.sqrt G.group.rawDefect ≤ Real.sqrt (2 * G.c * G.group.risk) +
      Real.sqrt (∑ k, G.group.ω k * G.group.responseGap k ^ 2) :=
    summary_bound_sqrt_le_covered G.group (fun _ => rfl)
  have h2 : Real.sqrt (∑ k, G.group.ω k * G.group.responseGap k ^ 2) ≤ G.remainderTerm := by
    unfold PhysicalGroup.remainderTerm
    apply Real.sqrt_le_sqrt
    rw [summary_bound_phys_sum]
    refine sum_le_sum fun h _ => mul_le_mul_of_nonneg_left ?_ (G.weight_nonneg h)
    exact pow_le_pow_left₀ (norm_nonneg _) (summary_bound_phys_act G h) 2
  linarith

/-! ### Lemma 785. Chain estimate of the total variation -/

/-- A sum over texts of length `n + 1` is a sum over the prefix and the last symbol. -/
theorem chain_sum_snoc {S : Type u} [Fintype S] (n : ℕ) (F : (Fin (n + 1) → S) → ℝ) :
    ∑ x, F x = ∑ c : Fin n → S, ∑ s : S, F (Fin.snoc (α := fun _ => S) c s) := by
  rw [← Equiv.sum_comp (chainSnocEquiv S n) F, Fintype.sum_prod_type]
  rfl

/-- The generated law of a text with a last symbol. -/
theorem chain_law_snoc {S : Type u} (p : List S → S → ℝ) (n : ℕ) (c : Fin n → S) (s : S) :
    generatedLaw p (n + 1) (Fin.snoc (α := fun _ => S) c s) =
      generatedLaw p n c * p (List.ofFn c) s := by
  simp [generatedLaw, Fin.init_snoc, Fin.snoc_last]

/-- The generated law is nonnegative. -/
theorem chain_law_nonneg {S : Type u} [Fintype S] (p : List S → S → ℝ)
    (hp : ∀ c, IsLaw (p c)) (n : ℕ) (c : Fin n → S) : 0 ≤ generatedLaw p n c := by
  induction n with
  | zero => simp [generatedLaw]
  | succ n ih =>
    show 0 ≤ generatedLaw p n (Fin.init c) * p _ _
    exact mul_nonneg (ih _) ((hp _).nonneg _)

/-- One step of the chain estimate. -/
theorem chain_tv_step {S : Type u} [Fintype S] (p q : List S → S → ℝ)
    (hp : ∀ c, IsLaw (p c)) (hq : ∀ c, IsLaw (q c)) (n : ℕ) :
    totalVariation (generatedLaw p (n + 1)) (generatedLaw q (n + 1)) ≤
      totalVariation (generatedLaw p n) (generatedLaw q n) +
        ∑ c : Fin n → S, generatedLaw p n c * totalVariation (p (List.ofFn c)) (q (List.ofFn c)) := by
  have hpt : ∀ c : Fin n → S,
      ∑ s, |generatedLaw p n c * p (List.ofFn c) s - generatedLaw q n c * q (List.ofFn c) s| ≤
        generatedLaw p n c * (2 * totalVariation (p (List.ofFn c)) (q (List.ofFn c))) +
          |generatedLaw p n c - generatedLaw q n c| := by
    intro c
    have h2 : 2 * totalVariation (p (List.ofFn c)) (q (List.ofFn c)) =
        ∑ s, |p (List.ofFn c) s - q (List.ofFn c) s| := by
      unfold totalVariation
      ring
    rw [h2]
    have hP := chain_law_nonneg p hp n c
    calc ∑ s, |generatedLaw p n c * p (List.ofFn c) s - generatedLaw q n c * q (List.ofFn c) s|
        ≤ ∑ s, (generatedLaw p n c * |p (List.ofFn c) s - q (List.ofFn c) s| +
            |generatedLaw p n c - generatedLaw q n c| * q (List.ofFn c) s) := by
          refine sum_le_sum fun s _ => ?_
          have e : generatedLaw p n c * p (List.ofFn c) s - generatedLaw q n c * q (List.ofFn c) s =
              generatedLaw p n c * (p (List.ofFn c) s - q (List.ofFn c) s) +
                (generatedLaw p n c - generatedLaw q n c) * q (List.ofFn c) s := by ring
          rw [e]
          have e1 : |generatedLaw p n c * (p (List.ofFn c) s - q (List.ofFn c) s)| =
              generatedLaw p n c * |p (List.ofFn c) s - q (List.ofFn c) s| := by
            rw [abs_mul, abs_of_nonneg hP]
          have e2 : |(generatedLaw p n c - generatedLaw q n c) * q (List.ofFn c) s| =
              |generatedLaw p n c - generatedLaw q n c| * q (List.ofFn c) s := by
            rw [abs_mul, abs_of_nonneg ((hq _).nonneg s)]
          rw [← e1, ← e2]
          refine abs_le.2 ⟨?_, ?_⟩
          · linarith [neg_abs_le (generatedLaw p n c * (p (List.ofFn c) s - q (List.ofFn c) s)),
              neg_abs_le ((generatedLaw p n c - generatedLaw q n c) * q (List.ofFn c) s)]
          · linarith [le_abs_self (generatedLaw p n c * (p (List.ofFn c) s - q (List.ofFn c) s)),
              le_abs_self ((generatedLaw p n c - generatedLaw q n c) * q (List.ofFn c) s)]
      _ = generatedLaw p n c * ∑ s, |p (List.ofFn c) s - q (List.ofFn c) s| +
            |generatedLaw p n c - generatedLaw q n c| * ∑ s, q (List.ofFn c) s := by
          rw [sum_add_distrib, ← mul_sum, ← mul_sum]
      _ = _ := by rw [(hq _).total, mul_one]
  have hsplit : ∑ x : Fin (n + 1) → S, |generatedLaw p (n + 1) x - generatedLaw q (n + 1) x| =
      ∑ c : Fin n → S, ∑ s : S,
        |generatedLaw p n c * p (List.ofFn c) s - generatedLaw q n c * q (List.ofFn c) s| := by
    rw [chain_sum_snoc n]
    simp only [chain_law_snoc]
  have h1 : 2 * totalVariation (generatedLaw p (n + 1)) (generatedLaw q (n + 1)) =
      ∑ x : Fin (n + 1) → S, |generatedLaw p (n + 1) x - generatedLaw q (n + 1) x| := by
    unfold totalVariation
    ring
  have hTVn : 2 * totalVariation (generatedLaw p n) (generatedLaw q n) =
      ∑ c : Fin n → S, |generatedLaw p n c - generatedLaw q n c| := by
    unfold totalVariation
    ring
  have hbound := sum_le_sum fun (c : Fin n → S) (_ : c ∈ univ) => hpt c
  have hexp : ∑ c : Fin n → S, (generatedLaw p n c *
        (2 * totalVariation (p (List.ofFn c)) (q (List.ofFn c))) +
        |generatedLaw p n c - generatedLaw q n c|) =
      2 * ∑ c : Fin n → S, generatedLaw p n c *
          totalVariation (p (List.ofFn c)) (q (List.ofFn c)) +
        ∑ c : Fin n → S, |generatedLaw p n c - generatedLaw q n c| := by
    rw [sum_add_distrib, mul_sum]
    congr 1
    exact sum_congr rfl fun c _ => by ring
  linarith

/-! ### Theorem 787. Exact discrete functional factor at a nonzero error -/

/-- The Euclidean norm of a finite vector as the norm of the Euclidean space. -/
theorem exact_discrete_factor_euclid_eq {B : Type u} [Fintype B] (v : B → ℝ) :
    euclidNorm v = ‖(WithLp.equiv 2 (B → ℝ)).symm v‖ := by
  rw [EuclideanSpace.norm_eq]
  simp [euclidNorm]

/-- The triangle inequality for the Euclidean norm of finite vectors. -/
theorem exact_discrete_factor_euclid_add_le {B : Type u} [Fintype B] (x y : B → ℝ) :
    euclidNorm (fun a => x a + y a) ≤ euclidNorm x + euclidNorm y := by
  rw [exact_discrete_factor_euclid_eq, exact_discrete_factor_euclid_eq,
    exact_discrete_factor_euclid_eq]
  have e : (WithLp.equiv 2 (B → ℝ)).symm (fun a => x a + y a) =
      (WithLp.equiv 2 (B → ℝ)).symm x + (WithLp.equiv 2 (B → ℝ)).symm y := by
    rfl
  rw [e]
  exact norm_add_le _ _

/-- The weight of a trial is positive. -/
theorem exact_discrete_factor_weight_pos {C : TrialCatalog.{u}} (i : C.Index) :
    0 < C.weight i :=
  mul_pos (C.μ_pos _) (C.lam_pos _ _)

/-- The weight of a trial is at most the weight of its history. -/
theorem exact_discrete_factor_weight_le {C : TrialCatalog.{u}} (i : C.Index) :
    C.weight i ≤ C.μ i.1 := by
  have h : C.lam i.1 i.2 ≤ 1 := by
    have := Finset.single_le_sum (f := fun j => C.lam i.1 j) (fun j _ => (C.lam_pos _ j).le)
      (mem_univ i.2)
    simpa [C.lam_sum i.1] using this
  unfold TrialCatalog.weight
  exact mul_le_of_le_one_right (C.μ_pos _).le h

/-- The weights of all trials of a catalog have sum one. -/
theorem exact_discrete_factor_sum_weight (C : TrialCatalog.{u}) : ∑ i, C.weight i = 1 := by
  rw [Fintype.sum_sigma]
  calc ∑ h, ∑ j, C.weight ⟨h, j⟩ = ∑ h, C.μ h := Finset.sum_congr rfl fun h _ => by
        simp only [TrialCatalog.weight]
        rw [← Finset.mul_sum, C.lam_sum, mul_one]
    _ = 1 := C.μ_sum

/-- The squared distance of two laws is at most two. -/
theorem exact_discrete_factor_sq_le_two {B : Type u} [Fintype B] {q p : B → ℝ}
    (hq : IsLaw q) (hp : IsLaw p) : ∑ a, (q a - p a) ^ 2 ≤ 2 := by
  have hq1 : ∀ a, q a ≤ 1 := fun a => by
    have := single_le_sum (f := q) (fun b _ => hq.nonneg b) (mem_univ a)
    rwa [hq.total] at this
  have hp1 : ∀ a, p a ≤ 1 := fun a => by
    have := single_le_sum (f := p) (fun b _ => hp.nonneg b) (mem_univ a)
    rwa [hp.total] at this
  calc ∑ a, (q a - p a) ^ 2 ≤ ∑ a, (q a + p a) := sum_le_sum fun a _ => by
        nlinarith [mul_nonneg (hq.nonneg a) (hp.nonneg a),
          mul_nonneg (hq.nonneg a) (sub_nonneg.2 (hq1 a)),
          mul_nonneg (hp.nonneg a) (sub_nonneg.2 (hp1 a))]
    _ = 2 := by rw [sum_add_distrib, hq.total, hp.total]; norm_num

/-- The quadratic error of a row is nonnegative. -/
theorem exact_discrete_factor_quad_nonneg {W : Type u} [Fintype W] (s : FunctionalStatus W) :
    0 ≤ s.quadratic := by
  cases s with
  | compared q p hq hp => exact sum_nonneg fun a _ => sq_nonneg _
  | failed => exact le_rfl
  | correctUndefined => exact le_rfl
  | unverified => exact le_rfl

/-- The loss of a row lies in `[0, 1]`. -/
theorem exact_discrete_factor_loss_bounds {W : Type u} [Fintype W] (s : FunctionalStatus W)
    (e : ℝ) (hs : s.IsLoss e) : 0 ≤ e ∧ e ≤ 1 := by
  cases s with
  | compared q p hq hp =>
    have h : e = (∑ a, (q a - p a) ^ 2) / 2 := hs
    have h2 := exact_discrete_factor_sq_le_two hq hp
    have h3 : 0 ≤ ∑ a, (q a - p a) ^ 2 := sum_nonneg fun a _ => sq_nonneg _
    rw [h]
    constructor <;> linarith
  | failed =>
    have h : e = 1 := hs
    rw [h]
    exact ⟨zero_le_one, le_rfl⟩
  | correctUndefined =>
    have h : e = 0 := hs
    rw [h]
    exact ⟨le_rfl, zero_le_one⟩
  | unverified => exact hs

/-- Half of the quadratic error of a certified row is at most one. -/
theorem exact_discrete_factor_quad_le_one {W : Type u} [Fintype W] (s : FunctionalStatus W)
    (hu : ¬ s.Uncertified) : s.quadratic / 2 ≤ 1 := by
  cases s with
  | compared q p hq hp =>
    have h2 := exact_discrete_factor_sq_le_two hq hp
    show (∑ a, (q a - p a) ^ 2) / 2 ≤ 1
    linarith
  | failed => exact (hu (Or.inl rfl)).elim
  | correctUndefined =>
    show (0 : ℝ) / 2 ≤ 1
    norm_num
  | unverified => exact (hu (Or.inr rfl)).elim

/-- The loss of a certified row is at most half of its quadratic error. -/
theorem exact_discrete_factor_loss_le_quad {W : Type u} [Fintype W] (s : FunctionalStatus W)
    (e : ℝ) (hs : s.IsLoss e) (hu : ¬ s.Uncertified) : e ≤ s.quadratic / 2 := by
  cases s with
  | compared q p hq hp => exact le_of_eq hs
  | failed => exact (hu (Or.inl rfl)).elim
  | correctUndefined =>
    have h : e = 0 := hs
    rw [h]
    show (0 : ℝ) ≤ 0 / 2
    norm_num
  | unverified => exact (hu (Or.inr rfl)).elim

open Classical in
/-- Splitting of a sum over the rows into the rows of the histories accounted for as a whole,
the rows of the groups and the other rows. -/
theorem exact_discrete_factor_split {C : TrialCatalog.{u}} {F : FunctionalReading C}
    (U : UpperEstimate F) (f : C.Index → ℝ) :
    ∑ i, f i = ∑ i ∈ (univ : Finset C.Index).filter (fun i => i.1 ∈ U.whole), f i +
      ∑ g, ∑ i ∈ (univ : Finset C.Index).filter
        (fun i => i.1 ∉ U.whole ∧ U.group i = some g), f i +
      ∑ i ∈ (univ : Finset C.Index).filter (fun i => i.1 ∉ U.whole ∧ U.group i = none), f i := by
  simp only [sum_filter]
  rw [Finset.sum_comm, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  by_cases hw : i.1 ∈ U.whole
  · simp [hw]
  · rcases hg : U.group i with _ | g0
    · simp [hw, hg]
    · simp [hw, hg]

open Classical in
/-- The weight of the rows of the histories accounted for as a whole. -/
theorem exact_discrete_factor_whole_weight {C : TrialCatalog.{u}} {F : FunctionalReading C}
    (U : UpperEstimate F) :
    ∑ i ∈ (univ : Finset C.Index).filter (fun i => i.1 ∈ U.whole), C.weight i =
      ∑ h ∈ (univ : Finset C.History).filter (fun h => h ∈ U.whole), C.μ h := by
  simp only [sum_filter]
  rw [Fintype.sum_sigma]
  refine sum_congr rfl fun h _ => ?_
  by_cases hh : h ∈ U.whole
  · simp only [hh, if_true, TrialCatalog.weight]
    rw [← mul_sum, C.lam_sum, mul_one]
  · simp [hh]

/-- The bounds of a row given by a group are nonnegative. -/
theorem exact_discrete_factor_bound_nonneg {C : TrialCatalog.{u}} {F : FunctionalReading C}
    (U : UpperEstimate F) (g : U.Group) : 0 ≤ U.bound g :=
  le_trans (sum_nonneg fun i _ => mul_nonneg (exact_discrete_factor_weight_pos i).le
    (exact_discrete_factor_quad_nonneg _)) (U.proved g)

open Classical in
/-- A lower estimate by an arbitrary nonnegative loss of the rows, which does not exceed one and
does not exceed half of the quadratic error on the rows of the groups. -/
theorem exact_discrete_factor_value_ge {C : TrialCatalog.{u}} {F : FunctionalReading C}
    (U : UpperEstimate F) (ℓ : C.Index → ℝ) (h1 : ∀ i, ℓ i ≤ 1)
    (h2 : ∀ i g, U.group i = some g → ℓ i ≤ (F.status i).quadratic / 2) :
    ∑ i, C.weight i * ℓ i ≤ U.value := by
  have hw := fun i : C.Index => exact_discrete_factor_weight_pos i
  refine (le_of_eq (exact_discrete_factor_split U _)).trans ?_
  unfold UpperEstimate.value
  refine add_le_add (add_le_add ?_ ?_) ?_
  · rw [← exact_discrete_factor_whole_weight U]
    exact sum_le_sum fun i _ => mul_le_of_le_one_right (hw i).le (h1 i)
  · refine sum_le_sum fun g _ => le_min ?_ ?_
    · calc ∑ i ∈ (univ : Finset C.Index).filter
            (fun i => i.1 ∉ U.whole ∧ U.group i = some g), C.weight i * ℓ i
          ≤ ∑ i ∈ (univ : Finset C.Index).filter
            (fun i => i.1 ∉ U.whole ∧ U.group i = some g),
              C.weight i * ((F.status i).quadratic / 2) :=
            sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
              (h2 i g (mem_filter.1 hi).2.2) (hw i).le
        _ ≤ ∑ i ∈ (univ : Finset C.Index).filter (fun i => U.group i = some g),
              C.weight i * ((F.status i).quadratic / 2) :=
            sum_le_sum_of_subset_of_nonneg
              (fun i hi => mem_filter.2 ⟨mem_univ i, (mem_filter.1 hi).2.2⟩)
              (fun i _ _ => mul_nonneg (hw i).le
                (div_nonneg (exact_discrete_factor_quad_nonneg _) (by norm_num)))
        _ = (∑ i ∈ (univ : Finset C.Index).filter (fun i => U.group i = some g),
              C.weight i * (F.status i).quadratic) / 2 := by
            rw [sum_div]
            exact sum_congr rfl fun i _ => by ring
        _ ≤ U.bound g / 2 := by
            have := U.proved g
            linarith
    · exact sum_le_sum fun i _ => mul_le_of_le_one_right (hw i).le (h1 i)
  · exact sum_le_sum fun i _ => mul_le_of_le_one_right (hw i).le (h1 i)

/-- The estimate `ℰ` is at most one. -/
theorem exact_discrete_factor_value_le_one {C : TrialCatalog.{u}} {F : FunctionalReading C}
    (U : UpperEstimate F) : U.value ≤ 1 := by
  classical
  have hsplit := exact_discrete_factor_split U C.weight
  calc U.value ≤ ∑ i, C.weight i := by
        rw [hsplit]
        unfold UpperEstimate.value
        refine add_le_add (add_le_add (le_of_eq (exact_discrete_factor_whole_weight U).symm) ?_)
          le_rfl
        exact sum_le_sum fun g _ => min_le_right _ _
    _ = 1 := exact_discrete_factor_sum_weight C

/-- The functional defect is at most the estimate `ℰ`. -/
theorem exact_discrete_factor_defect_le {C : TrialCatalog.{u}} {F : FunctionalReading C}
    (U : UpperEstimate F) : F.defect ≤ U.value := by
  exact exact_discrete_factor_value_ge U F.loss
    (fun i => (exact_discrete_factor_loss_bounds _ _ (F.isLoss i)).2)
    (fun i g hg => exact_discrete_factor_loss_le_quad _ _ (F.isLoss i) (U.verified i g hg))

/-- A history accounted for as a whole contributes its weight to the estimate. -/
theorem exact_discrete_factor_value_ge_whole {C : TrialCatalog.{u}} {F : FunctionalReading C}
    (U : UpperEstimate F) (h : C.History) (hh : h ∈ U.whole) : C.μ h ≤ U.value := by
  classical
  unfold UpperEstimate.value
  have h1 : C.μ h ≤ ∑ h ∈ (univ : Finset C.History).filter (fun h => h ∈ U.whole), C.μ h :=
    Finset.single_le_sum (f := C.μ) (fun h _ => (C.μ_pos h).le)
      (mem_filter.2 ⟨mem_univ h, hh⟩)
  have h2 : 0 ≤ ∑ g, min (U.bound g / 2)
      (∑ i ∈ univ.filter (fun i : C.Index => i.1 ∉ U.whole ∧ U.group i = some g),
        C.weight i) :=
    sum_nonneg fun g _ => le_min (div_nonneg (exact_discrete_factor_bound_nonneg U g)
      (by norm_num)) (sum_nonneg fun i _ => (exact_discrete_factor_weight_pos i).le)
  have h3 : 0 ≤ ∑ i ∈ univ.filter (fun i : C.Index => i.1 ∉ U.whole ∧ U.group i = none),
      C.weight i := sum_nonneg fun i _ => (exact_discrete_factor_weight_pos i).le
  linarith

/-- A row outside the whole histories and outside the groups contributes its weight to the
estimate. -/
theorem exact_discrete_factor_value_ge_none {C : TrialCatalog.{u}} {F : FunctionalReading C}
    (U : UpperEstimate F) (i : C.Index) (hW : i.1 ∉ U.whole) (hg : U.group i = none) :
    C.weight i ≤ U.value := by
  classical
  unfold UpperEstimate.value
  have h1 : 0 ≤ ∑ h ∈ (univ : Finset C.History).filter (fun h => h ∈ U.whole), C.μ h :=
    sum_nonneg fun h _ => (C.μ_pos h).le
  have h2 : 0 ≤ ∑ g, min (U.bound g / 2)
      (∑ i ∈ univ.filter (fun i : C.Index => i.1 ∉ U.whole ∧ U.group i = some g),
        C.weight i) :=
    sum_nonneg fun g _ => le_min (div_nonneg (exact_discrete_factor_bound_nonneg U g)
      (by norm_num)) (sum_nonneg fun i _ => (exact_discrete_factor_weight_pos i).le)
  have h3 : C.weight i ≤ ∑ i ∈ univ.filter
      (fun i : C.Index => i.1 ∉ U.whole ∧ U.group i = none), C.weight i :=
    Finset.single_le_sum (f := C.weight)
      (fun i _ => (exact_discrete_factor_weight_pos i).le) (mem_filter.2 ⟨mem_univ i, hW, hg⟩)
  linarith

/-- No mandatory row is absent or uncertified when the estimate is below the minimal weight. -/
theorem exact_discrete_factor_mandatory {C : TrialCatalog.{u}} {F : FunctionalReading C}
    (U : UpperEstimate F) (B : SufficientBlocks F)
    (hv : U.value < B.wmin * min 1 (B.γ ^ 2 / 4)) :
    ∀ i ∈ B.mandatory, ¬ (F.status i).Uncertified ∧ i.1 ∉ F.linkAbsent ∧
      i.1 ∉ U.linkUnknown := by
  have hlt : U.value < B.wmin :=
    hv.trans_le (mul_le_of_le_one_right B.wmin_pos.le (min_le_left _ _))
  intro i hi
  have hnW : i.1 ∉ U.whole := by
    intro hW
    have h1 := exact_discrete_factor_value_ge_whole U i.1 hW
    have h2 := B.check_mass i hi
    have h3 := exact_discrete_factor_weight_le (B.check i)
    rw [B.check_history i hi] at h3
    linarith
  have hnU : ¬ (F.status i).Uncertified := by
    intro hu
    have hcu := B.certifies i hi hu
    have hg : U.group (B.check i) = none := by
      rcases hgrp : U.group (B.check i) with _ | g
      · rfl
      · exact absurd hcu (U.verified _ g hgrp)
    have hW' : (B.check i).1 ∉ U.whole := by
      rw [B.check_history i hi]
      exact hnW
    have h1 := exact_discrete_factor_value_ge_none U (B.check i) hW' hg
    have h2 := B.check_mass i hi
    linarith
  refine ⟨hnU, fun h => hnW ?_, fun h => hnW ?_⟩
  · unfold UpperEstimate.whole
    exact Set.mem_union_left _ h
  · unfold UpperEstimate.whole
    exact Set.mem_union_right _ h

/-- The block distance as the Euclidean norm of a finite vector. -/
theorem exact_discrete_factor_blockDist_eq {C : TrialCatalog.{u}} (F : FunctionalReading C)
    (rows : Finset C.Index) (P Q : ∀ i, F.Outcome i → ℝ) :
    blockDist F rows P Q = euclidNorm (fun x : (Σ i : rows, F.Outcome i.1) =>
      Real.sqrt (C.weight x.1.1 / (∑ k ∈ rows, C.weight k) / 2) *
        (P x.1.1 x.2 - Q x.1.1 x.2)) := by
  unfold blockDist euclidNorm
  congr 1
  rw [Fintype.sum_sigma, ← Finset.sum_coe_sort rows]
  refine sum_congr rfl fun i _ => ?_
  have hc : 0 ≤ C.weight i.1 / (∑ k ∈ rows, C.weight k) / 2 :=
    div_nonneg (div_nonneg (exact_discrete_factor_weight_pos _).le
      (sum_nonneg fun k _ => (exact_discrete_factor_weight_pos k).le)) (by norm_num)
  simp only [mul_pow, Real.sq_sqrt hc]
  rw [← mul_sum]
  ring

/-- The block distance is symmetric. -/
theorem exact_discrete_factor_blockDist_comm {C : TrialCatalog.{u}} (F : FunctionalReading C)
    (rows : Finset C.Index) (P Q : ∀ i, F.Outcome i → ℝ) :
    blockDist F rows P Q = blockDist F rows Q P := by
  have h : ∀ i, ∑ a, (P i a - Q i a) ^ 2 = ∑ a, (Q i a - P i a) ^ 2 := fun i =>
    sum_congr rfl fun a _ => by ring
  unfold blockDist
  simp only [h]

/-- The triangle inequality for the block distance. -/
theorem exact_discrete_factor_blockDist_tri {C : TrialCatalog.{u}} (F : FunctionalReading C)
    (rows : Finset C.Index) (P Q R : ∀ i, F.Outcome i → ℝ) :
    blockDist F rows P R ≤ blockDist F rows P Q + blockDist F rows Q R := by
  rw [exact_discrete_factor_blockDist_eq F rows P R, exact_discrete_factor_blockDist_eq F rows P Q,
    exact_discrete_factor_blockDist_eq F rows Q R]
  refine le_trans (le_of_eq ?_) (exact_discrete_factor_euclid_add_le _ _)
  congr 1
  funext x
  ring

/-- On a mandatory row of a block the response differs from the signature of the correct class by
the quadratic error of the row. -/
theorem exact_discrete_factor_resp_quad {C : TrialCatalog.{u}} {F : FunctionalReading C}
    (B : SufficientBlocks F) (b : B.Block) (i : C.Index) (hi : i ∈ B.rows b)
    (hu : ¬ (F.status i).Uncertified) :
    ∑ a, ((F.status i).response a - B.sig b (B.truth b) i a) ^ 2 = (F.status i).quadratic := by
  have hu' := hu
  rcases hst : F.status i with ⟨q, p, hq, hp⟩ | _ | _ | _
  · have ht := B.target b i hi q p hq hp hst
    simp only [FunctionalStatus.response, FunctionalStatus.quadratic, ← ht]
  · rw [hst] at hu'
    exact (hu' (Or.inl rfl)).elim
  · exact (B.observation b i hi hst).elim
  · rw [hst] at hu'
    exact (hu' (Or.inr rfl)).elim

/-- Each sufficient block identifies the correct class. -/
theorem exact_discrete_factor_identifies {C : TrialCatalog.{u}} {F : FunctionalReading C}
    (U : UpperEstimate F) (B : SufficientBlocks F)
    (hv : U.value < B.wmin * min 1 (B.γ ^ 2 / 4)) (b : B.Block) :
    B.distTo b (B.truth b) < B.γ / 2 := by
  classical
  have hmand := exact_discrete_factor_mandatory U B hv
  have hℓ : ∑ i, C.weight i * (if i ∈ B.rows b then (F.status i).quadratic / 2 else 0) ≤
      U.value := by
    refine exact_discrete_factor_value_ge U _ (fun i => ?_) (fun i g _ => ?_)
    · show (if i ∈ B.rows b then (F.status i).quadratic / 2 else 0) ≤ 1
      split_ifs with h
      · exact exact_discrete_factor_quad_le_one _ (hmand i (B.rows_mandatory b h)).1
      · exact zero_le_one
    · show (if i ∈ B.rows b then (F.status i).quadratic / 2 else 0) ≤ (F.status i).quadratic / 2
      split_ifs
      · exact le_rfl
      · exact div_nonneg (exact_discrete_factor_quad_nonneg _) (by norm_num)
  have hsum : ∑ i, C.weight i * (if i ∈ B.rows b then (F.status i).quadratic / 2 else 0) =
      ∑ i ∈ B.rows b, C.weight i * ((F.status i).quadratic / 2) := by
    calc ∑ i, C.weight i * (if i ∈ B.rows b then (F.status i).quadratic / 2 else 0)
        = ∑ i, (if i ∈ B.rows b then C.weight i * ((F.status i).quadratic / 2) else 0) :=
          sum_congr rfl fun i _ => by split_ifs <;> simp
      _ = ∑ i ∈ B.rows b, C.weight i * ((F.status i).quadratic / 2) := by
          rw [← sum_filter]
          congr 1
          ext i
          simp
  have hSpos : 0 < ∑ k ∈ B.rows b, C.weight k :=
    lt_of_lt_of_le B.wmin_pos (B.block_mass b)
  have hdist : B.distTo b (B.truth b) ^ 2 =
      (∑ i ∈ B.rows b, C.weight i * ((F.status i).quadratic / 2)) /
        ∑ k ∈ B.rows b, C.weight k := by
    have hnn : 0 ≤ ∑ i ∈ B.rows b, C.weight i / (∑ k ∈ B.rows b, C.weight k) *
        ((∑ a, ((F.status i).response a - B.sig b (B.truth b) i a) ^ 2) / 2) :=
      sum_nonneg fun i _ => mul_nonneg
        (div_nonneg (exact_discrete_factor_weight_pos i).le hSpos.le)
        (div_nonneg (sum_nonneg fun a _ => sq_nonneg _) (by norm_num))
    have hd : B.distTo b (B.truth b) = Real.sqrt (∑ i ∈ B.rows b,
        C.weight i / (∑ k ∈ B.rows b, C.weight k) *
          ((∑ a, ((F.status i).response a - B.sig b (B.truth b) i a) ^ 2) / 2)) := rfl
    rw [hd, Real.sq_sqrt hnn, sum_div]
    refine sum_congr rfl fun i hi => ?_
    rw [exact_discrete_factor_resp_quad B b i hi (hmand i (B.rows_mandatory b hi)).1]
    ring
  have hm0 : 0 ≤ min 1 (B.γ ^ 2 / 4) := le_min zero_le_one (by positivity)
  have hX : ∑ i ∈ B.rows b, C.weight i * ((F.status i).quadratic / 2) ≤ U.value :=
    hsum ▸ hℓ
  have hx : (∑ i ∈ B.rows b, C.weight i * ((F.status i).quadratic / 2)) <
      min 1 (B.γ ^ 2 / 4) * ∑ k ∈ B.rows b, C.weight k := by
    have h1 := mul_le_mul_of_nonneg_right (B.block_mass b) hm0
    nlinarith
  have hlt : B.distTo b (B.truth b) ^ 2 < (B.γ / 2) ^ 2 := by
    rw [hdist, div_lt_iff₀ hSpos]
    have h2 := mul_le_mul_of_nonneg_right (min_le_right 1 (B.γ ^ 2 / 4)) hSpos.le
    nlinarith
  by_contra hge
  push_neg at hge
  have h0 : 0 ≤ B.γ / 2 := by have := B.γ_pos; positivity
  have := mul_self_le_mul_self h0 hge
  nlinarith

/-- The sufficient blocks identify the correct class uniquely. -/
theorem exact_discrete_factor_blocks {C : TrialCatalog.{u}} {F : FunctionalReading C}
    (U : UpperEstimate F) (B : SufficientBlocks F)
    (hv : U.value < B.wmin * min 1 (B.γ ^ 2 / 4)) :
    ∀ b, B.Identifies b (B.truth b) ∧
      ∀ s, s ≠ B.truth b → ¬ B.Identifies b s ∧ B.distTo b (B.truth b) < B.distTo b s := by
  intro b
  have hI := exact_discrete_factor_identifies U B hv b
  refine ⟨hI, fun s hs => ?_⟩
  have hsep := B.separated b (B.truth b) s (Ne.symm hs)
  have htri := exact_discrete_factor_blockDist_tri F (B.rows b) (B.sig b (B.truth b))
    (fun i => (F.status i).response) (B.sig b s)
  have hc := exact_discrete_factor_blockDist_comm F (B.rows b) (B.sig b (B.truth b))
    (fun i => (F.status i).response)
  have hd1 : B.distTo b (B.truth b) = blockDist F (B.rows b) (fun i => (F.status i).response)
      (B.sig b (B.truth b)) := rfl
  have hd2 : B.distTo b s = blockDist F (B.rows b) (fun i => (F.status i).response)
      (B.sig b s) := rfl
  have hI' : B.distTo b (B.truth b) < B.γ / 2 := hI
  constructor
  · intro h'
    have h'' : B.distTo b s < B.γ / 2 := h'
    linarith
  · linarith

/-- The exact functional factor of item 3. -/
theorem exact_discrete_factor_item3 {C : TrialCatalog.{u}} {F : FunctionalReading C}
    (B : SufficientBlocks F) (hid : ∀ b, B.Identifies b (B.truth b))
    (S : ActionSystem.{v, w}) (hS : CatalogSufficient B S) :
    ∃ (φ : ∀ i, S.Cls i ≃ S.ContextClass i)
      (Φ : ∀ i j, S.Word i j → S.ContextClass i → Option (S.ContextClass j)),
      (∀ i z, φ i (S.target i z) = S.contextClass i z) ∧
      (∀ i j (a : S.Word i j) z o, ActionSystem.actWord a z o →
        Φ i j a (S.contextClass i z) = o.map (S.contextClass j)) ∧
      (∀ i j (a : S.Word i j) s,
        Φ i j a (φ i s) = (ActionSystem.extWord a s).map (φ j)) ∧
      ∀ i j k (a : S.Word i j) (b : S.Word j k) c,
        Φ i k (a.comp b) c = (Φ i j a c).bind (Φ j k b) := by
  have hout : ∀ {i j : S.Ob} (g : S.Gen i j) (z : S.State i) (o : Option (S.State j)),
      S.act g z o → S.ext g (S.target i z) = o.map (S.target j) := by
    intro i j g z o hact
    cases o with
    | none => exact (hS.definite g z none hact).1 rfl
    | some z' =>
      rcases hext : S.ext g (S.target i z) with _ | s'
      · have := (hS.definite g z (some z') hact).2 hext
        exact absurd this (by simp)
      · obtain ⟨b, ι, hι, h1, h2⟩ := hS.sufficient g z z' hact
        have e1 := h1 s' hext
        have e2 := h2 (B.truth b) (hid b)
        have : s' = S.target j z' := hι (e1.symm.trans e2)
        simp [this]
  have hC : S.Correct :=
    ⟨hS.signature_contextual, hS.recovered, hS.observed, hout, hS.lift⟩
  obtain ⟨-, φ, ⟨hφ, Φ, ⟨hΦ1, hΦ2, -, hΦ4, -⟩, -⟩, -⟩ := exact_correspondence_of_actions S hC
  exact ⟨φ, Φ, hφ, hΦ1, hΦ2, hΦ4⟩

end
end LTIntRelease.LTInt.Ch8
