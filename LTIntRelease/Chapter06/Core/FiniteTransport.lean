/- Formation and reuse of semantic structures.
In the paper: Sections 5.7, 7.2.
Related paper statements: Proposition 528, Proposition 701. -/
import LTIntRelease.Chapter06.Core.ReuseGraph

namespace LTIntRelease.LTInt.P05
open Finset Set
open scoped BigOperators RealInnerProductSpace
noncomputable section

section Coupling
variable {I J : Type*} [Fintype I] [Fintype J]

-- Exactly the finite transportation polytope, not an arbitrary positive
-- scalar called W1. Both marginals are part of the data and are verified.
/- Paper: Proposition 528 "Functional equivalence of donor remainders" (Section 5.7);
   Proposition 701 "Comparison of the mixed and the natural law" (Section 7.2). -/
structure FiniteCoupling (p : I → ℝ) (q : J → ℝ) where
  mass : I → J → ℝ
  nonneg : ∀ i j,0≤ mass i j
  left : ∀ i,(∑ j,mass i j)=p i
  right : ∀ j,(∑ i,mass i j)=q j

def productCoupling (p : I → ℝ) (q : J → ℝ)
    (hp : ∀ i,0≤p i) (hq : ∀ j,0≤q j)
    (hp1 : ∑ i,p i=1) (hq1 : ∑ j,q j=1) : FiniteCoupling p q where
  mass i j := p i*q j
  nonneg i j := mul_nonneg (hp i) (hq j)
  left i := by rw [← Finset.mul_sum,hq1,mul_one]
  right j := by rw [← Finset.sum_mul,hp1,one_mul]

variable {D H : Type*} [PseudoMetricSpace D]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

def couplingCost {p : I → ℝ} {q : J → ℝ}
    (c : FiniteCoupling p q) (x : I → D) (y : J → D) : ℝ :=
  ∑ i,∑ j,c.mass i j*dist (x i) (y j)

theorem couplingCost_nonneg {p : I → ℝ} {q : J → ℝ}
    (c : FiniteCoupling p q) (x : I → D) (y : J → D) :
    0≤couplingCost c x y := by
  unfold couplingCost
  exact Finset.sum_nonneg (fun i _ => Finset.sum_nonneg
    (fun j _ => mul_nonneg (c.nonneg i j) dist_nonneg))

theorem coupling_mean_difference {p : I → ℝ} {q : J → ℝ}
    (c : FiniteCoupling p q) (f : I → H) (g : J → H) :
    weightedMean p f-weightedMean q g =
      ∑ i,∑ j,c.mass i j • (f i-g j) := by
  unfold weightedMean
  simp only [smul_sub,Finset.sum_sub_distrib]
  congr 1
  · apply Finset.sum_congr rfl
    intro i hi
    rw [← Finset.sum_smul,c.left i]
  · rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j hj
    rw [← Finset.sum_smul,c.right j]

-- Applies to actual f on the relevant feasible pairs; it does not require
-- a nonlinear continuation to be globally Lipschitz outside the domain.
theorem coupling_response_bound {p : I → ℝ} {q : J → ℝ}
    (c : FiniteCoupling p q) (x : I → D) (y : J → D)
    (f : I → H) (g : J → H) (L : ℝ)
    (hlip : ∀ i j,‖f i-g j‖≤L*dist (x i) (y j)) :
    ‖weightedMean p f-weightedMean q g‖≤L*couplingCost c x y := by
  rw [coupling_mean_difference c f g]
  calc
    _ ≤ ∑ i,‖∑ j,c.mass i j • (f i-g j)‖ := norm_sum_le _ _
    _ ≤ ∑ i,∑ j,‖c.mass i j • (f i-g j)‖ :=
      Finset.sum_le_sum (fun i _ => norm_sum_le _ _)
    _ ≤ ∑ i,∑ j,c.mass i j*(L*dist (x i) (y j)) := by
      apply Finset.sum_le_sum
      intro i hi
      apply Finset.sum_le_sum
      intro j hj
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (c.nonneg i j)]
      exact mul_le_mul_of_nonneg_left (hlip i j) (c.nonneg i j)
    _ = _ := by
      unfold couplingCost
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro j hj
      ring

def finiteW1 (p : I → ℝ) (q : J → ℝ) (x : I → D) (y : J → D) : ℝ :=
  sInf (Set.range (fun c : FiniteCoupling p q => couplingCost c x y))

theorem finiteW1_nonneg (p : I → ℝ) (q : J → ℝ) (x : I → D) (y : J → D)
    (c0 : FiniteCoupling p q) : 0≤finiteW1 p q x y := by
  apply le_csInf
  · exact ⟨_,⟨c0,rfl⟩⟩
  · rintro _ ⟨c,rfl⟩
    exact couplingCost_nonneg c x y

-- Infimum need not be attained to establish the upper bound.
-- The original finite transport law is used, not an assumed dual formula.
theorem finiteW1_response_bound (p : I → ℝ) (q : J → ℝ)
    (x : I → D) (y : J → D) (f : I → H) (g : J → H)
    (c0 : FiniteCoupling p q) (L : ℝ) (hL : 0≤L)
    (hlip : ∀ i j,‖f i-g j‖≤L*dist (x i) (y j)) :
    ‖weightedMean p f-weightedMean q g‖≤L*finiteW1 p q x y := by
  rcases hL.eq_or_lt with hzero|hpos
  · rw [← hzero,zero_mul]
    simpa [← hzero] using coupling_response_bound c0 x y f g L hlip
  · have h : ‖weightedMean p f-weightedMean q g‖/L≤finiteW1 p q x y := by
      apply le_csInf
      · exact ⟨_,⟨c0,rfl⟩⟩
      · rintro _ ⟨c,rfl⟩
        apply (div_le_iff₀ hpos).mpr
        simpa [mul_comm] using coupling_response_bound c x y f g L hlip
    exact (by simpa [mul_comm] using (div_le_iff₀ hpos).mp h)

end Coupling

section ClassLaw
variable {X S D H : Type*} [Fintype X] [Fintype S] [DecidableEq S]
  [Fintype D] [DecidableEq D] [NormedAddCommGroup H] [InnerProductSpace ℝ H]

def residualLaw (mu : X → ℝ) (R : X → D) : D → ℝ :=
  classMass R mu

def residualClassLaw (mu : X → ℝ) (sigma : X → S) (R : X → D)
    (s : S) (d : D) : ℝ :=
  classSum sigma (fun x => if R x=d then mu x else 0) s/classMass sigma mu s

theorem residualLaw_mean (mu : X → ℝ) (R : X → D) (G : D → H) :
    weightedMean (residualLaw mu R) G=weightedMean mu (fun x => G (R x)) := by
  classical
  unfold weightedMean residualLaw classMass classSum
  simp_rw [Finset.sum_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x hx
  simp

theorem residualClassLaw_mean (mu : X → ℝ) (sigma : X → S)
    (R : X → D) (G : D → H) (s : S) :
    weightedMean (residualClassLaw mu sigma R s) G=
      classAverage sigma mu (fun x => G (R x)) s := by
  classical
  unfold residualClassLaw weightedMean classAverage classSum
  simp_rw [div_eq_mul_inv,mul_comm,← smul_smul]
  rw [← Finset.smul_sum]
  congr 1
  simp_rw [Finset.sum_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x hx
  by_cases he : sigma x=s
  · simp [he]
  · simp [he]

-- Transport bound and the sufficient direction of the kernel criterion. No linearity of G.
theorem independent_residual_zero (mu : X → ℝ) (sigma : X → S)
    (R : X → D) (G : D → H)
    (h : ∀ s,residualClassLaw mu sigma R s=residualLaw mu R) :
    ∀ s,classAverage sigma mu (fun x => G (R x)) s =
      weightedMean mu (fun x => G (R x)) := by
  intro s
  rw [← residualClassLaw_mean mu sigma R G s, h s,residualLaw_mean]

-- Conversely test the indicator of every residual value, rather than
-- requiring the full fixed model to be capable of all such tests.
-- This is the mathematical consumer class of X, not all actual heads.
theorem residualLaw_eq_of_indicator_tests (mu : X → ℝ) (sigma : X → S)
    (R : X → D) (s : S)
    (h : ∀ d,classAverage sigma mu
        (fun x => if R x=d then (1:ℝ) else 0) s=
        weightedMean mu (fun x => if R x=d then (1:ℝ) else 0)) :
    residualClassLaw mu sigma R s=residualLaw mu R := by
  funext d
  have H := h d
  rw [← residualClassLaw_mean mu sigma R
      (fun v => if v=d then (1:ℝ) else 0) s,
    ← residualLaw_mean mu R (fun v => if v=d then (1:ℝ) else 0)] at H
  simpa [weightedMean,smul_eq_mul,mul_ite] using H

end ClassLaw
end
end LTIntRelease.LTInt.P05
