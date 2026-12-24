/- Language and internal semantic homomorphisms.
In the paper: Sections 8.6, 8.8, 8.9, 8.10, 8.11, 8.12, 8.13, 8.14.
Related paper statements: Definition 765, Definition 768, Proposition 775, Theorem 777,
  Corollary 780, Theorem 787, Theorem 788, Corollary 789, Proposition 793, Definition 794,
  Definition 800, Theorem 801. -/
import LTIntRelease.Chapter05.Core.LadderTraining
import LTIntRelease.Chapter08.Core.Core

/-! Mathematical kernels for chapter 8 of the paper. The physical testing
catalogue, natural-language coverage, and actual transformer derivatives
are separate scientific contracts. No claim about every trained network. -/
namespace LTIntRelease.LTInt.P07.Asymptotic
open Finset Set Filter
open scoped BigOperators RealInnerProductSpace Topology
noncomputable section

section Catalogue
variable {H I : Type*} [Fintype H] [Fintype I]

/- Paper: Definition 765 "Homomorphism defect" (Section 8.6);
   Definition 768 "Functional defect" (Section 8.6). -/
def historyDefect (lam : H → I → ℝ) (err : H → I → ℝ) (h : H) : ℝ :=
  ∑ i, lam h i * err h i

/- Paper: Definition 765 "Homomorphism defect" (Section 8.6);
   Definition 768 "Functional defect" (Section 8.6). -/
def structuralDefect (mu : H → ℝ) (lam err : H → I → ℝ) : ℝ :=
  ∑ h, mu h * historyDefect lam err h

/- Paper: Definition 765 "Homomorphism defect" (Section 8.6). -/
def composition (mu : H → ℝ) (lam err : H → I → ℝ) : ℝ :=
  1 - structuralDefect mu lam err

/- Paper: Definition 765 "Homomorphism defect" (Section 8.6). -/
theorem historyDefect_bounds (lam err : H → I → ℝ)
    (hl : ∀ h i, 0 ≤ lam h i) (hls : ∀ h, ∑ i, lam h i = 1)
    (he : ∀ h i, 0 ≤ err h i ∧ err h i ≤ 1) (h : H) :
    0 ≤ historyDefect lam err h ∧ historyDefect lam err h ≤ 1 := by
  constructor
  · unfold historyDefect
    exact Finset.sum_nonneg (fun i _ => mul_nonneg (hl h i) (he h i).1)
  · unfold historyDefect
    calc
      _ ≤ ∑ i, lam h i := Finset.sum_le_sum (fun i _ => by
        simpa using mul_le_mul_of_nonneg_left (he h i).2 (hl h i))
      _ = 1 := hls h

/- Paper: Definition 765 "Homomorphism defect" (Section 8.6). -/
theorem structuralDefect_bounds (mu : H → ℝ) (lam err : H → I → ℝ)
    (hm : ∀ h, 0 ≤ mu h) (hms : ∑ h, mu h = 1)
    (hl : ∀ h i, 0 ≤ lam h i) (hls : ∀ h, ∑ i, lam h i = 1)
    (he : ∀ h i, 0 ≤ err h i ∧ err h i ≤ 1) :
    0 ≤ structuralDefect mu lam err ∧ structuralDefect mu lam err ≤ 1 := by
  constructor
  · unfold structuralDefect
    exact Finset.sum_nonneg (fun h _ =>
      mul_nonneg (hm h) (historyDefect_bounds lam err hl hls he h).1)
  · unfold structuralDefect
    calc
      _ ≤ ∑ h, mu h := Finset.sum_le_sum (fun h _ => by
        simpa using mul_le_mul_of_nonneg_left
          (historyDefect_bounds lam err hl hls he h).2 (hm h))
      _ = 1 := hms

/- Paper: Definition 765 "Homomorphism defect" (Section 8.6). -/
theorem individual_error_le (mu : H → ℝ) (lam err : H → I → ℝ)
    (hm : ∀ h, 0 ≤ mu h) (hl : ∀ h i, 0 ≤ lam h i)
    (he : ∀ h i, 0 ≤ err h i) (h : H) (i : I)
    (hw : 0 < mu h * lam h i) :
    err h i ≤ structuralDefect mu lam err / (mu h * lam h i) := by
  classical
  have h1 : lam h i * err h i ≤ historyDefect lam err h := by
    unfold historyDefect
    exact Finset.single_le_sum (f := fun j => lam h j * err h j)
      (fun j _ => mul_nonneg (hl h j) (he h j)) (Finset.mem_univ i)
  have h2 : mu h * historyDefect lam err h ≤ structuralDefect mu lam err := by
    unfold structuralDefect
    exact Finset.single_le_sum (f := fun j => mu j * historyDefect lam err j)
      (fun j _ => mul_nonneg (hm j) (Finset.sum_nonneg
        (fun k _ => mul_nonneg (hl j k) (he j k)))) (Finset.mem_univ h)
  apply (le_div_iff₀ hw).2
  calc
    _ = mu h * (lam h i * err h i) := by ring
    _ ≤ mu h * historyDefect lam err h := mul_le_mul_of_nonneg_left h1 (hm h)
    _ ≤ _ := h2

/- Paper: Definition 765 "Homomorphism defect" (Section 8.6). -/
theorem bad_history_mass_le (mu e : H → ℝ) (u : ℝ) (hu : 0 < u)
    (hm : ∀ h, 0 ≤ mu h) (he : ∀ h, 0 ≤ e h) :
    (∑ h ∈ univ.filter (fun h => u ≤ e h), mu h) ≤ (∑ h, mu h * e h) / u := by
  classical
  apply (le_div_iff₀ hu).2
  rw [Finset.sum_mul]
  calc
    _ ≤ ∑ h ∈ univ.filter (fun h => u ≤ e h), mu h * e h :=
      Finset.sum_le_sum (fun h hh => mul_le_mul_of_nonneg_left
        (Finset.mem_filter.mp hh).2 (hm h))
    _ ≤ ∑ h, mu h * e h := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.filter_subset _ _) (fun h _ _ => mul_nonneg (hm h) (he h))

/- Paper: Proposition 775 "Estimate of the defect along the trajectory" (Section 8.8). -/
theorem natural_weighted_bound {X : Type*} [Fintype X]
    (w p err kl : X → ℝ) (kappa : ℝ)
    (hw : ∀ x, 0 ≤ w x) (hk : ∀ x, 0 ≤ kl x)
    (he : ∀ x, err x ≤ kl x) (hwp : ∀ x, w x ≤ kappa * p x) :
    ∑ x, w x * err x ≤ kappa * ∑ x, p x * kl x := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro x _
  calc
    _ ≤ w x * kl x := mul_le_mul_of_nonneg_left (he x) (hw x)
    _ ≤ (kappa * p x) * kl x := mul_le_mul_of_nonneg_right (hwp x) (hk x)
    _ = _ := by ring

/- Paper: Definition 794 "Accommodation homomorphism" (Section 8.13). -/
theorem individual_error_tends_zero (mu : H → ℝ) (lam : H → I → ℝ)
    (err : ℕ → H → I → ℝ) (hm : ∀ h, 0 ≤ mu h)
    (hl : ∀ h i, 0 ≤ lam h i) (he : ∀ n h i, 0 ≤ err n h i)
    (h : H) (i : I) (hw : 0 < mu h * lam h i)
    (hD : Tendsto (fun n => structuralDefect mu lam (err n)) atTop (𝓝 0)) :
    Tendsto (fun n => err n h i) atTop (𝓝 0) := by
  have ht : Tendsto (fun n => structuralDefect mu lam (err n) / (mu h * lam h i))
      atTop (𝓝 0) := by
    simpa using hD.div_const (mu h * lam h i)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun n => he n h i) (fun n => individual_error_le mu lam (err n) hm hl (he n) h i hw)

end Catalogue

section Trajectory
variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

-- 59: exact finite path bound, with jumps and the actual risk-energy budget.
/- Paper: Proposition 775 "Estimate of the defect along the trajectory" (Section 8.8). -/
theorem step_energy (Delta : ℕ → ℝ) (theta : ℕ → E) (eta : ℝ)
    (h : ∀ n, ‖theta (n+1) - theta n‖^2 ≤ 2*eta*(Delta n-Delta (n+1)))
    (N : ℕ) :
    ∑ t ∈ range N, ‖theta (t+1) - theta t‖^2 ≤ 2*eta*(Delta 0-Delta N) := by
  induction N with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ]
      linarith [h n]

/- Paper: Proposition 775 "Estimate of the defect along the trajectory" (Section 8.8). -/
theorem path_error (theta : ℕ → E) (X Vres : ℕ → V)
    (Delta b jump : ℕ → ℝ) (eta kappa : ℝ)
    (he : 0 < eta) (hk : 0 ≤ kappa) (hd : ∀ n, 0 ≤ Delta n)
    (hb : ∀ n, 0 ≤ b n) (hj : ∀ n, 0 ≤ jump n)
    (hx : ∀ n, ‖X n‖^2 ≤ kappa*Delta n)
    (hstep : ∀ n, ‖theta (n+1)-theta n‖^2 ≤ 2*eta*(Delta n-Delta (n+1)))
    (hv : ∀ n, ‖Vres (n+1)-Vres n‖ ≤
      b n*‖theta (n+1)-theta n‖+jump n) (N : ℕ) :
    ‖X N+Vres N‖ ≤ Real.sqrt (kappa*Delta N)+‖Vres 0‖+
      Real.sqrt (2*eta*(Delta 0-Delta N)*(∑ t ∈ range N, (b t)^2))+
      ∑ t ∈ range N, jump t := by
  have hlen : ∀ n, ‖Vres n‖ ≤ ‖Vres 0‖+
      (∑ t ∈ range n, b t*‖theta (t+1)-theta t‖)+(∑ t ∈ range n, jump t) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
        rw [Finset.sum_range_succ, Finset.sum_range_succ]
        have htri : ‖Vres (n+1)‖ ≤ ‖Vres (n+1)-Vres n‖+‖Vres n‖ := by
          calc
            _ = ‖(Vres (n+1)-Vres n)+Vres n‖ := by rw [sub_add_cancel]
            _ ≤ _ := norm_add_le _ _
        linarith [hv n]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (range N) b
    (fun t => ‖theta (t+1)-theta t‖)
  have hb2 : 0 ≤ ∑ t ∈ range N, (b t)^2 :=
    Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hprod := mul_le_mul_of_nonneg_left (step_energy Delta theta eta hstep N) hb2
  have hsq : (∑ t ∈ range N, b t*‖theta (t+1)-theta t‖)^2 ≤
      2*eta*(Delta 0-Delta N)*(∑ t ∈ range N, (b t)^2) := by
    calc
      _ ≤ (∑ t ∈ range N, (b t)^2)*(∑ t ∈ range N, ‖theta (t+1)-theta t‖^2) := hcs
      _ ≤ (∑ t ∈ range N, (b t)^2)*(2*eta*(Delta 0-Delta N)) := hprod
      _ = _ := by ring
  have hc := Real.le_sqrt_of_sq_le hsq
  have hn := Real.le_sqrt_of_sq_le (hx N)
  linarith [norm_add_le (X N) (Vres N), hlen N]

-- Link to the actual full gradient step and the previously proved descent bound.
/- Paper: Proposition 775 "Estimate of the defect along the trajectory" (Section 8.8). -/
theorem gradient_step_energy (theta g : ℕ → E) (Delta : ℕ → ℝ) (eta : ℝ)
    (he : 0 < eta)
    (hs : ∀ n, theta (n+1) = theta n-eta • g n)
    (hr : ∀ n, Delta (n+1) ≤ Delta n-eta/2*‖g n‖^2) :
    ∀ n, ‖theta (n+1)-theta n‖^2 ≤ 2*eta*(Delta n-Delta (n+1)) := by
  intro n
  rw [hs n, show theta n-eta • g n-theta n = -(eta • g n) by abel,
    norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos he]
  have h := mul_le_mul_of_nonneg_left (hr n) (show 0 ≤ 2*eta by positivity)
  nlinarith

end Trajectory

section Acquisition
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

-- 60: the price of an admissible tangent improvement implies a gradient bound.
/- Paper: Theorem 777 "Gradient training under a comparison of the cost of acquisition" (Section 8.9). -/
theorem acquisition_gradient_bound (g u : E) (L K : ℝ)
    (hL : 0 < L) (hK : 0 < K)
    (hdir : @inner ℝ E _ g u ≤ -L) (hcost : ‖u‖^2 ≤ K*L) :
    L ≤ K*‖g‖^2 := by
  have hi := real_inner_le_norm (-g) u
  rw [inner_neg_left, norm_neg] at hi
  have ha : L ≤ ‖g‖*‖u‖ := by linarith
  have hs : L^2 ≤ (‖g‖*‖u‖)^2 := by
    have h := mul_le_mul ha ha hL.le (by positivity : 0 ≤ ‖g‖*‖u‖)
    simpa [pow_two] using h
  have hc := mul_le_mul_of_nonneg_left hcost (sq_nonneg ‖g‖)
  have h' : L*L ≤ L*(K*‖g‖^2) := by nlinarith
  exact (mul_le_mul_left hL).mp h'

/- Paper: Theorem 777 "Gradient training under a comparison of the cost of acquisition" (Section 8.9). -/
theorem acquisition_geometric (L : ℕ → ℝ) (q : ℝ)
    (hq : 0 ≤ q) (h : ∀ n, L (n+1) ≤ q*L n) (n : ℕ) :
    L n ≤ q^n*L 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
      calc
        L (n+1) ≤ q*L n := h n
        _ ≤ q*(q^n*L 0) := mul_le_mul_of_nonneg_left ih hq
        _ = q^(n+1)*L 0 := by rw [pow_succ]; ring

/- Paper: Theorem 777 "Gradient training under a comparison of the cost of acquisition" (Section 8.9). -/
theorem acquisition_risk_tends_zero (L : ℕ → ℝ) (q : ℝ)
    (hq : 0 ≤ q) (hq1 : q < 1) (hn : ∀ n, 0 ≤ L n)
    (h : ∀ n, L (n+1) ≤ q*L n) :
    Tendsto L atTop (𝓝 0) := by
  have ht : Tendsto (fun n : ℕ => q^n*L 0) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq hq1).mul_const (L 0)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht hn
    (acquisition_geometric L q hq h)

-- (43.9) in multiplied form. No division by the zero gradient.
/- Paper: Theorem 777 "Gradient training under a comparison of the cost of acquisition" (Section 8.9). -/
theorem acquisition_length_step (L Lnext K eta gn : ℝ)
    (hL : 0 ≤ L) (hLn : 0 ≤ Lnext) (hK : 0 < K) (he : 0 < eta)
    (hg : 0 ≤ gn) (hprice : L ≤ K*gn^2)
    (hdec : Lnext ≤ L-eta/2*gn^2) :
    eta*gn ≤ 4*Real.sqrt K*(Real.sqrt L-Real.sqrt Lnext) := by
  have hs : Real.sqrt Lnext ≤ Real.sqrt L := Real.sqrt_le_sqrt (by
    have h : 0 ≤ eta/2*gn^2 := by positivity
    linarith)
  have hdiff : 0 ≤ Real.sqrt L-Real.sqrt Lnext := sub_nonneg.mpr hs
  have hgrad : Real.sqrt L ≤ Real.sqrt K*gn := by
    calc
      _ ≤ Real.sqrt (K*gn^2) := Real.sqrt_le_sqrt hprice
      _ = _ := by rw [Real.sqrt_mul hK.le, Real.sqrt_sq_eq_abs, abs_of_nonneg hg]
  by_cases hz : gn = 0
  · rw [hz, mul_zero]
    positivity
  have hgp : 0 < gn := lt_of_le_of_ne hg (Ne.symm hz)
  have h1 := mul_le_mul_of_nonneg_left (show Real.sqrt L+Real.sqrt Lnext ≤
      2*Real.sqrt L by linarith) hdiff
  have h2 := mul_le_mul_of_nonneg_left (show 2*Real.sqrt L ≤
      2*(Real.sqrt K*gn) by linarith) hdiff
  have h3 : eta*gn^2 ≤ 4*Real.sqrt K*gn*(Real.sqrt L-Real.sqrt Lnext) := by
    calc
      _ ≤ 2*(L-Lnext) := by linarith
      _ = 2*((Real.sqrt L-Real.sqrt Lnext)*(Real.sqrt L+Real.sqrt Lnext)) := by
        nlinarith [Real.sq_sqrt hL, Real.sq_sqrt hLn]
      _ ≤ 2*((Real.sqrt L-Real.sqrt Lnext)*(2*Real.sqrt L)) :=
        mul_le_mul_of_nonneg_left h1 (by norm_num)
      _ ≤ 2*((Real.sqrt L-Real.sqrt Lnext)*(2*(Real.sqrt K*gn))) :=
        mul_le_mul_of_nonneg_left h2 (by norm_num)
      _ = _ := by ring
  apply (mul_le_mul_right hgp).mp
  convert h3 using 1 <;> ring

/- Paper: Theorem 777 "Gradient training under a comparison of the cost of acquisition" (Section 8.9). -/
theorem acquisition_distance_bound (theta : ℕ → E) (L : ℕ → ℝ) (K : ℝ)
    (h : ∀ n, dist (theta n) (theta (n+1)) ≤
      4*Real.sqrt K*(Real.sqrt (L n)-Real.sqrt (L (n+1)))) :
    ∀ n, dist (theta 0) (theta n) ≤
      4*Real.sqrt K*(Real.sqrt (L 0)-Real.sqrt (L n)) := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
      have ht := dist_triangle (theta 0) (theta n) (theta (n+1))
      linarith [h n]

/- Paper: Theorem 777 "Gradient training under a comparison of the cost of acquisition" (Section 8.9). -/
theorem acquisition_stays_in_ball (theta : ℕ → E) (L : ℕ → ℝ) (K : ℝ)
    (hK : 0 ≤ K)
    (h : ∀ n, dist (theta 0) (theta n) ≤ 4*Real.sqrt K*Real.sqrt (L 0) →
      dist (theta n) (theta (n+1)) ≤
        4*Real.sqrt K*(Real.sqrt (L n)-Real.sqrt (L (n+1)))) :
    ∀ n, dist (theta 0) (theta n) ≤
      4*Real.sqrt K*(Real.sqrt (L 0)-Real.sqrt (L n)) := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
      have hb : dist (theta 0) (theta n) ≤ 4*Real.sqrt K*Real.sqrt (L 0) := by
        have hp : 0 ≤ 4*Real.sqrt K*Real.sqrt (L n) := by positivity
        linarith
      have ht := dist_triangle (theta 0) (theta n) (theta (n+1))
      linarith [h n hb]

/- Paper: Theorem 777 "Gradient training under a comparison of the cost of acquisition" (Section 8.9). -/
theorem acquisition_converges [CompleteSpace E] (theta : ℕ → E) (L : ℕ → ℝ)
    (K : ℝ)
    (h : ∀ n, dist (theta n) (theta (n+1)) ≤
      4*Real.sqrt K*(Real.sqrt (L n)-Real.sqrt (L (n+1)))) :
    ∃ thetaStar : E, Tendsto theta atTop (𝓝 thetaStar) := by
  have hs : ∀ n, ∑ t ∈ range n, dist (theta t) (theta (t+1)) ≤
      4*Real.sqrt K*(Real.sqrt (L 0)-Real.sqrt (L n)) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
        rw [Finset.sum_range_succ]
        linarith [h n]
  have hb : ∀ n, ∑ t ∈ range n, dist (theta t) (theta (t+1)) ≤
      4*Real.sqrt K*Real.sqrt (L 0) := by
    intro n
    have hp : 0 ≤ 4*Real.sqrt K*Real.sqrt (L n) := by positivity
    linarith [hs n]
  have hsum := summable_of_sum_range_le
    (f := fun n => dist (theta n) (theta (n+1))) (fun _ => dist_nonneg) hb
  exact cauchySeq_tendsto_of_complete (cauchySeq_of_summable_dist hsum)

-- The bound (43.7), using a price-controlled displacement, not a premise of
-- correct mixed computation. X,V refer to independently specified tests.
/- Paper: Theorem 777 "Gradient training under a comparison of the cost of acquisition" (Section 8.9). -/
theorem acquisition_composition_bound {V : Type*} [NormedAddCommGroup V]
    (X Vr Vl : V) (kappa d L0 Lt s : ℝ)
    (hk : 0 ≤ kappa) (hd : 0 ≤ d) (hL : 0 ≤ Lt)
    (hx : ‖X‖^2 ≤ kappa*(d+Lt))
    (hv : ‖Vr‖ ≤ ‖Vl‖+s*(Real.sqrt L0-Real.sqrt Lt)) :
    ‖X+Vr‖ ≤ Real.sqrt (kappa*d)+‖Vl‖+s*Real.sqrt L0+
      (Real.sqrt kappa-s)*Real.sqrt Lt := by
  have hr : Real.sqrt (d+Lt) ≤ Real.sqrt d+Real.sqrt Lt := by
    apply (Real.sqrt_le_iff).2
    constructor
    · positivity
    · have hp : 0 ≤ Real.sqrt d*Real.sqrt Lt := by positivity
      nlinarith [Real.sq_sqrt hd, Real.sq_sqrt hL]
  have hx' := Real.le_sqrt_of_sq_le hx
  rw [Real.sqrt_mul hk] at hx'
  have hmul := mul_le_mul_of_nonneg_left hr (Real.sqrt_nonneg kappa)
  rw [Real.sqrt_mul hk]
  linarith [norm_add_le X Vr]

/- Paper: Theorem 777 "Gradient training under a comparison of the cost of acquisition" (Section 8.9). -/
theorem strict_composition_gain (initial final lower upper : ℝ)
    (hi : 0 ≤ initial) (hf : 0 ≤ final)
    (hl : lower ≤ initial) (hu : final ≤ upper)
    (hup : 0 ≤ upper) (hgap : upper < lower) :
    (1-final^2)-(1-initial^2) ≥ lower^2-upper^2 ∧
      0 < lower^2-upper^2 := by
  have hln : 0 ≤ lower := by linarith
  have h1 : lower^2 ≤ initial^2 := by
    simpa [pow_two] using mul_le_mul hl hl hln hi
  have h2 : final^2 ≤ upper^2 := by
    simpa [pow_two] using mul_le_mul hu hu hf hup
  constructor
  · linarith
  · nlinarith [mul_pos (sub_pos.mpr hgap) (show 0 < lower+upper by linarith)]

end Acquisition

section Probability
variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]

-- 61: finite-law Markov and union bound; the continuous-law bridge uses
-- the same moment bounds with the measure-theoretic Markov inequality.
/- Paper: Corollary 780 "Probabilistic estimate of the decrease of the defect" (Section 8.10). -/
theorem finite_markov (p f : Ω → ℝ) (v : ℝ) (hv : 0 < v)
    (hp : ∀ x, 0 ≤ p x) (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ univ.filter (fun x => v ≤ f x), p x ≤ (∑ x, p x*f x)/v :=
  bad_history_mass_le p f v hv hp hf

/- Paper: Corollary 780 "Probabilistic estimate of the decrease of the defect" (Section 8.10). -/
theorem finite_union_bound (p : Ω → ℝ) (A B : Finset Ω)
    (hp : ∀ x, 0 ≤ p x) :
    ∑ x ∈ A ∪ B, p x ≤ (∑ x ∈ A, p x)+(∑ x ∈ B, p x) := by
  classical
  rw [← Finset.sum_union_inter]
  have h : 0 ≤ ∑ x ∈ A ∩ B, p x := Finset.sum_nonneg (fun x _ => hp x)
  linarith

/- Paper: Corollary 780 "Probabilistic estimate of the decrease of the defect" (Section 8.10). -/
theorem probability_gain_bound (initial final X0 v x F0 B0 : ℝ)
    (hi : 0 ≤ initial) (hf : 0 ≤ final) (hv : 0 ≤ v) (hx : 0 ≤ x)
    (hF : 0 ≤ F0) (hB : B0 = X0-x-v) (hinit : X0-x-v ≤ initial)
    (hfinal : final ≤ F0) (hgap : F0 < B0) :
    1-final^2 ≥ 1-F0^2 ∧
    (1-final^2)-(1-initial^2) ≥ B0^2-F0^2 ∧ 0 < B0^2-F0^2 := by
  have hu : final^2 ≤ F0^2 := by
    simpa [pow_two] using mul_le_mul hfinal hfinal hf hF
  have hh := strict_composition_gain initial final B0 F0 hi hf
    (by linarith) hfinal hF hgap
  exact ⟨by linarith, hh.1, hh.2⟩

end Probability

section Direction
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

-- 62: alignment of the natural gradient and the testing gradient.
/- Paper: Theorem 788 "Differential condition for the decrease of the defect" (Section 8.11). -/
theorem directional_alignment (a b w g : E) (rho m S bound : ℝ)
    (hr : 0 ≤ rho) (hr1 : rho < 1) (hm : 0 ≤ m) (hS : 0 ≤ S)
    (hb : ‖b‖ ≤ rho*‖a‖) (hw : ‖w‖ ≤ bound)
    (hco : m*S ≤ ‖a‖^2) (hg : g = a+b+w) :
    @inner ℝ E _ ((2:ℝ) • a) g ≥ (1-rho)*m*S-bound^2/(1-rho) := by
  have h1 := real_inner_le_norm a (-b)
  rw [inner_neg_right, norm_neg] at h1
  have h2 := real_inner_le_norm a (-w)
  rw [inner_neg_right, norm_neg] at h2
  have hb' := mul_le_mul_of_nonneg_left hb (norm_nonneg a)
  have hw' := mul_le_mul_of_nonneg_left hw (norm_nonneg a)
  rw [hg, real_inner_smul_left, inner_add_right, inner_add_right, real_inner_self_eq_norm_sq]
  have hraw : 2*(1-rho)*‖a‖^2-2*bound*‖a‖ ≤
      2*(‖a‖^2+@inner ℝ E _ a b+@inner ℝ E _ a w) := by nlinarith
  have hden : 0 < 1-rho := sub_pos.mpr hr1
  have hsq : (1-rho)*‖a‖^2-2*bound*‖a‖+bound^2/(1-rho) ≥ 0 := by
    have hh : ((1-rho)*‖a‖^2-2*bound*‖a‖+bound^2/(1-rho))*(1-rho) =
        ((1-rho)*‖a‖-bound)^2 := by field_simp [ne_of_gt hden]; ring
    by_contra! hn
    have hneg := mul_neg_of_neg_of_pos hn hden
    rw [hh] at hneg
    exact (not_lt_of_ge (sq_nonneg _)) hneg
  have hc := mul_le_mul_of_nonneg_left hco hden.le
  linarith

-- Directional descent with a general direction, not gradient descent on
-- the test loss. Adapted from the already proved descent lemma on a segment.
/- Paper: Theorem 788 "Differential condition for the decrease of the defect" (Section 8.11). -/
theorem directional_descent [CompleteSpace E] (D : E → ℝ) (d : E → E) (x g : E)
    (eta M : ℝ) (he : 0 < eta) (hM : 0 ≤ M)
    (hgrad : ∀ t ∈ Icc (0:ℝ) eta, HasGradientAt D (d (x-t • g)) (x-t • g))
    (hlip : ∀ t ∈ Icc (0:ℝ) eta,
      ‖d (x-t • g)-d x‖ ≤ M*‖(x-t • g)-x‖) :
    D (x-eta • g) ≤ D x-eta*@inner ℝ E _ (d x) g+M/2*eta^2*‖g‖^2 := by
  let f : ℝ → ℝ := fun t =>
    D (x-t • g)+t*@inner ℝ E _ (d x) g-M/2*t^2*‖g‖^2
  let df : ℝ → ℝ := fun t =>
    -(@inner ℝ E _ (d (x-t • g)) g)+@inner ℝ E _ (d x) g-M*t*‖g‖^2
  have hder : ∀ t ∈ Icc (0:ℝ) eta, HasDerivAt f (df t) t := by
    intro t ht
    have hline : HasDerivAt (fun z : ℝ => x-z • g) (-g) t := by
      convert (hasDerivAt_const t x).sub ((hasDerivAt_id t).smul_const g) using 1 <;> simp
    have hD : HasDerivAt (fun z : ℝ => D (x-z • g))
        (-(@inner ℝ E _ (d (x-t • g)) g)) t := by
      simpa [Function.comp_def, InnerProductSpace.toDual_apply, inner_neg_right] using
        (hgrad t ht).hasFDerivAt.comp_hasDerivAt (f := fun z : ℝ => x-z • g) t hline
    have hlin : HasDerivAt (fun y : ℝ => y*@inner ℝ E _ (d x) g)
        (@inner ℝ E _ (d x) g) t := by
      simpa only [id_eq, one_mul] using (hasDerivAt_id t).mul_const (@inner ℝ E _ (d x) g)
    have hquad : HasDerivAt (fun y : ℝ => M/2*y^2*‖g‖^2)
        (M*t*‖g‖^2) t := by
      have hh := (((hasDerivAt_id t).pow 2).const_mul (M/2)).mul_const (‖g‖^2)
      convert hh using 1
      · norm_num [id] <;> ring <;> simp
    exact (hD.add hlin).sub hquad
  have hn : ∀ t ∈ Icc (0:ℝ) eta, df t ≤ 0 := by
    intro t ht
    have heq : (x-t • g)-x = -(t • g) := by abel
    have h := hlip t ht
    rw [heq, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1] at h
    have hi := real_inner_le_norm (-(d (x-t • g)-d x)) g
    rw [norm_neg, inner_neg_left, inner_sub_left] at hi
    have hm := mul_le_mul_of_nonneg_right h (norm_nonneg g)
    dsimp [df]
    nlinarith
  have hc : ContinuousOn f (Icc (0:ℝ) eta) :=
    fun t ht => (hder t ht).continuousAt.continuousWithinAt
  have ha : AntitoneOn f (Icc (0:ℝ) eta) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) hc
    · intro t ht
      exact (hder t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [(hder t (interior_subset ht)).deriv]
      exact hn t (interior_subset ht)
  have h := ha (show (0:ℝ) ∈ Icc 0 eta from ⟨le_rfl,he.le⟩)
    (show eta ∈ Icc 0 eta from ⟨he.le,le_rfl⟩) he.le
  dsimp [f] at h
  simp only [zero_smul, sub_zero, zero_mul, zero_pow (by decide : 2 ≠ 0), add_zero] at h
  linarith

/- Paper: Theorem 788 "Differential condition for the decrease of the defect" (Section 8.11);
   Definition 800 "Conditions of accommodation" (Section 8.14);
   Theorem 801 "Accommodative homomorphism" (Section 8.14). -/
theorem directed_growth_step (D Dnext eta rho m S bound M gn innerDG : ℝ)
    (he : 0 < eta) (halign : (1-rho)*m*S-bound^2/(1-rho) ≤ innerDG)
    (htaylor : Dnext ≤ D-eta*innerDG+M/2*eta^2*gn^2) :
    (1-Dnext)-(1-D) ≥ eta*(1-rho)*m*S-
      (eta*bound^2/(1-rho)+M*eta^2/2*gn^2) := by
  have h := mul_le_mul_of_nonneg_left halign he.le
  calc
    (1-Dnext)-(1-D) = D-Dnext := by ring
    _ ≥ eta*innerDG-M/2*eta^2*gn^2 := by linarith only [htaylor]
    _ ≥ eta*((1-rho)*m*S-bound^2/(1-rho))-M/2*eta^2*gn^2 :=
      sub_le_sub_right h _
    _ = _ := by ring

end Direction

section Limit

-- 63: summation and convergence with summable nonnegative defects.
/- Paper: Corollary 789 "Limiting defect under directed decrease" (Section 8.11). -/
theorem directed_sum_bound (C S r : ℕ → ℝ) (a : ℝ)
    (ha : 0 < a) (hC : ∀ n, C n ≤ 1)
    (h : ∀ n, C (n+1)-C n ≥ a*S n-r n) (N : ℕ) :
    ∑ n ∈ range N, S n ≤ (1-C 0+∑ n ∈ range N, r n)/a := by
  have hs : ∀ n, a*(∑ k ∈ range n, S k) ≤ C n-C 0+(∑ k ∈ range n, r k) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
        rw [Finset.sum_range_succ, Finset.sum_range_succ]
        linarith [h n]
  apply (le_div_iff₀ ha).2
  linarith [hs N,hC N]

/- Paper: Corollary 789 "Limiting defect under directed decrease" (Section 8.11). -/
theorem directed_summable (C S r : ℕ → ℝ) (a : ℝ)
    (ha : 0 < a) (hC : ∀ n, C n ≤ 1) (hS : ∀ n, 0 ≤ S n)
    (hr : ∀ n, 0 ≤ r n) (hrs : Summable r)
    (h : ∀ n, C (n+1)-C n ≥ a*S n-r n) :
    Summable S := by
  apply summable_of_sum_range_le hS (c := (1-C 0+∑' n, r n)/a)
  intro N
  have hsum : ∑ n ∈ range N, r n ≤ ∑' n, r n :=
    hrs.sum_le_tsum (range N) (fun n _ => hr n)
  exact (directed_sum_bound C S r a ha hC h N).trans
    (div_le_div_of_nonneg_right (by linarith) ha.le)

/- Paper: Corollary 789 "Limiting defect under directed decrease" (Section 8.11). -/
theorem directed_composition_converges (C S r : ℕ → ℝ) (a : ℝ)
    (ha : 0 < a) (hC : ∀ n, C n ≤ 1) (hS : ∀ n, 0 ≤ S n)
    (hr : ∀ n, 0 ≤ r n) (hrs : Summable r)
    (h : ∀ n, C (n+1)-C n ≥ a*S n-r n) :
    ∃ c : ℝ, Tendsto C atTop (𝓝 c) := by
  let f : ℕ → ℝ := fun n => C n+∑ k ∈ range n, r k
  have hm : Monotone f := monotone_nat_of_le_succ (fun n => by
    dsimp [f]
    rw [Finset.sum_range_succ]
    have hp : 0 ≤ a*S n := mul_nonneg ha.le (hS n)
    linarith [h n])
  have hb : BddAbove (Set.range f) := by
    refine ⟨1+∑' n, r n, ?_⟩
    rintro _ ⟨n,rfl⟩
    have hs : ∑ k ∈ range n, r k ≤ ∑' k, r k :=
      hrs.sum_le_tsum (range n) (fun k _ => hr k)
    dsimp [f]
    linarith [hC n]
  have ht := tendsto_atTop_ciSup hm hb
  have hrT := hrs.hasSum.tendsto_sum_nat
  refine ⟨(⨆ n, f n)-∑' k, r k, ?_⟩
  have hh := ht.sub hrT
  convert hh using 1
  ext n
  simp [f]

/- Paper: Corollary 789 "Limiting defect under directed decrease" (Section 8.11). -/
theorem covered_history_tends_zero (S e : ℕ → ℝ) (c : ℝ)
    (hc : 0 < c) (hs : Tendsto S atTop (𝓝 0)) (he : ∀ n, 0 ≤ e n)
    (h : ∀ᶠ n in atTop, c*e n ≤ S n) :
    Tendsto e atTop (𝓝 0) := by
  have ht : Tendsto (fun n => S n/c) atTop (𝓝 0) := by
    simpa using hs.div_const c
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (Eventually.of_forall he) ?_
  filter_upwards [h] with n hn
  exact (le_div_iff₀ hc).2 (by simpa [mul_comm] using hn)

/- Paper: Corollary 789 "Limiting defect under directed decrease" (Section 8.11). -/
theorem contraction_convolution (D r : ℕ → ℝ) (beta : ℝ)
    (hb : 0 ≤ beta) (h : ∀ n, D (n+1) ≤ beta*D n+r n) (n : ℕ) :
    D n ≤ beta^n*D 0+∑ j ∈ range n, beta^(n-1-j)*r j := by
  induction n with
  | zero => simp
  | succ n ih =>
      calc
        _ ≤ beta*D n+r n := h n
        _ ≤ beta*(beta^n*D 0+∑ j ∈ range n, beta^(n-1-j)*r j)+r n :=
          add_le_add_right (mul_le_mul_of_nonneg_left ih hb) _
        _ = _ := by
          rw [Finset.sum_range_succ, mul_add, Finset.mul_sum, pow_succ]
          have hs : (∑ j ∈ range n, beta*(beta^(n-1-j)*r j)) =
              ∑ j ∈ range n, beta^(n+1-1-j)*r j := by
            apply Finset.sum_congr rfl
            intro j hj
            have hj' := Finset.mem_range.mp hj
            have hh : n+1-1-j = (n-1-j)+1 := by omega
            rw [hh,pow_succ]
            ring
          rw [hs]
          have hz : n+1-1-n = 0 := by omega
          rw [hz,pow_zero,one_mul]
          ring

/- Paper: Corollary 789 "Limiting defect under directed decrease" (Section 8.11). -/
theorem contraction_tends_zero (D r : ℕ → ℝ) (beta : ℝ)
    (hb : 0 ≤ beta) (hb1 : beta < 1) (hD : ∀ n, 0 ≤ D n)
    (hr : ∀ n, 0 ≤ r n) (hrs : Summable r)
    (h : ∀ n, D (n+1) ≤ beta*D n+r n) :
    Tendsto D atTop (𝓝 0) := by
  have hc : 0 < 1-beta := sub_pos.mpr hb1
  have hs : ∀ n, (1-beta)*(∑ k ∈ range n, D k) ≤
      D 0-D n+∑ k ∈ range n, r k := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
        rw [Finset.sum_range_succ,Finset.sum_range_succ]
        linarith [h n]
  have hsum : Summable D := by
    apply summable_of_sum_range_le hD (c := (D 0+∑' n, r n)/(1-beta))
    intro n
    have hrb := hrs.sum_le_tsum (range n) (fun k _ => hr k)
    apply (le_div_iff₀ hc).2
    linarith [hs n,hD n]
  exact hsum.tendsto_atTop_zero

-- 64: a persistent error at positive execution advantage contradicts (43.12).
/- Paper: Proposition 793 "The saving at execution does not determine the trajectory" (Section 8.12). -/
theorem persistent_error_obstruction (C S r : ℕ → ℝ) (a c : ℝ)
    (ha : 0 < a) (hc : 0 < c) (hC : ∀ n, C n ≤ 1)
    (hS : ∀ n, 0 ≤ S n) (hr : ∀ n, 0 ≤ r n) (hrs : Summable r)
    (hbad : ∀ᶠ n in atTop, c ≤ S n) :
    ¬ (∀ n, C (n+1)-C n ≥ a*S n-r n) := by
  intro h
  have hs := (directed_summable C S r a ha hC hS hr hrs h).tendsto_atTop_zero
  have hsmall : ∀ᶠ n in atTop, S n < c := hs.eventually (gt_mem_nhds hc)
  have hfalse : ∀ᶠ n : ℕ in atTop, False := by
    filter_upwards [hbad,hsmall] with n hn hm
    exact (not_lt_of_ge hn) hm
  obtain ⟨N,hN⟩ := eventually_atTop.1 hfalse
  exact hN N le_rfl

-- The price comparison is on the declared complete-group budget, not FLOPs.
/- Paper: Proposition 793 "The saving at execution does not determine the trajectory" (Section 8.12). -/
theorem bypass_price_gap (a0 LR Rnorm readPrice : ℝ)
    (ha : 0 < a0) (hLR : 0 ≤ LR) (hR : 0 ≤ Rnorm)
    (hbound : 2*a0 ≤ Real.sqrt 2*LR*Rnorm)
    (hread : readPrice ≤ (11/10)*a0) :
    LR*Rnorm-readPrice ≥ (Real.sqrt 2-11/10)*a0 ∧ 0 < LR*Rnorm-readPrice := by
  have hroot : Real.sqrt 2*Real.sqrt 2 = 2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  have hp : 0 < Real.sqrt (2:ℝ) := Real.sqrt_pos.2 (by norm_num)
  have hcost : Real.sqrt 2*a0 ≤ LR*Rnorm := by
    have hh : 2*(Real.sqrt 2*a0) ≤ 2*(LR*Rnorm) := calc
      _ = Real.sqrt 2*(2*a0) := by ring
      _ ≤ Real.sqrt 2*(Real.sqrt 2*LR*Rnorm) := mul_le_mul_of_nonneg_left hbound hp.le
      _ = _ := by calc
        _ = (Real.sqrt 2*Real.sqrt 2)*(LR*Rnorm) := by ring
        _ = _ := by rw [hroot]
    linarith
  have hs : (11/10:ℝ) < Real.sqrt 2 := by
    apply (Real.lt_sqrt (by norm_num)).2
    norm_num
  constructor
  · linarith
  · nlinarith [mul_pos (sub_pos.mpr hs) ha]

-- A wrong common response cannot approximate two separated target laws.
/- Paper: Theorem 787 "Exact discrete functional factor at a nonzero error" (Section 8.10);
   Proposition 793 "The saving at execution does not determine the trajectory" (Section 8.12). -/
theorem separation_from_common_response {V : Type*} [PseudoMetricSpace V]
    (p q z : V) (gamma : ℝ) (h : gamma ≤ dist p q) :
    gamma/2 ≤ max (dist p z) (dist q z) := by
  have ht := dist_triangle p z q
  rw [dist_comm z q] at ht
  linarith [le_max_left (dist p z) (dist q z), le_max_right (dist p z) (dist q z)]

-- Divergent saving: if the defect decreases by a times the weighted saving up to
-- a summable remainder, and the smallest saving g has a divergent sum, the defect
-- tends to zero (the deterministic case of the Robbins-Siegmund argument).
/- Paper: Theorem 801 "Accommodative homomorphism" (Section 8.14). -/
theorem divergent_saving_defect_tends_zero (D S g r : ℕ → ℝ) (a : ℝ)
    (ha : 0 < a) (hD : ∀ n, 0 ≤ D n) (hg : ∀ n, 0 ≤ g n)
    (hgS : ∀ n, g n*D n ≤ S n) (hr : ∀ n, 0 ≤ r n) (hrs : Summable r)
    (h : ∀ n, D (n+1) ≤ D n-a*S n+r n) (hdiv : ¬ Summable g) :
    Tendsto D atTop (𝓝 0) := by
  have hS : ∀ n, 0 ≤ S n := fun n => (mul_nonneg (hg n) (hD n)).trans (hgS n)
  have hC : ∀ n, 1-D n ≤ 1 := fun n => by linarith [hD n]
  have hstep : ∀ n, (1-D (n+1))-(1-D n) ≥ a*S n-r n := fun n => by
    linarith [h n]
  have hsum := directed_summable (fun n => 1-D n) S r a ha hC hS hr hrs hstep
  obtain ⟨c,hc⟩ := directed_composition_converges (fun n => 1-D n) S r a ha hC
    hS hr hrs hstep
  have hDlim : Tendsto D atTop (𝓝 (1-c)) := by
    have hconst : Tendsto (fun _ : ℕ => (1:ℝ)) atTop (𝓝 1) := tendsto_const_nhds
    simpa using hconst.sub hc
  have hL : 0 ≤ 1-c := ge_of_tendsto' hDlim hD
  rcases hL.eq_or_lt with h0 | hpos
  · rw [← h0] at hDlim
    exact hDlim
  · exfalso
    have hhalf : 0 < (1-c)/2 := by linarith
    have hev : ∀ᶠ n in atTop, (1-c)/2 < D n :=
      hDlim.eventually (lt_mem_nhds (by linarith))
    obtain ⟨N,hN⟩ := eventually_atTop.1 hev
    have hbound : ∀ n, g (n+N) ≤ S (n+N)/((1-c)/2) := fun n =>
      (le_div_iff₀ hhalf).2 ((mul_le_mul_of_nonneg_left
        (hN (n+N) (Nat.le_add_left N n)).le (hg _)).trans (hgS _))
    have hsN : Summable (fun n => S (n+N)/((1-c)/2)) :=
      ((summable_nat_add_iff N).2 hsum).div_const _
    have hgN : Summable (fun n => g (n+N)) :=
      Summable.of_nonneg_of_le (fun n => hg _) hbound hsN
    exact hdiv ((summable_nat_add_iff N).1 hgN)

end Limit
end
end LTIntRelease.LTInt.P07.Asymptotic
