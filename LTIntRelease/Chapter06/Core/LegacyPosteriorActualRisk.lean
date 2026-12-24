/- Formation and reuse of semantic structures.
In the paper: Appendix G.4.
Related paper statements: Proposition 835. -/
import LTIntRelease.Chapter06.Core.LegacyStagedDonorContinuity

namespace LTIntRelease.LTInt.P05

open Finset Matrix LTIntRelease.LTInt.P04 LTIntRelease.LTInt.P01R

open scoped BigOperators

noncomputable section

section Probability

variable {Y : Type*} [Fintype Y]

-- For normalized probability vectors each coordinate difference is
-- bounded by TV (singleton event). Thus the exact constant is 2,
-- not 4 from the unrefined l1/l2 inequality.

theorem posterior_coordinate_TV (p q : Y→ℝ)
    (hm : ∑ y,p y=∑ y,q y) (y : Y) : |p y-q y|≤totalVariation p q := by
  classical
  simpa using event_diff_le_tv p q {y} hm

theorem posterior_squared_difference_TV (p q : Y→ℝ)
    (hm : ∑ y,p y=∑ y,q y) :
    ∑ y,(p y-q y)^2≤2*(totalVariation p q)^2 := by
  calc
    _≤∑ y,totalVariation p q*|p y-q y| := by
      apply Finset.sum_le_sum
      intro y _
      rw [← sq_abs (p y-q y),pow_two]
      exact mul_le_mul_of_nonneg_right (posterior_coordinate_TV p q hm y) (abs_nonneg _)
    _=2*(totalVariation p q)^2 := by
      rw [← Finset.mul_sum]
      unfold totalVariation
      ring

theorem posterior_squared_difference_KL (p q : Y→ℝ)
    (hp : ∀ y,0≤p y) (hq : ∀ y,0<q y)
    (hp1 : ∑ y,p y=1) (hq1 : ∑ y,q y=1) :
    ∑ y,(p y-q y)^2≤finiteKL p q :=
  (posterior_squared_difference_TV p q (hp1.trans hq1.symm)).trans
    (finite_pinsker p q hp hq hp1 hq1)

end Probability

section Posterior

variable {X C S Y : Type*} [Fintype X] [Fintype C] [Fintype S] [Fintype Y]
  [DecidableEq S] [DecidableEq C] [DecidableEq Y]

-- Joint interpretation alphabet S, not a tuple of independent
-- marginals. K is a genuine column-stochastic kernel for each c.

def posteriorKernelLaw (K : C→Y→S→ℝ) (r : S→ℝ) (c : C) (y : Y) : ℝ :=
  ∑ s,K c y s*r s

theorem posterior_kernel_positive_mass (K : C→Y→S→ℝ) (r : S→ℝ)
    (hK : ∀ c y s,0≤K c y s) (hK1 : ∀ c s,∑ y,K c y s=1)
    (hr : ∀ s,0≤r s) (hr1 : ∑ s,r s=1) (c : C) :
    (∀ y,0≤posteriorKernelLaw K r c y) ∧ ∑ y,posteriorKernelLaw K r c y=1 := by
  refine ⟨fun y=>Finset.sum_nonneg (fun s _=>mul_nonneg (hK c y s) (hr s)),?_⟩
  unfold posteriorKernelLaw
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul,hK1,one_mul]
  exact hr1

def posteriorVector (r : S→ℝ) : EuclideanSpace ℝ S :=
  (WithLp.equiv 2 _).symm r

-- Isometric coordinates of the actual L²(nu;R^Y) observation space.

def posteriorObservation (nu : C→ℝ) (q : C→Y→ℝ) : EuclideanSpace ℝ (C×Y) :=
  (WithLp.equiv 2 _).symm (fun a=>Real.sqrt (nu a.1)*q a.1 a.2)

def posteriorKernelMatrix (nu : C→ℝ) (K : C→Y→S→ℝ) : Matrix (C×Y) S ℝ :=
  fun a s=>Real.sqrt (nu a.1)*K a.1 a.2 s

def posteriorKernelLinear (nu : C→ℝ) (K : C→Y→S→ℝ) :
    EuclideanSpace ℝ S→ₗ[ℝ]EuclideanSpace ℝ (C×Y) :=
  Matrix.toEuclideanLin (posteriorKernelMatrix nu K)

theorem posterior_kernel_linear_actual (nu : C→ℝ) (K : C→Y→S→ℝ) (r : S→ℝ) :
    posteriorKernelLinear nu K (posteriorVector r)=
      posteriorObservation nu (posteriorKernelLaw K r) := by
  unfold posteriorKernelLinear posteriorVector
  rw [Matrix.toEuclideanLin_apply_piLp_equiv_symm]
  apply congrArg (WithLp.equiv 2 _).symm
  funext a
  simp only [posteriorKernelMatrix,Matrix.mulVec,dotProduct,posteriorKernelLaw]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  ring

theorem posterior_observation_squared_distance (nu : C→ℝ) (hn : ∀ c,0≤nu c)
    (p q : C→Y→ℝ) :
    ‖posteriorObservation nu q-posteriorObservation nu p‖^2=
      ∑ c,nu c*∑ y,(p c y-q c y)^2 := by
  rw [EuclideanSpace.norm_eq,Real.sq_sqrt (Finset.sum_nonneg (fun a _=>sq_nonneg _)),
    Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro c _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  rw [Real.norm_eq_abs,sq_abs]
  change (Real.sqrt (nu c)*q c y-Real.sqrt (nu c)*p c y)^2=_
  rw [show Real.sqrt (nu c)*q c y-Real.sqrt (nu c)*p c y=
    Real.sqrt (nu c)*(q c y-p c y) by ring,mul_pow,Real.sq_sqrt (hn c)]
  ring

def posteriorActualExcess (mu : X→ℝ) (nu : C→ℝ) (p q : X→C→Y→ℝ) : ℝ :=
  ∑ x,mu x*∑ c,nu c*finiteKL (p x c) (q x c)

theorem posterior_actual_observation_error (mu : X→ℝ) (nu : C→ℝ)
    (p q : X→C→Y→ℝ) (hm : ∀ x,0≤ mu x) (hn : ∀ c,0≤nu c)
    (hp : ∀ x c y,0≤p x c y) (hq : ∀ x c y,0<q x c y)
    (hp1 : ∀ x c,∑ y,p x c y=1) (hq1 : ∀ x c,∑ y,q x c y=1) :
    ∑ x,mu x*‖posteriorObservation nu (q x)-posteriorObservation nu (p x)‖^2≤
      posteriorActualExcess mu nu p q := by
  unfold posteriorActualExcess
  apply Finset.sum_le_sum
  intro x _
  rw [posterior_observation_squared_distance nu hn]
  apply mul_le_mul_of_nonneg_left _ (hm x)
  exact Finset.sum_le_sum (fun c _=>mul_le_mul_of_nonneg_left
    (posterior_squared_difference_KL (p x c) (q x c) (hp x c) (hq x c) (hp1 x c) (hq1 x c))
    (hn c))

def posteriorDifferenceSpan (R0 : S→ℝ) (R : X→S→ℝ) :
    Submodule ℝ (EuclideanSpace ℝ S) :=
  Submodule.span ℝ (Set.range (fun x=>posteriorVector (R x)-posteriorVector R0))

-- Actual pseudo-inverse of the independently declared weighted kernel.
-- The reader q is the true predicted outcome law through the full
-- marked interface, never a fitted internal latent decoder.

def posteriorRecovered (nu : C→ℝ) (K : C→Y→S→ℝ)
    (R0 : S→ℝ) (R : X→S→ℝ) (q : X→C→Y→ℝ) (sigma : ℝ)
    (hs : 0<sigma)
    (hK : ∀ v∈posteriorDifferenceSpan R0 R,sigma*‖v‖≤‖posteriorKernelLinear nu K v‖)
    (x : X) : EuclideanSpace ℝ S :=
  posteriorVector R0+
    pinvV (posteriorKernelLinear nu K) (posteriorDifferenceSpan R0 R) hs hK
      (posteriorObservation nu (q x)-posteriorKernelLinear nu K (posteriorVector R0))

/- Paper: Proposition 835 "Recovery of the joint distribution" (Appendix G.4). -/
theorem posterior_recovered_actual_risk (mu : X→ℝ) (nu : C→ℝ) (K : C→Y→S→ℝ)
    (R0 : S→ℝ) (R : X→S→ℝ) (q : X→C→Y→ℝ) (sigma : ℝ)
    (hs : 0<sigma)
    (hK : ∀ v∈posteriorDifferenceSpan R0 R,sigma*‖v‖≤‖posteriorKernelLinear nu K v‖)
    (hm : ∀ x,0≤ mu x) (hn : ∀ c,0≤nu c)
    (hK0 : ∀ c y s,0≤K c y s) (hK1 : ∀ c s,∑ y,K c y s=1)
    (hR : ∀ x s,0≤R x s) (hR1 : ∀ x,∑ s,R x s=1)
    (hq : ∀ x c y,0<q x c y) (hq1 : ∀ x c,∑ y,q x c y=1) :
    ∑ x,mu x*‖posteriorRecovered nu K R0 R q sigma hs hK x-posteriorVector (R x)‖^2≤
      posteriorActualExcess mu nu (fun x=>posteriorKernelLaw K (R x)) q/sigma^2 := by
  rcases isEmpty_or_nonempty X with h | h
  · simp [posteriorActualExcess]
  let p := fun x=>posteriorKernelLaw K (R x)
  let e := fun x=>‖posteriorObservation nu (q x)-posteriorObservation nu (p x)‖
  let r := fun x=>‖posteriorRecovered nu K R0 R q sigma hs hK x-posteriorVector (R x)‖
  have hp (x : X) (c : C) := posterior_kernel_positive_mass K (R x) hK0 hK1 (hR x) (hR1 x) c
  have hgap : ∑ x,mu x*(e x)^2≤posteriorActualExcess mu nu p q :=
    posterior_actual_observation_error mu nu p q hm hn (fun x c=>(hp x c).1) hq
      (fun x c=>(hp x c).2) hq1
  have hi (x : X) : sigma*r x≤e x := by
    have hv : posteriorVector (R x)-posteriorVector R0∈posteriorDifferenceSpan R0 R :=
      Submodule.subset_span ⟨x,rfl⟩
    have H := (linear_identifiability
      (Kl:=posteriorKernelLinear nu K) (V:=posteriorDifferenceSpan R0 R)
      hs hK (posteriorVector R0) (posteriorVector (R x)) hv
      (posteriorObservation nu (q x))).1
    rw [posterior_kernel_linear_actual nu K (R x)] at H
    calc
      sigma*r x=r x*sigma := mul_comm _ _
      _≤e x := (le_div_iff₀ hs).mp H
  exact weighted_inverse_risk_bound mu e r sigma _ hm hs
    (fun _=>norm_nonneg _) (fun _=>norm_nonneg _) hi hgap

theorem posterior_zero_risk_exact (mu : X→ℝ) (r R : X→EuclideanSpace ℝ S)
    (hm : ∀ x,0< mu x) (h : ∑ x,mu x*‖r x-R x‖^2≤0) :
    ∀ x,r x=R x := by
  intro x
  have hx := (Finset.single_le_sum (fun y _=>mul_nonneg (hm y).le (sq_nonneg ‖r y-R y‖))
    (mem_univ x)).trans h
  have hz : ‖r x-R x‖=0 := by
    by_contra hne
    exact (not_lt_of_ge hx) (mul_pos (hm x) (sq_pos_of_ne_zero hne))
  exact sub_eq_zero.mp (norm_eq_zero.mp hz)

end Posterior

end

end LTIntRelease.LTInt.P05

