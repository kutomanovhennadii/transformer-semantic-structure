/- Formation and reuse of semantic structures.
In the paper: Section 6.8.
Related paper statements: Proposition 654, Lemma 657, Corollary 662, Theorem 664. -/
import LTIntRelease.Chapter06.Core.KernelResource

namespace LTIntRelease.LTInt.P05
open Finset
open scoped BigOperators RealInnerProductSpace
noncomputable section
section Resource

-- The following are the arithmetic consequences of the port resource bounds.
-- All b,B,a,ρ must be computed from one fixed physical port contract.
-- No identification of C with FLOPs or the whole model risk is made.
/- Paper: Proposition 654 "Simultaneous payment for two ways of reading" (Section 6.8);
   Theorem 664 "Joint economic gap" (Section 6.8). -/
theorem resource_slack (a b B rho : ℝ) (hr : rho<1)
    (h : a≤b+rho*B) :
    B≤(b+B-a)/(1-rho) := by
  apply (le_div_iff₀ (by linarith : 0<1-rho)).mpr
  nlinarith

/- Paper: Proposition 654 "Simultaneous payment for two ways of reading" (Section 6.8);
   Corollary 662 "Exact substitution at the cost minimum" (Section 6.8). -/
theorem economic_zero_regeneration (a b B rho : ℝ)
    (hB : 0≤B) (hr : rho<1) (ha : a=b+B)
    (h : a≤b+rho*B) : B=0 := by
  have H := resource_slack a b B rho hr h
  rw [ha,sub_self,zero_div] at H
  exact le_antisymm H hB

/- Paper: Proposition 654 "Simultaneous payment for two ways of reading" (Section 6.8). -/
theorem double_cost_lower (a av b B r r0 rmax : ℝ)
    (hr : 0<r) (hv : av≤b) (hread : a-r0≤b) (hregen : rmax≤r*B) :
    max av (a-r0)+rmax/r≤b+B := by
  have h1 : max av (a-r0)≤b := max_le hv hread
  have h2 : rmax/r≤B := (div_le_iff₀ hr).mpr (by simpa [mul_comm] using hregen)
  linarith

theorem resource_directed_lower (a b B rho r j : ℝ)
    (hr0 : 0≤rho) (hr : rho<1)
    (ha : a≤b+rho*B) (hregen : r≤rho*B) (hj : a-r≤j) :
    (a-rho*(b+B))/(1-rho)≤j := by
  have H := resource_slack a b B rho hr ha
  have Hr := mul_le_mul_of_nonneg_left H hr0
  have hj' : a-rho*((b+B-a)/(1-rho))≤j := by linarith
  apply (div_le_iff₀ (by linarith : 0<1-rho)).mpr
  have he : (a-rho*((b+B-a)/(1-rho)))*(1-rho)=a-rho*(b+B) := by
    field_simp [show 1-rho≠0 by linarith] <;> ring
  rw [← he]
  exact mul_le_mul_of_nonneg_right hj' (by linarith)

theorem economic_inf_price (a C : ℝ) (hmin : ∀ η:ℝ,0<η→C≤a+η)
    (hlower : a≤C) : C=a := by
  apply le_antisymm _ hlower
  by_contra hn
  have hp : 0<(C-a)/2 := by linarith
  linarith [hmin ((C-a)/2) hp]

-- The independent alternative-cover certificate, using the actual
-- finite sets that each alternative reader covers.
/- Paper: Lemma 657 "Comparison of complete ways of computing" (Section 6.8). -/
theorem alternative_cover_lower {E J : Type*} [Fintype E] [Fintype J] [DecidableEq E]
    (covers : J → Finset E) (cost : J → ℝ) (price : E → ℝ)
    (hprice : ∀ e,0≤price e)
    (hdual : ∀ j,∑ e∈covers j,price e≤cost j)
    (hcover : ∀ e,∃ j,e∈covers j) :
    ∑ e,price e≤∑ j,cost j := by
  calc
    _ ≤ ∑ e,∑ j,if e∈covers j then price e else 0 := by
      apply Finset.sum_le_sum
      intro e he
      obtain ⟨j,hj⟩:=hcover e
      have H := Finset.single_le_sum
        (s:=univ) (f:=fun j=>if e∈covers j then price e else 0)
        (fun k _=>by dsimp; split <;> simp [hprice e]) (mem_univ j)
      simpa [hj] using H
    _ = ∑ j,∑ e∈covers j,price e := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j hj
      rw [← Finset.sum_filter]
      congr 1
      ext e
      simp
    _ ≤ _ := Finset.sum_le_sum (fun j _=>hdual j)

end Resource

section Pair
variable {X H : Type*} [Fintype X]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

-- Independently drawing two recipients doubles the centered
-- residual variance, not an independence assumption on internal errors.
theorem centered_pair_variance (mu : X → ℝ) (R : X → H)
    (hm : ∑ x,mu x=1) (hcenter : weightedMean mu R=0) :
    pairEnergy mu R=2*(∑ x,mu x*‖R x‖^2) := by
  rw [pair_energy_identity,hm,hcenter,norm_zero]
  ring

-- The pointwise estimate for a compatible pair does not require the
-- entire Cartesian product to consist of allowable mixed states.
theorem point_mass_norm_bound (mu : X → ℝ) (R : X → H)
    (hm : ∀ x,0< mu x) (x : X) :
    ‖R x‖≤weightedRMS mu R/Real.sqrt (mu x) := by
  have hs : 0<Real.sqrt (mu x):=Real.sqrt_pos.mpr (hm x)
  apply (le_div_iff₀ hs).mpr
  have H : (‖R x‖*Real.sqrt (mu x))^2≤weightedRMS mu R^2 := by
    rw [mul_pow,Real.sq_sqrt (hm x).le,weightedRMS_sq mu R (fun y=>(hm y).le),mul_comm]
    exact Finset.single_le_sum (fun y _=>mul_nonneg (hm y).le (sq_nonneg ‖R y‖)) (mem_univ x)
  nlinarith [mul_nonneg (norm_nonneg (R x)) hs.le,weightedRMS_nonneg mu R]

end Pair
end
end LTIntRelease.LTInt.P05
