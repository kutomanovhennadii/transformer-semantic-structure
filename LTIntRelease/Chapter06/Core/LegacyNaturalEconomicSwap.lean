/- Formation and reuse of semantic structures.
In the paper: Sections 6.8, 7.2, 8.3.
Related paper statements: Lemma 655, Definition 656, Lemma 657, Corollary 662, Proposition 690,
  Lemma 756. -/
import LTIntRelease.Chapter06.Core.ActualPortResource
import LTIntRelease.Chapter06.Core.ResourceConsequences

namespace LTIntRelease.LTInt.P05
open Finset
open scoped BigOperators
noncomputable section

section Exchange
variable {Theta F R : Type*} [Preorder R]

-- Preserve the complete declared mastered function and all other
-- independently accounted resources. The target price is separate.
/- Paper: Definition 656 "Cost minimum" (Section 6.8). -/
def economicCompetitor (allowed : Theta→Prop) (mastered : Theta→F)
    (other : Theta→R) (theta phi : Theta) : Prop :=
  allowed phi ∧ mastered phi=mastered theta ∧ other phi≤other theta

/- Paper: Definition 656 "Cost minimum" (Section 6.8). -/
def economicNoStrictImprovement (allowed : Theta→Prop) (mastered : Theta→F)
    (other : Theta→R) (cost : Theta→ℝ) (theta : Theta) : Prop :=
  ∀ phi,economicCompetitor allowed mastered other theta phi→cost theta≤cost phi

/- Paper: Definition 656 "Cost minimum" (Section 6.8);
   Lemma 657 "Comparison of complete ways of computing" (Section 6.8). -/
theorem economic_reuse_exchange (allowed : Theta→Prop) (mastered : Theta→F)
    (other : Theta→R) (cost : Theta→ℝ) (theta phi : Theta)
    (read extra : ℝ)
    (hi : economicNoStrictImprovement allowed mastered other cost theta)
    (hc : economicCompetitor allowed mastered other theta phi)
    (hnew : cost phi≤read+extra) :
    cost theta≤read+extra :=
  (hi phi hc).trans hnew

/- Paper: Definition 656 "Cost minimum" (Section 6.8). -/
theorem economic_equal_cost_not_strict (allowed : Theta→Prop) (mastered : Theta→F)
    (other : Theta→R) (cost : Theta→ℝ) (theta phi : Theta)
    (hi : economicNoStrictImprovement allowed mastered other cost theta)
    (hc : economicCompetitor allowed mastered other theta phi)
    (hnew : cost phi≤cost theta) :
    cost phi=cost theta :=
  le_antisymm hnew (hi phi hc)

/- Paper: Definition 656 "Cost minimum" (Section 6.8);
   Corollary 662 "Exact substitution at the cost minimum" (Section 6.8);
   Proposition 690 "Transfer of a donor record" (Section 7.2);
   Lemma 756 "Economic condition for the output trial" (Section 8.3). -/
theorem economic_attained_inf_price (allowed : Theta→Prop) (mastered : Theta→F)
    (other : Theta→R) (cost : Theta→ℝ) (theta : Theta) (a : ℝ)
    (hi : economicNoStrictImprovement allowed mastered other cost theta)
    (hlower : a≤cost theta)
    (happrox : ∀ eta:ℝ,0<eta→∃ phi,economicCompetitor allowed mastered other theta phi ∧
      cost phi≤a+eta) :
    cost theta=a := by
  apply economic_inf_price a (cost theta) _ hlower
  intro eta he
  obtain ⟨phi,hphi,hc⟩ := happrox eta he
  exact (hi phi hphi).trans hc

end Exchange

section NaturalSubstitution
variable {X I K H : Type*} [Fintype X] [Fintype I] [DecidableEq I]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

-- H is the Hilbert vector of the SAME reader's responses over
-- all declared contexts, with the fixed contextual metric.
-- The separately varied argument is the residual-port tuple.
def donorResidualTuple (R : I→X→K) (x : X) : I→K :=
  fun i=>R i x

theorem natural_donor_pair_bound (D : X→Set (I→K))
    (G : ∀ y,{r:I→K // r∈D y}→H)
    (R : I→X→K) (L : I→ℝ) (x y : X)
    (hx : donorResidualTuple R x∈D y) (hy : donorResidualTuple R y∈D y)
    (hpatch : ∀ s,portPatch s (donorResidualTuple R x) (donorResidualTuple R y)∈D y)
    (hstep : ∀ (u v : {r:I→K // r∈D y}) i,
      (∀ j,j≠i→u.val j=v.val j)→
      ‖G y u-G y v‖≤L i*‖u.val i-v.val i‖) :
    ‖G y ⟨donorResidualTuple R x,hx⟩-
      G y ⟨donorResidualTuple R y,hy⟩‖≤∑ i,L i*‖R i x-R i y‖ :=
  admissible_port_telescope (D y) (G y) L _ _ hpatch hstep

-- D y fixes the natural donor's J, the unchanged independent
-- arguments, reader parameters and all contexts. For each y the
-- function G y is the restriction of that reader; the next theorem
-- binds it explicitly to ONE function on the full admissible domain.
/- Paper: Lemma 655 "Comparison with a natural donor" (Section 6.8);
   Proposition 690 "Transfer of a donor record" (Section 7.2). -/
theorem natural_donor_same_reader_bound (D : Set ((I→K)×(I→K)))
    (G : D→H) (J R : I→X→K) (L : I→ℝ) (x y : X)
    (hx : (donorResidualTuple J y,donorResidualTuple R x)∈D)
    (hy : (donorResidualTuple J y,donorResidualTuple R y)∈D)
    (hpatch : ∀ s,(donorResidualTuple J y,
      portPatch s (donorResidualTuple R x) (donorResidualTuple R y))∈D)
    (hstep : ∀ u v:D,∀ i,u.val.1=v.val.1→
      (∀ j,j≠i→u.val.2 j=v.val.2 j)→
      ‖G u-G v‖≤L i*‖u.val.2 i-v.val.2 i‖) :
    ‖G ⟨(donorResidualTuple J y,donorResidualTuple R x),hx⟩-
      G ⟨(donorResidualTuple J y,donorResidualTuple R y),hy⟩‖≤
      ∑ i,L i*‖R i x-R i y‖ := by
  let S : Set (I→K) := {r | (donorResidualTuple J y,r)∈D}
  let F : S→H := fun r=>G ⟨(donorResidualTuple J y,r.val),r.property⟩
  exact admissible_port_telescope S F L ⟨_,hx⟩ ⟨_,hy⟩ hpatch
    (fun u v i he=>hstep _ _ i rfl he)

def donorResidualBudget (mu : X→ℝ) (L : I→ℝ) (R : I→X→K) : ℝ :=
  ∑ i,L i*weightedRMS mu (R i)

/- Paper: Lemma 655 "Comparison with a natural donor" (Section 6.8);
   Proposition 690 "Transfer of a donor record" (Section 7.2). -/
theorem natural_donor_rms_bound (mu : X→ℝ) (hmu : ∀ x,0≤ mu x)
    (hm : ∑ x,mu x=1) (L : I→ℝ) (hL : ∀ i,0≤L i)
    (R : I→X→K) (hc : ∀ i,weightedMean mu (R i)=0)
    (swap donor : X×X→H)
    (hpair : ∀ x y,‖swap (x,y)-donor (x,y)‖≤∑ i,L i*‖R i x-R i y‖) :
    weightedRMS (fun z:X×X=>mu z.1*mu z.2) (fun z=>swap z-donor z)≤
      Real.sqrt 2*donorResidualBudget mu L R := by
  have H' := weightedRMS_port_bound (fun z:X×X=>mu z.1*mu z.2)
    (fun z=>mul_nonneg (hmu z.1) (hmu z.2)) L hL
    (fun i z=>R i z.1-R i z.2) (fun z=>swap z-donor z)
    (fun z=>hpair z.1 z.2)
  simp_rw [pairRMS_center mu hmu hm] at H'
  have hz (i : I) : weightedCenter mu (R i)=R i := by
    funext x
    simp [weightedCenter,hc]
  simp_rw [hz] at H'
  unfold donorResidualBudget
  rw [Finset.mul_sum]
  exact H'.trans_eq (Finset.sum_congr rfl (fun i _=>by ring))

/- Paper: Lemma 655 "Comparison with a natural donor" (Section 6.8);
   Proposition 690 "Transfer of a donor record" (Section 7.2). -/
theorem natural_donor_compatible_pair_bound (mu : X→ℝ) (hmu : ∀ x,0< mu x)
    (L : I→ℝ) (hL : ∀ i,0≤L i) (R : I→X→K) (x y : X)
    (s t : H) (hpair : ‖s-t‖≤∑ i,L i*‖R i x-R i y‖) :
    ‖s-t‖≤((Real.sqrt (mu x))⁻¹+(Real.sqrt (mu y))⁻¹)*
      donorResidualBudget mu L R := by
  apply hpair.trans
  unfold donorResidualBudget
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have hx := point_mass_norm_bound mu (R i) hmu x
  have hy := point_mass_norm_bound mu (R i) hmu y
  have h := mul_le_mul_of_nonneg_left
    ((norm_sub_le _ _).trans (add_le_add hx hy)) (hL i)
  exact h.trans_eq (by rw [div_eq_mul_inv,div_eq_mul_inv]; ring)

/- Paper: Lemma 655 "Comparison with a natural donor" (Section 6.8);
   Corollary 662 "Exact substitution at the cost minimum" (Section 6.8);
   Proposition 690 "Transfer of a donor record" (Section 7.2). -/
theorem natural_donor_economic_rms (mu : X→ℝ) (L : I→ℝ)
    (R : I→X→K) (a b rho err : ℝ) (hrho : rho<1)
    (ha : a≤b+rho*donorResidualBudget mu L R)
    (herr : err≤Real.sqrt 2*donorResidualBudget mu L R) :
    err≤Real.sqrt 2*((b+donorResidualBudget mu L R-a)/(1-rho)) :=
  herr.trans (mul_le_mul_of_nonneg_left
    (resource_slack a b (donorResidualBudget mu L R) rho hrho ha) (Real.sqrt_nonneg 2))

/- Paper: Corollary 662 "Exact substitution at the cost minimum" (Section 6.8);
   Proposition 690 "Transfer of a donor record" (Section 7.2);
   Lemma 756 "Economic condition for the output trial" (Section 8.3). -/
theorem natural_donor_ideal_exact (mu : X→ℝ) (hmu : ∀ x,0< mu x)
    (L : I→ℝ) (hL : ∀ i,0≤L i) (R : I→X→K) (a b rho : ℝ)
    (hrho : rho<1) (ha : a≤b+rho*donorResidualBudget mu L R)
    (hprice : a=b+donorResidualBudget mu L R)
    (x y : X) (s t : H)
    (hpair : ‖s-t‖≤∑ i,L i*‖R i x-R i y‖) :
    s=t := by
  have hB : 0≤donorResidualBudget mu L R :=
    Finset.sum_nonneg (fun i _=>mul_nonneg (hL i) (weightedRMS_nonneg mu _))
  have hzero := economic_zero_regeneration a b _ rho hB hrho hprice ha
  have h := natural_donor_compatible_pair_bound mu hmu L hL R x y s t hpair
  rw [hzero,mul_zero] at h
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm h (norm_nonneg _)))

end NaturalSubstitution
end
end LTIntRelease.LTInt.P05
