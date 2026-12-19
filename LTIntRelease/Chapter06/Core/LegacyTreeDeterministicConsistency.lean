/- Formation and reuse of semantic structures. -/
/- Formation and reuse of semantic structures. -/
/- Formation and reuse of semantic structures. -/
/- Formation and reuse of semantic structures.
Auxiliary declarations required by the selected proofs and their elaboration context. -/
import LTIntRelease.Chapter06.Core.LegacyTreeActualGridFamily

namespace LTIntRelease.LTInt.P05

open Finset Filter Topology

open scoped BigOperators

noncomputable section

theorem tree_finite_frequency_l1_limit {X : Type*} [Fintype X]
    (freq : ℕ→X→ℝ) (P : X→ℝ) (h : ∀ x,Tendsto (fun n=>freq n x) atTop (𝓝 (P x))) :
    Tendsto (fun n=>∑ x,|freq n x-P x|) atTop (𝓝 0) := by
  classical
  suffices H : ∀ S:Finset X,Tendsto (fun n=>∑ x∈S,|freq n x-P x|) atTop (𝓝 0) from H univ
  intro S
  induction S using Finset.induction_on with
  | empty=>simp
  | @insert x S hx ih=>
    have hx' : Tendsto (fun n=>|freq n x-P x|) atTop (𝓝 0) := by
      simpa using ((h x).sub (tendsto_const_nhds (x := P x))).abs
    simpa [Finset.sum_insert hx] using hx'.add ih

variable {C : Type*} [Fintype C] [Nonempty C]

variable (N : ℕ) (trees : C→LearnedTree)

variable (counts : ∀ c,learnedLeafCount (trees c)=N) (m : ℕ)

variable (hm : 0< m) (R : ℝ) (hR : 0≤R∧R<1)

def treeSelectedCandidate (fs : TreeGridPrograms trees R hR)
    (freq : ℕ→TreeCommonText N m→ℝ) (n : ℕ) : C×Fin (n+2) :=
  treeGridERM n (freq n) (treeActualGridLoss N trees counts m hm R hR fs n)

def treeSelectedTopology (fs : TreeGridPrograms trees R hR)
    (freq : ℕ→TreeCommonText N m→ℝ) (n : ℕ) : C :=
  (treeSelectedCandidate N trees counts m hm R hR fs freq n).1

def treeSelectedParameter (fs : TreeGridPrograms trees R hR)
    (freq : ℕ→TreeCommonText N m→ℝ) (n : ℕ) : ℝ :=
  treeGridPoint R n (treeSelectedCandidate N trees counts m hm R hR fs freq n).2

theorem tree_selected_parameter_mem (fs : TreeGridPrograms trees R hR)
    (freq : ℕ→TreeCommonText N m→ℝ) (n : ℕ) :
    treeSelectedParameter N trees counts m hm R hR fs freq n∈Set.Icc 0 R :=
  tree_grid_point_mem R hR.1 n _

theorem tree_grid_population_kl_limit (fs : TreeGridPrograms trees R hR)
    (happrox : ∀ n k x,|treeActualGridLoss N trees counts m hm R hR fs n k x-
      treeIdealGridLoss N trees counts m R n k x|≤1/((n+1:ℕ):ℝ))
    (c0 : C) (rho0 : ℝ) (h0 : rho0∈Set.Icc 0 R) (hr0 : 0<rho0)
    (freq : ℕ→TreeCommonText N m→ℝ)
    (hf : ∀ x,Tendsto (fun n=>freq n x) atTop
      (𝓝 (treeFamilyMass N trees counts m c0 rho0 x))) :
    Tendsto (fun n=>treeFamilyKL N trees counts m c0 rho0
      (treeSelectedTopology N trees counts m hm R hR fs freq n)
      (treeSelectedParameter N trees counts m hm R hR fs freq n)) atTop (𝓝 0) := by
  let P := treeFamilyMass N trees counts m c0 rho0
  let k := treeSelectedCandidate N trees counts m hm R hR fs freq
  let best (n : ℕ) : C×Fin (n+2) :=
    (c0,treeGridComparator R rho0 (hr0.trans_le h0.2) h0 n)
  let L := fun n=>treeFamilyKL N trees counts m c0 rho0 (k n).1
    (treeGridPoint R n (k n).2)
  let Lbest := fun n=>treeFamilyKL N trees counts m c0 rho0 c0
    (treeGridPoint R n (best n).2)
  have hP := tree_family_interval_positive N trees counts m hm R hR.2 c0 rho0 h0
  have hmP : ∑ x,P x=1 := learned_common_mass_total N (trees c0) (counts c0) m hm rho0
  obtain ⟨M,hM,HM⟩:=tree_actual_grid_family_nll_bounded N trees counts m hm R hR fs happrox
  have hbound (n : ℕ) : L n≤Lbest n+2*(1/((n+1:ℕ):ℝ))+
      2*M*∑ x,|freq n x-P x| := by
    have H := tree_erm_exact_risk_comparison n P (freq n) (fun x=>(hP x).le) hmP
      (treeActualGridLoss N trees counts m hm R hR fs n)
      (treeIdealGridLoss N trees counts m R n) M (1/((n+1:ℕ):ℝ)) (HM n)
      (happrox n) (best n)
    unfold L Lbest treeFamilyKL treeIdealGridLoss at *
    simp only [←tree_exact_risk_kl]
    change treeRisk P (treeIdealGridLoss N trees counts m R n (k n))-
      treeRisk P (treeExactNLL P)≤_
    change treeRisk P (treeIdealGridLoss N trees counts m R n (k n))≤_ at H
    linarith
  have hnon (n : ℕ) : 0≤L n :=
    tree_family_kl_nonnegative N trees counts m hm R hR.2 c0 (k n).1 rho0 _
      h0 (tree_grid_point_mem R hR.1 n (k n).2)
  have hgrid := tree_grid_comparator_tendsto R rho0 (hr0.trans_le h0.2) h0
  have hgrid' : Tendsto (fun n=>treeGridPoint R n (best n).2)
      atTop (𝓝[Set.Icc 0 R] rho0) := by
    apply tendsto_inf.mpr
    exact ⟨hgrid,tendsto_principal.mpr (Eventually.of_forall (fun n=>tree_grid_point_mem R hR.1 n _))⟩
  have hzero : treeFamilyKL N trees counts m c0 rho0 c0 rho0=0 := by
    simp [treeFamilyKL,treeTextKL]
  have hbest : Tendsto Lbest atTop (𝓝 0) := by
    rw [←hzero]
    have ht := tree_family_kl_continuous N trees counts m hm R hR.2 c0 rho0 c0 rho0 h0
    unfold ContinuousWithinAt at ht
    have ht' := ht.comp hgrid'
    exact ht'
  have he : Tendsto (fun n:ℕ=>1/((n+1:ℕ):ℝ)) atTop (𝓝 0) := by
    simpa [Nat.cast_add] using tendsto_one_div_add_atTop_nhds_zero_nat
  have hfreq := tree_finite_frequency_l1_limit freq P hf
  have hupper : Tendsto (fun n=>Lbest n+2*(1/((n+1:ℕ):ℝ))+
      2*M*∑ x,|freq n x-P x|) atTop (𝓝 0) := by
    simpa using (hbest.add (tendsto_const_nhds.mul he)).add (tendsto_const_nhds.mul hfreq)
  have H := tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (f:=L) (g:=fun _ : ℕ=>(0:ℝ))
    tendsto_const_nhds hupper (Eventually.of_forall hnon) (Eventually.of_forall hbound)
  exact H

theorem tree_grid_deterministic_selection_consistency
    (fs : TreeGridPrograms trees R hR)
    (happrox : ∀ n k x,|treeActualGridLoss N trees counts m hm R hR fs n k x-
      treeIdealGridLoss N trees counts m R n k x|≤1/((n+1:ℕ):ℝ))
    (c0 : C) (rho0 : ℝ) (h0 : rho0∈Set.Icc 0 R) (hr0 : 0<rho0)
    (i0 j0 : Fin N) (D : C→Fin N→Fin N→ℕ)
    (hD : ∀ t i j,D t i j=learnedPathDistance
      (learnedLeafAddress (trees t) (Fin.cast (counts t).symm i))
      (learnedLeafAddress (trees t) (Fin.cast (counts t).symm j)))
    (hsib : ∀ t,D t i0 j0=2)
    (hinj : ∀ t t',(∀ i j,D t i j=D t' i j)→t=t')
    (freq : ℕ→TreeCommonText N m→ℝ)
    (hf : ∀ x,Tendsto (fun n=>freq n x) atTop
      (𝓝 (treeFamilyMass N trees counts m c0 rho0 x))) :
    (∀ᶠ n in atTop,treeSelectedTopology N trees counts m hm R hR fs freq n=c0) ∧
      Tendsto (treeSelectedParameter N trees counts m hm R hR fs freq) atTop (𝓝 rho0) :=
  tree_family_selection_consistency N trees counts m hm R rho0 hR.2 c0 h0 hr0 i0 j0 D hD
    hsib hinj (treeSelectedTopology N trees counts m hm R hR fs freq)
    (treeSelectedParameter N trees counts m hm R hR fs freq)
    (tree_selected_parameter_mem N trees counts m hm R hR fs freq)
    (tree_grid_population_kl_limit N trees counts m hm R hR fs happrox c0 rho0 h0 hr0 freq hf)

end

end LTIntRelease.LTInt.P05

