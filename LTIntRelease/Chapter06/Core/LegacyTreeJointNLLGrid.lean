/- Formation and reuse of semantic structures. -/
/- Formation and reuse of semantic structures. -/
/- Formation and reuse of semantic structures. -/
/- Formation and reuse of semantic structures.
Auxiliary declarations required by the selected proofs and their elaboration context. -/
import LTIntRelease.Chapter06.Core.LegacyTreeCompactMessageMargin

namespace LTIntRelease.LTInt.P05

open Finset Filter Topology LTIntRelease.Literature.ModernCausal

open DenseHeads DenseDecoder LocalMaps

open scoped BigOperators

noncomputable section

theorem tree_joint_approx_nll {m : ℕ} (hm : 0< m) (t : LearnedTree)
    (R eta : ℝ) (hR : 0≤R∧R<1)
    (fs : List (TreeReluStage (treeFullDim t R hR)))
    (H : TreeNaturalGroupApprox (m:=m) t R eta hR fs)
    (rho : ℝ) (hr : rho∈Set.Icc 0 R) (x : LearnedText t m) :
    |treeActualTextNLL hm t R rho hR fs x-(-Real.log (learnedTextMass t m rho x))|
      ≤2*(learnedLeafCount t:ℝ)*eta := by
  letI : Nonempty (LearnedToken m):=⟨(false,⟨0,hm⟩)⟩
  have hρ : 0≤rho∧rho<1:=⟨hr.1,hr.2.trans_lt hR.2⟩
  rw [tree_natural_nll_identity hm t rho hρ]
  unfold treeActualTextNLL
  rw [←Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  have hb (i : Fin (learnedLeafCount t)) :
      |(-Real.log (softmaxLaw (treeActualLogits t R rho hR fs i x) (x i)))-
        (-Real.log (learnedCausalPrediction t m rho i x (x i)))|≤2*eta := by
    let u:=treeNaturalMean t rho i x
    have hu : |u|<1:=(learned_down_range t rho 0 hρ (by simpa using hρ.1) _ _).trans_lt hρ.2
    have HC:=tree_softmax_nll_delta (treeActualLogits t R rho hR fs i x)
      (treeIdealLogit (m:=m) u) eta (H.2.1 rho hr i x) (x i)
    rw [tree_ideal_softmax_exact m hm u hu] at HC
    unfold learnedCausalPrediction
    rw [←learned_down_exact t m hm rho hρ]
    exact HC
  calc
    _≤∑ _i:Fin (learnedLeafCount t),2*eta:=Finset.sum_le_sum (fun i _=>hb i)
    _=2*(learnedLeafCount t:ℝ)*eta:=by simp [nsmul_eq_mul];ring

variable {C : Type*} [Fintype C] [Nonempty C]

-- The existential family is chosen independently of any sample or
-- true topology and works for natural and intervened execution.

theorem tree_joint_grid_family_exists (N : ℕ) (trees : C→LearnedTree)
    (counts : ∀ c,learnedLeafCount (trees c)=N) (m : ℕ) (hm : 0< m)
    (R : ℝ) (hR : 0≤R∧R<1) :
    ∃ fs : TreeGridPrograms trees R hR,
      (∀ n c,TreeNaturalGroupApprox (m:=m) (trees c) R (treeGridAccuracy N n) hR (fs n c)) ∧
      ∀ n k x,|treeActualGridLoss N trees counts m hm R hR fs n k x-
        treeIdealGridLoss N trees counts m R n k x|≤1/((n+1:ℕ):ℝ) := by
  classical
  have H (n : ℕ) (c : C):=tree_actual_natural_group_uniform (m:=m)
    (trees c) R (treeGridAccuracy N n) hR (tree_grid_accuracy_positive N n)
  choose fs hfs using H
  refine ⟨fs,hfs,?_⟩
  intro n k x
  have h:=tree_joint_approx_nll hm (trees k.1) R (treeGridAccuracy N n) hR
    (fs n k.1) (hfs n k.1) (treeGridPoint R n k.2)
    (tree_grid_point_mem R hR.1 n k.2) (fun i=>x (Fin.cast (counts k.1) i))
  apply h.trans
  rw [counts k.1]
  exact tree_grid_accuracy_budget N n

theorem tree_grid_accuracy_tendsto (N : ℕ) :
    Tendsto (treeGridAccuracy N) atTop (𝓝 0) := by
  have H : Tendsto (fun n:ℕ=>1/((n:ℝ)+1)) atTop (𝓝 0):=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have H':=tendsto_const_nhds.mul H
    (f:=fun _ : ℕ=>1/(2*((N+1:ℕ):ℝ)))
  convert H' using 1
  · funext n
    unfold treeGridAccuracy
    push_cast
    simp only [one_div, mul_inv_rev]
    ring
  · ring

-- At every completed node the actual learned family retains the
-- strict natural and intervened read after the parameter converges.

theorem tree_joint_grid_node_eventual {m : ℕ} (hm : 0< m) (t : LearnedTree)
    (N : ℕ) (R rho₀ : ℝ) (hR : 0≤R∧R<1) (h₀ : 0<rho₀∧rho₀≤R)
    (fs : ℕ→List (TreeReluStage (treeFullDim t R hR)))
    (H : ∀ n,TreeNaturalGroupApprox (m:=m) t R (treeGridAccuracy N n) hR (fs n))
    (rho : ℕ→ℝ) (hmem : ∀ n,rho n∈Set.Icc 0 R)
    (hconv : Tendsto rho atTop (𝓝 rho₀))
    (v : List Bool) (hv : v∈learnedNodePaths t)
    (hn : (learnedLastDescendant t v hv).val+1<learnedLeafCount t)
    (x : LearnedText t m) :
    letI : Nonempty (LearnedToken m):=⟨(false,⟨0,hm⟩)⟩
    ∀ᶠ n in atTop,
      let i:=learnedCompletionTarget t v hv hn
      let y:=learnedNaturalText t hm v x false
      let y':=learnedNaturalText t hm v x true
      let z:=treeCompletedDonor hm t (rho n) v hv hn x true
      softmaxLaw (treeActualLogits t R (rho n) hR (fs n) i y) (true,⟨0,hm⟩)<
        softmaxLaw (treeActualGroupLogits t R (rho n) hR (fs n) i y v z) (true,⟨0,hm⟩) ∧
      softmaxLaw (treeActualLogits t R (rho n) hR (fs n) i y) (true,⟨0,hm⟩)<
        softmaxLaw (treeActualLogits t R (rho n) hR (fs n) i y') (true,⟨0,hm⟩) := by
  filter_upwards [tree_completed_gap_eventual hm t R rho₀ hR h₀ v hv hn x rho
    (treeGridAccuracy N) hmem hconv (tree_grid_accuracy_tendsto N)] with n h
  exact tree_completed_physical_reaction hm t R (rho n) (treeGridAccuracy N n) hR
    ⟨h.1,(hmem n).2⟩ (fs n) (H n) v hv hn x h.2

end

end LTIntRelease.LTInt.P05

