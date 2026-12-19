/- Formation and reuse of semantic structures.
Related numbered paper statements: 492. -/
import LTIntRelease.Chapter06.Core.LegacyTreeJointCommonModels

namespace LTIntRelease.LTInt.P05

open Finset Filter Topology MeasureTheory ProbabilityTheory Function

open LTIntRelease.Literature.ModernCausal DenseHeads DenseDecoder LocalMaps

open scoped BigOperators

noncomputable section

theorem tree_eventually_finset_forall {A : Type*} (s : Finset A)
    (P : A→ℕ→Prop) (H : ∀ a∈s,∀ᶠ n in atTop,P a n) :
    ∀ᶠ n in atTop,∀ a∈s,P a n := by
  classical
  induction s using Finset.induction_on with
  | empty=>exact Filter.Eventually.of_forall (by simp)
  | @insert a s ha ih=>
    have Ha:=H a (mem_insert_self _ _)
    have Hs:=ih (fun b hb=>H b (mem_insert_of_mem hb))
    filter_upwards [Ha,Hs] with n hn hsn
    intro b hb
    rcases mem_insert.mp hb with rfl|hb
    · exact hn
    · exact hsn b hb

def TreeCompletedRead {m : ℕ} (hm : 0< m) (t : LearnedTree)
    (R rho : ℝ) (hR : 0≤R∧R<1) (fs : List (TreeReluStage (treeFullDim t R hR)))
    (v : List Bool) (hv : v∈learnedNodePaths t)
    (hn : (learnedLastDescendant t v hv).val+1<learnedLeafCount t)
    (x : LearnedText t m) : Prop :=
  letI : Nonempty (LearnedToken m):=⟨(false,⟨0,hm⟩)⟩
  let i:=learnedCompletionTarget t v hv hn
  let y:=learnedNaturalText t hm v x false
  let y':=learnedNaturalText t hm v x true
  let z:=treeCompletedDonor hm t rho v hv hn x true
  softmaxLaw (treeActualLogits t R rho hR fs i y) (true,⟨0,hm⟩)<
    softmaxLaw (treeActualGroupLogits t R rho hR fs i y v z) (true,⟨0,hm⟩) ∧
  softmaxLaw (treeActualLogits t R rho hR fs i y) (true,⟨0,hm⟩)<
    softmaxLaw (treeActualLogits t R rho hR fs i y') (true,⟨0,hm⟩)

/- Paper statement 492 (partial). -/
theorem tree_joint_grid_all_nodes_eventual {m : ℕ} (hm : 0< m) (t : LearnedTree)
    (N : ℕ) (R rho₀ : ℝ) (hR : 0≤R∧R<1) (h₀ : 0<rho₀∧rho₀≤R)
    (fs : ℕ→List (TreeReluStage (treeFullDim t R hR)))
    (H : ∀ n,TreeNaturalGroupApprox (m:=m) t R (treeGridAccuracy N n) hR (fs n))
    (rho : ℕ→ℝ) (hmem : ∀ n,rho n∈Set.Icc 0 R)
    (hconv : Tendsto rho atTop (𝓝 rho₀)) :
    ∀ᶠ n in atTop,∀ v,∀ hv:v∈learnedNodePaths t,
      ∀ hn:(learnedLastDescendant t v hv).val+1<learnedLeafCount t,
      ∀ x:LearnedText t m,TreeCompletedRead hm t R (rho n) hR (fs n) v hv hn x := by
  classical
  let P (v : List Bool) (n : ℕ):=∀ hv:v∈learnedNodePaths t,
    ∀ hn:(learnedLastDescendant t v hv).val+1<learnedLeafCount t,
      ∀ x:LearnedText t m,TreeCompletedRead hm t R (rho n) hR (fs n) v hv hn x
  have Hv : ∀ v∈(learnedNodePaths t).toFinset,∀ᶠ n in atTop,P v n := by
    intro v hv
    have h:=List.mem_toFinset.mp hv
    by_cases hn:(learnedLastDescendant t v h).val+1<learnedLeafCount t
    · have Hx (x : LearnedText t m):=
        tree_joint_grid_node_eventual hm t N R rho₀ hR h₀ fs H rho hmem hconv v h hn x
      have Hfin:=tree_eventually_finset_forall (univ : Finset (LearnedText t m))
        (fun x n=>TreeCompletedRead hm t R (rho n) hR (fs n) v h hn x)
        (fun x _=>Hx x)
      filter_upwards [Hfin] with n he
      intro hv' hn' x
      exact he x (mem_univ x)
    · exact Filter.Eventually.of_forall (fun n hv' hn' x=>(hn hn').elim)
  filter_upwards [tree_eventually_finset_forall (learnedNodePaths t).toFinset P Hv] with n he
  intro v hv
  exact he v (List.mem_toFinset.mpr hv) hv

section Selection

variable {C Ω : Type*} [Fintype C] [Nonempty C] [MeasurableSpace Ω]

variable (N : ℕ) (trees : C→LearnedTree)

variable (counts : ∀ c,learnedLeafCount (trees c)=N) (m : ℕ)

variable (hm : 0< m) (R : ℝ) (hR : 0≤R∧R<1)

variable [MeasurableSpace (TreeCommonText N m)] [MeasurableSingletonClass (TreeCommonText N m)]

-- The joint family must be fixed before the sample; selection still
-- uses only actual natural text loss. Diagnostics are consequences.

/- Paper statement 492 (partial). -/
theorem tree_joint_selection_all_reads_ae
    (fs : TreeGridPrograms trees R hR)
    (H : ∀ n c,TreeNaturalGroupApprox (m:=m) (trees c) R (treeGridAccuracy N n) hR (fs n c))
    (happrox : ∀ n k x,|treeActualGridLoss N trees counts m hm R hR fs n k x-
      treeIdealGridLoss N trees counts m R n k x|≤1/((n+1:ℕ):ℝ))
    (c0 : C) (rho0 : ℝ) (h0 : rho0∈Set.Icc 0 R) (hr0 : 0<rho0)
    (i0 j0 : Fin N) (D : C→Fin N→Fin N→ℕ)
    (hD : ∀ t i j,D t i j=learnedPathDistance
      (learnedLeafAddress (trees t) (Fin.cast (counts t).symm i))
      (learnedLeafAddress (trees t) (Fin.cast (counts t).symm j)))
    (hsib : ∀ t,D t i0 j0=2)
    (hinj : ∀ t t',(∀ i j,D t i j=D t' i j)→t=t')
    (mu : Measure Ω) [IsProbabilityMeasure mu]
    (sample : ℕ→Ω→TreeCommonText N m) (hmeas : ∀ i,Measurable (sample i))
    (hind : Pairwise ((IndepFun · · mu) on sample))
    (hid : ∀ i,IdentDistrib (sample i) (sample 0) mu mu)
    (hP : ∀ x,mu.real {w|sample 0 w=x}=treeFamilyMass N trees counts m c0 rho0 x) :
    ∀ᵐ w ∂mu,
      let freq:=treeEmpiricalFrequency sample w
      let rho:=treeSelectedParameter N trees counts m hm R hR fs freq
      Tendsto rho atTop (𝓝 rho0) ∧
      (∀ᶠ n in atTop,
        treeSelectedTopology N trees counts m hm R hR fs freq n=c0 ∧
        ∀ v,∀ hv:v∈learnedNodePaths (trees c0),
          ∀ hn:(learnedLastDescendant (trees c0) v hv).val+1<learnedLeafCount (trees c0),
          ∀ x:LearnedText (trees c0) m,
          TreeCompletedRead hm (trees c0) R (rho n) hR (fs n c0) v hv hn x) ∧
      Tendsto (fun n=>treeFamilyKL N trees counts m c0 rho0
        (treeSelectedTopology N trees counts m hm R hR fs freq n) (rho n)) atTop (𝓝 0) := by
  filter_upwards [tree_token_only_ae_selection N trees counts m hm R hR fs happrox
    c0 rho0 h0 hr0 i0 j0 D hD hsib hinj mu sample hmeas hind hid hP] with w hw
  dsimp only
  let freq:=treeEmpiricalFrequency sample w
  let rho:=treeSelectedParameter N trees counts m hm R hR fs freq
  have Hread:=tree_joint_grid_all_nodes_eventual hm (trees c0) N R rho0 hR ⟨hr0,h0.2⟩
    (fun n=>fs n c0) (fun n=>H n c0) rho
    (tree_selected_parameter_mem N trees counts m hm R hR fs freq) hw.2.1
  refine ⟨hw.2.1,?_,hw.2.2⟩
  filter_upwards [hw.1,Hread] with n hn hr
  exact ⟨hn,hr⟩

end Selection

end

end LTIntRelease.LTInt.P05

