/- Formation and reuse of semantic structures. -/
/- Formation and reuse of semantic structures. -/
/- Formation and reuse of semantic structures. -/
/- Formation and reuse of semantic structures.
Auxiliary declarations required by the selected proofs and their elaboration context. -/
import LTIntRelease.Chapter06.Core.LegacyTreeCompletedDonorMargin

namespace LTIntRelease.LTInt.P05

open Finset Filter Topology

noncomputable section

theorem tree_arithmetic_continuous {A : Type} (e : TreeArithmetic A)
    (f : ℝ→A→ℝ) (hf : ∀ a,Continuous (fun r=>f r a)) :
    Continuous (fun r=>e.eval (f r)) := by
  induction e with
  | input a=>exact hf a
  | const c=>exact continuous_const
  | add x y hx hy=>exact hx.add hy
  | mul x y hx hy=>exact hx.mul hy
  | inv x c hc hx=>
    change Continuous (fun r=>1/max c (x.eval (f r)))
    exact continuous_const.div (continuous_const.max hx)
      (fun r=>ne_of_gt (hc.trans_le (le_max_left _ _)))
  | log x c hc hx=>
    change Continuous (fun r=>Real.log (max c (x.eval (f r))))
    exact (continuous_const.max hx).log
      (fun r=>ne_of_gt (hc.trans_le (le_max_left _ _)))
  | clip x a b hab hx=>
    unfold TreeArithmetic.eval treeClip
    fun_prop

theorem tree_natural_read_continuous {m : ℕ} (t : LearnedTree)
    (i : Fin (learnedLeafCount t)) (x : LearnedText t m)
    (a : TreeInput (learnedLeafCount t)) :
    Continuous (fun rho=>treeNaturalRead t rho i x a) := by
  cases a <;> simp only [treeNaturalRead]
  · exact continuous_id
  · exact continuous_const
  · exact continuous_const

theorem tree_natural_contrast_continuousOn {m : ℕ} (t : LearnedTree)
    (R : ℝ) (hR : 0≤R∧R<1) (i : Fin (learnedLeafCount t)) (x : LearnedText t m) :
    ContinuousOn (fun rho=>treeSignContrast (treeNaturalMean t rho i x)) (Set.Icc 0 R) := by
  let f:=fun rho=>treeNaturalRead t rho i x
  have ht:=tree_arithmetic_continuous (treePositionLogit t R hR true) f
    (tree_natural_read_continuous t i x)
  have hf:=tree_arithmetic_continuous (treePositionLogit t R hR false) f
    (tree_natural_read_continuous t i x)
  apply (ht.sub hf).continuousOn.congr
  intro rho hr
  simp only [f,tree_position_logit_exact t R rho hR hr i x,bitSign,Bool.false_eq_true,if_true,if_false,
    one_mul,neg_one_mul,treeNaturalMean,treeSignContrast]
  congr 2 <;> ring

theorem tree_completed_gap_continuousOn {m : ℕ} (hm : 0< m) (t : LearnedTree)
    (R : ℝ) (hR : 0≤R∧R<1) (v : List Bool) (hv : v∈learnedNodePaths t)
    (hn : (learnedLastDescendant t v hv).val+1<learnedLeafCount t)
    (x : LearnedText t m) :
    ContinuousOn (fun rho=>treeCompletedGap hm t rho v hv hn x) (Set.Icc 0 R) := by
  exact (tree_natural_contrast_continuousOn t R hR (learnedCompletionTarget t v hv hn)
    (learnedNaturalText t hm v x true)).sub
    (tree_natural_contrast_continuousOn t R hR (learnedCompletionTarget t v hv hn)
      (learnedNaturalText t hm v x false))

-- A compact margin for each node over the entire interval [r,R].
-- r>0 is essential; no positive margin at rho=0 is asserted.

theorem tree_completed_gap_compact {m : ℕ} (hm : 0< m) (t : LearnedTree)
    (R r : ℝ) (hR : 0≤R∧R<1) (hr : 0<r∧r≤R)
    (v : List Bool) (hv : v∈learnedNodePaths t)
    (hn : (learnedLastDescendant t v hv).val+1<learnedLeafCount t)
    (x : LearnedText t m) :
    ∃ delta>0,∀ rho∈Set.Icc r R,delta≤treeCompletedGap hm t rho v hv hn x := by
  have hcont:= (tree_completed_gap_continuousOn hm t R hR v hv hn x).mono
    (Set.Icc_subset_Icc hr.1.le (le_refl R))
  obtain ⟨a,ha,hmin⟩:=isCompact_Icc.exists_isMinOn
    (show (Set.Icc r R).Nonempty from ⟨r,le_rfl,hr.2⟩) hcont
  refine ⟨treeCompletedGap hm t a v hv hn x,
    tree_completed_gap_positive hm t R a hR ⟨hr.1.trans_le ha.1,ha.2⟩ v hv hn x,?_⟩
  exact fun rho h=>hmin h

theorem tree_completed_gap_eventual {m : ℕ} (hm : 0< m) (t : LearnedTree)
    (R rho₀ : ℝ) (hR : 0≤R∧R<1) (h₀ : 0<rho₀∧rho₀≤R)
    (v : List Bool) (hv : v∈learnedNodePaths t)
    (hn : (learnedLastDescendant t v hv).val+1<learnedLeafCount t)
    (x : LearnedText t m) (rho eta : ℕ→ℝ)
    (hmem : ∀ n,rho n∈Set.Icc 0 R) (hconv : Tendsto rho atTop (𝓝 rho₀))
    (he : Tendsto eta atTop (𝓝 0)) :
    ∀ᶠ n in atTop,0<rho n ∧ 4*eta n<treeCompletedGap hm t (rho n) v hv hn x := by
  let r:=rho₀/2
  have hr : 0<r∧r≤R:=⟨by dsimp [r];linarith [h₀.1],by dsimp [r];linarith [h₀.1,h₀.2]⟩
  obtain ⟨delta,hd,H⟩:=tree_completed_gap_compact hm t R r hR hr v hv hn x
  have hrl : r<rho₀:=by dsimp [r];linarith [h₀.1]
  have h1 : ∀ᶠ n in atTop,r<rho n:=hconv.eventually (lt_mem_nhds hrl)
  have h2 : ∀ᶠ n in atTop,eta n<delta/4:=he.eventually (gt_mem_nhds (by linarith : (0:ℝ)<delta/4))
  filter_upwards [h1,h2] with n hn₁ hn₂
  exact ⟨hr.1.trans hn₁,by linarith [H (rho n) ⟨hn₁.le,(hmem n).2⟩]⟩

end

end LTIntRelease.LTInt.P05

