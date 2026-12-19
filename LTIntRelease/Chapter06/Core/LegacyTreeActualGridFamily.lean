/- Formation and reuse of semantic structures. -/
/- Formation and reuse of semantic structures. -/
/- Formation and reuse of semantic structures. -/
/- Formation and reuse of semantic structures.
Auxiliary declarations required by the selected proofs and their elaboration context. -/
import LTIntRelease.Chapter06.Core.LegacyTreeCompactConsistency

import Mathlib.Analysis.SpecificLimits.Basic

namespace LTIntRelease.LTInt.P05

open Finset Filter Topology LTIntRelease.Literature.ModernCausal

open DenseDecoder LocalMaps

open scoped BigOperators

noncomputable section

variable {C : Type*} [Fintype C] [Nonempty C]

variable (N : ℕ) (trees : C→LearnedTree)

variable (counts : ∀ c,learnedLeafCount (trees c)=N) (m : ℕ)

abbrev TreeCommonText (N m : ℕ) := Fin N→LearnedToken m

def treeGridAccuracy (N n : ℕ) : ℝ :=
  1/(2*((N+1:ℕ):ℝ)*((n+1:ℕ):ℝ))

theorem tree_grid_accuracy_positive (N n : ℕ) : 0<treeGridAccuracy N n := by
  unfold treeGridAccuracy
  positivity

theorem tree_grid_accuracy_budget (N n : ℕ) :
    2*(N:ℝ)*treeGridAccuracy N n≤1/((n+1:ℕ):ℝ) := by
  unfold treeGridAccuracy
  have hN : 0<((N+1:ℕ):ℝ) := by positivity
  have hn : 0<((n+1:ℕ):ℝ) := by positivity
  rw [← mul_div_assoc, mul_one]
  apply (div_le_div_iff₀ (by positivity) hn).mpr
  push_cast
  linarith [Nat.cast_nonneg (α := ℝ) n]

def treeCommonActualNLL (hm : 0< m) (R : ℝ) (hR : 0≤R∧R<1)
    (c : C) (rho : ℝ) (fs : List (TreeReluStage (treeFullDim (trees c) R hR)))
    (x : TreeCommonText N m) : ℝ :=
  treeActualTextNLL hm (trees c) R rho hR fs (fun i=>x (Fin.cast (counts c) i))

abbrev TreeGridPrograms (R : ℝ) (hR : 0≤R∧R<1) :=
  ∀ n:ℕ,∀ c:C,List (TreeReluStage (treeFullDim (trees c) R hR))

def treeActualGridLoss (hm : 0< m) (R : ℝ) (hR : 0≤R∧R<1)
    (fs : TreeGridPrograms trees R hR) (n : ℕ) (k : C×Fin (n+2))
    (x : TreeCommonText N m) : ℝ :=
  treeCommonActualNLL N trees counts m hm R hR k.1
    (treeGridPoint R n k.2) (fs n k.1) x

def treeIdealGridLoss (R : ℝ) (n : ℕ) (k : C×Fin (n+2)) :
    TreeCommonText N m→ℝ :=
  treeExactNLL (treeFamilyMass N trees counts m k.1 (treeGridPoint R n k.2))

-- One approximation family is chosen before any observed corpus.
-- Its weights depend on candidate and precision, not on true c,rho
-- or on the sample. The same stages work at every candidate grid rho.

theorem tree_ideal_family_nll_bounded (hm : 0< m) (R : ℝ) (hR : 0≤R∧R<1) :
    ∃ M:ℝ,0≤M ∧ ∀ c rho,rho∈Set.Icc 0 R→∀ x:TreeCommonText N m,
      |treeExactNLL (treeFamilyMass N trees counts m c rho) x|≤M := by
  classical
  have hcont (c : C) (x : TreeCommonText N m) :
      ContinuousOn (fun rho=>|treeExactNLL (treeFamilyMass N trees counts m c rho) x|)
        (Set.Icc 0 R) := by
    apply ContinuousOn.abs
    apply tree_exact_nll_continuous_on
    · intro y
      exact (learned_common_mass_continuous N (trees c) (counts c) m y).continuousOn
    · exact fun rho hr y=>tree_family_interval_positive N trees counts m hm R hR.2 c rho hr y
  have H (cx : C×TreeCommonText N m) :=
    isCompact_Icc.exists_isMaxOn
      (show (Set.Icc (0:ℝ) R).Nonempty from ⟨0,le_rfl,hR.1⟩) (hcont cx.1 cx.2)
  choose a ha hmax using H
  let f (cx : C×TreeCommonText N m) :=
    |treeExactNLL (treeFamilyMass N trees counts m cx.1 (a cx)) cx.2|
  refine ⟨∑ cx,f cx,Finset.sum_nonneg (fun cx _=>abs_nonneg _),?_⟩
  intro c rho hr x
  exact (hmax (c,x) hr).trans
    (Finset.single_le_sum (fun cx _=>abs_nonneg _) (mem_univ (c,x)))

theorem tree_actual_grid_family_nll_bounded (hm : 0< m) (R : ℝ) (hR : 0≤R∧R<1)
    (fs : TreeGridPrograms trees R hR)
    (happrox : ∀ n k x,|treeActualGridLoss N trees counts m hm R hR fs n k x-
      treeIdealGridLoss N trees counts m R n k x|≤1/((n+1:ℕ):ℝ)) :
    ∃ M:ℝ,0≤M ∧ ∀ n k x,|treeActualGridLoss N trees counts m hm R hR fs n k x|≤M := by
  obtain ⟨M,hM,H⟩:=tree_ideal_family_nll_bounded N trees counts m hm R hR
  refine ⟨M+1,by linarith,?_⟩
  intro n k x
  let a := treeActualGridLoss N trees counts m hm R hR fs n k x
  let b := treeIdealGridLoss N trees counts m R n k x
  have hb : |b|≤M := H k.1 _ (tree_grid_point_mem R hR.1 n k.2) x
  have he : (1:ℝ)/((n+1:ℕ):ℝ)≤1 := by
    apply (div_le_iff₀ (by positivity : (0:ℝ)<((n+1:ℕ):ℝ))).mpr
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) n]
  calc
    |a|=|(a-b)+b| := by ring_nf
    _≤|a-b|+|b| := abs_add_le _ _
    _≤M+1 := by linarith [happrox n k x]

end

end LTIntRelease.LTInt.P05

