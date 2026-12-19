/- Formation and reuse of semantic structures. -/
/- Formation and reuse of semantic structures. -/
/- Formation and reuse of semantic structures. -/
/- Formation and reuse of semantic structures.
Auxiliary declarations required by the selected proofs and their elaboration context. -/
import LTIntRelease.Chapter06.Core.LegacyRmsPhysicalBridge

import LTIntRelease.Chapter06.Core.LegacyPrefixPorts

import LTIntRelease.Support.Literature.ModernProgramSimulation

namespace LTIntRelease.LTInt.P05

open Finset LTIntRelease.LTabs.A04

open LTIntRelease.Literature.ModernCausal

open DenseHeads LocalMaps HeadKernel AnchorSimulation ProgramSimulation

open scoped BigOperators

noncomputable section

section Normalized

variable {I F : Type*} [DecidableEq I] [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem index_score_oscillation (J : Finset I) (hJ : J.Nonempty)
    (s t : I→ℝ) (e : ℝ) (he : ∀ j∈J,|s j-t j|≤e) :
    LTIntRelease.LTabs.A03.oscillation J hJ (fun j=>s j-t j)≤2*e := by
  have hhi := LTIntRelease.LTabs.A03.finiteMax_le J hJ (fun j=>s j-t j) e
    (fun j hj=>(abs_le.mp (he j hj)).2)
  have hlo := LTIntRelease.LTabs.A03.le_finiteMin J hJ (fun j=>s j-t j) (-e)
    (fun j hj=>(abs_le.mp (he j hj)).1)
  unfold LTIntRelease.LTabs.A03.oscillation
  linarith

theorem index_normalized_stability (J : Finset I) (hJ : J.Nonempty)
    (s t : I→ℝ) (v w : I→F) (R e B : ℝ) (hR : 0≤R)
    (hv : ∀ j∈J,‖v j‖≤R) (hw : ∀ j∈J,‖w j‖≤R)
    (he : ∀ j∈J,|s j-t j|≤e)
    (hB : ∀ j∈J,‖v j-w j‖≤B) :
    ‖attend J s v-attend J t w‖≤B+R*e := by
  have hD (z : I→F) (hz : ∀ j∈J,‖z j‖≤R) : DiameterBound J z (2*R) :=
    ⟨by positivity,fun j hj k hk=>(norm_sub_le _ _).trans (by linarith [hz j hj,hz k hk])⟩
  have H := finite_joint_bound J hJ t (fun j=>s j-t j) w v
    (2*R) (2*R) B (hD w hw) (hD v hv) hB
  have hs : (fun j=>t j+(s j-t j))=s := by funext j; ring
  rw [hs,min_self] at H
  have hu := index_score_oscillation J hJ s t e he
  have hmin := (min_le_right 1
    (LTIntRelease.LTabs.A03.oscillation J hJ (fun j=>s j-t j)/4)).trans
      (div_le_div_of_nonneg_right hu (by norm_num : (0:ℝ)≤4))
  apply H.trans
  have hh := mul_le_mul_of_nonneg_left hmin (show 0≤2*R by positivity)
  linarith

-- DenseHeads.headVector uses exactly the same normalized weights.

theorem modern_head_coordinate_A04 (J : Finset ℕ) (s v : ℕ→ℝ) :
    headCoord J s v=attend J s v := by
  unfold headCoord LTIntRelease.Literature.CausalPrediction.Resources.scalarMean
    LTIntRelease.Propagation.mean attend avg soft LTabs.A04.weight LTabs.A04.mass
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j _
  simp [smul_eq_mul]
  ring

end Normalized

section Lifted

variable {d : ℕ}

-- The actual affine map evaluated after scaled RMSNorm vs the ideal
-- affine map at a nearby decoded state. The input scaling is NOT
-- counted as an extra arbitrary independent error.

end Lifted

-- SiLU on a bounded interval: sigmoid is 1/4-Lipschitz (packet 71),
-- and the multiplier has norm at most 1. This is polynomial in R.

theorem index_silu_bounded_lipschitz (x y R : ℝ) (hR : |y|≤R) :
    |siluValue x-siluValue y|≤(1+R/4)*|x-y| := by
  have hs (z : ℝ) : siluValue z=z*prefixMixWeight z 0 := by
    unfold siluValue prefixMixWeight
    rw [Real.exp_zero,Real.exp_neg]
    have h := Real.exp_pos z
    field_simp
  rw [hs,hs]
  have ha := prefix_mix_weight_range x 0
  have hl := prefix_mix_weight_lipschitz x y 0
  rw [show x*prefixMixWeight x 0-y*prefixMixWeight y 0=
    (x-y)*prefixMixWeight x 0+y*(prefixMixWeight x 0-prefixMixWeight y 0) by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_of_nonneg ha.1]
  have h1 := mul_le_of_le_one_right (abs_nonneg (x-y)) ha.2
  have h2 := mul_le_mul hR hl (abs_nonneg _) ((abs_nonneg y).trans hR)
  nlinarith

-- An explicit inverse-polynomial scale is sufficient for a quadratic
-- error with a polynomial coefficient P. The witness chooses P uniformly on
-- the unit tube around the ideal state at fixed depth.

end

end LTIntRelease.LTInt.P05

