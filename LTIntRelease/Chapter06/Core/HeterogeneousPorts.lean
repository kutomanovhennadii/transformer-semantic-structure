/- Formation and reuse of semantic structures. -/
/- Formation and reuse of semantic structures. -/
/- Formation and reuse of semantic structures. -/
/- Formation and reuse of semantic structures.
Auxiliary declarations required by the selected proofs and their elaboration context. -/
import LTIntRelease.Chapter06.Core.LiveChainCertificate

import Mathlib.Analysis.InnerProductSpace.PiL2

namespace LTIntRelease.LTInt.P05

open Finset

open scoped BigOperators

noncomputable section

section Heterogeneous

variable {I E H : Type*} [Fintype I] [DecidableEq I]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

variable (W : I→Type*) [∀ i,NormedAddCommGroup (W i)]
  [∀ i,InnerProductSpace ℝ (W i)]

def embedPort (i : I) : W i→ₗ[ℝ] PiLp 2 W :=
  (WithLp.linearEquiv 2 ℝ (∀ j,W j)).symm.toLinearMap.comp
    (LinearMap.single ℝ W i)

def readPort (i : I) : PiLp 2 W→ₗ[ℝ] W i := PiLp.projₗ 2 W i

theorem embedPort_norm (i : I) (v : W i) :
    ‖embedPort W i v‖=‖v‖ := by
  exact PiLp.norm_equiv_symm_single 2 W i v

theorem readPort_embed (i : I) (v : W i) :
    readPort W i (embedPort W i v)=v := by
  change Pi.single i v i=v
  exact Pi.single_eq_same i v

theorem readPort_norm (i : I) (v : PiLp 2 W) :
    ‖readPort W i v‖≤‖v‖ :=
  PiLp.norm_apply_le v i

def commonPortProj (P : ∀ i,E→ₗ[ℝ] W i) (i : I) : E→ₗ[ℝ] PiLp 2 W :=
  (embedPort W i).comp (P i)

def commonPortEmbed (B : ∀ i,W i→ₗ[ℝ] E) (i : I) : PiLp 2 W→ₗ[ℝ] E :=
  (B i).comp (readPort W i)

theorem common_port_amplitude (P : ∀ i,E→ₗ[ℝ] W i) (i : I) (v : E) :
    ‖commonPortProj W P i v‖=‖P i v‖ :=
  embedPort_norm W i (P i v)

theorem common_port_reconstruction
    (P : ∀ i,E→ₗ[ℝ] W i) (B : ∀ i,W i→ₗ[ℝ] E)
    (h : ∀ v:E,v=∑ i,B i (P i v)) (v : E) :
    v=∑ i,commonPortEmbed W B i (commonPortProj W P i v) := by
  calc
    v=∑ i,B i (P i v) := h v
    _= _ := by
      apply Finset.sum_congr rfl
      intro i hi
      change B i (P i v)=B i (readPort W i (embedPort W i (P i v)))
      rw [readPort_embed]

theorem common_port_hessian_bound
    (B : ∀ i,W i→ₗ[ℝ] E) (Q : E→L[ℝ] (E→L[ℝ] H))
    (K : I→I→ℝ) (hK : ∀ i j,0≤K i j)
    (h : ∀ i j (u : W i) (v : W j),
      ‖Q (B i u) (B j v)‖≤K i j*‖u‖*‖v‖)
    (i j : I) (u v : PiLp 2 W) :
    ‖Q (commonPortEmbed W B i u) (commonPortEmbed W B j v)‖≤
      K i j*‖u‖*‖v‖ := by
  exact (h i j (readPort W i u) (readPort W j v)).trans
    (mul_le_mul (mul_le_mul_of_nonneg_left (readPort_norm W i u) (hK i j))
      (readPort_norm W j v) (norm_nonneg _) (mul_nonneg (hK i j) (norm_nonneg _)))

theorem common_port_RMS {X : Type*} [Fintype X]
    (mu : X→ℝ) (hm : ∀ x,0≤ mu x)
    (P : ∀ i,E→ₗ[ℝ] W i) (i : I) (z : X→E) :
    weightedRMS mu (fun x=>commonPortProj W P i (z x))=
      weightedRMS mu (fun x=>P i (z x)) := by
  have he : weightedRMS mu (fun x=>commonPortProj W P i (z x))^2=
      weightedRMS mu (fun x=>P i (z x))^2 := by
    rw [weightedRMS_sq _ _ hm,weightedRMS_sq _ _ hm]
    simp_rw [common_port_amplitude]
  nlinarith [weightedRMS_nonneg mu (fun x=>commonPortProj W P i (z x)),
    weightedRMS_nonneg mu (fun x=>P i (z x))]

end Heterogeneous

end

end LTIntRelease.LTInt.P05

