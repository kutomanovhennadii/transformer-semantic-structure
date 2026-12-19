/- Formation and reuse of semantic structures.
Related numbered paper statements: 336. -/
import LTIntRelease.Chapter06.Core.SlotBridge

import Mathlib.Analysis.Analytic.Uniqueness

import Mathlib.Analysis.Analytic.Constructions

namespace LTIntRelease.LTInt.P05

open Finset Set Filter

open scoped BigOperators Topology

noncomputable section

section Analytic

variable {X I J W : Type*} [Fintype X] [Fintype I] [Fintype J]
  [DecidableEq X] [DecidableEq I] [DecidableEq J]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

-- Analyticity of M is a consequence of feature analyticity and fixed δ
-- at A=0, not a separate premise postulating the desired nonzero gradient.

/- Paper statement 336 (partial). -/
theorem inactive_matrixSignal_analytic
    (L : (X → I → ℝ) →L[ℝ] ℝ) (feature : W → X → J → ℝ)
    (U : Set W) (hana : ∀ x j,AnalyticOnNhd ℝ (fun w => feature w x j) U)
    (i : I) (j : J) :
    AnalyticOnNhd ℝ (fun w => matrixSignal L (feature w) i j) U := by
  intro w hw
  unfold matrixSignal
  have hs : ∀ s : Finset X,AnalyticAt ℝ
      (fun v => ∑ x∈s,boundarySensitivity L x i*feature v x j) w := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using (analyticAt_const (𝕜:=ℝ) (v:=(0:ℝ)) (x:=w))
    | @insert x s hxs ih =>
      have hc : AnalyticAt ℝ (fun _ : W => boundarySensitivity L x i) w :=
        analyticAt_const
      have hf := hc.fun_mul (hana x j w hw)
      simpa [Finset.sum_insert hxs] using hf.fun_add ih
  exact hs univ

-- Actual inactive-slot form of N4. W is the actual setting space, U its
-- connected open admissible domain, and the matrix coordinates are those
-- of the independent real output slot. The scalar identity principle
-- avoids identifying a Pi sup norm with a Frobenius norm.

/- Paper statement 336 (partial). -/
theorem actual_inactive_not_local_min
    (R : (X → I → ℝ) → ℝ) (b : X → I → ℝ)
    (feature : W → X → J → ℝ) (U : Set W) (w0 : W)
    (hw0 : w0∈U) (ho : IsOpen U) (hconn : IsPreconnected U)
    (L : (X → I → ℝ) →L[ℝ] ℝ) (hR : HasFDerivAt R L b)
    (hana : ∀ x j,AnalyticOnNhd ℝ (fun w => feature w x j) U)
    (hvisible : ∃ w∈U,∃ i j,matrixSignal L (feature w) i j≠0) :
    ¬ IsLocalMin (fun z : (I→J→ℝ)×W =>
      R (slotTable b z.1 (feature z.2))) (0,w0) := by
  let r : (I→J→ℝ)×W → ℝ := fun z => R (slotTable b z.1 (feature z.2))
  intro hm
  have hn : {z : (I→J→ℝ)×W | r (0,w0)≤r z}∈𝓝 (0,w0) := hm
  obtain ⟨O,hO,hopen,hcenter⟩:=mem_nhds_iff.mp hn
  have hw : ∀ᶠ w in 𝓝 w0, ((0:I→J→ℝ),w)∈O := by
    have hc : ContinuousAt (fun w : W => ((0:I→J→ℝ),w)) w0 :=
      continuous_const.continuousAt.prodMk continuousAt_id
    exact hc.eventually (hopen.mem_nhds hcenter)
  obtain ⟨w1,hw1,i,j,hne⟩:=hvisible
  have hzeroSlot (w : W) : slotTable b (0:I→J→ℝ) (feature w) = b := slot_zero_table b (feature w)
  have hzero : (fun w => matrixSignal L (feature w) i j)=ᶠ[𝓝 w0] 0 := by
    filter_upwards [hw] with w hwo
    have hA : ∀ᶠ A : I→J→ℝ in 𝓝 0,(A,w)∈O := by
      have hc : ContinuousAt (fun A : I→J→ℝ => (A,w)) 0 :=
        continuousAt_id.prodMk continuous_const.continuousAt
      exact hc.eventually (hopen.mem_nhds hwo)
    have hminA : IsLocalMin (fun A : I→J→ℝ => R (slotTable b A (feature w))) 0 := by
      change ∀ᶠ A : I→J→ℝ in 𝓝 0,
        R (slotTable b 0 (feature w))≤R (slotTable b A (feature w))
      filter_upwards [hA] with A ha
      have H := hO ha
      simpa only [r,hzeroSlot] using H
    have hR' : HasFDerivAt R L (slotTable b (0:I→J→ℝ) (feature w)) := by
      rw [hzeroSlot]
      exact hR
    exact slot_matrix_local_balance R b 0 (feature w) L hR' hminA i j
  have H := (inactive_matrixSignal_analytic L feature U hana i j).eqOn_zero_of_preconnected_of_eventuallyEq_zero hconn hw0 hzero
  exact hne (H hw1)

end Analytic

end

end LTIntRelease.LTInt.P05

