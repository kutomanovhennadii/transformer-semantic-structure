/- Formation and reuse of semantic structures.
Related numbered paper statements: 385. -/
import LTIntRelease.Chapter06.Core.LegacyAnalyticProfile

import Mathlib.Topology.MetricSpace.Cauchy

import Mathlib.Topology.Order.Compact

namespace LTIntRelease.LTInt.P05

open Filter Set Metric

open scoped Topology

noncomputable section

variable {E : Type} [MetricSpace E] [CompleteSpace E]

/- Paper statement 385 (partial). -/
theorem semantic_positive_starts (V : E → ℝ) (hV : Continuous V)
    (w : E) (hw : V w = 0) (R : ℝ) (hr : 0 < R)
    (hn : ∃ᶠ x in 𝓝 w, 0 < V x) :
    ∃ U : Set E, IsOpen U ∧ U.Nonempty ∧
      ∀ x ∈ U, 0 < V x ∧ dist x w + V x < R/2 := by
  let B := {x | dist x w + V x < R/2}
  have ho : IsOpen B := isOpen_lt ((continuous_id.dist continuous_const).add hV) continuous_const
  have h : B ∈ 𝓝 w := ho.mem_nhds (by simpa [B,hw] using half_pos hr)
  obtain ⟨x,hx,hb⟩ := (hn.and_eventually (show ∀ᶠ x in 𝓝 w, x ∈ B from h)).exists
  exact ⟨{x | 0 < V x} ∩ B,(isOpen_lt continuous_const hV).inter ho,⟨x,hx,hb⟩,fun _ hi => hi⟩

/- Paper statement 385 (partial). -/
theorem semantic_regular_excess {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (F : E → Y) (V : E → ℝ) (w : E) (γ : ℝ → E)
    (hγ : ContinuousAt γ 0) (h0 : γ 0 = w)
    (v : Y) (hv : v ≠ 0) (hd : HasDerivAt (F ∘ γ) v 0)
    (strict : ∀ x, F x ≠ F w → 0 < V x) :
    ∃ᶠ x in 𝓝 w, 0 < V x := by
  by_contra h
  have hn : ∀ᶠ x in 𝓝 w, ¬ 0 < V x := not_frequently.mp h
  have ht : Tendsto γ (𝓝 0) (𝓝 w) := by simpa [h0] using hγ.tendsto
  have e : (fun _ : ℝ => F w) =ᶠ[𝓝 0] F ∘ γ := by
    filter_upwards [ht.eventually hn] with t ht'
    exact Eq.symm (Classical.byContradiction fun he => ht' (strict _ he))
  exact hv (hd.unique ((hasDerivAt_const (0:ℝ) (F w)).congr_of_eventuallyEq e.symm))

/- Paper statement 385 (partial). -/
theorem semantic_local_PL (s h L g v t : ℝ)
    (hs : 0 ≤ s) (hh : 0 < h) (hg : s*v ≤ g) (hv : 0 ≤ v)
    (strong : L ≤ v*t-h*t^2/2) : 2*(s^2*h)*L ≤ g^2 := by
  have h0 : 2*h*L ≤ v^2 := by
    nlinarith [mul_le_mul_of_nonneg_left strong hh.le,sq_nonneg (v-h*t)]
  calc
    _ = s^2 * (2*h*L) := by ring
    _ ≤ s^2 * v^2 := mul_le_mul_of_nonneg_left h0 (sq_nonneg s)
    _ ≤ _ := by rw [← mul_pow]; exact pow_le_pow_left₀ (mul_nonneg hs hv) hg 2

/- Paper statement 385 (partial). -/
theorem semantic_step_length (L L' g c η : ℝ) (hL : 0 < L) (hL' : 0 ≤ L')
    (hg : 0 ≤ g) (hc : 0 < c) (hη : 0 < η)
    (pl : 2*c*L ≤ g^2) (drop : L' ≤ L - η*g^2/2) :
    L' ≤ (1-η*c)*L ∧
      Real.sqrt (2*c) * (η*g) ≤ 4 * (Real.sqrt L - Real.sqrt L') := by
  have hs : Real.sqrt (2*c) * Real.sqrt L ≤ g := by
    rw [← Real.sqrt_mul (by positivity)]
    exact (Real.sqrt_le_sqrt pl).trans_eq (Real.sqrt_sq hg)
  have hle : L' ≤ L := by nlinarith [mul_nonneg hη.le (sq_nonneg g)]
  refine ⟨by nlinarith [mul_le_mul_of_nonneg_left pl hη.le],?_⟩
  apply le_of_mul_le_mul_right _ (Real.sqrt_pos.2 hL)
  have hd := Real.sqrt_le_sqrt hle
  have ha := mul_le_mul_of_nonneg_right hs (mul_nonneg hη.le hg)
  nlinarith [Real.sq_sqrt hL.le,Real.sq_sqrt hL',sq_nonneg (Real.sqrt L - Real.sqrt L')]

/- Paper statement 385 (partial). -/
theorem semantic_trajectory_limit {T : Type} [LinearOrder T] [OrderBot T]
    [TopologicalSpace T] [CompactIccSpace T] [ClosedIicTopology T]
    (V : E → ℝ) (hV : Continuous V) (hn : ∀ y, 0 ≤ V y)
    (w : E) (R : ℝ) (hr : 0 < R) (x : T → E) (hx : Continuous x)
    (hstart : dist (x ⊥) w + V (x ⊥) < R/2)
    (rate : T → ℝ) (hz : Tendsto rate atTop (𝓝 0))
    (localEstimate : ∀ t, (∀ u < t, dist (x u) w < R) →
      V (x t) ≤ rate t ∧ ∀ u ≤ t, dist (x t) (x u) ≤ V (x u)-V (x t)) :
    (∀ t, dist (x t) w < R/2) ∧
      ∃ z, Tendsto x atTop (𝓝 z) ∧ V z = 0 ∧ dist z w < R := by
  have inside : ∀ t, dist (x t) w < R := by
    intro t
    by_contra! h
    let B := Icc (⊥ : T) t ∩ {u | R ≤ dist (x u) w}
    have hc : IsCompact B := isCompact_Icc.inter_right
      (isClosed_le continuous_const (hx.dist continuous_const))
    obtain ⟨s,hs,least⟩ := hc.exists_isLeast ⟨t,⟨bot_le,le_rfl⟩,h⟩
    have prior : ∀ u < s, dist (x u) w < R := by
      intro u hu
      by_contra! hn'
      exact not_le_of_gt hu (least ⟨⟨bot_le,le_trans (le_of_lt hu) hs.1.2⟩,hn'⟩)
    have hbad : R ≤ dist (x s) w := hs.2
    linarith [(localEstimate s prior).2 ⊥ bot_le,dist_triangle (x s) (x ⊥) w,hn (x s)]
  have H := fun t => localEstimate t (fun u _ => inside u)
  have hhalf : ∀ t, dist (x t) w < R/2 := fun t => by
    linarith [(H t).2 ⊥ bot_le,dist_triangle (x t) (x ⊥) w,hn (x t)]
  have ht : Tendsto (V ∘ x) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hz
      (fun t => hn (x t)) (fun t => (H t).1)
  have cauchy : CauchySeq x := by
    apply Metric.cauchySeq_iff'.2
    intro ε hε
    obtain ⟨N,hN⟩ := (ht.eventually (gt_mem_nhds hε)).exists
    refine ⟨N,fun t h => ?_⟩
    exact ((H t).2 N h).trans_lt ((sub_le_self _ (hn _)).trans_lt hN)
  obtain ⟨z,hz'⟩ := cauchySeq_tendsto_of_complete cauchy
  have hd : dist z w ≤ R/2 := le_of_tendsto (hz'.dist tendsto_const_nhds)
    (Eventually.of_forall fun t => (hhalf t).le)
  exact ⟨hhalf,z,hz',tendsto_nhds_unique (hV.continuousAt.tendsto.comp hz') ht,
    hd.trans_lt (half_lt_self hr)⟩

end

end LTIntRelease.LTInt.P05

