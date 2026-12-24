/- Formation and reuse of semantic structures.
In the paper: Section 6.8; Appendix G.2.
Related paper statements: Theorem 652, Theorem 661, Lemma 819. -/
import LTIntRelease.Chapter06.Core.LegacyResourceC1Composition

import Mathlib.Analysis.Calculus.ContDiff.Basic

namespace LTIntRelease.LTInt.P05

open Set Filter

open scoped Topology

noncomputable section

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

structure ResourceTail (s : Set E) (f : ℕ → E → F) (u : E → F) : Prop where
  close : resourceUniformC1On s f u
  diff : ∀ᶠ n in atTop, ∀ x ∈ s, DifferentiableAt ℝ (f n) x
  smooth : ∀ x ∈ s, ContDiffAt ℝ 1 u x

/- Paper: Theorem 652 "Price of the residual path" (Section 6.8). -/
theorem resource_mixed_image {s : Set E} {t : Set F}
    {f : ℕ → E → F} {u : E → F} (h : resourceUniformC1On s f u)
    {r : ℝ} (hr : 0 < r) (buffer : ∀ x ∈ s, Metric.ball (u x) r ⊆ t) :
    MapsTo u s t ∧ ∀ᶠ n in atTop, MapsTo (f n) s t := by
  obtain ⟨N, hN⟩ := h r hr
  refine ⟨fun x hx => buffer x hx (Metric.mem_ball_self hr), ?_⟩
  filter_upwards [eventually_ge_atTop N] with n hn
  intro x hx
  exact buffer x hx (by rw [Metric.mem_ball, dist_eq_norm]; exact (hN n hn x hx).1)

/- Paper: Theorem 652 "Price of the residual path" (Section 6.8). -/
theorem resource_uniform_tail {s : Set E} (f : ℕ → E → F) (u : E → F) (k : ℕ) :
    resourceUniformC1On s (fun n => f (k+n)) u ↔ resourceUniformC1On s f u := by
  constructor
  · intro h e he
    obtain ⟨N, hN⟩ := h e he
    refine ⟨k+N, fun n hn => ?_⟩
    simpa only [Nat.add_sub_of_le (show k ≤ n by omega)] using
      hN (n-k) (by omega)
  · intro h e he
    obtain ⟨N, hN⟩ := h e he
    exact ⟨N, fun n hn => hN (k+n) (by omega)⟩

/- Paper: Theorem 652 "Price of the residual path" (Section 6.8). -/
theorem resource_chain_step {s : Set E} {t : Set F}
    {f : ℕ → E → F} {u : E → F} {g : ℕ → F → G} {v : F → G}
    (hs : IsCompact s) (ht : IsCompact t)
    (a : ResourceTail s f u) (b : ResourceTail t g v)
    (image : MapsTo u s t ∧ ∀ᶠ n in atTop, MapsTo (f n) s t) :
    ResourceTail s (fun n => g n ∘ f n) (v ∘ u) := by
  obtain ⟨k, hk⟩ := eventually_atTop.1 (image.2.and (a.diff.and b.diff))
  have hu : ContinuousOn (fderiv ℝ u) s :=
    fun x hx => ((a.smooth x hx).fderiv_right (m := 0) (by simp)).continuousAt.continuousWithinAt
  have hv : ContinuousOn (fderiv ℝ v) t :=
    fun y hy => ((b.smooth y hy).fderiv_right (m := 0) (by simp)).continuousAt.continuousWithinAt
  constructor
  · apply (resource_uniform_tail _ _ k).mp
    exact resource_uniform_C1_comp s t hs ht (fun n => f (k+n)) u
      (fun n => g (k+n)) v ((resource_uniform_tail f u k).mpr a.close)
      ((resource_uniform_tail g v k).mpr b.close)
      (fun n => (hk (k+n) (by omega)).1) image.1
      (fun n => (hk (k+n) (by omega)).2.1)
      (fun x hx => (a.smooth x hx).differentiableAt le_rfl)
      (fun n => (hk (k+n) (by omega)).2.2)
      (fun y hy => (b.smooth y hy).differentiableAt le_rfl)
      hu (fun y hy => (b.smooth y hy).continuousAt.continuousWithinAt) hv
  · filter_upwards [image.2, a.diff, b.diff] with n hn hf hg
    intro x hx
    exact (hg _ (hn hx)).comp x (hf x hx)
  · exact fun x hx => (b.smooth _ (image.1 hx)).comp x (a.smooth x hx)

/- Paper: Theorem 652 "Price of the residual path" (Section 6.8). -/
theorem resource_fixed_stage (s : Set E) (u : E → F)
    (hu : ∀ x ∈ s, ContDiffAt ℝ 1 u x) :
    ResourceTail s (fun _ => u) u := by
  refine ⟨?_, Eventually.of_forall (fun _ x hx => (hu x hx).differentiableAt le_rfl), hu⟩
  intro e he
  exact ⟨0, fun _ _ _ _ => by simp [he]⟩

/- Paper: Theorem 652 "Price of the residual path" (Section 6.8). -/
theorem resource_rms_stage {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (s : Set V) (hs : IsCompact s) (a : ℕ → ℝ)
    (ha : ∀ n, 0 ≤ a n) (hz : Tendsto a atTop (𝓝 0)) :
    ResourceTail s (fun n => resourceNormalizedRead (a n)) id := by
  refine ⟨?_, Eventually.of_forall (fun n x _ =>
    (resource_normalized_read_hasFDerivAt _ (ha n) x).differentiableAt),
    fun _ _ => contDiffAt_id⟩
  obtain ⟨R, hR, hbound⟩ := resource_compact_norm_bound hs id continuousOn_id
  intro e he
  obtain ⟨A, hA, hsmall⟩ := resource_normalized_read_uniform_small (E := V)
    R (e/2) hR (by positivity)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hz.eventually (gt_mem_nhds hA))
  refine ⟨N, fun n hn x hx => ?_⟩
  have h := hsmall _ (ha n) (hN n hn).le x (hbound x hx)
  simpa only [id_eq, fderiv_id] using
    And.intro (h.1.trans_lt (half_lt_self he)) (h.2.trans_lt (half_lt_self he))

inductive ResourceChain (s : Set E) :
    {V : Type} → [NormedAddCommGroup V] → [NormedSpace ℝ V] →
    (ℕ → E → V) → (E → V) → Prop where
  | input : ResourceChain s (fun _ => id) id
  | next {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
      [NormedAddCommGroup W] [NormedSpace ℝ W]
      {f : ℕ → E → V} {u : E → V} {g : ℕ → V → W} {v : V → W}
      {t : Set V} {r : ℝ}
      (prev : ResourceChain s f u) (ht : IsCompact t)
      (step : ResourceTail t g v) (hr : 0 < r)
      (buffer : ∀ x ∈ s, Metric.ball (u x) r ⊆ t) :
      ResourceChain s (fun n => g n ∘ f n) (v ∘ u)

/- Paper: Theorem 652 "Price of the residual path" (Section 6.8);
   Theorem 661 "Sufficient reserve for positive participation" (Section 6.8);
   Lemma 819 "Finite chain of operators" (Appendix G.2). -/
theorem resource_finite_chain {s : Set E} {f : ℕ → E → F} {u : E → F}
    (hs : IsCompact s) (chain : ResourceChain s f u) : ResourceTail s f u := by
  induction chain with
  | input => exact resource_fixed_stage _ _ (fun _ _ => contDiffAt_id)
  | next _ ht step hr buffer ih =>
    exact resource_chain_step hs ht ih step (resource_mixed_image ih.close hr buffer)

end

end LTIntRelease.LTInt.P05

