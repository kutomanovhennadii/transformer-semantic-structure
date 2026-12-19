/- Formation and reuse of semantic structures.
Related numbered paper statements: 373, 380, 381. -/
import LTIntRelease.Chapter06.Core.LegacyFiniteResourceChain

import LTIntRelease.Chapter06.Core.LegacyGeneralResource

import LTIntRelease.Chapter06.Core.ActualPortResource

namespace LTIntRelease.LTInt.P05

open Set Filter Finset

open scoped Topology BigOperators

noncomputable section

variable {I X U F G : Type} [Fintype I] [DecidableEq I] [Fintype X]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

def resourceBox (D : I → Set U) : Set (I → U) := {z | ∀ i, z i ∈ D i}

/- Paper statement 373 (partial). -/
theorem resource_box_patch {D : I → Set U} {z w : I → U}
    (hz : z ∈ resourceBox D) (hw : w ∈ resourceBox D) (s : Finset I) :
    portPatch s z w ∈ resourceBox D := by
  intro i
  unfold portPatch
  split
  · exact hz i
  · exact hw i

/- Paper statement 381 (partial). -/
theorem resource_source_tail (D : I → Set U) (Z : ℕ → I → X → U)
    (z : I → X → U) (h : Tendsto Z atTop (𝓝 z))
    (hint : ∀ i x, D i ∈ 𝓝 (z i x)) :
    ∀ᶠ n in atTop, ∀ x, (fun i => Z n i x) ∈ resourceBox D := by
  apply eventually_all.2
  intro x
  apply eventually_all.2
  intro i
  exact ((tendsto_pi_nhds.mp (tendsto_pi_nhds.mp h i)) x).eventually (hint i x)

/- Paper statement 373 (partial). -/
theorem resource_reader_tail {D : I → Set U}
    {f : ℕ → (I → U) → F} {u : (I → U) → F}
    (run : ResourceTail (resourceBox D) f u) (cv : Convex ℝ (resourceBox D))
    (L : I → ℝ) (lip : ∀ z ∈ resourceBox D, ∀ w ∈ resourceBox D,
      ∀ i, (∀ j, j ≠ i → z j = w j) → ‖u z-u w‖ ≤ L i*‖z i-w i‖)
    (e : ℝ) (he : 0 < e) :
    ∀ᶠ n in atTop, ∀ z ∈ resourceBox D, ∀ w ∈ resourceBox D,
      ‖f n z-f n w‖ ≤ ∑ i, (L i+e)*‖z i-w i‖ := by
  obtain ⟨N, hN⟩ := run.close e he
  filter_upwards [run.diff, eventually_ge_atTop N] with n hn hNn
  have hu (x) (hx : x ∈ resourceBox D) := (run.smooth x hx).differentiableAt le_rfl
  have herr := resource_derivative_bound_independent_convex _ cv (f n-u) e
    (fun x hx => (hn x hx).sub (hu x hx))
    (fun x hx => by
      change ‖fderiv ℝ (fun y => f n y - u y) x‖ ≤ e
      rw [fderiv_sub (hn x hx) (hu x hx)]
      exact (hN n hNn x hx).2.le)
  intro z hz w hw
  apply admissible_port_telescope (resourceBox D) (fun a => f n a.val)
    (fun i => L i+e) ⟨z,hz⟩ ⟨w,hw⟩ (resource_box_patch hz hw)
  intro a b i same
  have hpi : ‖a.val-b.val‖ ≤ ‖a.val i-b.val i‖ := by
    apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    intro j
    by_cases h : j = i
    · subst j; exact le_rfl
    · simp [same j h]
  have hdiff := (herr b.val b.property a.val a.property).trans
    (mul_le_mul_of_nonneg_left hpi he.le)
  change ‖f n a.val-f n b.val‖ ≤ (L i+e)*‖a.val i-b.val i‖
  rw [add_mul]
  apply le_trans _ (add_le_add (lip a.val a.property b.val b.property i same) hdiff)
  convert norm_add_le (u a.val-u b.val) ((f n-u) a.val-(f n-u) b.val) using 2
  simp only [Pi.sub_apply]
  abel

/- Paper statements 373 (partial), 380 (partial). -/
theorem resource_price_continuous (μ : X → ℝ) (hμ : ∀ x, 0 ≤ μ x) (L : I → ℝ) :
    Continuous (fun Z : I → X → U => totalResidualPrice μ L Z) := by
  unfold totalResidualPrice residualPortPrice
  apply continuous_finset_sum
  intro i _
  apply continuous_const.mul
  have eq : (fun Z : I → X → U => weightedRMS μ (Z i)) =
      fun Z => Real.sqrt (∑ x, μ x*‖Z i x‖^2) := by
    funext Z
    rw [← weightedRMS_sq μ _ hμ, Real.sqrt_sq (weightedRMS_nonneg _ _)]
  rw [eq]
  exact (continuous_finset_sum _ fun x _ =>
    continuous_const.mul (((continuous_apply x).comp (continuous_apply i)).norm.pow 2)).sqrt

/- Paper statement 373 (partial). -/
theorem resource_actual_output {D : I → Set U}
    {f : ℕ → (I → U) → F} {u : (I → U) → F}
    (run : ResourceTail (resourceBox D) f u)
    (Z : ℕ → I → X → U) (z : I → X → U) (lim : Tendsto Z atTop (𝓝 z))
    (dom : ∀ᶠ n in atTop, ∀ x, (fun i => Z n i x) ∈ resourceBox D)
    (dom₀ : ∀ x, (fun i => z i x) ∈ resourceBox D) :
    Tendsto (fun n x => f n (fun i => Z n i x)) atTop
      (𝓝 (fun x => u (fun i => z i x))) := by
  apply tendsto_pi_nhds.mpr
  intro x
  have hx : Tendsto (fun n i => Z n i x) atTop (𝓝 (fun i => z i x)) :=
    tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mp (tendsto_pi_nhds.mp lim i) x
  have hy := (run.smooth _ (dom₀ x)).continuousAt.tendsto.comp hx
  apply Metric.tendsto_nhds.mpr
  intro e he
  obtain ⟨N,hN⟩ := run.close (e/2) (by positivity)
  filter_upwards [dom, eventually_ge_atTop N, Metric.tendsto_nhds.mp hy _ (half_pos he)]
    with n hn hNn hnear
  apply (dist_triangle _ (u (fun i => Z n i x)) _).trans_lt
  rw [dist_eq_norm]
  exact (add_lt_add (hN n hNn _ (hn x)).1 hnear).trans_eq (add_halves e)

/- Paper statements 373 (partial), 380 (partial), 381 (partial). -/
theorem resource_finite_chain_price (μ : X → ℝ) (hμ : ∀ x, 0 ≤ μ x)
    (D : I → Set U) (hc : IsCompact (resourceBox D)) (cv : Convex ℝ (resourceBox D))
    (f : ℕ → (I → U) → F) (u : (I → U) → F) (chain : ResourceChain (resourceBox D) f u)
    (Z : ℕ → I → X → U) (z : I → X → U) (lim : Tendsto Z atTop (𝓝 z))
    (dom : ∀ᶠ n in atTop, ∀ x, (fun i => Z n i x) ∈ resourceBox D)
    (dom₀ : ∀ x, (fun i => z i x) ∈ resourceBox D)
    (L : I → ℝ) (hL : ∀ i, 0 ≤ L i)
    (lip : ∀ v ∈ resourceBox D, ∀ w ∈ resourceBox D,
      ∀ i, (∀ j, j ≠ i → v j = w j) → ‖u v-u w‖ ≤ L i*‖v i-w i‖)
    (Q : (X → F) →L[ℝ] G) (ρ : ℝ)
    (gap : ρ*totalResidualPrice μ L z < ‖Q (fun x => u (fun i => z i x))‖) :
    ∀ᶠ n in atTop, ∃ B : I → ℝ, (∀ i, 0 ≤ B i) ∧
      (∀ v ∈ resourceBox D, ∀ w ∈ resourceBox D,
        ‖f n v-f n w‖ ≤ ∑ i, B i*‖v i-w i‖) ∧
      ρ*totalResidualPrice μ B (Z n) < ‖Q (fun x => f n (fun i => Z n i x))‖ := by
  have run := resource_finite_chain hc chain
  have hout := (Q.continuous.continuousAt.tendsto.comp
    (resource_actual_output run Z z lim dom dom₀)).norm
  let c : ℝ → ℝ := fun e => ρ*totalResidualPrice μ (fun i => L i+e) z
  have hcont : Continuous c := by
    unfold c totalResidualPrice residualPortPrice
    exact continuous_const.mul (continuous_finset_sum _ fun i _ =>
      (continuous_const.add continuous_id).mul continuous_const)
  have hgap : c 0 < ‖Q (fun x => u (fun i => z i x))‖ := by simpa [c] using gap
  obtain ⟨cut,hcut,hout₀⟩ := exists_between hgap
  obtain ⟨d,hd,hball⟩ := Metric.mem_nhds_iff.mp
    (hcont.continuousAt.preimage_mem_nhds (gt_mem_nhds hcut))
  let e := d/2
  have he : 0 < e := half_pos hd
  have he' : c e < cut := hball (show e ∈ Metric.ball (0 : ℝ) d by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos he]
    exact half_lt_self hd)
  let B : I → ℝ := fun i => L i+e
  have hprice := ((continuous_const.mul
    (resource_price_continuous (U := U) μ hμ B) :
      Continuous (fun W => ρ*totalResidualPrice μ B W)).continuousAt.tendsto.comp lim)
  filter_upwards [resource_reader_tail run cv L lip e he,
    hprice.eventually (gt_mem_nhds he'), hout.eventually (lt_mem_nhds hout₀)]
    with n hn hlow hhigh
  exact ⟨B, fun i => add_nonneg (hL i) he.le, hn, lt_trans hlow hhigh⟩

end

end LTIntRelease.LTInt.P05

