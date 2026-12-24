/- Formation and reuse of semantic structures.
In the paper: Section 6.9; Appendices G.1, H.4.
Related paper statements: Theorem 668, Lemma 816, Proposition 817, Remark 818, Proposition 851. -/
import LTIntRelease.Chapter06.Core.LegacyAnalyticAffineTable

import Mathlib.Analysis.Analytic.IsolatedZeros

import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

import Mathlib.MeasureTheory.Measure.Prod

namespace LTIntRelease.LTInt.P05

open Set Filter MeasureTheory TopologicalSpace

open scoped Topology

noncomputable section

theorem pattern_line_zeros (g : ℝ → ℝ) (hg : AnalyticOnNhd ℝ g (Icc 0 1))
    (h0 : g 0 ≠ 0) : {t ∈ Icc (0 : ℝ) 1 | g t = 0}.Countable := by
  let S := {t ∈ Icc (0 : ℝ) 1 | g t = 0}
  have isolated (t : ℝ) (ht : t ∈ S) : ({t} : Set ℝ) ∈ 𝓝[S] t := by
    have hne : ∀ᶠ u in 𝓝[≠] t, g u ≠ 0 := by
      by_contra h
      have hf : ∃ᶠ u in 𝓝[≠] t, g u = 0 := h
      exact h0 (hg.eqOn_zero_of_preconnected_of_frequently_eq_zero
        isPreconnected_Icc ht.1 hf (left_mem_Icc.mpr zero_le_one))
    rw [eventually_nhdsWithin_iff] at hne
    change ∀ᶠ u in 𝓝[S] t, u ∈ ({t} : Set ℝ)
    rw [eventually_nhdsWithin_iff]
    filter_upwards [hne] with u hu
    intro huS
    exact Classical.byContradiction fun hn => hu hn huS.2
  obtain ⟨T,_,ht,hcov⟩ := countable_cover_nhdsWithin
    (s := S) (f := fun t => ({t} : Set ℝ)) isolated
  exact ht.mono (by simpa using hcov)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [μ.IsAddHaarMeasure]

theorem pattern_radial_zero_ball (U : Set E) (op : IsOpen U) (f : E → ℝ)
    (hf : AnalyticOnNhd ℝ f U) (w : E) (hw : f w ≠ 0)
    (r : ℝ) (hr : 0 < r) (inc : Metric.ball w r ⊆ U) :
    μ (Metric.ball w (r/2) ∩ {z | f z = 0}) = 0 := by
  let B := Metric.ball w r
  let bad := U ∩ {z | f z = 0}
  let H := fun (y : E) (t : ℝ) => t • (y-w) + w
  have hbad : MeasurableSet bad := by
    have h := (hf.continuousOn.isOpen_inter_preimage op
      (isClosed_singleton (x := (0 : ℝ))).isOpen_compl).measurableSet
    convert op.measurableSet.diff h using 1
    ext z
    simp [bad]
  have inside (y : E) (hy : y ∈ B) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      H y t ∈ U := by
    apply inc
    rw [Metric.mem_ball,dist_eq_norm]
    unfold H
    rw [add_sub_cancel_right,norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans_lt
      (by simpa only [B,Metric.mem_ball,dist_eq_norm] using hy)
  let p := fun (y : E) (t : ℝ) => y ∈ B → t ∈ Icc (0 : ℝ) 1 → H y t ∉ bad
  have meas : MeasurableSet {a : E × ℝ | p a.1 a.2} := by
    have hh : Continuous (fun a : E × ℝ => H a.1 a.2) := by unfold H; fun_prop
    have hb : MeasurableSet B := Metric.isOpen_ball.measurableSet
    have he : {a : E × ℝ | p a.1 a.2} =
        ((B ×ˢ Icc (0 : ℝ) 1) ∩ (fun a : E × ℝ => H a.1 a.2) ⁻¹' bad)ᶜ := by
      ext a; simp [p,not_and]
    rw [he]
    exact ((hb.prod measurableSet_Icc).inter (hh.measurable hbad)).compl
  have lines : ∀ᵐ y ∂μ, ∀ᵐ t ∂(volume : Measure ℝ), p y t := by
    apply Eventually.of_forall
    intro y
    by_cases hy : y ∈ B
    · have analytic : AnalyticOnNhd ℝ (f ∘ H y) (Icc (0 : ℝ) 1) := by
        intro t ht
        have hH : AnalyticAt ℝ (H y) t :=
          (analyticAt_id.fun_smul analyticAt_const).fun_add analyticAt_const
        exact (hf _ (inside y hy t ht)).comp hH
      have hline := pattern_line_zeros (f ∘ H y) analytic (by simpa [H] using hw)
      rw [ae_iff]
      apply measure_mono_null _ (hline.measure_zero volume)
      intro t h
      by_contra ht
      exact h (fun _ ht' hb => ht ⟨ht',hb.2⟩)
    · exact Eventually.of_forall (fun _ h => (hy h).elim)
  have swapped := (Measure.ae_ae_comm (p := p) meas).mp lines
  obtain ⟨t,ht,good⟩ : ∃ t ∈ Ioo (1/2 : ℝ) 1, ∀ᵐ y ∂μ, p y t := by
    by_contra h
    have hnull : volume (Ioo (1/2 : ℝ) 1) = 0 :=
      measure_mono_null (fun t ht good => h ⟨t,ht,good⟩) (ae_iff.mp swapped)
    exact (ne_of_gt (by rw [Real.volume_Ioo]; norm_num : 0 < volume (Ioo (1/2 : ℝ) 1))) hnull
  let N := {y | ¬ p y t}
  have hN : μ N = 0 := ae_iff.mp good
  have ht0 : 0 < t := by linarith [ht.1]
  have im : Metric.ball w (r/2) ∩ {z | f z = 0} ⊆ AffineMap.homothety w t '' N := by
    rintro z ⟨hz,hfz⟩
    let y := t⁻¹ • (z-w) + w
    have hy : y ∈ B := by
      change dist y w < r
      rw [dist_eq_norm,show y-w = t⁻¹ • (z-w) by dsimp [y]; abel,
        norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr ht0),inv_mul_lt_iff₀ ht0]
      rw [Metric.mem_ball,dist_eq_norm] at hz
      nlinarith [ht.1]
    have he : H y t = z := by
      simp [H,y,smul_smul,ht0.ne']
    have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨ht0.le,ht.2.le⟩
    refine ⟨y,?_,he⟩
    intro hp
    exact hp hy ht' ⟨inside y hy t ht',by rw [he]; exact hfz⟩
  exact measure_mono_null im (by rw [Measure.addHaar_image_homothety,hN,mul_zero])

/- Paper: Theorem 668 "Two signs for one law" (Section 6.9);
   Lemma 816 "Rank on natural prefixes" (Appendix G.1);
   Proposition 817 "What a nontrivial minor gives" (Appendix G.1);
   Remark 818 "Finite time" (Appendix G.1);
   Proposition 851 "Preservation of separate roles after removal of the projection" (Appendix H.4). -/
theorem pattern_analytic_minor_null (U : Set E) (op : IsOpen U)
    (conn : IsPreconnected U) (f : E → ℝ) (hf : AnalyticOnNhd ℝ f U)
    (w₀ : E) (hw₀ : w₀ ∈ U) (hne : f w₀ ≠ 0) :
    μ (U ∩ {z | f z = 0}) = 0 := by
  have loc (x : E) (hx : x ∈ U) :
      ∃ B ∈ 𝓝 x, μ (B ∩ {z | f z = 0}) = 0 := by
    obtain ⟨r,hr,sub⟩ := Metric.mem_nhds_iff.mp (op.mem_nhds hx)
    obtain ⟨w,hw,hn⟩ : ∃ w ∈ Metric.ball x (r/4), f w ≠ 0 := by
      by_contra! h
      have he : f =ᶠ[𝓝 x] 0 := by
        filter_upwards [Metric.ball_mem_nhds x (show 0 < r/4 by positivity)] with y hy
        exact h y hy
      exact hne (hf.eqOn_zero_of_preconnected_of_eventuallyEq_zero conn hx he hw₀)
    have hb : Metric.ball w (r/2) ⊆ U := by
      intro z hz
      apply sub
      rw [Metric.mem_ball] at hz hw ⊢
      linarith [dist_triangle z w x]
    refine ⟨Metric.ball w (r/2/2),Metric.isOpen_ball.mem_nhds ?_,
      pattern_radial_zero_ball μ U op f hf w hn _ (by positivity) hb⟩
    rwa [Metric.mem_ball,dist_comm,show r/2/2 = r/4 by ring]
  choose! B hB hnull using loc
  obtain ⟨T,hTU,hT,hcov⟩ := countable_cover_nhdsWithin (s := U) (f := B)
    (fun x hx => mem_nhdsWithin_of_mem_nhds (hB x hx))
  have hset : U ∩ {z | f z = 0} ⊆ ⋃ x ∈ T, B x ∩ {z | f z = 0} := by
    rintro z ⟨hz,hfz⟩
    obtain ⟨x,hx,hzx⟩ := mem_iUnion₂.mp (hcov hz)
    exact mem_iUnion₂.mpr ⟨x,hx,hzx,hfz⟩
  exact measure_mono_null hset
    ((measure_biUnion_null_iff hT).mpr (fun x hx => hnull x (hTU hx)))

/- Paper: Proposition 817 "What a nontrivial minor gives" (Appendix G.1). -/
theorem pattern_joint_minors_ae (U : Set E) (op : IsOpen U)
    (conn : IsPreconnected U) (g m : E → ℝ)
    (hg : AnalyticOnNhd ℝ g U) (hm : AnalyticOnNhd ℝ m U)
    (w : E) (hw : w ∈ U) (gw : g w ≠ 0) (mw : m w ≠ 0) :
    ∀ᵐ θ ∂μ, θ ∈ U → g θ ≠ 0 ∧ m θ ≠ 0 := by
  have hn := pattern_analytic_minor_null μ U op conn (g*m) (hg.mul hm)
    w hw (mul_ne_zero gw mw)
  rw [ae_iff]
  apply measure_mono_null _ hn
  intro θ h
  by_contra h'
  apply h
  intro hu
  exact ⟨fun hz => h' ⟨hu,by simp [hz]⟩,fun hz => h' ⟨hu,by simp [hz]⟩⟩

end

end LTIntRelease.LTInt.P05

