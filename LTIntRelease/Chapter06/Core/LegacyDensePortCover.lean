/- Formation and reuse of semantic structures.
In the paper: Appendix G.5.
Related paper statements: Lemma 839. -/
import LTIntRelease.Chapter06.Core.LegacyDenseStackStability

import LTIntRelease.Chapter06.Core.LegacyVolumetricCover

namespace LTIntRelease.LTInt.P05

open Finset MeasureTheory Metric

open LTIntRelease.Literature.ModernCausal

open DenseHeads DenseDecoder LocalMaps HeadKernel

open scoped BigOperators

noncomputable section

variable {d k : ℕ}

theorem dense_port_dimension (H : Head d) :
    Module.finrank ℝ (DensePort H)=1+H.vdim := by
  simp [DensePort,V,Module.finrank_prod,Module.finrank_pi]

theorem dense_port_max_cube (H : Head d) (m : DensePort H)
    (R : ℝ) (h : ‖m‖≤R) : Cube R m.2 := by
  intro c
  have hv : ‖m.2‖≤R := (le_max_right _ _).trans
    (by simpa [Prod.norm_def] using h)
  apply le_trans _ hv
  simpa [Real.norm_eq_abs] using norm_le_pi_norm m.2 c

theorem dense_port_coordinate_distance (H : Head d) (a b : DensePort H)
    (e : ℝ) (h : dist a b≤e) :
    |a.1-b.1|≤e ∧ ∀ c,|a.2 c-b.2 c|≤e := by
  rw [dist_eq_norm,Prod.norm_def] at h
  have h1 : ‖a.1-b.1‖≤e := (le_max_left _ _).trans h
  have h2 : ‖a.2-b.2‖≤e := (le_max_right _ _).trans h
  refine ⟨by simpa [Real.norm_eq_abs] using h1,?_⟩
  intro c
  apply le_trans _ h2
  simpa [Real.norm_eq_abs] using norm_le_pi_norm (a.2-b.2) c

theorem dense_actual_port_radius (H : Head d) (x : State d) (p i : ℕ)
    (hp : 0<p) (b R : ℝ)
    (hs : ∀ j<p,|denseHeadScores H x i j|≤b)
    (hv : ∀ j<p,‖denseHeadValues H x j‖≤R) :
    ‖denseActualPort H x p i‖≤ max (b+Real.log p) R := by
  have H' := prefix_port_bounds (range p) (denseHeadScores H x i)
    (denseHeadValues H x) ⟨0,mem_range.mpr hp⟩ b R
    (fun j hj=>hs j (mem_range.mp hj)) (fun j hj=>hv j (mem_range.mp hj))
  change ‖(prefixPortLogMass (range p) (denseHeadScores H x i),
    prefixPortValue (range p) (denseHeadScores H x i) (denseHeadValues H x))‖≤_
  rw [Prod.norm_def,Real.norm_eq_abs]
  have hlog : |prefixPortLogMass (range p) (denseHeadScores H x i)|≤b+Real.log p := by
    simpa using H'.1
  exact max_le (hlog.trans (le_max_left _ _)) (H'.2.trans (le_max_right _ _))

-- Retain the ball-membership certificate discarded in the previous
-- generic code lemma: the rounded transcript also satisfies the
-- full-stack radius hypothesis.

/- Paper: Lemma 839 "What must be transmitted across the memory boundary" (Appendix G.5). -/
theorem dense_port_finite_code (H : Head d)
    [MeasurableSpace (DensePort H)] [BorelSpace (DensePort H)]
    (mu : Measure (DensePort H)) [Measure.IsAddHaarMeasure mu]
    (R eps : ℝ) (hR : 0≤R) (he : 0<eps) :
    ∃ (P : Finset (DensePort H))
      (code : {a : DensePort H // ‖a‖≤R}→{c : DensePort H // c∈P}),
      0<P.card ∧
      (∀ c∈P,‖c‖≤R) ∧
      (∀ a,dist a.val (code a).val≤eps) ∧
      (∀ a b,code a=code b→dist a.val b.val≤2*eps) ∧
      Real.log (P.card:ℝ)/Real.log 2≤
        ((1+H.vdim:ℕ):ℝ)*Real.log (1+2*R/eps)/Real.log 2 := by
  classical
  obtain ⟨P,hP,hcov,hcard⟩ := exact_port_cover mu R eps hR he
  let code (a : {a : DensePort H // ‖a‖≤R}) : {c : DensePort H // c∈P} :=
    ⟨Classical.choose (hcov a.val a.property),
      (Classical.choose_spec (hcov a.val a.property)).1⟩
  have hc (a : {a : DensePort H // ‖a‖≤R}) : dist a.val (code a).val≤eps :=
    (Classical.choose_spec (hcov a.val a.property)).2
  have hn : 0<P.card := Finset.card_pos.mpr
    ⟨(code ⟨0,by simpa using hR⟩).val,(code ⟨0,by simpa using hR⟩).property⟩
  refine ⟨P,code,hn,hP.1,hc,?_,?_⟩
  · intro a b hab
    have ha := hc a
    have hb := hc b
    rw [← hab,dist_comm] at hb
    linarith [dist_triangle a.val (code a).val b.val]
  · rw [dense_port_dimension H] at hcard
    exact exact_port_log_budget R eps hR he _ _ hn hcard

variable (layers : ℕ→Block d)

theorem dense_stack_cube_from_norm (K : ℕ) (M : ℕ→ℝ)
    (m : ∀ l:Fin K,DenseLayerPorts (layers l.val) k)
    (hm : ∀ l j a,‖m l j a‖≤M l.val) :
    ∀ l,DensePortCube (layers l.val) (M l.val) (m l) := by
  intro l j a
  exact dense_port_max_cube _ _ _ (hm l j a)

theorem dense_stack_close_from_distance (K : ℕ) (e : ℝ)
    (m m' : ∀ l:Fin K,DenseLayerPorts (layers l.val) k)
    (hm : ∀ l j a,dist (m l j a) (m' l j a)≤e) :
    ∀ l,DensePortClose (layers l.val) e (m l) (m' l) := by
  intro l j a
  exact dense_port_coordinate_distance _ _ _ _ (hm l j a)

def denseStackReadoutLip {T : Type*} [Fintype T]
    (out : LocalMap (Fin d) T) (M : ℕ→ℝ) (R0 : ℝ) (K : ℕ) : ℝ :=
  mapLip out (denseStackRadius layers M R0 K)*denseStackError layers M R0 0 1 K

-- The input suffix is held fixed, and no old cache is accessed.
-- Both actual and rounded messages may be used as arguments.

theorem dense_stack_contrast_stability {T : Type*} [Fintype T]
    (out : LocalMap (Fin d) T) (t0 t1 : T)
    (M : ℕ→ℝ) (R0 e : ℝ) (hM : ∀ l,0≤M l) (hR : 0≤R0)
    (p : ℕ) (x : DenseSuffix d k) (hx : DenseSuffixCube R0 x)
    (K : ℕ) (m m' : ∀ l:Fin K,DenseLayerPorts (layers l.val) k)
    (hm : ∀ l j a,‖m l j a‖≤M l.val)
    (hm' : ∀ l j a,‖m' l j a‖≤M l.val)
    (hmm' : ∀ l j a,dist (m l j a) (m' l j a)≤e) (i : Fin k) :
    let f := evalMap out (denseSuffixReconstruction layers p k x K m i)
    let g := evalMap out (denseSuffixReconstruction layers p k x K m' i)
    |(f t1-f t0)-(g t1-g t0)|≤2*denseStackReadoutLip layers out M R0 K*e := by
  dsimp only
  have h1 := dense_stack_port_lipschitz layers out M R0 e hM hR p x hx K m m'
    (dense_stack_cube_from_norm layers K M m hm)
    (dense_stack_cube_from_norm layers K M m' hm')
    (dense_stack_close_from_distance layers K e m m' hmm') i t1
  have h0 := dense_stack_port_lipschitz layers out M R0 e hM hR p x hx K m m'
    (dense_stack_cube_from_norm layers K M m hm)
    (dense_stack_cube_from_norm layers K M m' hm')
    (dense_stack_close_from_distance layers K e m m' hmm') i t0
  let f := evalMap out (denseSuffixReconstruction layers p k x K m i)
  let g := evalMap out (denseSuffixReconstruction layers p k x K m' i)
  change |(f t1-f t0)-(g t1-g t0)|≤_
  rw [show (f t1-f t0)-(g t1-g t0)=(f t1-g t1)-(f t0-g t0) by ring]
  exact (abs_sub _ _).trans (by unfold denseStackReadoutLip; linarith)

end

end LTIntRelease.LTInt.P05

