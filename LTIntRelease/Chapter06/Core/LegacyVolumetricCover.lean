/- Formation and reuse of semantic structures.
In the paper: Appendix G.5.
Related paper statements: Theorem 840. -/
import LTIntRelease.Chapter06.Core.LegacyPrefixPorts

import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

import Mathlib.MeasureTheory.Measure.Real

namespace LTIntRelease.LTInt.P05

open Finset MeasureTheory Metric

open scoped BigOperators

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [ProperSpace E]

-- The constant R is a radius in the ACTUAL message norm. The same
-- Haar normalization is used for the small and large balls.

def separatedBallPack (R eps : ℝ) (P : Finset E) : Prop :=
  (∀ x∈P,‖x‖≤R) ∧ (∀ x∈P,∀ y∈P,x≠y→eps<dist x y)

theorem port_open_ball_disjoint (x y : E) (eps : ℝ)
    (h : eps<dist x y) :
    Disjoint (ball x (eps/2)) (ball y (eps/2)) := by
  apply Set.disjoint_left.mpr
  intro z hx hy
  have hx' : dist x z<eps/2 := by rw [dist_comm]; exact hx
  have hy' : dist z y<eps/2 := hy
  linarith [dist_triangle x z y]

theorem port_ball_containment (R eps : ℝ) (P : Finset E)
    (hP : separatedBallPack R eps P) :
    (⋃ x∈P,ball x (eps/2))⊆closedBall (0:E) (R+eps/2) := by
  intro z hz
  simp only [Set.mem_iUnion] at hz
  obtain ⟨x,hx,hz⟩ := hz
  change dist z 0≤R+eps/2
  have h1 := dist_triangle z x (0:E)
  have h2 : dist x 0≤R := by simpa [dist_zero_right] using hP.1 x hx
  have h3 : dist z x<eps/2 := hz
  linarith

/- Paper: Theorem 840 "Price of separate responses" (Appendix G.5). -/
theorem port_ball_real_scale (mu : Measure E) [Measure.IsAddHaarMeasure mu]
    (x : E) (r : ℝ) (hr : 0<r) :
    mu.real (ball x r)=r^Module.finrank ℝ E*mu.real (ball (0:E) 1) := by
  rw [measureReal_def,Measure.addHaar_ball_of_pos mu x hr,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity),← measureReal_def]

/- Paper: Theorem 840 "Price of separate responses" (Appendix G.5). -/
theorem exact_port_pack_bound (mu : Measure E) [Measure.IsAddHaarMeasure mu]
    (R eps : ℝ) (hR : 0≤R) (he : 0<eps)
    (P : Finset E) (hP : separatedBallPack R eps P) :
    (P.card:ℝ)≤(1+2*R/eps)^Module.finrank ℝ E := by
  classical
  let r := eps/2
  let d := Module.finrank ℝ E
  let v := mu.real (ball (0:E) 1)
  have hr : 0<r := by dsimp [r]; positivity
  have hRr : 0<R+r := add_pos_of_nonneg_of_pos hR hr
  have hv : 0<v := by
    unfold v
    rw [measureReal_def]
    exact ENNReal.toReal_pos (ne_of_gt (measure_ball_pos mu (0:E) (by norm_num)))
      (ne_of_lt (measure_ball_lt_top (μ:=mu)))
  have hd : Set.PairwiseDisjoint (↑P : Set E) (fun x=>ball x r) := by
    intro x hx y hy hxy
    exact port_open_ball_disjoint x y eps (hP.2 x hx y hy hxy)
  have hsum : mu.real (⋃ x∈P,ball x r)=(P.card:ℝ)*(r^d*v) := by
    rw [measureReal_biUnion_finset hd (fun _ _=>measurableSet_ball)
      (fun _ _=>ne_of_lt (measure_ball_lt_top (μ:=mu)))]
    simp_rw [port_ball_real_scale mu _ r hr]
    simp [nsmul_eq_mul,d,v]
  have hmono := measureReal_mono (μ:=mu)
    (port_ball_containment R eps P hP)
    (ne_of_lt (measure_closedBall_lt_top (μ:=mu)))
  change mu.real (⋃ x∈P,ball x r)≤ mu.real (closedBall (0:E) (R+r)) at hmono
  rw [hsum,Measure.addHaar_real_closedBall mu (0:E) hRr.le] at hmono
  change (P.card:ℝ)*(r^d*v)≤(R+r)^d*v at hmono
  have h1 : (P.card:ℝ)*r^d≤(R+r)^d := by
    apply (mul_le_mul_right hv).mp
    simpa [mul_assoc] using hmono
  have h2 := (le_div_iff₀ (pow_pos hr d)).mpr h1
  rw [← div_pow] at h2
  have hratio : (R+r)/r=1+2*R/eps := by
    dsimp [r]; field_simp [he.ne']; ring
  rw [hratio] at h2
  exact h2

-- Construct a maximal separated set of the entire bounded ball, not
-- only of a previously sampled finite table. A failed cover permits
-- adding a point. Arbitrarily large finite packs contradict the
-- preceding volume bound.

/- Paper: Theorem 840 "Price of separate responses" (Appendix G.5). -/
theorem exact_port_cover (mu : Measure E) [Measure.IsAddHaarMeasure mu]
    (R eps : ℝ) (hR : 0≤R) (he : 0<eps) :
    ∃ P : Finset E,separatedBallPack R eps P ∧
      (∀ x,‖x‖≤R→∃ y∈P,dist x y≤eps) ∧
      (P.card:ℝ)≤(1+2*R/eps)^Module.finrank ℝ E := by
  classical
  by_contra hn
  have hext : ∀ P : Finset E,separatedBallPack R eps P →
      ∃ x,‖x‖≤R ∧ (∀ y∈P,eps<dist x y) := by
    intro P hp
    by_contra hnone
    push_neg at hnone
    exact hn ⟨P,hp,hnone,exact_port_pack_bound mu R eps hR he P hp⟩
  have hex : ∀ k : ℕ,∃ P : Finset E,separatedBallPack R eps P ∧ P.card=k := by
    intro k
    induction k with
    | zero => exact ⟨∅,by simp [separatedBallPack],by simp⟩
    | succ k ih =>
      obtain ⟨P,hP,hk⟩ := ih
      obtain ⟨x,hx,hs⟩ := hext P hP
      have hnot : x∉P := by
        intro h
        have H := hs x h
        rw [dist_self] at H
        linarith
      refine ⟨insert x P,⟨?_,?_⟩,by rw [Finset.card_insert_of_not_mem hnot,hk]⟩
      · intro y hy
        rcases Finset.mem_insert.mp hy with rfl|hy
        · exact hx
        · exact hP.1 y hy
      · intro y hy z hz hyz
        rcases Finset.mem_insert.mp hy with rfl|hyP
        · rcases Finset.mem_insert.mp hz with rfl|hz
          · exact (hyz rfl).elim
          · exact hs z hz
        · rcases Finset.mem_insert.mp hz with rfl|hz
          · rw [dist_comm]
            exact hs y hyP
          · exact hP.2 y hyP z hz hyz
  obtain ⟨k,hk⟩ := exists_nat_gt ((1+2*R/eps)^Module.finrank ℝ E)
  obtain ⟨P,hP,hcard⟩ := hex k
  have H := exact_port_pack_bound mu R eps hR he P hP
  rw [hcard] at H
  exact (not_lt_of_ge H) hk

-- Quantization is a proof function on the actual bounded domain.
-- Same code implies at most 2 eps distance. No precision premise.

/- Paper: Theorem 840 "Price of separate responses" (Appendix G.5). -/
theorem exact_port_cover_code (mu : Measure E) [Measure.IsAddHaarMeasure mu]
    (R eps : ℝ) (hR : 0≤R) (he : 0<eps) :
    ∃ (P : Finset E) (code : {x:E // ‖x‖≤R}→{y:E // y∈P}),
      (P.card:ℝ)≤(1+2*R/eps)^Module.finrank ℝ E ∧
      (∀ x,dist x.val (code x).val≤eps) ∧
      ∀ x y,code x=code y→dist x.val y.val≤2*eps := by
  classical
  obtain ⟨P,_,hc,hcard⟩ := exact_port_cover mu R eps hR he
  let code (x : {x:E // ‖x‖≤R}) : {y:E // y∈P} :=
    ⟨Classical.choose (hc x.val x.property),(Classical.choose_spec (hc x.val x.property)).1⟩
  have hcode (x : {x:E // ‖x‖≤R}) : dist x.val (code x).val≤eps :=
    (Classical.choose_spec (hc x.val x.property)).2
  refine ⟨P,code,hcard,hcode,?_⟩
  intro x y hxy
  have hx := hcode x
  have hy := hcode y
  rw [← hxy] at hy
  rw [dist_comm] at hy
  linarith [dist_triangle x.val (code x).val y.val]

/- Paper: Theorem 840 "Price of separate responses" (Appendix G.5). -/
theorem exact_port_log_budget (R eps : ℝ) (hR : 0≤R) (he : 0<eps)
    (d k : ℕ) (hk : 0<k) (hc : (k:ℝ)≤(1+2*R/eps)^d) :
    Real.log (k:ℝ)/Real.log 2≤
      (d:ℝ)*Real.log (1+2*R/eps)/Real.log 2 := by
  have hb : 0<1+2*R/eps := by positivity
  have H := Real.strictMonoOn_log.monotoneOn
    (show (0:ℝ)<k by exact_mod_cast hk) (pow_pos hb d) hc
  rw [Real.log_pow] at H
  exact div_le_div_of_nonneg_right H (Real.log_pos (by norm_num : (1:ℝ)<2)).le

end

end LTIntRelease.LTInt.P05

