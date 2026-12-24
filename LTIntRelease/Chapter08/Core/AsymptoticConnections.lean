/- Language and internal semantic homomorphisms.
In the paper: Sections 8.6, 8.7, 8.8, 8.9, 8.10, 8.11, 8.12, 8.13, 8.14.
Related paper statements: Definition 765, Definition 771, Proposition 775, Theorem 777,
  Corollary 780, Theorem 788, Corollary 789, Proposition 793, Definition 794, Definition 800,
  Theorem 801. -/
import LTIntRelease.Chapter08.Core.Asymptotic
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! Bridges from the scalar kernels to the actual training and testing
operators in chapter 8 of the paper. The finite physical counterexample remains an
analytic construction, with its quantitative obstruction checked separately. -/
namespace LTIntRelease.LTInt.P07.Asymptotic
open Finset Set Filter MeasureTheory
open scoped BigOperators RealInnerProductSpace Topology ENNReal
noncomputable section

section Natural
variable {W : Type*} [Fintype W]

-- (43.3): normalized squared Euclidean law error is bounded by KL.
/- Paper: Proposition 775 "Estimate of the defect along the trajectory" (Section 8.8). -/
theorem squared_law_error_le_KL (p q : W → ℝ)
    (hp : ∀ w, 0 ≤ p w) (hq : ∀ w, 0 < q w)
    (hp1 : ∑ w, p w = 1) (hq1 : ∑ w, q w = 1) :
    (∑ w, (p w-q w)^2)/2 ≤ P04.finiteKL p q/2 := by
  classical
  have hcoord : ∀ w, |p w-q w| ≤ P04.totalVariation p q := by
    intro w
    have h := P04.event_diff_le_tv p q ({w} : Finset W) (hp1.trans hq1.symm)
    simpa using h
  have hsq : ∑ w, (p w-q w)^2 ≤
      P04.totalVariation p q * ∑ w, |p w-q w| := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro w _
    have h := mul_le_mul_of_nonneg_right (hcoord w) (abs_nonneg (p w-q w))
    rw [← pow_two, sq_abs] at h
    exact h
  have hpin := P04.finite_pinsker p q hp hq hp1 hq1
  unfold P04.totalVariation at hsq hpin
  nlinarith

end Natural

section Overlap
variable {H : Type*} [Fintype H]

theorem weighted_l2_triangle (mu a b : H → ℝ) (hm : ∀ h, 0 ≤ mu h) :
    Real.sqrt (∑ h, mu h*(a h+b h)^2) ≤
      Real.sqrt (∑ h, mu h*(a h)^2)+Real.sqrt (∑ h, mu h*(b h)^2) := by
  let A := ∑ h, mu h*(a h)^2
  let B := ∑ h, mu h*(b h)^2
  let C := ∑ h, mu h*a h*b h
  have hA : 0 ≤ A := Finset.sum_nonneg (fun h _ => mul_nonneg (hm h) (sq_nonneg _))
  have hB : 0 ≤ B := Finset.sum_nonneg (fun h _ => mul_nonneg (hm h) (sq_nonneg _))
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset H)
    (fun h => Real.sqrt (mu h)*a h) (fun h => Real.sqrt (mu h)*b h)
  have h1 : (∑ h, (Real.sqrt (mu h)*a h)*(Real.sqrt (mu h)*b h)) = C := by
    dsimp [C]
    apply Finset.sum_congr rfl
    intro h _
    calc
      _ = (Real.sqrt (mu h))^2*a h*b h := by ring
      _ = _ := by rw [Real.sq_sqrt (hm h)]
  have h2 : (∑ h, (Real.sqrt (mu h)*a h)^2) = A := by
    dsimp [A]
    apply Finset.sum_congr rfl
    intro h _
    rw [mul_pow, Real.sq_sqrt (hm h)]
  have h3 : (∑ h, (Real.sqrt (mu h)*b h)^2) = B := by
    dsimp [B]
    apply Finset.sum_congr rfl
    intro h _
    rw [mul_pow, Real.sq_sqrt (hm h)]
  rw [h1,h2,h3] at hcs
  have hc : C ≤ Real.sqrt A*Real.sqrt B := by
    have hh := Real.le_sqrt_of_sq_le hcs
    rwa [Real.sqrt_mul hA] at hh
  have he : (∑ h, mu h*(a h+b h)^2) = A+2*C+B := by
    dsimp [A,B,C]
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro h _
    ring
  rw [he]
  change Real.sqrt (A+2*C+B) ≤ Real.sqrt A+Real.sqrt B
  apply Real.sqrt_le_iff.2
  constructor
  · positivity
  · nlinarith [Real.sq_sqrt hA,Real.sq_sqrt hB]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

-- Exact quadratic form of the weighted sum of self-adjoint idempotents.
theorem projector_quadratic (P : H → E →L[ℝ] E) (mu : H → ℝ)
    (hself : ∀ h, (P h).adjoint = P h)
    (hid : ∀ h u, P h (P h u) = P h u) (u : E) :
    (∑ h, mu h*‖P h u‖^2) =
      @inner ℝ E _ u ((∑ h, mu h • P h) u) := by
  rw [ContinuousLinearMap.sum_apply, inner_sum]
  apply Finset.sum_congr rfl
  intro h _
  rw [ContinuousLinearMap.smul_apply, real_inner_smul_right]
  congr 1
  rw [← real_inner_self_eq_norm_sq, ← ContinuousLinearMap.adjoint_inner_right,
    hself, hid]

theorem projector_energy_le (P : H → E →L[ℝ] E) (mu : H → ℝ)
    (hself : ∀ h, (P h).adjoint = P h)
    (hid : ∀ h u, P h (P h u) = P h u) (u : E) :
    ∑ h, mu h*‖P h u‖^2 ≤ ‖∑ h, mu h • P h‖*‖u‖^2 := by
  rw [projector_quadratic P mu hself hid]
  let Q : E →L[ℝ] E := ∑ h, mu h • P h
  change @inner ℝ E _ u (Q u) ≤ ‖Q‖*‖u‖^2
  calc
    _ ≤ ‖u‖*‖Q u‖ := real_inner_le_norm _ _
    _ ≤ ‖u‖*(‖Q‖*‖u‖) := mul_le_mul_of_nonneg_left (Q.le_opNorm u) (norm_nonneg _)
    _ = _ := by ring

-- (43.5): weighted block sensitivities and the true common parameter space.
theorem weighted_overlap_bound (P : H → E →L[ℝ] E) (mu v : H → ℝ)
    (B xi : ℝ) (u : E)
    (hm : ∀ h, 0 ≤ mu h) (hms : ∑ h, mu h = 1)
    (hB : 0 ≤ B) (hxi : 0 ≤ xi)
    (hv : ∀ h, 0 ≤ v h ∧ v h ≤ B*‖P h u‖+xi*‖u‖)
    (hself : ∀ h, (P h).adjoint = P h)
    (hid : ∀ h z, P h (P h z) = P h z) :
    Real.sqrt (∑ h, mu h*(v h)^2) ≤
      (B*Real.sqrt ‖∑ h, mu h • P h‖+xi)*‖u‖ := by
  have hsq : (∑ h, mu h*(v h)^2) ≤
      ∑ h, mu h*(B*‖P h u‖+xi*‖u‖)^2 := by
    apply Finset.sum_le_sum
    intro h _
    apply mul_le_mul_of_nonneg_left _ (hm h)
    have hnon : 0 ≤ B*‖P h u‖+xi*‖u‖ := by positivity
    simpa [pow_two] using mul_le_mul (hv h).2 (hv h).2 (hv h).1 hnon
  have htri := weighted_l2_triangle mu (fun h => B*‖P h u‖)
    (fun _ => xi*‖u‖) hm
  have h1 : (∑ h, mu h*(B*‖P h u‖)^2) = B^2*(∑ h, mu h*‖P h u‖^2) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro h _
    ring
  have h2 : (∑ h, mu h*(xi*‖u‖)^2) = (xi*‖u‖)^2 := by
    rw [← Finset.sum_mul,hms,one_mul]
  have hproj := Real.sqrt_le_sqrt (projector_energy_le P mu hself hid u)
  rw [Real.sqrt_mul (norm_nonneg _), Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _)] at hproj
  rw [h1,h2,Real.sqrt_mul (sq_nonneg B),Real.sqrt_sq_eq_abs,abs_of_nonneg hB,
    Real.sqrt_sq_eq_abs,abs_of_nonneg (mul_nonneg hxi (norm_nonneg _))] at htri
  have hh := mul_le_mul_of_nonneg_left hproj hB
  calc
    _ ≤ Real.sqrt (∑ h, mu h*(B*‖P h u‖+xi*‖u‖)^2) := Real.sqrt_le_sqrt hsq
    _ ≤ B*Real.sqrt (∑ h, mu h*‖P h u‖^2)+xi*‖u‖ := htri
    _ ≤ _ := by nlinarith

end Overlap

section ActualTraining
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

-- 60: the contraction follows from the independently available tangent.
/- Paper: Theorem 777 "Gradient training under a comparison of the cost of acquisition" (Section 8.9). -/
theorem acquisition_one_step (L Lnext K eta : ℝ) (g : E)
    (hL : 0 ≤ L) (hLn : 0 ≤ Lnext) (hK : 0 < K) (he : 0 < eta)
    (hdec : Lnext ≤ L-eta/2*‖g‖^2)
    (hprice : L > 0 → ∃ u : E, @inner ℝ E _ g u ≤ -L ∧ ‖u‖^2 ≤ K*L) :
    Lnext ≤ (1-eta/(2*K))*L ∧
      eta*‖g‖ ≤ 4*Real.sqrt K*(Real.sqrt L-Real.sqrt Lnext) := by
  have hgrad : L ≤ K*‖g‖^2 := by
    by_cases hz : L=0
    · rw [hz]
      positivity
    · have hp : 0 < L := lt_of_le_of_ne hL (Ne.symm hz)
      obtain ⟨u,hu,hc⟩ := hprice hp
      exact acquisition_gradient_bound g u L K hp hK hu hc
  constructor
  · have hmul : L/K ≤ ‖g‖^2 := (div_le_iff₀ hK).2 (by simpa [mul_comm] using hgrad)
    have hh := mul_le_mul_of_nonneg_left hmul (show 0 ≤ eta/2 by positivity)
    have heq : eta/2*(L/K) = eta/(2*K)*L := by
      field_simp [ne_of_gt hK] <;> ring
    rw [heq] at hh
    nlinarith
  · exact acquisition_length_step L Lnext K eta ‖g‖ hL hLn hK he
      (norm_nonneg _) hgrad hdec

-- A local minimum is a consequence of the attained local lower bound.
/- Paper: Theorem 777 "Gradient training under a comparison of the cost of acquisition" (Section 8.9). -/
theorem acquired_local_minimum (R : E → ℝ) (theta : ℕ → E) (thetaStar : E)
    (d : ℝ) (hθ : Tendsto theta atTop (𝓝 thetaStar))
    (hR : ContinuousAt R thetaStar) (hlim : Tendsto (fun n => R (theta n)) atTop (𝓝 d))
    (hmin : ∀ᶠ z in 𝓝 thetaStar, d ≤ R z) :
    R thetaStar = d ∧ IsLocalMin R thetaStar := by
  have he : R thetaStar = d := tendsto_nhds_unique (hR.tendsto.comp hθ) hlim
  refine ⟨he, ?_⟩
  change ∀ᶠ z in 𝓝 thetaStar, R thetaStar ≤ R z
  rwa [he]

-- Actual all-parameter path: the regional estimates hold on the next
-- segment from every point in the trapping ball (not an optimizer on D).
/- Paper: Theorem 777 "Gradient training under a comparison of the cost of acquisition" (Section 8.9). -/
theorem acquisition_actual_path (R : E → ℝ) (theta g : ℕ → E)
    (L : ℕ → ℝ) (d K eta : ℝ)
    (hK : 0 < K) (he : 0 < eta) (hq : 0 ≤ 1-eta/(2*K))
    (hL : ∀ n, 0 ≤ L n) (hR : ∀ n, R (theta n) = d+L n)
    (hupdate : ∀ n, theta (n+1) = theta n-eta • g n)
    (hregional : ∀ n, dist (theta 0) (theta n) ≤ 4*Real.sqrt K*Real.sqrt (L 0) →
      (L (n+1) ≤ L n-eta/2*‖g n‖^2) ∧
      (0 < L n → ∃ u : E, @inner ℝ E _ (g n) u ≤ -L n ∧ ‖u‖^2 ≤ K*L n))
    (hcontinuous : ∀ x, dist (theta 0) x ≤ 4*Real.sqrt K*Real.sqrt (L 0) → ContinuousAt R x) :
    (∀ n, dist (theta 0) (theta n) ≤ 4*Real.sqrt K*(Real.sqrt (L 0)-Real.sqrt (L n))) ∧
    (∀ n, L n ≤ (1-eta/(2*K))^n*L 0) ∧
    ∃ thetaStar : E, Tendsto theta atTop (𝓝 thetaStar) ∧ R thetaStar = d := by
  have hdist : ∀ n, dist (theta n) (theta (n+1)) = eta*‖g n‖ := by
    intro n
    rw [hupdate n,dist_eq_norm,show theta n-(theta n-eta • g n) = eta • g n by abel,
      norm_smul,Real.norm_eq_abs,abs_of_pos he]
  have hlen : ∀ n, dist (theta 0) (theta n) ≤ 4*Real.sqrt K*Real.sqrt (L 0) →
      dist (theta n) (theta (n+1)) ≤
        4*Real.sqrt K*(Real.sqrt (L n)-Real.sqrt (L (n+1))) := by
    intro n hn
    obtain ⟨hd,hp⟩ := hregional n hn
    rw [hdist n]
    exact (acquisition_one_step (L n) (L (n+1)) K eta (g n)
      (hL n) (hL (n+1)) hK he hd hp).2
  have hball := acquisition_stays_in_ball theta L K hK.le hlen
  have hregion : ∀ n, dist (theta 0) (theta n) ≤ 4*Real.sqrt K*Real.sqrt (L 0) := by
    intro n
    have hnn : 0 ≤ 4*Real.sqrt K*Real.sqrt (L n) := by positivity
    linarith [hball n]
  have hrate : ∀ n, L (n+1) ≤ (1-eta/(2*K))*L n := by
    intro n
    obtain ⟨hd,hp⟩ := hregional n (hregion n)
    exact (acquisition_one_step (L n) (L (n+1)) K eta (g n)
      (hL n) (hL (n+1)) hK he hd hp).1
  have hq1 : 1-eta/(2*K) < 1 := by
    have hh : 0 < eta/(2*K) := by positivity
    linarith
  have hlim := acquisition_risk_tends_zero L (1-eta/(2*K)) hq hq1 hL hrate
  obtain ⟨thetaStar,hθ⟩ := acquisition_converges theta L K (fun n => hlen n (hregion n))
  have hRt : Tendsto (fun n => R (theta n)) atTop (𝓝 d) := by
    have hh : Tendsto (fun n => d+L n) atTop (𝓝 (d+0)) := tendsto_const_nhds.add hlim
    simpa [hR] using hh
  have hclosed : dist (theta 0) thetaStar ≤ 4*Real.sqrt K*Real.sqrt (L 0) :=
    le_of_tendsto (tendsto_const_nhds.dist hθ) (Eventually.of_forall hregion)
  have hvalue : R thetaStar = d :=
    tendsto_nhds_unique ((hcontinuous thetaStar hclosed).tendsto.comp hθ) hRt
  exact ⟨hball, acquisition_geometric L _ hq hrate, thetaStar,hθ,hvalue⟩

end ActualTraining

section GeneralProbability
variable {Ω : Type*} [MeasurableSpace Ω]

-- 61 for arbitrary probability laws. V and X are nonnegative squared
-- errors, v and x are their positive finite thresholds (v^2,x^2 in paper).
/- Paper: Corollary 780 "Probabilistic estimate of the decrease of the defect" (Section 8.10). -/
theorem general_markov_union (nu : Measure Ω) (bad : Set Ω)
    (V X : Ω → ℝ≥0∞) (v x mV mX delta0 : ℝ≥0∞)
    (hv : v ≠ 0) (hvf : v ≠ ∞) (hx : x ≠ 0) (hxf : x ≠ ∞)
    (hVm : AEMeasurable V nu) (hXm : AEMeasurable X nu)
    (hV : ∫⁻ w, V w ∂nu ≤ mV) (hX : ∫⁻ w, X w ∂nu ≤ mX)
    (hbad : nu bad ≤ delta0) :
    nu (bad ∪ {w | v ≤ V w} ∪ {w | x ≤ X w}) ≤ delta0+mV/v+mX/x := by
  have h1 := meas_ge_le_lintegral_div hVm hv hvf
  have h2 := meas_ge_le_lintegral_div hXm hx hxf
  calc
    _ ≤ nu (bad ∪ {w | v ≤ V w})+nu {w | x ≤ X w} := measure_union_le _ _
    _ ≤ (nu bad+nu {w | v ≤ V w})+nu {w | x ≤ X w} :=
      add_le_add_right (measure_union_le _ _) _
    _ ≤ delta0+mV/v+mX/x :=
      add_le_add (add_le_add hbad (h1.trans (by gcongr)))
        (h2.trans (by gcongr))

/- Paper: Corollary 780 "Probabilistic estimate of the decrease of the defect" (Section 8.10). -/
theorem general_success_probability (nu : Measure Ω) [IsProbabilityMeasure nu]
    (bad : Set Ω) (delta : ℝ≥0∞) (hm : MeasurableSet bad)
    (h : nu bad ≤ delta) :
    1-delta ≤ nu badᶜ := by
  rw [prob_compl_eq_one_sub hm]
  exact tsub_le_tsub_left h _

end GeneralProbability

section Derivatives
variable {E F V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

-- Gradient of D=‖Y‖², from the actual differential U=DY.
/- Paper: Theorem 788 "Differential condition for the decrease of the defect" (Section 8.11). -/
theorem testing_gradient (Y : E → V) (U : E →L[ℝ] V) (theta : E)
    (hU : HasFDerivAt Y U theta) :
    HasGradientAt (fun z => ‖Y z‖^2) ((2:ℝ) • U.adjoint (Y theta)) theta := by
  rw [hasGradientAt_iff_hasFDerivAt]
  convert hU.norm_sq using 1
  ext z
  simp [InnerProductSpace.toDual_apply, real_inner_smul_left,
    ContinuousLinearMap.adjoint_inner_left]

-- B = T* A - U and w = z - TY imply the exact gradient decomposition.
/- Paper: Theorem 788 "Differential condition for the decrease of the defect" (Section 8.11). -/
theorem natural_gradient_decomposition (A : E →L[ℝ] F) (T : V →L[ℝ] F)
    (U : E →L[ℝ] V) (z : F) (Y : V) :
    A.adjoint z =
      U.adjoint Y + (T.adjoint.comp A-U).adjoint Y + A.adjoint (z-T Y) := by
  rw [map_sub, ContinuousLinearMap.adjoint_comp]
  simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.comp_apply,
    map_sub, ContinuousLinearMap.adjoint_adjoint]
  abel

-- Direct connection between (43.13), the actual natural gradient and
-- the differential of the test defect. This is not training on tests.
/- Paper: Theorem 788 "Differential condition for the decrease of the defect" (Section 8.11). -/
theorem directed_alignment_operators (A : E →L[ℝ] F) (T : V →L[ℝ] F)
    (U : E →L[ℝ] V) (z : F) (Y : V) (rho m S b : ℝ)
    (hr : 0 ≤ rho) (hr1 : rho < 1) (hm : 0 ≤ m) (hS : 0 ≤ S)
    (hB : ‖(T.adjoint.comp A-U).adjoint Y‖ ≤ rho*‖U.adjoint Y‖)
    (hw : ‖A.adjoint (z-T Y)‖ ≤ b)
    (hco : m*S ≤ ‖U.adjoint Y‖^2) :
    @inner ℝ E _ ((2:ℝ) • U.adjoint Y) (A.adjoint z) ≥
      (1-rho)*m*S-b^2/(1-rho) := by
  exact directional_alignment (U.adjoint Y) ((T.adjoint.comp A-U).adjoint Y)
    (A.adjoint (z-T Y)) (A.adjoint z) rho m S b hr hr1 hm hS hB hw hco
    (natural_gradient_decomposition A T U z Y)

/- Paper: Theorem 788 "Differential condition for the decrease of the defect" (Section 8.11). -/
theorem remainder_summable (b g : ℕ → ℝ) (eta rho M : ℝ)
    (hb : Summable (fun n => (b n)^2))
    (hg : Summable (fun n => (g n)^2)) :
    Summable (fun n => eta*(b n)^2/(1-rho)+M*eta^2/2*(g n)^2) := by
  have hb' := (hb.mul_left eta).div_const (1-rho)
  exact hb'.add (hg.mul_left (M*eta^2/2))

end Derivatives

section PhysicalLimit
variable {E F : Type*} [PseudoMetricSpace E] [PseudoMetricSpace F]

-- Uniform continuity of actual controlled readers and the positive
-- independent target gap prevent merging distinct physical records.
/- Paper: Definition 794 "Accommodation homomorphism" (Section 8.13);
   Theorem 801 "Accommodative homomorphism" (Section 8.14). -/
theorem separation_under_uniform_reading (u v : ℕ → E)
    (read : ℕ → E → F) (p q : F) (gamma : ℝ)
    (hgamma : 0 < gamma) (hgap : gamma ≤ dist p q)
    (hu : Tendsto (fun n => read n (u n)) atTop (𝓝 p))
    (hv : Tendsto (fun n => read n (v n)) atTop (𝓝 q))
    (huc : ∀ eps : ℝ, 0 < eps → ∃ delta > 0, ∀ n,
      dist (u n) (v n) < delta → dist (read n (u n)) (read n (v n)) < eps) :
    ∃ delta > 0, ∀ᶠ n in atTop, delta ≤ dist (u n) (v n) := by
  obtain ⟨delta,hd,hcontrol⟩ := huc (gamma/2) (by positivity)
  refine ⟨delta,hd,?_⟩
  have hdist : Tendsto (fun n => dist (read n (u n)) (read n (v n)))
      atTop (𝓝 (dist p q)) := hu.dist hv
  have ht : ∀ᶠ n in atTop, gamma/2 < dist (read n (u n)) (read n (v n)) :=
    hdist.eventually (lt_mem_nhds (by linarith))
  filter_upwards [ht] with n hn
  by_contra! hf
  exact (not_lt_of_ge hn.le) (hcontrol n hf)

end PhysicalLimit

section Closing

/- Paper: Definition 794 "Accommodation homomorphism" (Section 8.13). -/
theorem normalized_error_reflects_distance (r : ℕ → ℝ)
    (hr : ∀ n, 0 ≤ r n)
    (he : Tendsto (fun n => (r n)^2/(1+(r n)^2)) atTop (𝓝 0)) :
    Tendsto r atTop (𝓝 0) := by
  apply Metric.tendsto_atTop.2
  intro eps hep
  let c := eps^2/(1+eps^2)
  have hc : 0 < c := by dsimp [c]; positivity
  obtain ⟨N,hN⟩ := eventually_atTop.1 (he.eventually (gt_mem_nhds hc))
  refine ⟨N,fun n hn => ?_⟩
  have ht : (r n)^2/(1+(r n)^2) < eps^2/(1+eps^2) := hN n hn
  have hcross := (div_lt_div_iff₀ (by positivity : 0 < 1+(r n)^2)
    (by positivity : 0 < 1+eps^2)).1 ht
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (hr n)]
  by_contra! hge
  have hsq : eps^2 ≤ (r n)^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hge) (add_nonneg hep.le (hr n))]
  nlinarith

/- Paper: Definition 794 "Accommodation homomorphism" (Section 8.13). -/
theorem unit_failure_eventually_absent (e : ℕ → ℝ) (failed : ℕ → Prop)
    (he : Tendsto e atTop (𝓝 0)) (hf : ∀ n, failed n → e n = 1) :
    ∀ᶠ n in atTop, ¬ failed n := by
  have hsmall : ∀ᶠ n in atTop, e n < 1 := he.eventually (gt_mem_nhds zero_lt_one)
  filter_upwards [hsmall] with n hn
  intro h
  linarith [hf n h]

/- Paper: Definition 794 "Accommodation homomorphism" (Section 8.13). -/
theorem limit_records_equal {V : Type*} [MetricSpace V] (x y : ℕ → V) (a b : V)
    (hx : Tendsto x atTop (𝓝 a)) (hy : Tendsto y atTop (𝓝 b))
    (hd : Tendsto (fun n => dist (x n) (y n)) atTop (𝓝 0)) :
    a = b := by
  exact dist_eq_zero.mp (tendsto_nhds_unique (hx.dist hy) hd)

/- Paper: Corollary 789 "Limiting defect under directed decrease" (Section 8.11). -/
theorem directed_total_gain (C S r : ℕ → ℝ) (a c : ℝ)
    (hs : Summable S) (hr : Summable r) (hc : Tendsto C atTop (𝓝 c))
    (h : ∀ n, C (n+1)-C n ≥ a*S n-r n) :
    c-C 0 ≥ a*(∑' n, S n)-∑' n, r n := by
  have hfin : ∀ N, C N-C 0 ≥ a*(∑ n ∈ range N, S n)-∑ n ∈ range N, r n := by
    intro N
    induction N with
    | zero => simp
    | succ n ih =>
        rw [Finset.sum_range_succ,Finset.sum_range_succ]
        linarith [h n]
  have ht := (hs.hasSum.tendsto_sum_nat.const_mul a).sub hr.hasSum.tendsto_sum_nat
  exact le_of_tendsto_of_tendsto ht (hc.sub_const (C 0)) (Eventually.of_forall hfin)

variable {H : Type*} [Fintype H]

/- Paper: Corollary 789 "Limiting defect under directed decrease" (Section 8.11). -/
theorem covered_history_from_advantage (mu : H → ℝ) (G e : ℕ → H → ℝ)
    (hm : ∀ h, 0 ≤ mu h) (hg : ∀ n h, 0 ≤ G n h) (he : ∀ n h, 0 ≤ e n h)
    (h : H) (g0 : ℝ) (hw : 0 < mu h) (hg0 : 0 < g0)
    (hgain : ∀ᶠ n in atTop, g0 ≤ G n h)
    (hs : Tendsto (fun n => ∑ j, mu j*G n j*e n j) atTop (𝓝 0)) :
    Tendsto (fun n => e n h) atTop (𝓝 0) := by
  classical
  apply covered_history_tends_zero (fun n => ∑ j, mu j*G n j*e n j)
    (fun n => e n h) (mu h*g0) (mul_pos hw hg0) hs (fun n => he n h)
  filter_upwards [hgain] with n hn
  calc
    _ ≤ mu h*G n h*e n h :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hn (hm h)) (he n h)
    _ ≤ _ := Finset.single_le_sum (f := fun j => mu j*G n j*e n j)
      (fun j _ => mul_nonneg (mul_nonneg (hm j) (hg n j)) (he n j)) (mem_univ h)

/- Paper: Corollary 789 "Limiting defect under directed decrease" (Section 8.11). -/
theorem covered_mass_limit (mu : H → ℝ) (e : ℕ → H → ℝ) (A : Finset H)
    (hm : ∀ h, 0 ≤ mu h) (he : ∀ n h, e n h ≤ 1)
    (hzero : ∀ h ∈ A, Tendsto (fun n => e n h) atTop (𝓝 0))
    (c : ℝ) (hc : Tendsto (fun n => ∑ h, mu h*(1-e n h)) atTop (𝓝 c)) :
    ∑ h ∈ A, mu h ≤ c := by
  have hs : Tendsto (fun n => ∑ h ∈ A, mu h*(1-e n h)) atTop
      (𝓝 (∑ h ∈ A, mu h)) := by
    classical
    induction A using Finset.induction_on with
    | empty => simp
    | @insert a A ha ih =>
        have h1 := hzero a (mem_insert_self a A)
        have h2 := ih (fun h hh => hzero h (mem_insert_of_mem hh))
        have hh : Tendsto (fun n => mu a*(1-e n a)) atTop (𝓝 (mu a)) := by
          have hconst : Tendsto (fun _ : ℕ => (1:ℝ)) atTop (𝓝 1) := tendsto_const_nhds
          simpa using (hconst.sub h1).const_mul (mu a)
        simpa [Finset.sum_insert ha] using hh.add h2
  apply le_of_tendsto_of_tendsto hs hc
  exact Eventually.of_forall (fun n => Finset.sum_le_sum_of_subset_of_nonneg
    (subset_univ A) (fun h _ _ => mul_nonneg (hm h) (sub_nonneg.mpr (he n h))))

/- Paper: Corollary 789 "Limiting defect under directed decrease" (Section 8.11);
   Theorem 801 "Accommodative homomorphism" (Section 8.14). -/
theorem uniform_advantage_controls_defect (mu G e : H → ℝ) (g0 : ℝ)
    (hm : ∀ h, 0 ≤ mu h) (he : ∀ h, 0 ≤ e h) (hg : ∀ h, g0 ≤ G h) :
    g0*(∑ h, mu h*e h) ≤ ∑ h, mu h*G h*e h := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro h _
  calc
    _ = mu h*g0*e h := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hg h) (hm h)) (he h)

end Closing

section CounterexampleEnergy
variable {I J E V : Type*} [Fintype I] [Fintype J]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/- Paper: Proposition 793 "The saving at execution does not determine the trajectory" (Section 8.12). -/
theorem centered_independent_energy (p : I → ℝ) (q : J → ℝ)
    (u : I → E) (v : J → E)
    (hp : ∑ i, p i = 1) (hq : ∑ j, q j = 1)
    (hz : ∑ j, q j • v j = 0) :
    ∑ i, ∑ j, p i*q j*‖u i-v j‖^2 =
      (∑ i, p i*‖u i‖^2)+(∑ j, q j*‖v j‖^2) := by
  have hi : ∀ i, ∑ j, q j * @inner ℝ E _ (u i) (v j) = 0 := by
    intro i
    calc
      _ = @inner ℝ E _ (u i) (∑ j, q j • v j) := by
        rw [inner_sum]
        apply Finset.sum_congr rfl
        intro j _
        rw [real_inner_smul_right]
      _ = 0 := by rw [hz,inner_zero_right]
  calc
    _ = ∑ i, p i*(‖u i‖^2 + ∑ j, q j*‖v j‖^2) := by
      apply Finset.sum_congr rfl
      intro i _
      calc
        _ = p i*(∑ j, q j*‖u i-v j‖^2) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro j _
          ring
        _ = _ := by
          congr 1
          simp_rw [norm_sub_sq_real,mul_add,mul_sub]
          rw [Finset.sum_add_distrib,Finset.sum_sub_distrib]
          have hh : (∑ j, q j*‖u i‖^2) = ‖u i‖^2 := by
            rw [← Finset.sum_mul,hq,one_mul]
          have hk : (∑ j, q j*(2*@inner ℝ E _ (u i) (v j))) = 0 := by
            calc
              _ = 2*(∑ j, q j*@inner ℝ E _ (u i) (v j)) := by
                rw [Finset.mul_sum]
                apply Finset.sum_congr rfl
                intro j _
                ring
              _ = 0 := by rw [hi i,mul_zero]
          rw [hh,hk,sub_zero]
    _ = _ := by
      simp_rw [mul_add]
      rw [Finset.sum_add_distrib,← Finset.sum_mul,hp,one_mul]

/- Paper: Proposition 793 "The saving at execution does not determine the trajectory" (Section 8.12). -/
theorem weighted_mean_norm_le_rms (w : I → ℝ) (z : I → V)
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) :
    ‖∑ i, w i • z i‖ ≤ Real.sqrt (∑ i, w i*‖z i‖^2) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset I)
    (fun i => Real.sqrt (w i)) (fun i => Real.sqrt (w i)*‖z i‖)
  have h1 : (∑ i, Real.sqrt (w i)*(Real.sqrt (w i)*‖z i‖)) =
      ∑ i, w i*‖z i‖ := by
    apply Finset.sum_congr rfl
    intro i _
    calc
      _ = (Real.sqrt (w i))^2*‖z i‖ := by ring
      _ = _ := by rw [Real.sq_sqrt (hw i)]
  have h2 : (∑ i, (Real.sqrt (w i))^2) = 1 := by
    simp_rw [Real.sq_sqrt (hw _)]
    exact hs
  have h3 : (∑ i, (Real.sqrt (w i)*‖z i‖)^2) = ∑ i, w i*‖z i‖^2 := by
    apply Finset.sum_congr rfl
    intro i _
    rw [mul_pow,Real.sq_sqrt (hw i)]
  rw [h1,h2,h3,one_mul] at hcs
  calc
    _ ≤ ∑ i, ‖w i • z i‖ := norm_sum_le _ _
    _ = ∑ i, w i*‖z i‖ := by
      apply Finset.sum_congr rfl
      intro i _
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (hw i)]
    _ ≤ _ := Real.le_sqrt_of_sq_le hcs

/- Paper: Proposition 793 "The saving at execution does not determine the trajectory" (Section 8.12). -/
theorem coupled_reader_bound (w : I → ℝ) (u v : I → E) (read : E → V)
    (L : ℝ) (hL : 0 ≤ L) (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1)
    (hread : ∀ i, ‖read (u i)-read (v i)‖ ≤ L*‖u i-v i‖) :
    ‖∑ i, w i • (read (u i)-read (v i))‖ ≤
      L*Real.sqrt (∑ i, w i*‖u i-v i‖^2) := by
  have h1 := weighted_mean_norm_le_rms w (fun i => read (u i)-read (v i)) hw hs
  have h2 : (∑ i, w i*‖read (u i)-read (v i)‖^2) ≤
      L^2*(∑ i, w i*‖u i-v i‖^2) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    have h := mul_le_mul (hread i) (hread i) (norm_nonneg _)
      (mul_nonneg hL (norm_nonneg _))
    calc
      _ ≤ w i*(L*‖u i-v i‖)^2 := mul_le_mul_of_nonneg_left (by simpa [pow_two] using h) (hw i)
      _ = _ := by ring
  have h3 := h1.trans (Real.sqrt_le_sqrt h2)
  rwa [Real.sqrt_mul (sq_nonneg L), Real.sqrt_sq_eq_abs, abs_of_nonneg hL] at h3

end CounterexampleEnergy

section EconomicStructure

variable {H I : Type*} [Fintype H] [Fintype I]

/- Paper: Definition 771 "Saving at execution" (Section 8.7). -/
/-- Execution saving, for independently comparable feasible costs.
    It is not the acquisition cost of a parameter displacement. -/
def executionAdvantage (recompute read : ℝ) : ℝ :=
  max (recompute-read) 0

/- Paper: Definition 771 "Saving at execution" (Section 8.7). -/
theorem executionAdvantage_nonneg (recompute read : ℝ) :
    0 ≤ executionAdvantage recompute read := by
  exact le_max_right _ _

/- Paper: Definition 800 "Conditions of accommodation" (Section 8.14). -/
def economicDefect (mu : H → ℝ) (lam err : H → I → ℝ)
    (recompute read : H → ℝ) : ℝ :=
  ∑ h, mu h * executionAdvantage (recompute h) (read h) *
    historyDefect lam err h

def approximateInternalHom (mu : H → ℝ) (lam err : H → I → ℝ)
    (eps : ℝ) : Prop :=
  structuralDefect mu lam err ≤ eps

/- Paper: Definition 800 "Conditions of accommodation" (Section 8.14). -/
theorem economicDefect_nonneg (mu : H → ℝ) (lam err : H → I → ℝ)
    (recompute read : H → ℝ) (hm : ∀ h, 0 ≤ mu h)
    (hl : ∀ h i, 0 ≤ lam h i) (hls : ∀ h, ∑ i, lam h i = 1)
    (he : ∀ h i, 0 ≤ err h i ∧ err h i ≤ 1) :
    0 ≤ economicDefect mu lam err recompute read := by
  unfold economicDefect
  exact Finset.sum_nonneg (fun h _ =>
    mul_nonneg (mul_nonneg (hm h) (executionAdvantage_nonneg _ _))
      (historyDefect_bounds lam err hl hls he h).1)

/- Paper: Corollary 789 "Limiting defect under directed decrease" (Section 8.11). -/
/-- The actual named execution prices enter the directed growth law.
    Positive saving must persist on the history whose error is controlled. -/
theorem economic_covered_history (mu : H → ℝ) (lam : H → I → ℝ)
    (err : ℕ → H → I → ℝ) (recompute read : ℕ → H → ℝ)
    (r : ℕ → ℝ) (a : ℝ)
    (hm : ∀ h, 0 ≤ mu h) (hms : ∑ h, mu h = 1)
    (hl : ∀ h i, 0 ≤ lam h i) (hls : ∀ h, ∑ i, lam h i = 1)
    (he : ∀ n h i, 0 ≤ err n h i ∧ err n h i ≤ 1)
    (ha : 0 < a) (hr : ∀ n, 0 ≤ r n) (hrs : Summable r)
    (hgrowth : ∀ n, composition mu lam (err (n+1)) -
      composition mu lam (err n) ≥
      a * economicDefect mu lam (err n) (recompute n) (read n) - r n)
    (h : H) (hmh : 0 < mu h)
    (hgap : ∃ c > 0, ∀ᶠ n in atTop,
      c ≤ executionAdvantage (recompute n h) (read n h)) :
    Tendsto (fun n => historyDefect lam (err n) h) atTop (𝓝 0) := by
  let C := fun n => composition mu lam (err n)
  let S := fun n => economicDefect mu lam (err n) (recompute n) (read n)
  have hC : ∀ n, C n ≤ 1 := by
    intro n
    have hn := (structuralDefect_bounds mu lam (err n) hm hms hl hls (he n)).1
    dsimp [C, composition]
    linarith
  have hS : ∀ n, 0 ≤ S n := fun n =>
    economicDefect_nonneg mu lam (err n) (recompute n) (read n) hm hl hls (he n)
  have hsum := directed_summable C S r a ha hC hS hr hrs hgrowth
  obtain ⟨c,hc,hgc⟩ := hgap
  apply covered_history_tends_zero S _ (mu h*c) (mul_pos hmh hc)
    hsum.tendsto_atTop_zero
    (fun n => (historyDefect_bounds lam (err n) hl hls (he n) h).1)
  filter_upwards [hgc] with n hn
  have hterm : mu h * executionAdvantage (recompute n h) (read n h) *
      historyDefect lam (err n) h ≤ S n := by
    dsimp [S, economicDefect]
    exact Finset.single_le_sum
      (f := fun k => mu k * executionAdvantage (recompute n k) (read n k) *
        historyDefect lam (err n) k)
      (fun k _ => mul_nonneg (mul_nonneg (hm k) (executionAdvantage_nonneg _ _))
        (historyDefect_bounds lam (err n) hl hls (he n) k).1)
      (Finset.mem_univ h)
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hn (hm h))
    (historyDefect_bounds lam (err n) hl hls (he n) h).1).trans hterm

/- Paper: Corollary 789 "Limiting defect under directed decrease" (Section 8.11);
   Theorem 801 "Accommodative homomorphism" (Section 8.14). -/
/-- Full finite coverage and persistent positive savings imply vanishing
    aggregate structural error, not just a bound on an unconnected scalar. -/
theorem economic_full_cover (mu : H → ℝ) (lam : H → I → ℝ)
    (err : ℕ → H → I → ℝ) (recompute read : ℕ → H → ℝ)
    (r : ℕ → ℝ) (a : ℝ)
    (hm : ∀ h, 0 < mu h) (hms : ∑ h, mu h = 1)
    (hl : ∀ h i, 0 ≤ lam h i) (hls : ∀ h, ∑ i, lam h i = 1)
    (he : ∀ n h i, 0 ≤ err n h i ∧ err n h i ≤ 1)
    (ha : 0 < a) (hr : ∀ n, 0 ≤ r n) (hrs : Summable r)
    (hgrowth : ∀ n, composition mu lam (err (n+1)) -
      composition mu lam (err n) ≥
      a * economicDefect mu lam (err n) (recompute n) (read n) - r n)
    (hgap : ∀ h, ∃ c > 0, ∀ᶠ n in atTop,
      c ≤ executionAdvantage (recompute n h) (read n h)) :
    Tendsto (fun n => structuralDefect mu lam (err n)) atTop (𝓝 0) ∧
      Tendsto (fun n => composition mu lam (err n)) atTop (𝓝 1) := by
  have hhist (h : H) :
      Tendsto (fun n => historyDefect lam (err n) h) atTop (𝓝 0) :=
    economic_covered_history mu lam err recompute read r a
      (fun k => (hm k).le) hms hl hls he ha hr hrs hgrowth h (hm h) (hgap h)
  classical
  have hsum (s : Finset H) : Tendsto
      (fun n => ∑ h ∈ s, mu h * historyDefect lam (err n) h) atTop (𝓝 0) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert h s hnot ih =>
        have ht : Tendsto (fun n => mu h * historyDefect lam (err n) h)
            atTop (𝓝 0) := by
          simpa using (hhist h).const_mul (mu h)
        simpa [Finset.sum_insert, hnot] using ht.add ih
  have hd : Tendsto (fun n => structuralDefect mu lam (err n)) atTop (𝓝 0) :=
    hsum Finset.univ
  refine ⟨hd, ?_⟩
  simpa [composition] using tendsto_const_nhds.sub hd

end EconomicStructure

section HomomorphismTests

variable {H I : Type*} [Fintype H] [Fintype I]

/- Paper: Definition 765 "Homomorphism defect" (Section 8.6);
   Definition 794 "Accommodation homomorphism" (Section 8.13). -/
/-- Direct physical discrepancy, with a maximal penalty for failure.
    A correctly observed semantic bottom is a valid trial, not a failure. -/
def physicalTrialDefect (valid : Bool) (d : ℝ) : ℝ :=
  if valid = true then d^2/(1+d^2) else 1

/- Paper: Definition 765 "Homomorphism defect" (Section 8.6). -/
theorem physicalTrialDefect_bounds (valid : Bool) (d : ℝ) :
    0 ≤ physicalTrialDefect valid d ∧ physicalTrialDefect valid d ≤ 1 := by
  unfold physicalTrialDefect
  split
  · have hp : 0 < 1+d^2 := by positivity
    exact ⟨div_nonneg (sq_nonneg _) hp.le,
      (div_le_iff₀ hp).2 (by linarith)⟩
  · norm_num

/- Paper: Theorem 801 "Accommodative homomorphism" (Section 8.14). -/
theorem physicalTrialDefect_limit (valid : ℕ → Bool) (d : ℕ → ℝ)
    (hd : ∀ n, 0 ≤ d n)
    (ht : Tendsto (fun n => physicalTrialDefect (valid n) (d n)) atTop (𝓝 0)) :
    (∀ᶠ n in atTop, valid n = true) ∧ Tendsto d atTop (𝓝 0) := by
  have hf : ∀ᶠ n in atTop, physicalTrialDefect (valid n) (d n) < 1 :=
    ht.eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))
  have hok : ∀ᶠ n in atTop, valid n = true := by
    filter_upwards [hf] with n hn
    by_contra h
    simp [physicalTrialDefect, h] at hn
  refine ⟨hok, tendsto_order.2 ⟨?_, ?_⟩⟩
  · intro b hb
    exact Eventually.of_forall (fun n => lt_of_lt_of_le hb (hd n))
  · intro b hb
    have hc : 0 < b^2/(1+b^2) := by positivity
    have hv : ∀ᶠ n in atTop, physicalTrialDefect (valid n) (d n) <
        b^2/(1+b^2) := ht.eventually (gt_mem_nhds hc)
    filter_upwards [hv, hok] with n hn ho
    by_contra! hh
    have hs : b*b ≤ d n*d n := mul_le_mul hh hh hb.le (hd n)
    have hnorm : b^2/(1+b^2) ≤ (d n)^2/(1+(d n)^2) := by
      apply (div_le_div_iff₀ (by positivity) (by positivity)).2
      nlinarith
    simp only [physicalTrialDefect, ho, if_true] at hn
    exact (not_lt_of_ge hnorm) hn

/- Paper: Definition 794 "Accommodation homomorphism" (Section 8.13). -/
/-- The typed finite catalogue is represented by rows in a common metric
    realization. F is the actual operator on recursively reached inputs;
    target is the independent language target at the receiving port.
    Validity encodes the separately certified provenance, role, transfer,
    definedness and admissibility tests. It cannot be inferred from logits. -/
def asymptoticTestHom {A E : Type*} [MetricSpace E]
    (F : ℕ → H → I → A → E) (input : ℕ → H → I → A)
    (target : ℕ → H → I → E) (valid : ℕ → H → I → Bool) : Prop :=
  ∀ h i, (∀ᶠ n in atTop, valid n h i = true) ∧
    Tendsto (fun n => dist (F n h i (input n h i)) (target n h i))
      atTop (𝓝 0)

/- Paper: Definition 794 "Accommodation homomorphism" (Section 8.13);
   Theorem 801 "Accommodative homomorphism" (Section 8.14). -/
/-- Aggregate convergence gives actual commutation in distance, including
    eventual absence of failed transfers. The fixed positive weights and
    the independently specified physical tests are essential. -/
theorem catalogue_limit_implies_asymptotic_test_hom {A E : Type*} [MetricSpace E]
    (mu : H → ℝ) (lam : H → I → ℝ) (err : ℕ → H → I → ℝ)
    (F : ℕ → H → I → A → E) (input : ℕ → H → I → A)
    (target : ℕ → H → I → E) (valid : ℕ → H → I → Bool)
    (hm : ∀ h, 0 < mu h) (hl : ∀ h i, 0 < lam h i)
    (he : ∀ n h i, 0 ≤ err n h i)
    (htest : ∀ n h i, physicalTrialDefect (valid n h i)
      (dist (F n h i (input n h i)) (target n h i)) ≤ err n h i)
    (hD : Tendsto (fun n => structuralDefect mu lam (err n)) atTop (𝓝 0)) :
    asymptoticTestHom F input target valid := by
  intro h i
  have hrow := individual_error_tends_zero mu lam err
    (fun k => (hm k).le) (fun k j => (hl k j).le) he h i
    (mul_pos (hm h) (hl h i)) hD
  have hphys : Tendsto (fun n => physicalTrialDefect (valid n h i)
      (dist (F n h i (input n h i)) (target n h i))) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hrow
      (fun n => (physicalTrialDefect_bounds _ _).1) (fun n => htest n h i)
  exact physicalTrialDefect_limit (fun n => valid n h i) _
    (fun n => dist_nonneg) hphys

/- Paper: Theorem 801 "Accommodative homomorphism" (Section 8.14). -/
/-- Joint economic and physical statement, retaining every hypothesis.
    The smallest saving over the histories may decay; its sum over the
    steps diverges. Independent separation of the classes is additionally
    certified by separation_under_uniform_reading. -/
theorem economic_full_cover_asymptotic_test_hom {A E : Type*} [MetricSpace E]
    (mu : H → ℝ) (lam : H → I → ℝ) (err : ℕ → H → I → ℝ)
    (recompute read : ℕ → H → ℝ) (r : ℕ → ℝ) (a : ℝ)
    (F : ℕ → H → I → A → E) (input : ℕ → H → I → A)
    (target : ℕ → H → I → E) (valid : ℕ → H → I → Bool)
    (hm : ∀ h, 0 < mu h) (hms : ∑ h, mu h = 1)
    (hl : ∀ h i, 0 < lam h i) (hls : ∀ h, ∑ i, lam h i = 1)
    (he : ∀ n h i, 0 ≤ err n h i ∧ err n h i ≤ 1)
    (ha : 0 < a) (hr : ∀ n, 0 ≤ r n) (hrs : Summable r)
    (hgrowth : ∀ n, composition mu lam (err (n+1)) -
      composition mu lam (err n) ≥
      a * economicDefect mu lam (err n) (recompute n) (read n) - r n)
    (hdiv : ¬ Summable (fun n => ⨅ h, executionAdvantage (recompute n h) (read n h)))
    (htest : ∀ n h i, physicalTrialDefect (valid n h i)
      (dist (F n h i (input n h i)) (target n h i)) ≤ err n h i) :
    asymptoticTestHom F input target valid ∧
      Tendsto (fun n => composition mu lam (err n)) atTop (𝓝 1) := by
  have hD : ∀ n, 0 ≤ structuralDefect mu lam (err n) := fun n =>
    (structuralDefect_bounds mu lam (err n) (fun h => (hm h).le) hms
      (fun h i => (hl h i).le) hls (he n)).1
  have hg : ∀ n, 0 ≤ ⨅ h, executionAdvantage (recompute n h) (read n h) :=
    fun n => Real.iInf_nonneg (fun h => executionAdvantage_nonneg _ _)
  have hgS : ∀ n, (⨅ h, executionAdvantage (recompute n h) (read n h)) *
      structuralDefect mu lam (err n) ≤
      economicDefect mu lam (err n) (recompute n) (read n) := by
    intro n
    exact uniform_advantage_controls_defect mu
      (fun h => executionAdvantage (recompute n h) (read n h))
      (fun h => historyDefect lam (err n) h)
      (⨅ h, executionAdvantage (recompute n h) (read n h)) (fun h => (hm h).le)
      (fun h => (historyDefect_bounds lam (err n) (fun k j => (hl k j).le)
        hls (he n) h).1)
      (fun h => ciInf_le (Set.finite_range _).bddBelow h)
  have hstep : ∀ n, structuralDefect mu lam (err (n+1)) ≤
      structuralDefect mu lam (err n) -
        a * economicDefect mu lam (err n) (recompute n) (read n) + r n := by
    intro n
    have hn := hgrowth n
    simp only [composition] at hn
    linarith
  have hd : Tendsto (fun n => structuralDefect mu lam (err n)) atTop (𝓝 0) :=
    divergent_saving_defect_tends_zero (fun n => structuralDefect mu lam (err n))
      (fun n => economicDefect mu lam (err n) (recompute n) (read n))
      (fun n => ⨅ h, executionAdvantage (recompute n h) (read n h)) r a
      ha hD hg hgS hr hrs hstep hdiv
  refine ⟨catalogue_limit_implies_asymptotic_test_hom mu lam err F input
    target valid hm hl (fun n h i => (he n h i).1) htest hd, ?_⟩
  simpa [composition] using tendsto_const_nhds.sub hd

/- Paper: Definition 794 "Accommodation homomorphism" (Section 8.13);
   Theorem 801 "Accommodative homomorphism" (Section 8.14). -/
/-- If the actual and target records converge, vanishing commutation
    defect yields equality at the limit. Existence of these limits,
    continuity of the operators and the physical contracts are separate. -/
theorem exact_record_at_limit {E : Type*} [MetricSpace E]
    (u v : ℕ → E) (p q : E)
    (hu : Tendsto u atTop (𝓝 p)) (hv : Tendsto v atTop (𝓝 q))
    (hd : Tendsto (fun n => dist (u n) (v n)) atTop (𝓝 0)) : p = q := by
  exact dist_eq_zero.mp (tendsto_nhds_unique (hu.dist hv) hd)

end HomomorphismTests

end
end LTIntRelease.LTInt.P07.Asymptotic
