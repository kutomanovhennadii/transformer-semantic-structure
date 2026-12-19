/- Formation and reuse of semantic structures.
Related numbered paper statements: 385, 465. -/
import LTIntRelease.Chapter06.Core.LegacyTrainingNeighborhoods

import Mathlib.Analysis.Calculus.MeanValue

namespace LTIntRelease.LTInt.P05

open Set

noncomputable section

def semanticPotential (c L : ℝ) := 4 / Real.sqrt (2*c) * Real.sqrt L

/- Paper statement 385 (partial). -/
theorem semantic_gd_estimates {E : Type} [MetricSpace E]
    (x : ℕ → E) (L g : ℕ → ℝ) (c η : ℝ) (hc : 0 < c) (hη : 0 < η)
    (hηc : η*c ≤ 1/2) (hn : ∀ k, 0 ≤ L k) (hg : ∀ k, 0 ≤ g k)
    (n : ℕ) (step : ∀ k < n, dist (x (k+1)) (x k) = η * g k ∧
      2*c*L k ≤ g k^2 ∧ L (k+1) ≤ L k - η*g k^2/2) :
    let V := fun k => semanticPotential c (L k)
    V n ≤ (Real.sqrt (1-η*c))^n * V 0 ∧
      ∀ k ≤ n, dist (x n) (x k) ≤ V k - V n := by
  intro V
  let r := Real.sqrt (1-η*c)
  have hr : 0 ≤ 1-η*c := by linarith
  have hs : ∀ k < n, V (k+1) ≤ r*V k ∧ dist (x (k+1)) (x k) ≤ V k - V (k+1) := by
    intro k hk
    obtain ⟨hd,hpl,hdrop⟩ := step k hk
    have hstep : L (k+1) ≤ (1-η*c)*L k ∧
        Real.sqrt (2*c) * (η*g k) ≤ 4 * (Real.sqrt (L k)-Real.sqrt (L (k+1))) := by
      rcases (hn k).eq_or_lt with h | h
      · have hgz : g k = 0 := by
          by_contra hne
          nlinarith [hn (k+1),mul_pos hη (sq_pos_of_ne_zero hne)]
        have hz : L (k+1) = 0 := by rw [hgz] at hdrop; nlinarith [hn (k+1)]
        simp [← h,hz,hgz]
      · exact semantic_step_length _ _ _ _ _ h (hn (k+1)) (hg k) hc hη hpl hdrop
    constructor
    · have hp := Real.sqrt_le_sqrt hstep.1
      rw [Real.sqrt_mul hr] at hp
      unfold V semanticPotential r
      rw [mul_left_comm (Real.sqrt (1-η*c))]
      exact mul_le_mul_of_nonneg_left hp (by positivity)
    · rw [hd]
      unfold V semanticPotential
      rw [← mul_sub,div_mul_eq_mul_div]
      exact (le_div_iff₀ (by positivity)).mpr (by rw [mul_comm]; exact hstep.2)
  suffices H : ∀ m ≤ n, V m ≤ r^m * V 0 ∧
      ∀ k ≤ m, dist (x m) (x k) ≤ V k - V m from H n le_rfl
  intro m
  induction m with
  | zero =>
    intro _
    exact ⟨by simp,fun k hk => by simp [Nat.eq_zero_of_le_zero hk]⟩
  | succ m ih =>
    intro hm
    obtain ⟨hval,hlen⟩ := ih (by omega)
    obtain ⟨hV,hd⟩ := hs m hm
    refine ⟨hV.trans ?_,?_⟩
    · rw [pow_succ',mul_assoc]
      exact mul_le_mul_of_nonneg_left hval (Real.sqrt_nonneg _)
    · intro k hk
      rcases hk.eq_or_lt with rfl | h
      · simp
      · exact (dist_triangle (x (m+1)) (x m) (x k)).trans
          (by linarith [hlen k (by omega)])

/- Paper statements 385 (partial), 465 (partial). -/
theorem semantic_flow_scalar (c L g : ℝ) (hc : 0 < c) (hL : 0 < L)
    (hg : 0 ≤ g) (pl : 2*c*L ≤ g^2) :
    let v := (4 / Real.sqrt (2*c)) * (-g^2 / (2 * Real.sqrt L))
    g ≤ -v ∧ c * semanticPotential c L + v ≤ 0 := by
  have hs : Real.sqrt (2*c) * Real.sqrt L ≤ g := by
    rw [← Real.sqrt_mul (by positivity)]
    exact (Real.sqrt_le_sqrt pl).trans_eq (Real.sqrt_sq hg)
  have ha : 0 < Real.sqrt (2*c) := by positivity
  have hb : 0 < Real.sqrt L := by positivity
  dsimp only [semanticPotential]
  constructor
  · rw [div_mul_div_comm,mul_neg,neg_div,neg_neg,le_div_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right hs hg, sq_nonneg g]
  · rw [mul_left_comm c,← mul_add]
    apply mul_nonpos_of_nonneg_of_nonpos (by positivity)
    rw [add_comm,← le_neg_iff_add_nonpos_left, ← neg_div,neg_neg,le_div_iff₀ (by positivity)]
    nlinarith [congrArg (fun z => c*z) (Real.sq_sqrt hL.le)]

/- Paper statements 385 (partial), 465 (partial). -/
theorem semantic_flow_estimates {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x dx : ℝ → E) (L : ℝ → ℝ) (c t : ℝ) (hc : 0 < c) (ht : 0 ≤ t)
    (hx : ContinuousOn x (Icc 0 t)) (hl : ContinuousOn L (Icc 0 t))
    (hn : ∀ u ∈ Icc 0 t, 0 ≤ L u)
    (ode : ∀ u ∈ Ico 0 t, HasDerivWithinAt x (dx u) (Ici u) u ∧
      HasDerivWithinAt L (-(‖dx u‖^2)) (Ici u) u ∧ 2*c*L u ≤ ‖dx u‖^2)
    (rest : ∀ u ∈ Ico 0 t, L u = 0 → dx u = 0 ∧ ∀ v ≥ u, L v = 0) :
    let V := fun u => semanticPotential c (L u)
    V t ≤ V 0 / Real.exp (c*t) ∧ ∀ u ∈ Icc 0 t, dist (x t) (x u) ≤ V u - V t := by
  intro V
  let d := fun u => (4 / Real.sqrt (2*c)) * (-(‖dx u‖^2) / (2 * Real.sqrt (L u)))
  have hv : ContinuousOn V (Icc 0 t) := continuousOn_const.mul hl.sqrt
  have H : ∀ u ∈ Ico 0 t, HasDerivWithinAt V (d u) (Ici u) u ∧
      ‖dx u‖ ≤ -d u ∧ c * V u + d u ≤ 0 := by
    intro u hu
    obtain ⟨_,hL,hpl⟩ := ode u hu
    rcases (hn u ⟨hu.1,hu.2.le⟩).eq_or_lt with hz | hp
    · obtain ⟨hd,he⟩ := rest u hu hz.symm
      have e : EqOn V (fun _ => 0) (Ici u) := fun v hv => by
        simp [V,semanticPotential,he v hv]
      have hz' : d u = 0 := by simp [d,hd]
      rw [hz',hd,e (show u ∈ Ici u from Set.mem_Ici.mpr le_rfl)]
      exact ⟨(hasDerivWithinAt_const u (Ici u) (0:ℝ)).congr
        (fun _ h => e h) (e (show u ∈ Ici u from Set.mem_Ici.mpr le_rfl)),by simp,by simp⟩
    · exact ⟨(hL.sqrt hp.ne').const_mul _,semantic_flow_scalar c _ _ hc hp (norm_nonneg _) hpl⟩
  have et : t ∈ Icc (0:ℝ) t := ⟨ht,le_rfl⟩
  constructor
  · let W := fun u => Real.exp (c*u)*V u
    let dW := fun u => Real.exp (c*u)*c*V u + Real.exp (c*u)*d u
    have hW : ContinuousOn W (Icc 0 t) :=
      (continuous_const.mul continuous_id).rexp.continuousOn.mul hv
    have hdW : ∀ u ∈ Ico 0 t, HasDerivWithinAt W (dW u) (Ici u) u := by
      intro u hu
      have hE : HasDerivAt (fun y => Real.exp (c*y)) (Real.exp (c*u)*c) u := by
        simpa using ((hasDerivAt_id' u).const_mul c).exp
      exact hE.hasDerivWithinAt.mul (H u hu).1
    have hbound : ∀ u ∈ Ico 0 t, dW u ≤ 0 := by
      intro u hu
      unfold dW
      rw [mul_assoc,← mul_add]
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (H u hu).2.2
    have h := image_le_of_deriv_right_le_deriv_boundary hW hdW
      (B := fun _ => V 0) (B' := fun _ => 0) (by simp [W]) continuousOn_const
      (fun _ _ => hasDerivWithinAt_const _ _ _) hbound et
    exact (le_div_iff₀ (Real.exp_pos _)).mpr (by rw [mul_comm]; exact h)
  · intro u hu
    have sub : Icc u t ⊆ Icc 0 t := Icc_subset_Icc_left hu.1
    have sub' : Ico u t ⊆ Ico 0 t := fun _ h => ⟨hu.1.trans h.1,h.2⟩
    rw [dist_eq_norm]
    exact image_norm_le_of_norm_deriv_right_le_deriv_boundary'
      (f := fun s => x s - x u) (f' := dx)
      ((hx.mono sub).sub continuousOn_const)
      (fun s hs => (ode s (sub' hs)).1.sub_const _)
      (B := fun s => V u - V s) (B' := fun s => -d s)
      (by simp) (continuousOn_const.sub (hv.mono sub))
      (fun s hs => (H s (sub' hs)).1.const_sub _)
      (fun s hs => (H s (sub' hs)).2.1) ⟨hu.2,le_rfl⟩

end

end LTIntRelease.LTInt.P05

