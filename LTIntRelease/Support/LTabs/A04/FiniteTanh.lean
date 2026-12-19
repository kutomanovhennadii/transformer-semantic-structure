/- Shared formal support for the paper results. -/
import LTIntRelease.Support.LTabs.A04.FinalBridges

/-! Finite estimate with the sharp factor (theorem `ltabs:a04:thm:finite`, edition v5).

The total variation bound `TV ≤ tanh (osc / 4)` for two positive rows is
Cohen–Fausti, arXiv:2309.02413, Theorem 5.1; the proof below follows
Usami, arXiv:2610.30505, Lemma 12. The rest uses `zero_sum_diameter` and
`moving_values` of this chapter. -/

namespace LTIntRelease.LTabs.A04
open scoped BigOperators
open Finset
noncomputable section
variable {I : Type*} [DecidableEq I]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem tanh_nonneg_of_nonneg (x : ℝ) (hx : 0 ≤ x) : 0 ≤ Real.tanh x := by
  rw [Real.tanh_eq_sinh_div_cosh]
  exact div_nonneg (Real.sinh_nonneg_iff.mpr hx) (Real.cosh_pos x).le

theorem tanh_le_one (x : ℝ) : Real.tanh x ≤ 1 := by
  rw [Real.tanh_eq_sinh_div_cosh, div_le_one (Real.cosh_pos x)]
  exact (Real.sinh_lt_cosh x).le

theorem sinh_le_mul_cosh (x : ℝ) (hx : 0 ≤ x) : Real.sinh x ≤ x * Real.cosh x := by
  have hd : ∀ t : ℝ, HasDerivAt (fun t => t * Real.cosh t - Real.sinh t)
      (t * Real.sinh t) t := by
    intro t
    have h := ((hasDerivAt_id t).mul (Real.hasDerivAt_cosh t)).sub (Real.hasDerivAt_sinh t)
    convert h using 1
    simp
  have hm : MonotoneOn (fun t : ℝ => t * Real.cosh t - Real.sinh t) (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact fun t _ => (hd t).continuousAt.continuousWithinAt
    · exact fun t _ => (hd t).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      rw [(hd t).deriv]
      exact mul_nonneg ht.le (Real.sinh_nonneg_iff.mpr ht.le)
  have h0 := hm (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx) hx
  simp at h0
  exact h0

theorem tanh_le_self (x : ℝ) (hx : 0 ≤ x) : Real.tanh x ≤ x := by
  rw [Real.tanh_eq_sinh_div_cosh, div_le_iff₀ (Real.cosh_pos x)]
  exact sinh_le_mul_cosh x hx

theorem tanh_le_min (x : ℝ) (hx : 0 ≤ x) : Real.tanh x ≤ min 1 x :=
  le_min (tanh_le_one x) (tanh_le_self x hx)

/-- `(q - p) / (q + p) = tanh ((β - α) / 4)` for `p = exp (α / 2)`, `q = exp (β / 2)`. -/
theorem tanh_quarter (α β : ℝ) :
    (Real.exp (β / 2) - Real.exp (α / 2)) / (Real.exp (β / 2) + Real.exp (α / 2)) =
      Real.tanh ((β - α) / 4) := by
  have hq : Real.exp (β / 2) = Real.exp ((α + β) / 4) * Real.exp ((β - α) / 4) := by
    rw [← Real.exp_add]; congr 1; ring
  have hp : Real.exp (α / 2) = Real.exp ((α + β) / 4) * Real.exp (-((β - α) / 4)) := by
    rw [← Real.exp_add]; congr 1; ring
  have hc : Real.exp ((α + β) / 4) ≠ 0 := (Real.exp_pos _).ne'
  rw [hq, hp, ← mul_sub, ← mul_add, mul_div_mul_left _ _ hc, Real.tanh_eq_sinh_div_cosh,
    Real.sinh_eq, Real.cosh_eq]
  have h2 : Real.exp ((β - α) / 4) + Real.exp (-((β - α) / 4)) ≠ 0 :=
    (add_pos (Real.exp_pos _) (Real.exp_pos _)).ne'
  field_simp

/-- Convexity of the absolute value on `[m, M]`. -/
theorem abs_sub_chord (m M z x : ℝ) (hx : m ≤ x) (hx' : x ≤ M) (hz : m ≤ z) (hz' : z ≤ M) :
    (M - m) * |x - z| ≤ (x - m) * (M - z) + (M - x) * (z - m) := by
  rcases le_total z x with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    nlinarith [mul_nonneg (sub_nonneg.mpr hx') (sub_nonneg.mpr hz)]
  · rw [abs_of_nonpos (sub_nonpos.mpr h)]
    nlinarith [mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hz')]

omit [DecidableEq I] in
/-- Change of a row under reweighting by factors in `[p², q²]`. -/
theorem reweight_l1 (J : Finset I) (a r : I → ℝ) (ha : ProbRow J a) (p q : ℝ)
    (hp : 0 < p) (hpq : p ≤ q) (hm : ∀ j ∈ J, p ^ 2 ≤ r j) (hM : ∀ j ∈ J, r j ≤ q ^ 2) :
    ∑ j ∈ J, |a j * r j / (∑ k ∈ J, a k * r k) - a j| ≤ 2 * ((q - p) / (q + p)) := by
  set z := ∑ k ∈ J, a k * r k with hzdef
  have hs : ∑ j ∈ J, a j = 1 := ha.2
  have hzm : p ^ 2 ≤ z := by
    calc p ^ 2 = ∑ j ∈ J, a j * p ^ 2 := by rw [← Finset.sum_mul, hs, one_mul]
      _ ≤ z := Finset.sum_le_sum (fun j hj => mul_le_mul_of_nonneg_left (hm j hj) (ha.1 j hj))
  have hzM : z ≤ q ^ 2 := by
    calc z ≤ ∑ j ∈ J, a j * q ^ 2 :=
          Finset.sum_le_sum (fun j hj => mul_le_mul_of_nonneg_left (hM j hj) (ha.1 j hj))
      _ = q ^ 2 := by rw [← Finset.sum_mul, hs, one_mul]
  have hz : 0 < z := lt_of_lt_of_le (by positivity) hzm
  have hq : 0 < q := lt_of_lt_of_le hp hpq
  have hterm : ∀ j ∈ J, |a j * r j / z - a j| = a j * |r j - z| / z := by
    intro j hj
    have : a j * r j / z - a j = a j * (r j - z) / z := by
      field_simp
      ring
    rw [this, abs_div, abs_mul, abs_of_nonneg (ha.1 j hj), abs_of_pos hz]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_div]
  rcases eq_or_lt_of_le hpq with h | h
  · have hr : ∀ j ∈ J, a j * |r j - z| = 0 := by
      intro j hj
      have h1 := hm j hj
      have h2 := hM j hj
      rw [← h] at h2 hzM
      have : r j - z = 0 := by linarith
      rw [this, abs_zero, mul_zero]
    rw [Finset.sum_eq_zero hr, zero_div, h, sub_self, zero_div, mul_zero]
  · have hsum : (q ^ 2 - p ^ 2) * ∑ j ∈ J, a j * |r j - z| ≤
        2 * ((z - p ^ 2) * (q ^ 2 - z)) := by
      rw [Finset.mul_sum]
      calc ∑ j ∈ J, (q ^ 2 - p ^ 2) * (a j * |r j - z|)
          ≤ ∑ j ∈ J, a j * ((r j - p ^ 2) * (q ^ 2 - z) + (q ^ 2 - r j) * (z - p ^ 2)) := by
            apply Finset.sum_le_sum
            intro j hj
            have := abs_sub_chord (p ^ 2) (q ^ 2) z (r j) (hm j hj) (hM j hj) hzm hzM
            calc (q ^ 2 - p ^ 2) * (a j * |r j - z|) = a j * ((q ^ 2 - p ^ 2) * |r j - z|) := by ring
              _ ≤ _ := mul_le_mul_of_nonneg_left this (ha.1 j hj)
        _ = (q ^ 2 - z) * (z - p ^ 2 * ∑ j ∈ J, a j) + (z - p ^ 2) * (q ^ 2 * ∑ j ∈ J, a j - z) := by
            rw [hzdef, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
              ← Finset.sum_sub_distrib, ← hzdef, Finset.mul_sum, Finset.mul_sum,
              ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl (fun j _ => by ring)
        _ = _ := by rw [hs]; ring
    have hkey : (z - p ^ 2) * (q ^ 2 - z) ≤ z * (q - p) ^ 2 := by nlinarith [sq_nonneg (z - p * q)]
    have hpos : 0 < q ^ 2 - p ^ 2 := by nlinarith
    have hS : (q ^ 2 - p ^ 2) * ∑ j ∈ J, a j * |r j - z| ≤ 2 * (z * (q - p) ^ 2) := by linarith
    have hqp : 0 < q + p := by linarith
    have hfac : q ^ 2 - p ^ 2 = (q - p) * (q + p) := by ring
    have hd : 0 < q - p := sub_pos.mpr h
    have hS' : (q + p) * ∑ j ∈ J, a j * |r j - z| ≤ 2 * (z * (q - p)) := by
      have : (q - p) * ((q + p) * ∑ j ∈ J, a j * |r j - z|) ≤ (q - p) * (2 * (z * (q - p))) := by
        rw [hfac] at hS
        nlinarith
      exact le_of_mul_le_mul_left this hd
    rw [div_le_iff₀ hz, show 2 * ((q - p) / (q + p)) * z = 2 * (z * (q - p)) / (q + p) by ring,
      le_div_iff₀ hqp]
    linarith

theorem soft_reweight (J : Finset I) (hJ : J.Nonempty) (u h : I → ℝ) (j : I) :
    soft J (fun k => u k + h k) j =
      soft J u j * Real.exp (h j) / ∑ k ∈ J, soft J u k * Real.exp (h k) := by
  have hW : mass J (fun k => Real.exp (u k)) ≠ 0 :=
    (mass_pos J hJ _ (fun _ _ => Real.exp_pos _)).ne'
  have hsum : ∑ k ∈ J, soft J u k * Real.exp (h k) =
      mass J (fun k => Real.exp (u k + h k)) / mass J (fun k => Real.exp (u k)) := by
    have e1 : mass J (fun k => Real.exp (u k + h k)) = ∑ k ∈ J, Real.exp (u k) * Real.exp (h k) :=
      Finset.sum_congr rfl (fun k _ => Real.exp_add _ _)
    rw [e1, Finset.sum_div]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    show Real.exp (u k) / mass J (fun k => Real.exp (u k)) * Real.exp (h k) = _
    ring
  have hV : mass J (fun k => Real.exp (u k + h k)) ≠ 0 :=
    (mass_pos J hJ _ (fun _ _ => Real.exp_pos _)).ne'
  rw [hsum]
  show Real.exp (u j + h j) / mass J (fun k => Real.exp (u k + h k)) =
    Real.exp (u j) / mass J (fun k => Real.exp (u k)) * Real.exp (h j) /
      (mass J (fun k => Real.exp (u k + h k)) / mass J (fun k => Real.exp (u k)))
  rw [Real.exp_add (u j) (h j)]
  field_simp

theorem oscillation_nonneg' (J : Finset I) (hJ : J.Nonempty) (h : I → ℝ) :
    0 ≤ LTIntRelease.LTabs.A03.oscillation J hJ h := by
  obtain ⟨j, hj⟩ := hJ
  have h1 := LTIntRelease.LTabs.A03.finiteMin_le J ⟨j, hj⟩ h j hj
  have h2 := LTIntRelease.LTabs.A03.le_finiteMax J ⟨j, hj⟩ h j hj
  unfold LTIntRelease.LTabs.A03.oscillation
  linarith

/-- `‖a' - a‖₁ ≤ 2 tanh (osc h / 4)` for `a = softmax u`, `a' = softmax (u + h)`. -/
theorem soft_l1_tanh (J : Finset I) (hJ : J.Nonempty) (u h : I → ℝ) :
    ∑ j ∈ J, |soft J (fun k => u k + h k) j - soft J u j| ≤
      2 * Real.tanh (LTIntRelease.LTabs.A03.oscillation J hJ h / 4) := by
  set α := LTIntRelease.LTabs.A03.finiteMin J hJ h
  set β := LTIntRelease.LTabs.A03.finiteMax J hJ h
  have hsq : ∀ x : ℝ, Real.exp (x / 2) ^ 2 = Real.exp x := by
    intro x; rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have hαβ : α ≤ β := by
    have := oscillation_nonneg' J hJ h
    unfold LTIntRelease.LTabs.A03.oscillation at this
    linarith
  have H := reweight_l1 J (soft J u) (fun j => Real.exp (h j)) (soft_prob J hJ u)
    (Real.exp (α / 2)) (Real.exp (β / 2)) (Real.exp_pos _)
    (Real.exp_le_exp.mpr (by linarith))
    (fun j hj => by rw [hsq]; exact Real.exp_le_exp.mpr (LTIntRelease.LTabs.A03.finiteMin_le J hJ h j hj))
    (fun j hj => by rw [hsq]; exact Real.exp_le_exp.mpr (LTIntRelease.LTabs.A03.le_finiteMax J hJ h j hj))
  rw [tanh_quarter] at H
  have he : ∀ j ∈ J, |soft J (fun k => u k + h k) j - soft J u j| =
      |soft J u j * Real.exp (h j) / (∑ k ∈ J, soft J u k * Real.exp (h k)) - soft J u j| :=
    fun j _ => by rw [soft_reweight J hJ u h j]
  rw [Finset.sum_congr rfl he]
  exact H

/-- First inequality of `ltabs:a04:eq:finite`. -/
theorem finite_weight_tanh (J : Finset I) (hJ : J.Nonempty)
    (u h : I → ℝ) (v : I → F) (D : ℝ) (hD : DiameterBound J v D) :
    ‖attend J (fun j => u j + h j) v - attend J u v‖ ≤
      D * Real.tanh (LTIntRelease.LTabs.A03.oscillation J hJ h / 4) := by
  have he : attend J (fun j => u j + h j) v - attend J u v =
      avg J (fun j => soft J (fun k => u k + h k) j - soft J u j) v := by
    unfold attend avg
    simp only [sub_smul, Finset.sum_sub_distrib]
  have h0 : mass J (fun j => soft J (fun k => u k + h k) j - soft J u j) = 0 := by
    unfold mass
    rw [Finset.sum_sub_distrib, ← mass, ← mass, (soft_prob J hJ _).2, (soft_prob J hJ _).2, sub_self]
  rw [he]
  have h1 := zero_sum_diameter J _ v h0 D hD
  have h2 := mul_le_mul_of_nonneg_left (soft_l1_tanh J hJ u h) hD.1
  linarith

/-- Second inequality of `ltabs:a04:eq:finite`. -/
theorem finite_tanh_le_min (J : Finset I) (hJ : J.Nonempty) (h : I → ℝ) (D : ℝ) (hD : 0 ≤ D) :
    D * Real.tanh (LTIntRelease.LTabs.A03.oscillation J hJ h / 4) ≤
      D * min 1 (LTIntRelease.LTabs.A03.oscillation J hJ h / 4) :=
  mul_le_mul_of_nonneg_left
    (tanh_le_min _ (div_nonneg (oscillation_nonneg' J hJ h) (by norm_num))) hD

/-- `ltabs:a04:eq:finite-joint`. -/
theorem finite_joint_tanh (J : Finset I) (hJ : J.Nonempty)
    (u h : I → ℝ) (v v' : I → F) (D D' B : ℝ)
    (hD : DiameterBound J v D) (hD' : DiameterBound J v' D')
    (hB : ∀ j ∈ J, ‖v' j - v j‖ ≤ B) :
    ‖attend J (fun j => u j + h j) v' - attend J u v‖ ≤
      B + min D D' * Real.tanh (LTIntRelease.LTabs.A03.oscillation J hJ h / 4) := by
  by_cases hh : D ≤ D'
  · rw [min_eq_left hh]
    have h1 : ‖attend J (fun j => u j + h j) v' - attend J (fun j => u j + h j) v‖ ≤ B :=
      moving_values J (soft J (fun j => u j + h j)) (soft_prob J hJ _) v v' B hB
    have h2 := finite_weight_tanh J hJ u h v D hD
    calc
      _ ≤ ‖attend J (fun j => u j + h j) v' - attend J (fun j => u j + h j) v‖ +
        ‖attend J (fun j => u j + h j) v - attend J u v‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ _ := add_le_add h1 h2
  · rw [min_eq_right (le_of_lt (lt_of_not_ge hh))]
    have h1 := finite_weight_tanh J hJ u h v' D' hD'
    have h2 : ‖attend J u v' - attend J u v‖ ≤ B :=
      moving_values J (soft J u) (soft_prob J hJ _) v v' B hB
    calc
      _ ≤ ‖attend J (fun j => u j + h j) v' - attend J u v'‖ +
        ‖attend J u v' - attend J u v‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ _ := by linarith

/-- The same for two families of positive potentials, `h j = log w' j - log w j`. -/
theorem finite_joint_potentials_tanh (J : Finset I) (hJ : J.Nonempty)
    (w w' : I → ℝ) (hw : ∀ j ∈ J, 0 < w j) (hw' : ∀ j ∈ J, 0 < w' j)
    (v v' : I → F) (D D' B : ℝ)
    (hD : DiameterBound J v D) (hD' : DiameterBound J v' D')
    (hB : ∀ j ∈ J, ‖v' j - v j‖ ≤ B) :
    ‖kernel J w' v' - kernel J w v‖ ≤
      B + min D D' * Real.tanh (LTIntRelease.LTabs.A03.oscillation J hJ
        (fun j => Real.log (w' j) - Real.log (w j)) / 4) := by
  rw [← attend_log_kernel J w v hw, ← attend_log_kernel J w' v' hw']
  have H := finite_joint_tanh J hJ (logits w)
    (fun j => Real.log (w' j) - Real.log (w j)) v v' D D' B hD hD' hB
  have he : (fun j => logits w j + (Real.log (w' j) - Real.log (w j))) = logits w' := by
    funext j
    unfold logits
    ring
  rwa [he] at H

end
end LTIntRelease.LTabs.A04
