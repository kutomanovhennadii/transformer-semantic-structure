/- Shared formal support for the paper results. -/
import LTIntRelease.Support.LTabs.A04.Estimates

namespace LTIntRelease.LTabs.A04
open scoped BigOperators
open Set
noncomputable section
variable {I : Type*} [DecidableEq I]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem attend_line_deriv (J : Finset I) (hJ : J.Nonempty)
    (u h : I → ℝ) (v : I → F) (t : ℝ) :
    HasDerivAt (fun r => attend J (fun j => u j+r*h j) v)
      (avg J (rate J (soft J (fun j => u j+t*h j)) h) v) t := by
  let du : I → ℝ →L[ℝ] ℝ := fun j => h j • ContinuousLinearMap.id ℝ ℝ
  have hu : ∀ j ∈ J, HasFDerivAt (fun r : ℝ => u j+r*h j) (du j) t := by
    intro j hj
    have hf : (fun r : ℝ => u j+r*h j) = fun r => u j + du j r := by
      funext r
      simp only [du, ContinuousLinearMap.smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
      ring
    rw [hf]
    exact (du j).hasFDerivAt.const_add (u j)
  have hv : ∀ j ∈ J, HasFDerivAt (fun _ : ℝ => v j)
      (0 : ℝ →L[ℝ] F) t := fun j hj => hasFDerivAt_const _ _
  have H := (attend_hasFDerivAt J hJ (fun j r => u j+r*h j)
    (fun j _ => v j) du (fun _ => 0) t hu hv).hasDerivAt
  convert H using 1
  simp [outputCLM,rateCLM_apply,avg,du,ContinuousLinearMap.sum_apply]

theorem finite_weight_bound (J : Finset I) (hJ : J.Nonempty)
    (u h : I → ℝ) (v : I → F) (D : ℝ) (hD : DiameterBound J v D) :
    ‖attend J (fun j => u j+h j) v-attend J u v‖ ≤
      D*min 1 (LTIntRelease.LTabs.A03.oscillation J hJ h/4) := by
  have h1 : ‖attend J (fun j => u j+h j) v-attend J u v‖ ≤
      D*LTIntRelease.LTabs.A03.oscillation J hJ h/4 := by
    have H := norm_image_sub_le_of_norm_deriv_le_segment_01'
      (f := fun r : ℝ => attend J (fun j => u j+r*h j) v)
      (f' := fun r : ℝ => avg J (rate J (soft J (fun j => u j+r*h j)) h) v)
      (fun t ht => (attend_line_deriv J hJ u h v t).hasDerivWithinAt)
      (fun t ht => sharp_rate_bound J hJ _ h (soft_prob J hJ _) v D hD)
    simpa using H
  have h2 := avg_diff_diameter J (soft J (fun j => u j+h j))
    (soft J u) v (soft_prob J hJ _) (soft_prob J hJ _) D hD
  by_cases hh : LTIntRelease.LTabs.A03.oscillation J hJ h/4 ≤ 1
  · rw [min_eq_right hh]; nlinarith
  · rw [min_eq_left (le_of_lt (lt_of_not_ge hh)),mul_one]
    exact h2

theorem finite_joint_bound (J : Finset I) (hJ : J.Nonempty)
    (u h : I → ℝ) (v v' : I → F) (D D' B : ℝ)
    (hD : DiameterBound J v D) (hD' : DiameterBound J v' D')
    (hB : ∀ j ∈ J, ‖v' j-v j‖ ≤ B) :
    ‖attend J (fun j => u j+h j) v'-attend J u v‖ ≤
      B+min D D'*min 1 (LTIntRelease.LTabs.A03.oscillation J hJ h/4) := by
  by_cases hh : D ≤ D'
  · rw [min_eq_left hh]
    have h1 := moving_values J (soft J (fun j => u j+h j)) (soft_prob J hJ _) v v' B hB
    have h2 := finite_weight_bound J hJ u h v D hD
    calc
      _ ≤ ‖attend J (fun j => u j+h j) v'-attend J (fun j => u j+h j) v‖ +
        ‖attend J (fun j => u j+h j) v-attend J u v‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ _ := add_le_add h1 h2
  · rw [min_eq_right (le_of_lt (lt_of_not_ge hh))]
    have h1 := finite_weight_bound J hJ u h v' D' hD'
    have h2 := moving_values J (soft J u) (soft_prob J hJ _) v v' B hB
    calc
      _ ≤ ‖attend J (fun j => u j+h j) v'-attend J u v'‖ +
        ‖attend J u v'-attend J u v‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ _ := by
        have h2' : ‖attend J u v'-attend J u v‖ ≤ B := h2
        linarith

theorem soft_target_formula (J : Finset I) (t : I) (ht : t ∈ J)
    (s : I → ℝ) :
    soft J s t=(1+∑ j ∈ J.erase t, Real.exp (s j-s t))⁻¹ := by
  have hd := mass_pos J ⟨t,ht⟩ (fun j => Real.exp (s j))
    (fun _ _ => Real.exp_pos _)
  have he : Real.exp (s t) ≠ 0 := (Real.exp_pos _).ne'
  have hden : mass J (fun j => Real.exp (s j))=
      Real.exp (s t)*(1+∑ j ∈ J.erase t,Real.exp (s j-s t)) := by
    unfold mass
    rw [← Finset.sum_erase_add _ _ ht]
    simp only [Real.exp_sub, mul_add,mul_one,Finset.mul_sum]
    have H : (∑ j ∈ J.erase t, Real.exp (s t)*(Real.exp (s j)/Real.exp (s t))) =
        ∑ j ∈ J.erase t,Real.exp (s j) := by
      apply Finset.sum_congr rfl
      intro j hj
      field_simp [he]
    rw [H]; ring
  unfold soft weight
  rw [hden, ← div_div, div_self he, one_div]

theorem target_mass_bound (J : Finset I) (t : I) (ht : t ∈ J)
    (hc : (J.erase t).Nonempty) (s : I → ℝ) :
    (1+((J.erase t).card:ℝ)*Real.exp (-LTIntRelease.LTabs.A03.positionMargin J t hc s))⁻¹
      ≤ soft J s t := by
  rw [soft_target_formula J t ht s]
  apply inv_anti₀ (by positivity)
  gcongr
  calc
    _ ≤ ∑ j ∈ J.erase t, Real.exp (-LTIntRelease.LTabs.A03.positionMargin J t hc s) := by
      apply Finset.sum_le_sum
      intro j hj
      apply Real.exp_le_exp.mpr
      unfold LTIntRelease.LTabs.A03.positionMargin
      linarith [LTIntRelease.LTabs.A03.le_finiteMax (J.erase t) hc s j hj]
    _ = _ := by simp

theorem target_mass_equal (J : Finset I) (t : I) (ht : t ∈ J)
    (hc : (J.erase t).Nonempty) (s : I → ℝ)
    (he : ∀ j ∈ J.erase t, s j=LTIntRelease.LTabs.A03.finiteMax (J.erase t) hc s) :
    soft J s t =
      (1+((J.erase t).card:ℝ)*Real.exp (-LTIntRelease.LTabs.A03.positionMargin J t hc s))⁻¹ := by
  rw [soft_target_formula J t ht s]
  congr 1
  congr 1
  calc
    _ = ∑ j ∈ J.erase t, Real.exp (-LTIntRelease.LTabs.A03.positionMargin J t hc s) := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [he j hj]
      congr 1
      unfold LTIntRelease.LTabs.A03.positionMargin
      ring
    _ = _ := by simp

theorem target_expand (J K : Finset I) (t : I) (ht : t ∈ J)
    (hJK : J ⊆ K) (s : I → ℝ) :
    soft K s t ≤ soft J s t := by
  unfold soft weight
  apply div_le_div_of_nonneg_left (Real.exp_pos _).le
    (mass_pos J ⟨t,ht⟩ _ (fun _ _ => Real.exp_pos _))
  unfold mass
  exact Finset.sum_le_sum_of_subset_of_nonneg hJK (fun _ _ _ => (Real.exp_pos _).le)

theorem bounded_weight (J : Finset I) (t : I) (ht : t ∈ J)
    (s : I → ℝ) (D : ℝ) (hD : 0 ≤ D)
    (hs : ∀ j ∈ J, |s j-s t|≤D) :
    (1+((J.erase t).card:ℝ)*Real.exp D)⁻¹ ≤ soft J s t ∧
    soft J s t ≤ (1+((J.erase t).card:ℝ)*Real.exp (-D))⁻¹ := by
  rw [soft_target_formula J t ht s]
  constructor
  · apply inv_anti₀ (by positivity)
    gcongr
    calc
      _ ≤ ∑ j ∈ J.erase t, Real.exp D :=
        Finset.sum_le_sum (fun j hj => Real.exp_le_exp.mpr
          (abs_le.mp (hs j (Finset.mem_of_mem_erase hj))).2)
      _ = _ := by simp
  · apply inv_anti₀ (by positivity)
    gcongr
    calc
      _ = ∑ j ∈ J.erase t, Real.exp (-D) := by simp
      _ ≤ _ := Finset.sum_le_sum (fun j hj => Real.exp_le_exp.mpr
        (abs_le.mp (hs j (Finset.mem_of_mem_erase hj))).1)

theorem bounded_weight_card (J : Finset I) (t : I) (ht : t ∈ J)
    (s : I → ℝ) (D : ℝ) (hD : 0 ≤ D)
    (hs : ∀ j ∈ J, |s j-s t|≤D) :
    soft J s t ≤ Real.exp D/(J.card:ℝ) := by
  refine (bounded_weight J t ht s D hD hs).2.trans ?_
  have hc : 0 < (J.card:ℝ) := by exact_mod_cast Finset.card_pos.mpr ⟨t,ht⟩
  have he : (J.erase t).card+1=J.card := Finset.card_erase_add_one ht
  have he' : ((J.erase t).card:ℝ)+1=J.card := by exact_mod_cast he
  have hex : Real.exp D*Real.exp (-D)=1 := by rw [← Real.exp_add]; simp
  have h1 : 1 ≤ Real.exp D := by simpa using Real.exp_le_exp.mpr hD
  rw [inv_eq_one_div]
  apply (div_le_div_iff₀ (by positivity) hc).2
  nlinarith

theorem local_rate_bound (J : Finset I) (a : I → ℝ) (ha : ProbRow J a)
    (v dv : I → F) (h d LV LK LQ : I → ℝ) (q : ℝ)
    (hd : ∀ j ∈ J,0 ≤ d j) (hq : 0 ≤ q)
    (hLV : ∀ j ∈ J,0 ≤ LV j) (hLK : ∀ j ∈ J,0 ≤ LK j)
    (hLQ : ∀ j ∈ J,0 ≤ LQ j)
    (hv : ∀ j ∈ J, ‖dv j‖≤LV j*d j)
    (hh : ∀ j ∈ J, |h j|≤LQ j*q+LK j*d j) :
    ‖avg J a dv+avg J a (fun j => h j • (v j-avg J a v))‖ ≤
      (∑ j ∈ J,a j*‖v j-avg J a v‖*LQ j)*q+
        ∑ j ∈ J,a j*(LV j+‖v j-avg J a v‖*LK j)*d j := by
  refine (norm_add_le _ _).trans ?_
  have h1 := norm_avg_le J a dv ha.1
  have h2 := norm_avg_le J a (fun j => h j • (v j-avg J a v)) ha.1
  have h3 : (∑ j ∈ J,a j*‖dv j‖)≤∑ j ∈ J,a j*(LV j*d j) :=
    Finset.sum_le_sum (fun j hj => mul_le_mul_of_nonneg_left (hv j hj) (ha.1 j hj))
  have h4 : (∑ j ∈ J,a j*‖h j • (v j-avg J a v)‖)≤
      ∑ j ∈ J,a j*((LQ j*q+LK j*d j)*‖v j-avg J a v‖) := by
    apply Finset.sum_le_sum
    intro j hj
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (hh j hj) (norm_nonneg _)) (ha.1 j hj)
  have he : (∑ j ∈ J,a j*(LV j*d j))+
      (∑ j ∈ J,a j*((LQ j*q+LK j*d j)*‖v j-avg J a v‖)) =
      (∑ j ∈ J,a j*‖v j-avg J a v‖*LQ j)*q+
        ∑ j ∈ J,a j*(LV j+‖v j-avg J a v‖*LK j)*d j := by
    rw [Finset.sum_mul,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro j hj; ring
  linarith

theorem local_mean_bound (J : Finset I) (hJ : J.Nonempty)
    (s : I → ℝ) (v dv : I → F) (h d : I → ℝ)
    (q D B LV LK LQ : ℝ) (hq : 0 ≤ q) (hB : 0 ≤ B)
    (hLV : 0 ≤ LV) (hLK : 0 ≤ LK) (hLQ : 0 ≤ LQ)
    (hD : DiameterBound J v D)
    (hs : ∀ j ∈ J,∀ k ∈ J,|s j-s k|≤B)
    (hd : ∀ j ∈ J,0 ≤ d j)
    (hv : ∀ j ∈ J, ‖dv j‖≤LV*d j)
    (hh : ∀ j ∈ J, |h j|≤LQ*q+LK*d j) :
    ‖avg J (soft J s) dv+
      avg J (soft J s) (fun j => h j • (v j-avg J (soft J s) v))‖ ≤
      D*LQ*q+Real.exp B*(LV+D*LK)*((∑ j ∈ J,d j)/(J.card:ℝ)) := by
  let a := soft J s
  have ha := soft_prob J hJ s
  have H := local_rate_bound J a ha v dv h d (fun _ => LV)
    (fun _ => LK) (fun _ => LQ) q hd hq (fun _ _ => hLV)
    (fun _ _ => hLK) (fun _ _ => hLQ) hv hh
  have hc : ∀ j ∈ J, ‖v j-avg J a v‖≤D :=
    fun j hj => centered_norm_le J a v ha D hD j hj
  have h1 : (∑ j ∈ J,a j*‖v j-avg J a v‖*LQ)≤D*LQ := by
    calc
      _ ≤ ∑ j ∈ J,a j*D*LQ := by
        apply Finset.sum_le_sum; intro j hj
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hc j hj) (ha.1 j hj)) hLQ
      _ = _ := by rw [← Finset.sum_mul,← Finset.sum_mul,← mass,ha.2,one_mul]
  have h2 : (∑ j ∈ J,a j*(LV+‖v j-avg J a v‖*LK)*d j) ≤
      ∑ j ∈ J,(Real.exp B/(J.card:ℝ))*(LV+D*LK)*d j := by
    apply Finset.sum_le_sum
    intro j hj
    have hjw : a j ≤ Real.exp B/(J.card:ℝ) :=
      bounded_weight_card J j hj s B hB (fun k hk => hs k hk j hj)
    have hjc := hc j hj
    have hjn : 0 ≤ LV+‖v j-avg J a v‖*LK := by positivity
    apply mul_le_mul_of_nonneg_right _ (hd j hj)
    exact mul_le_mul hjw (by gcongr) hjn (by positivity)
  have he : (∑ j ∈ J,(Real.exp B/(J.card:ℝ))*(LV+D*LK)*d j) =
      Real.exp B*(LV+D*LK)*((∑ j ∈ J,d j)/(J.card:ℝ)) := by
    rw [← Finset.mul_sum]; ring
  rw [he] at h2
  exact H.trans (add_le_add (mul_le_mul_of_nonneg_right h1 hq) h2)

end
end LTIntRelease.LTabs.A04
