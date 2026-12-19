/- Shared formal support for the paper results. -/
import LTIntRelease.Support.LTabs.A04.Differential

namespace LTIntRelease.LTabs.A04
open scoped BigOperators
noncomputable section
variable {I : Type*} [DecidableEq I]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

def variance (J : Finset I) (a h : I → ℝ) : ℝ :=
  ∑ j ∈ J, a j * (h j-avg J a h)^2

theorem variance_nonneg (J : Finset I) (a h : I → ℝ) (ha : ProbRow J a) :
    0 ≤ variance J a h :=
  Finset.sum_nonneg (fun j hj => mul_nonneg (ha.1 j hj) (sq_nonneg _))

theorem variance_center (J : Finset I) (a h : I → ℝ) (ha : ProbRow J a)
    (c : ℝ) :
    variance J a h = (∑ j ∈ J, a j*(h j-c)^2) - (avg J a h-c)^2 := by
  have hm := ha.2
  unfold variance avg mass at *
  simp only [smul_eq_mul]
  calc
    _ = ∑ j ∈ J, (a j*(h j-c)^2 -
        2*(∑ k ∈ J, a k*h k-c)*(a j*(h j-c)) +
        a j*(∑ k ∈ J,a k*h k-c)^2) := by
          apply Finset.sum_congr rfl; intro j hj; ring
    _ = _ := by
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        ← Finset.sum_mul]
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hm]
      ring

theorem variance_range (J : Finset I) (a h : I → ℝ) (ha : ProbRow J a)
    (l r : ℝ) (hlr : l ≤ r) (hh : ∀ j ∈ J, l ≤ h j ∧ h j ≤ r) :
    variance J a h ≤ (r-l)^2/4 := by
  rw [variance_center J a h ha ((l+r)/2)]
  have hb : (∑ j ∈ J, a j*(h j-(l+r)/2)^2) ≤
      ∑ j ∈ J, a j*((r-l)^2/4) := by
    apply Finset.sum_le_sum
    intro j hj
    have h' := hh j hj
    apply mul_le_mul_of_nonneg_left _ (ha.1 j hj)
    nlinarith [mul_nonneg (sub_nonneg.mpr h'.1) (sub_nonneg.mpr h'.2)]
  rw [← Finset.sum_mul, show (∑ i ∈ J, a i) = 1 from ha.2, one_mul] at hb
  nlinarith [sq_nonneg (avg J a h-(l+r)/2)]

theorem weighted_CS (J : Finset I) (a x y : I → ℝ)
    (ha : ∀ j ∈ J, 0 ≤ a j) :
    (∑ j ∈ J, a j*x j*y j)^2 ≤
      (∑ j ∈ J, a j*(x j)^2)*(∑ j ∈ J, a j*(y j)^2) := by
  apply Finset.sum_sq_le_sum_mul_sum_of_sq_eq_mul J
    (fun j hj => mul_nonneg (ha j hj) (sq_nonneg _))
    (fun j hj => mul_nonneg (ha j hj) (sq_nonneg _))
  intro j hj
  ring

theorem rate_l1_sq (J : Finset I) (a h : I → ℝ) (ha : ProbRow J a) :
    (∑ j ∈ J, |rate J a h j|)^2 ≤ variance J a h := by
  have hs := weighted_CS J a (fun _ => 1) (fun j => |h j-avg J a h|) ha.1
  simp only [mul_one, one_pow, abs_pow, sq_abs] at hs
  rw [show (∑ i ∈ J, a i) = 1 from ha.2, one_mul] at hs
  unfold rate variance
  convert hs using 2
  apply Finset.sum_congr rfl
  intro j hj
  rw [abs_mul, abs_of_nonneg (ha.1 j hj)]

theorem rate_l1_range (J : Finset I) (a h : I → ℝ) (ha : ProbRow J a)
    (l r : ℝ) (hlr : l ≤ r) (hh : ∀ j ∈ J, l ≤ h j ∧ h j ≤ r) :
    (∑ j ∈ J, |rate J a h j|) ≤ (r-l)/2 := by
  have h1 := rate_l1_sq J a h ha
  have h2 := variance_range J a h ha l r hlr hh
  have hn : 0 ≤ ∑ j ∈ J, |rate J a h j| :=
    Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  nlinarith [sq_nonneg ((∑ j ∈ J, |rate J a h j|)-(r-l)/2)]

theorem rate_l1_osc (J : Finset I) (hJ : J.Nonempty) (a h : I → ℝ)
    (ha : ProbRow J a) :
    (∑ j ∈ J, |rate J a h j|) ≤
      LTIntRelease.LTabs.A03.oscillation J hJ h/2 := by
  let l := LTIntRelease.LTabs.A03.finiteMin J hJ h
  let r := LTIntRelease.LTabs.A03.finiteMax J hJ h
  have hh : ∀ j ∈ J, l ≤ h j ∧ h j ≤ r := fun j hj =>
    ⟨LTIntRelease.LTabs.A03.finiteMin_le J hJ h j hj,
      LTIntRelease.LTabs.A03.le_finiteMax J hJ h j hj⟩
  obtain ⟨j,hj⟩ := hJ
  exact rate_l1_range J a h ha l r ((hh j hj).1.trans (hh j hj).2) hh

theorem rate_cross (J : Finset I) (a h : I → ℝ) (ha : ProbRow J a)
    (B : ℝ) (hB : 0 ≤ B) (hh : ∀ j ∈ J, |h j| ≤ B) :
    (∑ j ∈ J, |rate J a h j|) ≤ B := by
  have ht := rate_l1_range J a h ha (-B) B (by linarith)
    (fun j hj => abs_le.mp (hh j hj))
  linarith

theorem variance_euclidean (J : Finset I) (hJ : J.Nonempty)
    (a h : I → ℝ) (ha : ProbRow J a) :
    variance J a h ≤ (∑ j ∈ J, (h j)^2)/2 := by
  let l := LTIntRelease.LTabs.A03.finiteMin J hJ h
  let r := LTIntRelease.LTabs.A03.finiteMax J hJ h
  have hh : ∀ j ∈ J, l ≤ h j ∧ h j ≤ r := fun j hj =>
    ⟨LTIntRelease.LTabs.A03.finiteMin_le J hJ h j hj,
      LTIntRelease.LTabs.A03.le_finiteMax J hJ h j hj⟩
  obtain ⟨p,hp,hpl⟩ := Finset.mem_image.mp
    (Finset.min'_mem (J.image h) (hJ.image h))
  obtain ⟨q,hq,hqr⟩ := Finset.mem_image.mp
    (Finset.max'_mem (J.image h) (hJ.image h))
  change h p=l at hpl
  change h q=r at hqr
  have hv := variance_range J a h ha l r ((hh p hp).1.trans (hh p hp).2) hh
  by_cases he : p=q
  · rw [he, hqr] at hpl
    have hn := Finset.sum_nonneg (s := J) (fun j hj => sq_nonneg (h j))
    rw [← hpl] at hv
    nlinarith
  · have hs : (h p)^2+(h q)^2 ≤ ∑ j ∈ J, (h j)^2 := by
      have hsub : ({p,q} : Finset I) ⊆ J := by
        intro j hj
        simp only [Finset.mem_insert,Finset.mem_singleton] at hj
        rcases hj with e|e
        · simpa [e] using hp
        · simpa [e] using hq
      have H := Finset.sum_le_sum_of_subset_of_nonneg hsub
        (fun j _ _ => sq_nonneg (h j))
      simpa [he] using H
    rw [← hpl,← hqr] at hv
    nlinarith [sq_nonneg (h p+h q)]

theorem rate_covariance (J : Finset I) (a h k : I → ℝ) (ha : ProbRow J a) :
    (∑ j ∈ J, rate J a h j*k j) =
      ∑ j ∈ J, a j*(h j-avg J a h)*(k j-avg J a k) := by
  have hz := rate_mass J a h ha.2
  unfold mass at hz
  have e : ∀ j, a j * (h j - avg J a h) * (k j - avg J a k) =
      rate J a h j * k j - rate J a h j * avg J a k := fun j => by unfold rate; ring
  simp only [e, Finset.sum_sub_distrib, ← Finset.sum_mul, hz, zero_mul, sub_zero]

theorem rate_euclidean_sq (J : Finset I) (hJ : J.Nonempty)
    (a h : I → ℝ) (ha : ProbRow J a) :
    (∑ j ∈ J, (rate J a h j)^2) ≤ (∑ j ∈ J, (h j)^2)/4 := by
  let k := rate J a h
  let A := ∑ j ∈ J, (h j)^2
  let B := ∑ j ∈ J, (k j)^2
  have hcov := weighted_CS J a (fun j => h j-avg J a h)
    (fun j => k j-avg J a k) ha.1
  rw [← rate_covariance J a h k ha] at hcov
  have hBB : (∑ j ∈ J, rate J a h j*k j)=B := by
    unfold B k; apply Finset.sum_congr rfl; intro j hj; ring
  rw [hBB] at hcov
  change B^2 ≤ variance J a h * variance J a k at hcov
  have hA := variance_euclidean J hJ a h ha
  have hB := variance_euclidean J hJ a k ha
  have hprod := mul_le_mul hA hB (variance_nonneg J a k ha) (div_nonneg (Finset.sum_nonneg (fun j hj => sq_nonneg (h j))) (by norm_num))
  change _ ≤ A/2*(B/2) at hprod
  have hBn : 0 ≤ B := Finset.sum_nonneg (fun j hj => sq_nonneg (k j))
  have hAn : 0 ≤ A := Finset.sum_nonneg (fun j hj => sq_nonneg (h j))
  by_cases hzero : B=0
  · change B ≤ A/4; rw [hzero]; positivity
  · have hp : 0 < B := lt_of_le_of_ne hBn (Ne.symm hzero)
    have ht : B*B ≤ (A/4)*B := by nlinarith [hcov.trans hprod]
    exact le_of_mul_le_mul_right ht hp

/-- The diameter lemma uses the actual norm on F, not a coordinate max. -/
def DiameterBound (J : Finset I) (v : I → F) (D : ℝ) : Prop :=
  0 ≤ D ∧ ∀ j ∈ J, ∀ k ∈ J, ‖v j-v k‖ ≤ D

theorem norm_avg_le (J : Finset I) (a : I → ℝ) (v : I → F)
    (ha : ∀ j ∈ J, 0 ≤ a j) :
    ‖avg J a v‖ ≤ ∑ j ∈ J, a j*‖v j‖ := by
  unfold avg
  refine (norm_sum_le _ _).trans ?_
  apply Finset.sum_le_sum
  intro j hj
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (ha j hj)]

theorem avg_norm_le (J : Finset I) (a : I → ℝ) (v : I → F)
    (ha : ProbRow J a) (B : ℝ) (hv : ∀ j ∈ J, ‖v j‖ ≤ B) :
    ‖avg J a v‖ ≤ B := by
  refine (norm_avg_le J a v ha.1).trans ?_
  calc
    _ ≤ ∑ j ∈ J, a j*B := Finset.sum_le_sum
      (fun j hj => mul_le_mul_of_nonneg_left (hv j hj) (ha.1 j hj))
    _ = B := by rw [← Finset.sum_mul,← mass,ha.2,one_mul]

theorem avg_diff_diameter (J : Finset I) (a b : I → ℝ) (v : I → F)
    (ha : ProbRow J a) (hb : ProbRow J b) (D : ℝ)
    (hD : DiameterBound J v D) :
    ‖avg J a v-avg J b v‖ ≤ D := by
  have he : avg J a v-avg J b v =
      avg J a (fun j => avg J b (fun k => v j-v k)) := by
    have H : ∀ j, avg J b (fun k => v j-v k)=v j-avg J b v := by
      intro j; unfold avg
      simp only [smul_sub, Finset.sum_sub_distrib]
      rw [← Finset.sum_smul, ← mass,hb.2,one_smul]
    simp only [H]
    unfold avg
    simp only [smul_sub, Finset.sum_sub_distrib]
    rw [← Finset.sum_smul,← mass,ha.2,one_smul]
  rw [he]
  apply avg_norm_le J a _ ha D
  intro j hj
  exact avg_norm_le J b _ hb D (fun k hk => hD.2 j hj k hk)

theorem centered_norm_le (J : Finset I) (a : I → ℝ) (v : I → F)
    (ha : ProbRow J a) (D : ℝ) (hD : DiameterBound J v D)
    (j : I) (hj : j ∈ J) : ‖v j-avg J a v‖ ≤ D := by
  have he : v j-avg J a v=avg J a (fun k => v j-v k) := by
    unfold avg
    simp only [smul_sub, Finset.sum_sub_distrib]
    rw [← Finset.sum_smul,← mass,ha.2,one_smul]
  rw [he]
  exact avg_norm_le J a _ ha D (fun k hk => hD.2 j hj k hk)

def posPart (x : ℝ) := max x 0
def negPart (x : ℝ) := max (-x) 0

theorem parts_sub (x : ℝ) : posPart x-negPart x=x := by
  unfold posPart negPart
  rcases le_total x 0 with hx|hx
  · rw [max_eq_right hx,max_eq_left (by linarith : 0 ≤ -x)]; ring
  · rw [max_eq_left hx,max_eq_right (by linarith : -x ≤ 0)]; ring

theorem parts_add (x : ℝ) : posPart x+negPart x=|x| := by
  unfold posPart negPart
  rcases le_total x 0 with hx|hx
  · rw [max_eq_right hx,max_eq_left (by linarith : 0 ≤ -x),abs_of_nonpos hx]; ring
  · rw [max_eq_left hx,max_eq_right (by linarith : -x ≤ 0),abs_of_nonneg hx]; ring

theorem zero_sum_diameter (J : Finset I) (b : I → ℝ) (v : I → F)
    (hb : mass J b=0) (D : ℝ) (hD : DiameterBound J v D) :
    ‖avg J b v‖ ≤ D*(∑ j ∈ J, |b j|)/2 := by
  let p := fun j => posPart (b j)
  let n := fun j => negPart (b j)
  let m := mass J p
  have hn : mass J n=m := by
    have h : mass J p-mass J n=mass J b := by
      unfold mass
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl (fun j hj => parts_sub (b j))
    linarith
  have hs : (∑ j ∈ J, |b j|)=2*m := by
    have h : mass J p+mass J n=∑ j ∈ J, |b j| := by
      unfold mass
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun j hj => parts_add (b j))
    linarith
  have hp : ∀ j ∈ J, 0 ≤ p j := fun j hj => le_max_right _ _
  have hnn : ∀ j ∈ J, 0 ≤ n j := fun j hj => le_max_right _ _
  have hm : 0 ≤ m := Finset.sum_nonneg hp
  by_cases hm0 : m=0
  · have hp0 : ∀ j ∈ J,p j=0 := (Finset.sum_eq_zero_iff_of_nonneg hp).mp hm0
    have hn0 : ∀ j ∈ J,n j=0 :=
      (Finset.sum_eq_zero_iff_of_nonneg hnn).mp (hn.trans hm0)
    have hb0 : ∀ j ∈ J,b j=0 := by
      intro j hj
      rw [← parts_sub (b j)]
      exact sub_eq_zero.mpr ((hp0 j hj).trans (hn0 j hj).symm)
    have hz : avg J b v=0 := by
      unfold avg; exact Finset.sum_eq_zero (fun j hj => by rw [hb0 j hj,zero_smul])
    rw [hz, norm_zero, hs, hm0]
    simp
  · have hmpos : 0 < m := lt_of_le_of_ne hm (Ne.symm hm0)
    let p' := fun j => p j/m
    let n' := fun j => n j/m
    have hpp : ProbRow J p' := by
      refine ⟨fun j hj => div_nonneg (hp j hj) hm,?_⟩
      unfold mass p'; rw [← Finset.sum_div]; exact div_self hm0
    have hnp : ProbRow J n' := by
      refine ⟨fun j hj => div_nonneg (hnn j hj) hm,?_⟩
      unfold mass n'; rw [← Finset.sum_div,← mass,hn,div_self hm0]
    have he : avg J b v=m • (avg J p' v-avg J n' v) := by
      unfold avg
      rw [smul_sub,Finset.smul_sum,Finset.smul_sum,← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro j hj
      rw [smul_smul,smul_smul,← sub_smul]
      congr 1
      dsimp [p',n']
      field_simp [hm0]
      rw [← parts_sub (b j)]
    rw [he,norm_smul,Real.norm_eq_abs,abs_of_pos hmpos,hs]
    calc
      _ ≤ m*D := mul_le_mul_of_nonneg_left (avg_diff_diameter J p' n' v hpp hnp D hD) hm
      _ = _ := by ring

theorem sharp_rate_bound (J : Finset I) (hJ : J.Nonempty) (a h : I → ℝ)
    (ha : ProbRow J a) (v : I → F) (D : ℝ) (hD : DiameterBound J v D) :
    ‖avg J (rate J a h) v‖ ≤ D*LTIntRelease.LTabs.A03.oscillation J hJ h/4 := by
  have h1 := zero_sum_diameter J (rate J a h) v (rate_mass J a h ha.2) D hD
  have h2 := mul_le_mul_of_nonneg_left (rate_l1_osc J hJ a h ha) hD.1
  linarith

theorem moving_values (J : Finset I) (a : I → ℝ) (ha : ProbRow J a)
    (v v' : I → F) (B : ℝ) (hB : ∀ j ∈ J, ‖v' j-v j‖ ≤ B) :
    ‖avg J a v'-avg J a v‖ ≤ B := by
  have he : avg J a v'-avg J a v=avg J a (fun j => v' j-v j) := by
    unfold avg
    simp [smul_sub, Finset.sum_sub_distrib]
  rw [he]
  exact avg_norm_le J a _ ha B hB

end
end LTIntRelease.LTabs.A04
