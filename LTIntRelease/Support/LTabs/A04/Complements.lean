/- Shared formal support for the paper results. -/
import LTIntRelease.Support.LTabs.A04.Bridges

namespace LTIntRelease.LTabs.A04
open scoped BigOperators
noncomputable section
variable {I : Type*} [DecidableEq I]

/-- Equality in the Rayleigh bound is possible only for two balanced atoms,
    with a nonzero antisymmetric direction. All weights on J are positive. -/
theorem variance_equality_two (J : Finset I) (hJ : J.Nonempty)
    (a h : I → ℝ) (ha : ProbRow J a) (hp : ∀ j ∈ J,0<a j)
    (h0 : 0 < ∑ j ∈ J,(h j)^2)
    (he : variance J a h=(∑ j ∈ J,(h j)^2)/2) :
    ∃ p q : I, p≠q ∧ J={p,q} ∧ a p=1/2 ∧ a q=1/2 ∧
      h p= -h q ∧ h p≠0 := by
  let l := LTIntRelease.LTabs.A03.finiteMin J hJ h
  let r := LTIntRelease.LTabs.A03.finiteMax J hJ h
  let A := ∑ j ∈ J,(h j)^2
  have hh : ∀ j ∈ J,l≤h j ∧ h j≤r := fun j hj =>
    ⟨LTIntRelease.LTabs.A03.finiteMin_le J hJ h j hj,
      LTIntRelease.LTabs.A03.le_finiteMax J hJ h j hj⟩
  obtain ⟨p,hpJ,hpl⟩ := Finset.mem_image.mp
    (Finset.min'_mem (J.image h) (hJ.image h))
  obtain ⟨q,hqJ,hqr⟩ := Finset.mem_image.mp
    (Finset.max'_mem (J.image h) (hJ.image h))
  change h p=l at hpl
  change h q=r at hqr
  have hlr := (hh p hpJ).1.trans (hh p hpJ).2
  have hb := variance_range J a h ha l r hlr hh
  change 0<A at h0
  change variance J a h=A/2 at he
  rw [he] at hb
  have hlr' : l<r := by
    by_contra H
    have H' : l=r := le_antisymm hlr (le_of_not_gt H)
    rw [H',sub_self] at hb
    linarith
  have hpq : p≠q := by
    intro H; rw [H,hqr] at hpl; linarith
  let K : Finset I := {p,q}
  have hK : K⊆J := by
    intro j hj
    simp only [K,Finset.mem_insert,Finset.mem_singleton] at hj
    rcases hj with e|e
    · simpa [e] using hpJ
    · simpa [e] using hqJ
  have hsub : (h p)^2+(h q)^2≤A := by
    have H := Finset.sum_le_sum_of_subset_of_nonneg hK (fun j _ _ => sq_nonneg (h j))
    simpa [K,hpq,A] using H
  rw [← hpl,← hqr] at hb
  have hanti : h p= -h q := by
    have H : (h p+h q)^2≤0 := by nlinarith
    have H' : h p+h q=0 := by nlinarith [sq_nonneg (h p+h q)]
    linarith
  have hsum : A=(h p)^2+(h q)^2 := by nlinarith
  have hpn : h p≠0 := by
    intro e
    have e' : h q=0 := by linarith
    rw [hsum,e,e'] at h0
    norm_num at h0
  have hEq : variance J a h=(r-l)^2/4 := by
    rw [he,hsum,← hpl,← hqr]
    rw [hanti]; ring
  have tight := weighted_variance_tight J a h ha hp l r hlr hh hEq
  have hrest : ∀ j ∈ J, j∉K → h j=0 := by
    intro j hj hjK
    have hs : (∑ k ∈ J\K,(h k)^2)=0 := by
      have H := Finset.sum_sdiff hK (f := fun k => (h k)^2)
      have Hk : (∑ k ∈ K,(h k)^2)=(h p)^2+(h q)^2 := by simp [K,hpq]
      change _ + _ = A at H
      rw [Hk] at H
      linarith
    have H := (Finset.sum_eq_zero_iff_of_nonneg (fun k hk => sq_nonneg (h k))).mp hs j
      (Finset.mem_sdiff.mpr ⟨hj,hjK⟩)
    nlinarith
  have hJK : J=K := by
    apply Finset.Subset.antisymm _ hK
    intro j hj
    classical
    by_contra hjK
    have hz := hrest j hj hjK
    rcases tight.2 j hj with H|H
    · rw [← hpl,hz] at H; exact hpn H.symm
    · rw [← hqr,hz] at H; exact hpn (by linarith)
  have hm := ha.2
  rw [hJK] at hm
  have hmass : a p+a q=1 := by simpa [mass,K,hpq] using hm
  have hc : avg J a h=0 := by rw [tight.1,← hpl,← hqr,hanti]; ring
  rw [hJK] at hc
  have hc' : a p*h p+a q*h q=0 := by
    simpa [avg,K,hpq,smul_eq_mul] using hc
  have hab : a p=a q := by
    have H : (a p-a q)*h p=0 := by nlinarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp H).resolve_right hpn)
  exact ⟨p,q,hpq,hJK,by linarith,by linarith,hanti,hpn⟩

theorem rate_equality_two (J : Finset I) (hJ : J.Nonempty)
    (a h : I → ℝ) (ha : ProbRow J a) (hp : ∀ j ∈ J,0<a j)
    (h0 : 0 < ∑ j ∈ J,(h j)^2)
    (he : (∑ j ∈ J,(rate J a h j)^2)=(∑ j ∈ J,(h j)^2)/4) :
    ∃ p q : I,p≠q ∧ J={p,q} ∧ a p=1/2 ∧ a q=1/2 ∧
      h p= -h q ∧ h p≠0 := by
  let A := ∑ j ∈ J,(h j)^2
  let k := rate J a h
  let B := ∑ j ∈ J,(k j)^2
  have hA : 0<A := h0
  have hB : B=A/4 := he
  have hBpos : 0<B := by rw [hB]; positivity
  have hcs := weighted_CS J a (fun j => h j-avg J a h)
    (fun j => k j-avg J a k) ha.1
  rw [← rate_covariance J a h k ha] at hcs
  have hBB : (∑ j ∈ J,rate J a h j*k j)=B := by
    unfold B k
    apply Finset.sum_congr rfl
    intro j hj
    ring
  rw [hBB] at hcs
  change B^2≤variance J a h*variance J a k at hcs
  have hvh := variance_euclidean J hJ a h ha
  have hvk := variance_euclidean J hJ a k ha
  change _≤A/2 at hvh
  change _≤B/2 at hvk
  have hh := hcs.trans (mul_le_mul_of_nonneg_left hvk (variance_nonneg J a h ha))
  have hh' : B*B≤(variance J a h/2)*B := by nlinarith
  have hlow := le_of_mul_le_mul_right hh' hBpos
  have hv : variance J a h=A/2 := by linarith
  exact variance_equality_two J hJ a h ha hp h0 hv

/-- The two-atom converse and the near-sharp family for any larger J use
    directions supported on p,q; their value is exactly the common mass m. -/
def antisymmetric (p q : I) (r : ℝ) : I → ℝ :=
  fun j => if j=p then r else if j=q then -r else 0

theorem antisymmetric_mean (J : Finset I) (p q : I) (hp : p∈J) (hq : q∈J)
    (hpq : p≠q) (a : I → ℝ) (he : a p=a q) (r : ℝ) :
    avg J a (antisymmetric p q r)=0 := by
  unfold avg antisymmetric
  simp only [smul_ite,smul_zero,smul_eq_mul,mul_ite,mul_zero]
  have hh : ∑ j ∈ J, (if j=p then a j*r else if j=q then a j*(-r) else 0) =
      a p*r+a q*(-r) := by
    rw [← Finset.sum_erase_add _ _ hp]
    simp only [if_pos rfl]
    have hqe : q∈J.erase p := Finset.mem_erase.mpr ⟨Ne.symm hpq,hq⟩
    calc
      _ = (∑ j ∈ J.erase p,if j=q then a j*(-r) else 0)+a p*r := by
        congr 1
        apply Finset.sum_congr rfl
        intro j hj
        simp [Finset.ne_of_mem_erase hj]
      _ = _ := by simp [Finset.sum_ite_eq',hqe]; ring
  rw [hh,he]; ring

theorem antisymmetric_rate (J : Finset I) (p q : I)
    (hp : p∈J) (hq : q∈J) (hpq : p≠q) (a : I → ℝ) (m r : ℝ)
    (hap : a p=m) (haq : a q=m) (j : I) :
    rate J a (antisymmetric p q r) j=m*antisymmetric p q r j := by
  rw [rate,antisymmetric_mean J p q hp hq hpq a (hap.trans haq.symm) r,sub_zero]
  unfold antisymmetric
  split
  · rename_i h; subst j; rw [hap]
  · split
    · rename_i h; subst j; rw [haq]
    · ring

theorem target_mass_eq_iff (J : Finset I) (t : I) (ht : t∈J)
    (hc : (J.erase t).Nonempty) (s : I → ℝ) :
    soft J s t=(1+((J.erase t).card:ℝ)*
      Real.exp (-LTIntRelease.LTabs.A03.positionMargin J t hc s))⁻¹ ↔
      ∀ j ∈ J.erase t,s j=LTIntRelease.LTabs.A03.finiteMax (J.erase t) hc s := by
  constructor
  · intro he
    rw [soft_target_formula J t ht s] at he
    have hs : (∑ j ∈ J.erase t,Real.exp (s j-s t))=
        ((J.erase t).card:ℝ)*Real.exp (-LTIntRelease.LTabs.A03.positionMargin J t hc s) := by
      have H := congrArg Inv.inv he
      simp only [inv_inv,add_left_cancel_iff] at H
      exact H
    let m := LTIntRelease.LTabs.A03.finiteMax (J.erase t) hc s
    let B := Real.exp (m-s t)
    have hB : ∀ j ∈ J.erase t,Real.exp (s j-s t)≤B := by
      intro j hj
      apply Real.exp_le_exp.mpr
      linarith [LTIntRelease.LTabs.A03.le_finiteMax (J.erase t) hc s j hj]
    have hz : (∑ j ∈ J.erase t,(B-Real.exp (s j-s t)))=0 := by
      rw [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,hs]
      have hb : B=Real.exp (-LTIntRelease.LTabs.A03.positionMargin J t hc s) := by
        unfold B m LTIntRelease.LTabs.A03.positionMargin
        congr 1; ring
      rw [hb]; ring
    intro j hj
    have H := (Finset.sum_eq_zero_iff_of_nonneg (fun k hk => sub_nonneg.mpr (hB k hk))).mp hz j hj
    have H' : Real.exp (s j-s t)=B := (sub_eq_zero.mp H).symm
    have H'' := Real.exp_injective H'
    change s j-s t=m-s t at H''
    linarith
  · exact target_mass_equal J t ht hc s

theorem target_expand_strict (J K : Finset I) (t : I) (ht : t∈J)
    (hJK : J⊆K) (hneq : J≠K) (s : I → ℝ) :
    soft K s t<soft J s t := by
  have hdiff : (K\J).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro H
    apply hneq
    exact Finset.Subset.antisymm hJK (Finset.sdiff_eq_empty_iff_subset.mp H)
  have hp : 0 < ∑ j ∈ K\J,Real.exp (s j) :=
    Finset.sum_pos (fun _ _ => Real.exp_pos _) hdiff
  have hs := Finset.sum_sdiff hJK (f := fun j => Real.exp (s j))
  have hlt : mass J (fun j => Real.exp (s j)) < mass K (fun j => Real.exp (s j)) := by
    unfold mass; linarith
  unfold soft weight
  exact div_lt_div_of_pos_left (Real.exp_pos _)
    (mass_pos J ⟨t,ht⟩ _ (fun _ _ => Real.exp_pos _)) hlt

end
end LTIntRelease.LTabs.A04
