/- Formation and reuse of semantic structures. -/
/- Formation and reuse of semantic structures. -/
/- Formation and reuse of semantic structures. -/
/- Formation and reuse of semantic structures.
Auxiliary declarations required by the selected proofs and their elaboration context. -/
import LTIntRelease.Chapter06.Core.LegacyIndexLanguage

import LTIntRelease.Chapter06.Core.LegacyPrefixPorts

import LTIntRelease.Support.LTabs.A04.Bounds

namespace LTIntRelease.LTInt.P05

open Finset

open scoped BigOperators

noncomputable section

section Attention

open LTIntRelease.LTabs.A04

variable {I F : Type*} [DecidableEq I]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

-- Actual masked softmax. Also covers a singleton mask.

theorem index_head_target_error (J : Finset I) (t : I) (ht : t∈J)
    (s : I→ℝ) (margin : ℝ)
    (hs : ∀ j∈J.erase t,margin≤s t-s j) :
    1-soft J s t≤((J.erase t).card:ℝ)*Real.exp (-margin) := by
  rw [soft_target_formula J t ht s]
  let S := ∑ j∈J.erase t,Real.exp (s j-s t)
  have hS : 0≤S := Finset.sum_nonneg (fun j _=>(Real.exp_pos _).le)
  have hU : S≤((J.erase t).card:ℝ)*Real.exp (-margin) := by
    calc
      _≤∑ j∈J.erase t,Real.exp (-margin) := Finset.sum_le_sum
        (fun j hj=>Real.exp_le_exp.mpr (by linarith [hs j hj]))
      _=_ := by simp [nsmul_eq_mul]
  change 1-(1+S)⁻¹≤_
  apply le_trans _ hU
  rw [inv_eq_one_div]
  have hfrac : S/(1+S)≤S := by
    apply (div_le_iff₀ (by positivity : 0<1+S)).mpr
    nlinarith [sq_nonneg S]
  have he : 1-1/(1+S)=S/(1+S) := by field_simp
  linarith

-- Finite normalized weighted read of a bounded table. The numerical
-- error is controlled by actual leakage from the marked target.

theorem index_head_value_error (J : Finset I) (t : I) (ht : t∈J)
    (s : I→ℝ) (v : I→F) (R margin : ℝ) (hR : 0≤R)
    (hv : ∀ j∈J,‖v j‖≤R)
    (hs : ∀ j∈J.erase t,margin≤s t-s j) :
    ‖attend J s v-v t‖≤2*R*((J.erase t).card:ℝ)*Real.exp (-margin) := by
  let a := soft J s
  have ha := soft_prob J ⟨t,ht⟩ s
  have ha1 : (∑ j∈J,a j) = 1 := ha.2
  have he : attend J s v-v t=∑ j∈J.erase t,a j • (v j-v t) := by
    have hmean : attend J s v-v t=avg J a (fun j=>v j-v t) := by
      change avg J a v-v t=_
      unfold avg
      simp only [smul_sub,Finset.sum_sub_distrib]
      rw [← Finset.sum_smul,ha1,one_smul]
    rw [hmean]
    unfold avg
    rw [← Finset.sum_erase_add _ _ ht]
    simp
  have hw : (∑ j∈J.erase t,a j)=1-a t := by
    have H := Finset.sum_erase_add J a ht
    rw [ha1] at H
    linarith
  rw [he]
  calc
    _≤∑ j∈J.erase t,‖a j • (v j-v t)‖ := norm_sum_le _ _
    _≤∑ j∈J.erase t,a j*(2*R) := by
      apply Finset.sum_le_sum
      intro j hj
      have hj' := Finset.mem_of_mem_erase hj
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (ha.1 j hj')]
      exact mul_le_mul_of_nonneg_left
        ((norm_sub_le _ _).trans (by linarith [hv j hj',hv t ht])) (ha.1 j hj')
    _=2*R*(1-a t) := by rw [← Finset.sum_mul,hw,mul_comm]
    _≤_ := by
      have H := mul_le_mul_of_nonneg_left (index_head_target_error J t ht s margin hs)
        (show 0≤2*R by positivity)
      change 2*R*(1-a t)≤_ at H
      simpa [mul_assoc] using H

theorem index_head_requested_tolerance (J : Finset I) (t : I) (ht : t∈J)
    (s : I→ℝ) (v : I→F) (R A delta N : ℝ)
    (hR : 0≤R) (hd : 0<delta) (hN : 0<N)
    (hcard : ((J.erase t).card:ℝ)≤N)
    (hA : Real.log (N/delta)≤A)
    (hv : ∀ j∈J,‖v j‖≤R)
    (hs : ∀ j∈J.erase t,A≤s t-s j) :
    ‖attend J s v-v t‖≤2*R*delta := by
  have hE : Real.exp (-A)≤delta/N := by
    have h := Real.exp_le_exp.mpr hA
    rw [Real.exp_log (div_pos hN hd)] at h
    rw [Real.exp_neg]
    simpa only [one_div,inv_div] using one_div_le_one_div_of_le (div_pos hN hd) h
  have H := index_head_value_error J t ht s v R A hR hv hs
  apply H.trans
  have h := mul_le_mul hcard hE (Real.exp_pos _).le hN.le
  have h' : N*(delta/N)=delta := by field_simp [hN.ne']
  rw [h'] at h
  simpa [mul_assoc] using mul_le_mul_of_nonneg_left h (show 0≤2*R by positivity)

-- Marker head of the first attention block; exact target position.

theorem index_first_marker_read (J : Finset I) (t : I) (ht : t∈J)
    (v : I→F) (R A delta N : ℝ)
    (hR : 0≤R) (hd : 0<delta) (hN : 0<N)
    (hcard : ((J.erase t).card:ℝ)≤N)
    (hA : Real.log (N/delta)≤A) (hv : ∀ j∈J,‖v j‖≤R) :
    ‖attend J (fun j=>if j=t then A else 0) v-v t‖≤2*R*delta := by
  apply index_head_requested_tolerance J t ht _ v R A delta N
    hR hd hN hcard hA hv
  intro j hj
  simp [Finset.ne_of_mem_erase hj]

end Attention

section Address

variable {K : Type*} [Fintype K] [DecidableEq K]

def addressSign (b : Bool) : ℝ := if b then 1 else -1

def addressDot (q : K→ℝ) (a : K→Bool) : ℝ :=
  ∑ i,q i*addressSign (a i)

theorem address_sign_abs (b : Bool) : |addressSign b|=1 := by cases b <;> norm_num [addressSign]

theorem address_sign_product (a b : Bool) :
    addressSign a*addressSign b=if a=b then 1 else -1 := by
  cases a <;> cases b <;> norm_num [addressSign]

theorem exact_address_dot_self (a : K→Bool) :
    addressDot (fun i=>addressSign (a i)) a=Fintype.card K := by
  simp [addressDot,address_sign_product]

theorem exact_address_gap (a b : K→Bool) (hne : a≠b) :
    2≤addressDot (fun i=>addressSign (a i)) a-
      addressDot (fun i=>addressSign (a i)) b := by
  classical
  have h : ∃ i,a i≠b i := by
    by_contra hn
    push_neg at hn
    exact hne (funext hn)
  obtain ⟨i,hi⟩ := h
  unfold addressDot
  rw [← Finset.sum_sub_distrib]
  have H (j : K) : 0≤addressSign (a j)*addressSign (a j)-
      addressSign (a j)*addressSign (b j) := by
    rw [address_sign_product,address_sign_product]
    by_cases he : a j=b j <;> simp [he]
  have H' : addressSign (a i)*addressSign (a i)-
      addressSign (a i)*addressSign (b i)=2 := by
    rw [address_sign_product,address_sign_product]
    norm_num [hi]
  rw [← H']
  exact Finset.single_le_sum (fun j _=>H j) (mem_univ i)

theorem address_dot_perturbation (q : K→ℝ) (a b : K→Bool)
    (e : ℝ) (he : ∀ i,|q i-addressSign (a i)|≤e) :
    |addressDot q b-addressDot (fun i=>addressSign (a i)) b|≤
      (Fintype.card K:ℝ)*e := by
  unfold addressDot
  rw [← Finset.sum_sub_distrib]
  calc
    _≤∑ i,|q i*addressSign (b i)-addressSign (a i)*addressSign (b i)| :=
      Finset.abs_sum_le_sum_abs _ _
    _≤∑ i:K,e := by
      apply Finset.sum_le_sum
      intro i hi
      rw [← sub_mul,abs_mul,address_sign_abs,mul_one]
      exact he i
    _=_ := by simp [nsmul_eq_mul]

-- In the witness K is Fin (2*k), e=2*delta. The exact code gap is two,
-- and the two independent read errors cost at most 2|K|e.

theorem perturbed_address_gap (q : K→ℝ) (a b : K→Bool)
    (hne : a≠b) (e : ℝ) (he : ∀ i,|q i-addressSign (a i)|≤e)
    (hsmall : 2*(Fintype.card K:ℝ)*e≤1) :
    1≤addressDot q a-addressDot q b := by
  have h1 := exact_address_gap a b hne
  have h2 := abs_le.mp (address_dot_perturbation q a a e he)
  have h3 := abs_le.mp (address_dot_perturbation q a b e he)
  linarith

-- Non-table positions carry the fixed negative marker, not a fake
-- address. Target score still has a strict unit gap.

theorem address_nontable_gap (q : K→ℝ) (a : K→Bool)
    (e : ℝ) (he : ∀ i,|q i-addressSign (a i)|≤e)
    (hsmall : (Fintype.card K:ℝ)*e≤1) :
    1≤addressDot q a-(-((Fintype.card K:ℝ)+2)) := by
  have h := (abs_le.mp (address_dot_perturbation q a a e he)).1
  rw [exact_address_dot_self] at h
  linarith [show (0:ℝ)≤Fintype.card K by positivity]

end Address

end

end LTIntRelease.LTInt.P05

