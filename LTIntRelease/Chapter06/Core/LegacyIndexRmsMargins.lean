/- Formation and reuse of semantic structures. -/
/- Formation and reuse of semantic structures. -/
/- Formation and reuse of semantic structures. -/
/- Formation and reuse of semantic structures.
Auxiliary declarations required by the selected proofs and their elaboration context. -/
import LTIntRelease.Chapter06.Core.LegacyIndexRegisterRead

namespace LTIntRelease.LTInt.P05

open Finset LTIntRelease.LTabs.A04

open LTIntRelease.Literature.ModernCausal

open DenseHeads LocalMaps AnchorSimulation HeadKernel

open scoped BigOperators

noncomputable section

theorem index_rho_unit_error {d : ℕ} (eps s : ℝ) (heps : 0<eps)
    (u : V d) (hu : Cube 1 u) :
    0<rho eps s u ∧ rho eps s u≤1 ∧ 1-rho eps s u≤s^2/eps := by
  have h := rho_range eps s heps u
  have H := (index_rho_quadratic eps s 1 heps (by norm_num) u hu).2
  exact ⟨h.1,h.2,by simpa using H⟩

-- Algebra for the actual two independent local RMS multipliers.

theorem index_rho_product_error (a b E : ℝ)
    (ha : 0≤a ∧ a≤1 ∧ 1-a≤E)
    (hb : 0≤b ∧ b≤1 ∧ 1-b≤E) :
    0≤a*b ∧ a*b≤1 ∧ 1-a*b≤2*E := by
  refine ⟨mul_nonneg ha.1 hb.1,
    (mul_le_of_le_one_right ha.1 hb.2.1).trans ha.2.1,?_⟩
  nlinarith [mul_nonneg (sub_nonneg.mpr ha.2.1) (sub_nonneg.mpr hb.2.1)]

theorem index_rho_marker_half (a b E A : ℝ)
    (ha : 0≤a ∧ a≤1 ∧ 1-a≤E)
    (hb : 0≤b ∧ b≤1 ∧ 1-b≤E)
    (hE : E≤1/4) (hA : 0≤A) :
    A/2≤a*b*A := by
  have H := index_rho_product_error a b E ha hb
  have H' := mul_le_mul_of_nonneg_right (show (1/2:ℝ)≤a*b by linarith) hA
  nlinarith

theorem index_rho_score_dist (a b E S z : ℝ)
    (ha : 0≤a ∧ a≤1 ∧ 1-a≤E)
    (hb : 0≤b ∧ b≤1 ∧ 1-b≤E) (hz : |z|≤S) :
    |a*b*z-z|≤2*E*S := by
  have H := index_rho_product_error a b E ha hb
  rw [← sub_one_mul,abs_mul,abs_of_nonpos (sub_nonpos.mpr H.2.1),neg_sub]
  exact mul_le_mul H.2.2 hz (abs_nonneg _) ((sub_nonneg.mpr H.2.1).trans H.2.2)

theorem index_rho_joint_half (a b c E lam R t v : ℝ)
    (ha : 0≤a ∧ a≤1 ∧ 1-a≤E)
    (hb : 0≤b ∧ b≤1 ∧ 1-b≤E)
    (hc : 0≤c ∧ c≤1 ∧ 1-c≤E)
    (hlam : 0≤lam) (hR : 0≤R)
    (ht : |t|≤lam*R) (hv : |v|≤lam*R)
    (hgap : lam≤t-v) (hsmall : 4*E*R≤1/2) :
    lam/2≤a*b*t-a*c*v := by
  have Ht := abs_le.mp (index_rho_score_dist a b E (lam*R) t ha hb ht)
  have Hv := abs_le.mp (index_rho_score_dist a c E (lam*R) v ha hc hv)
  have h := mul_le_mul_of_nonneg_right hsmall hlam
  nlinarith only [Ht.1,Hv.2,h,hgap]

theorem index_rho_sign_value (rho' E : ℝ) (b : Bool)
    (hρ : 0≤rho' ∧ rho'≤1 ∧ 1-rho'≤E) :
    |rho'*addressSign b-addressSign b|≤E := by
  rw [← sub_one_mul,abs_mul,address_sign_abs,mul_one,
    abs_of_nonpos (sub_nonpos.mpr hρ.2.1),neg_sub]
  exact hρ.2.2

section ActualHead

variable {I : Type*} [DecidableEq I]

-- Actual first marker-head weighted read, not hard attention.

theorem index_actual_marker_read_bound (J : Finset I) (t : I) (ht : t∈J)
    (v rhoK : I→ℝ) (rhoQ A E delta N : ℝ) (truth : Bool)
    (hQ : 0≤rhoQ ∧ rhoQ≤1 ∧ 1-rhoQ≤E)
    (hK : ∀ j∈J,0≤rhoK j ∧ rhoK j≤1 ∧ 1-rhoK j≤E)
    (hv : ∀ j∈J,|v j|≤1) (hval : v t=addressSign truth)
    (hE : E≤1/4) (hA : 0≤A)
    (hd : 0<delta) (hN : 0<N)
    (hcard : ((J.erase t).card:ℝ)≤N)
    (hscale : Real.log (N/delta)≤A/2) :
    |attend J (fun j=>rhoQ*rhoK j*(if j=t then A else 0))
        (fun j=>rhoK j*v j)-addressSign truth|≤2*delta+E := by
  let s := fun j=>rhoQ*rhoK j*(if j=t then A else 0)
  let z := fun j=>rhoK j*v j
  have hz : ∀ j∈J,‖z j‖≤1 := by
    intro j hj
    rw [Real.norm_eq_abs]
    dsimp [z]
    rw [abs_mul,abs_of_nonneg (hK j hj).1]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hK j hj).2.1).trans (hv j hj)
  have hs : ∀ j∈J.erase t,A/2≤s t-s j := by
    intro j hj
    dsimp [s]
    simp [Finset.ne_of_mem_erase hj]
    exact index_rho_marker_half rhoQ (rhoK t) E A hQ (hK t ht) hE hA
  have H := index_head_requested_tolerance J t ht s z 1 (A/2) delta N
    (by norm_num) hd hN hcard hscale hz hs
  have H' : |z t-addressSign truth|≤E := by
    dsimp [z]
    rw [hval]
    exact index_rho_sign_value (rhoK t) E truth (hK t ht)
  have H'' := abs_add_le (attend J s z-z t) (z t-addressSign truth)
  rw [sub_add_sub_cancel] at H''
  rw [Real.norm_eq_abs] at H
  exact H''.trans (by linarith)

-- Actual second head: t_j is the ideal joint score computed from the
-- ALREADY attained physical work pair, not from a true-address oracle.

theorem index_actual_joint_read_bound (J : Finset I) (t : I) (ht : t∈J)
    (v rhoK score : I→ℝ) (rhoQ lam E R delta N : ℝ) (truth : Bool)
    (hQ : 0≤rhoQ ∧ rhoQ≤1 ∧ 1-rhoQ≤E)
    (hK : ∀ j∈J,0≤rhoK j ∧ rhoK j≤1 ∧ 1-rhoK j≤E)
    (hv : ∀ j∈J,|v j|≤1) (hval : v t=addressSign truth)
    (hlam : 0≤lam) (hR : 0≤R)
    (hs : ∀ j∈J,|score j|≤lam*R)
    (hgap : ∀ j∈J.erase t,lam≤score t-score j)
    (hsmall : 4*E*R≤1/2)
    (hd : 0<delta) (hN : 0<N)
    (hcard : ((J.erase t).card:ℝ)≤N)
    (hscale : Real.log (N/delta)≤lam/2) :
    |attend J (fun j=>rhoQ*rhoK j*score j)
      (fun j=>rhoK j*v j)-addressSign truth|≤2*delta+E := by
  let s := fun j=>rhoQ*rhoK j*score j
  let z := fun j=>rhoK j*v j
  have hz : ∀ j∈J,‖z j‖≤1 := by
    intro j hj
    rw [Real.norm_eq_abs]
    dsimp [z]
    rw [abs_mul,abs_of_nonneg (hK j hj).1]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hK j hj).2.1).trans (hv j hj)
  have hsep : ∀ j∈J.erase t,lam/2≤s t-s j := by
    intro j hj
    exact index_rho_joint_half rhoQ (rhoK t) (rhoK j) E lam R (score t) (score j)
      hQ (hK t ht) (hK j (Finset.mem_of_mem_erase hj)) hlam hR
      (hs t ht) (hs j (Finset.mem_of_mem_erase hj)) (hgap j hj) hsmall
  have H := index_head_requested_tolerance J t ht s z 1 (lam/2) delta N
    (by norm_num) hd hN hcard hscale hz hsep
  have H' : |z t-addressSign truth|≤E := by
    dsimp [z]
    rw [hval]
    exact index_rho_sign_value (rhoK t) E truth (hK t ht)
  have H'' := abs_add_le (attend J s z-z t) (z t-addressSign truth)
  rw [sub_add_sub_cancel] at H''
  rw [Real.norm_eq_abs] at H
  exact H''.trans (by linarith)

end ActualHead

-- Bounded physical work coordinates bound the joint dot itself,
-- including the fixed non-table penalty.

theorem index_joint_score_radius {K : Type*} [Fintype K] [DecidableEq K]
    (q : K→ℝ) (a : K→Bool) (hq : ∀ i,|q i|≤1) :
    |addressDot q a|≤Fintype.card K := by
  unfold addressDot
  calc
    _≤∑ i,|q i*addressSign (a i)| := Finset.abs_sum_le_sum_abs _ _
    _≤∑ _i:K,(1:ℝ) := by
      apply Finset.sum_le_sum
      intro i _
      rw [abs_mul,address_sign_abs,mul_one]
      exact hq i
    _=_ := by simp

theorem index_layout_score_radius {I : Type*} [DecidableEq I] {n : ℕ}
    (L : IndexReadLayout I n) (q : JointCoordinates n→ℝ) (lam : ℝ)
    (hlam : 0≤lam) (hq : ∀ i,|q i|≤1) (j : I) :
    |jointReadScore L q lam j|≤lam*((Fintype.card (JointCoordinates n):ℝ)+2) := by
  unfold jointReadScore
  rw [abs_mul,abs_of_nonneg hlam]
  apply mul_le_mul_of_nonneg_left _ hlam
  cases h : layoutAddress L j with
  | none=>
    rw [abs_neg,abs_of_nonneg (show 0≤(Fintype.card (JointCoordinates n):ℝ)+2 by positivity)]
  | some a=>exact (index_joint_score_radius q (jointIndexCode n a.1 a.2) hq).trans (by linarith)

-- Exact gate effect at the final position, with its true normalized
-- marker rho. No effect at other positions by 87.

theorem index_gate_final_error (rho' E z eta : ℝ) (truth : Bool)
    (hρ : 0≤rho' ∧ rho'≤1 ∧ 1-rho'≤E)
    (hz : |z|≤1) (he : |z-addressSign truth|≤eta) :
    |siluValue rho'/indexSilu 1*(rho'*z)-addressSign truth|≤
      eta+(1+(5/4)/indexSilu 1)*E := by
  have hd : 0< indexSilu 1 := by unfold indexSilu; positivity
  have hs := index_silu_unit_range rho' ⟨hρ.1,hρ.2.1⟩
  let g := siluValue rho'/indexSilu 1
  have hg0 : 0≤g := div_nonneg hs.1 hd.le
  have hg1 : g≤1 := (div_le_iff₀ hd).mpr (by simpa using hs.2)
  have hLip := index_silu_bounded_lipschitz rho' 1 1 (by norm_num)
  have hLip' : indexSilu 1-siluValue rho'≤(5/4)*E := by
    have heq : siluValue 1=indexSilu 1 := rfl
    rw [heq,abs_of_nonpos (sub_nonpos.mpr hs.2),
      abs_of_nonpos (by linarith : rho'-1≤0),neg_sub,neg_sub] at hLip
    linarith
  have hgE : 1-g≤((5/4)/indexSilu 1)*E := by
    dsimp [g]
    rw [show 1-siluValue rho'/indexSilu 1=
      (indexSilu 1-siluValue rho')/indexSilu 1 by field_simp [hd.ne']]
    have h := div_le_div_of_nonneg_right hLip' hd.le
    exact h.trans_eq (by ring)
  have hprod := index_rho_product_error g rho'
    ((5/4)/indexSilu 1*E+E) ⟨hg0,hg1,by
      have hE : 0≤E := (sub_nonneg.mpr hρ.2.1).trans hρ.2.2
      linarith⟩
    ⟨hρ.1,hρ.2.1,by
      have hE : 0≤E := (sub_nonneg.mpr hρ.2.1).trans hρ.2.2
      linarith [mul_nonneg (div_nonneg (by norm_num : (0:ℝ)≤5/4) hd.le) hE]⟩
  have hprod' : 1-g*rho'≤(1+(5/4)/indexSilu 1)*E := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hg1) (sub_nonneg.mpr hρ.2.1)]
  have hdiff : |g*(rho'*z)-z|≤(1+(5/4)/indexSilu 1)*E := by
    rw [show g*(rho'*z)-z=(g*rho'-1)*z by ring,abs_mul,
      abs_of_nonpos (sub_nonpos.mpr hprod.2.1),neg_sub]
    exact (mul_le_mul_of_nonneg_right hprod' (abs_nonneg _)).trans
      (mul_le_of_le_one_right (show 0≤(1+(5/4)/indexSilu 1)*E from
        (sub_nonneg.mpr hprod.2.1).trans hprod') hz)
  change |g*(rho'*z)-addressSign truth|≤_
  have H := abs_add_le (g*(rho'*z)-z) (z-addressSign truth)
  rw [sub_add_sub_cancel] at H
  exact H.trans (by linarith)

end

end LTIntRelease.LTInt.P05

