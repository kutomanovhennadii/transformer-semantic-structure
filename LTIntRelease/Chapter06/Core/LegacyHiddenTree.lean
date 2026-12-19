/- Formation and reuse of semantic structures. -/
/- Formation and reuse of semantic structures. -/
/- Formation and reuse of semantic structures. -/
/- Formation and reuse of semantic structures.
Auxiliary declarations required by the selected proofs and their elaboration context. -/
import LTIntRelease.Chapter06.Core.LegacyAddressReaction

import Mathlib

namespace LTIntRelease.LTInt.P05

open Finset

open scoped BigOperators

noncomputable section

def binaryCombine (a b : ℝ) : ℝ := (a+b)/(1+a*b)

def treePhi (rho a b : ℝ) : ℝ := binaryCombine (rho*a) (rho*b)

def treePsi (rho u r : ℝ) : ℝ := rho*binaryCombine u (rho*r)

theorem tree_combine_denom_pos (a b : ℝ) (ha : |a|<1) (hb : |b|≤1) :
    0<1+a*b := by
  have hp : |a*b|<1 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg a) hb).trans_lt ha
  linarith [(abs_lt.mp hp).1]

theorem tree_combine_range (a b : ℝ) (ha : |a|<1) (hb : |b|≤1) :
    |binaryCombine a b|≤1 := by
  have hd := tree_combine_denom_pos a b ha hb
  obtain ⟨ha1,ha2⟩ := abs_lt.mp ha
  obtain ⟨hb1,hb2⟩ := abs_le.mp hb
  unfold binaryCombine
  apply abs_le.mpr
  constructor
  · apply (le_div_iff₀ hd).mpr
    nlinarith [mul_nonneg (show 0≤1+a by linarith) (show 0≤1+b by linarith)]
  · apply (div_le_iff₀ hd).mpr
    nlinarith [mul_nonneg (show 0≤1-a by linarith) (show 0≤1-b by linarith)]

theorem tree_internal_likelihood (rho a b : ℝ) (ha : |rho*a|<1)
    (hb : |rho*b|≤1) :
    let plus := (1+rho*a)*(1+rho*b)
    let minus := (1-rho*a)*(1-rho*b)
    (plus-minus)/(plus+minus)=treePhi rho a b := by
  dsimp
  unfold treePhi binaryCombine
  have hd := tree_combine_denom_pos (rho*a) (rho*b) ha hb
  apply (div_eq_div_iff (by nlinarith : (1+rho*a)*(1+rho*b)+(1-rho*a)*(1-rho*b) ≠ 0) hd.ne').mpr
  ring

-- The same Bayesian product with the external parent mean, followed
-- by the edge transition; no future leaf is observed.

theorem tree_external_likelihood (rho u r : ℝ) (hu : |u|<1) (hr : |rho*r|≤1) :
    rho*((1+u)*(1+rho*r)-(1-u)*(1-rho*r))/
      ((1+u)*(1+rho*r)+(1-u)*(1-rho*r))=treePsi rho u r := by
  unfold treePsi binaryCombine
  have hd := tree_combine_denom_pos u (rho*r) hu hr
  rw [← mul_div_assoc]
  apply (div_eq_div_iff (by nlinarith : (1+u)*(1+rho*r)+(1-u)*(1-rho*r) ≠ 0) hd.ne').mpr
  ring

theorem tree_phi_range (rho a b : ℝ) (hr : 0≤rho ∧ rho<1)
    (ha : |a|≤1) (hb : |b|≤1) :
    |treePhi rho a b|≤1 := by
  apply tree_combine_range
  · rw [abs_mul,abs_of_nonneg hr.1]
    exact (mul_le_of_le_one_right hr.1 ha).trans_lt hr.2
  · rw [abs_mul,abs_of_nonneg hr.1]
    exact (mul_le_of_le_one_right hr.1 hb).trans hr.2.le

theorem tree_psi_range (rho u r : ℝ) (hr : 0≤rho ∧ rho<1)
    (hu : |u|≤rho) (hv : |r|≤1) :
    |treePsi rho u r|≤rho := by
  have hv' : |rho*r|≤1 := by
    rw [abs_mul,abs_of_nonneg hr.1]
    exact (mul_le_of_le_one_right hr.1 hv).trans hr.2.le
  have hc := tree_combine_range u (rho*r) (hu.trans_lt hr.2) hv'
  unfold treePsi
  rw [abs_mul,abs_of_nonneg hr.1]
  exact mul_le_of_le_one_right hr.1 hc

-- Strict monotonicity in the actually transmitted lower message.

theorem tree_combine_strict_left (a a' b : ℝ)
    (ha : |a|<1) (ha' : |a'|<1) (hb : |b|<1) (hlt : a<a') :
    binaryCombine a b<binaryCombine a' b := by
  have hd := tree_combine_denom_pos a b ha hb.le
  have hd' := tree_combine_denom_pos a' b ha' hb.le
  have hbb : 0<1-b^2 := by nlinarith [(abs_lt.mp hb).1,(abs_lt.mp hb).2]
  unfold binaryCombine
  apply (div_lt_div_iff₀ hd hd').mpr
  nlinarith [mul_pos (sub_pos.mpr hlt) hbb]

theorem tree_combine_comm (a b : ℝ) : binaryCombine a b=binaryCombine b a := by
  unfold binaryCombine
  rw [add_comm a b,mul_comm a b]

theorem tree_phi_strict_left (rho a a' b : ℝ)
    (hr : 0<rho ∧ rho<1) (ha : |a|≤1) (ha' : |a'|≤1) (hb : |b|≤1)
    (hlt : a<a') : treePhi rho a b<treePhi rho a' b := by
  have hs (x : ℝ) (hx : |x|≤1) : |rho*x|<1 := by
    rw [abs_mul,abs_of_pos hr.1]
    exact (mul_le_of_le_one_right hr.1.le hx).trans_lt hr.2
  exact tree_combine_strict_left _ _ _ (hs a ha) (hs a' ha') (hs b hb)
    (mul_lt_mul_of_pos_left hlt hr.1)

theorem tree_phi_strict_right (rho a b b' : ℝ)
    (hr : 0<rho ∧ rho<1) (ha : |a|≤1) (hb : |b|≤1) (hb' : |b'|≤1)
    (hlt : b<b') : treePhi rho a b<treePhi rho a b' := by
  unfold treePhi
  rw [tree_combine_comm (rho*a) (rho*b),tree_combine_comm (rho*a) (rho*b')]
  exact tree_phi_strict_left rho b b' a hr hb hb' ha hlt

theorem tree_psi_strict_external (rho u u' r : ℝ)
    (hr : 0<rho ∧ rho<1) (hu : |u|≤rho) (hu' : |u'|≤rho) (hv : |r|≤1)
    (hlt : u<u') : treePsi rho u r<treePsi rho u' r := by
  have hs : |rho*r|<1 := by
    rw [abs_mul,abs_of_pos hr.1]
    exact (mul_le_of_le_one_right hr.1.le hv).trans_lt hr.2
  exact mul_lt_mul_of_pos_left
    (tree_combine_strict_left _ _ _ (hu.trans_lt hr.2) (hu'.trans_lt hr.2) hs hlt) hr.1

theorem tree_psi_strict_sibling (rho u r r' : ℝ)
    (hr : 0<rho ∧ rho<1) (hu : |u|≤rho) (hv : |r|≤1) (hv' : |r'|≤1)
    (hlt : r<r') : treePsi rho u r<treePsi rho u r' := by
  have hs (x : ℝ) (hx : |x|≤1) : |rho*x|<1 := by
    rw [abs_mul,abs_of_pos hr.1]
    exact (mul_le_of_le_one_right hr.1.le hx).trans_lt hr.2
  unfold treePsi
  rw [tree_combine_comm u (rho*r),tree_combine_comm u (rho*r')]
  exact mul_lt_mul_of_pos_left
    (tree_combine_strict_left _ _ _ (hs r hv) (hs r' hv') (hu.trans_lt hr.2)
      (mul_lt_mul_of_pos_left hlt hr.1)) hr.1

def treeTokenProb (m : ℕ) (u : ℝ) (token : Bool×Fin m) : ℝ :=
  (1+bitSign token.1*u)/(2*(m:ℝ))

theorem tree_rho_identified (rho rho' : ℝ) (h : 0≤rho) (h' : 0≤rho')
    (he : rho^2=rho'^2) : rho=rho' := by nlinarith

theorem tree_empirical_risk_error {T : Type*} [Fintype T]
    (P Pn loss : T→ℝ) (M : ℝ) (hM : ∀ t,|loss t|≤M) :
    |(∑ t,Pn t*loss t)-(∑ t,P t*loss t)|≤M*∑ t,|Pn t-P t| := by
  rw [← Finset.sum_sub_distrib]
  calc
    _≤∑ t,|Pn t*loss t-P t*loss t| := Finset.abs_sum_le_sum_abs _ _
    _=∑ t,|Pn t-P t| *|loss t| := by
      apply Finset.sum_congr rfl
      intro t ht
      rw [← sub_mul,abs_mul]
    _≤∑ t,|Pn t-P t| *M := Finset.sum_le_sum (fun t ht=>
      mul_le_mul_of_nonneg_left (hM t) (abs_nonneg _))
    _=_ := by rw [← Finset.sum_mul,mul_comm]

end

end LTIntRelease.LTInt.P05

