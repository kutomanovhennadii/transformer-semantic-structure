/- Formation and reuse of semantic structures.
Related numbered paper statements: 329, 330, 331, 338, 339, 340, 341. -/
import LTIntRelease.Chapter06.Core.IndependentSlotClosure

import LTIntRelease.Chapter02.Revised.Contrasts

namespace LTIntRelease.LTInt.P05

open Finset Set LTIntRelease.LTInt.P01R

open scoped BigOperators

noncomputable section

section ZoneForce

variable {X Z S I J K : Type*}
  [Fintype X] [DecidableEq X] [Fintype Z] [Fintype S] [DecidableEq S]
  [Fintype I] [DecidableEq I] [Fintype J] [Fintype K]

/- Paper statement 339 (partial). -/
theorem zone_class_signal_mass (sigma : Z→S) (P : Z→ℝ) (delta : Z→I→ℝ)
    (hP : ∀ z,0<P z) (hT : 0<zoneTotal P)
    (hm : ∀ s,0<classMass sigma P s) (s : S) (i : I) :
    classSum sigma (fun z=>delta z i) s=
      classMass sigma P s*classMean sigma (zoneWeight P)
        (fun z=>zoneSensitivity P delta z i) s := by
  rw [zoneMean_eq sigma P _ s hT.ne' (hm s).ne',
    classMean_mass sigma P _ s (hm s).ne']
  congr 1
  funext z
  unfold zoneSensitivity
  field_simp [(hP z).ne']

/- Paper statements 338 (partial), 339 (partial), 341 (partial). -/
theorem zone_actual_reader_force (sigma : Z→S) (inc : Z→X)
    (L : (X→I→ℝ)→L[ℝ] ℝ) (alpha : S→J→ℝ)
    (a : X→J→ℝ) (hreader : ∀ z j,a (inc z) j=alpha (sigma z) j) :
    (fun i j=>∑ z,boundarySensitivity L (inc z) i*a (inc z) j)=
      fun i j=>∑ s,classSum sigma (fun z=>boundarySensitivity L (inc z) i) s*
        alpha s j := by
  simp_rw [hreader]
  exact classReader_force sigma (fun z=>boundarySensitivity L (inc z)) alpha

/- Paper statements 329 (full), 339 (partial). -/
theorem zone_actual_reader_settings (sigma : Z→S) (inc : Z→X)
    (L : (X→I→ℝ)→L[ℝ] ℝ) (A : I→J→ℝ)
    (da : X→J→K→ℝ) (alphaD : S→J→K→ℝ)
    (hreaderD : ∀ z j k,da (inc z) j k=alphaD (sigma z) j k) :
    (fun k=>∑ z,∑ i,boundarySensitivity L (inc z) i*
        (∑ j,A i j*da (inc z) j k))=
      fun k=>∑ s,∑ i,classSum sigma (fun z=>boundarySensitivity L (inc z) i) s*
        (∑ j,A i j*alphaD s j k) := by
  simp_rw [hreaderD]
  exact classReader_setting_force sigma (fun z=>boundarySensitivity L (inc z))
    (fun s i k=>∑ j,A i j*alphaD s j k)

-- S(1) step on a zone is an additive contribution to the whole gradient;
-- no monotonicity in number of repetitions is asserted for its norm.

end ZoneForce

section D27

variable {U V S : Type*} [Fintype U] [DecidableEq U]
  [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S]

-- The full joint law may be correlated. These are just finite
-- conditional sums, not a product-measure specialization.

theorem role_fst_classSum (f : U×V→ℝ) (u : U) :
    classSum Prod.fst f u=∑ v,f (u,v) := by
  classical
  have he : classSum Prod.fst f u=
      ∑ x,f x*(if x.1=u then 1 else 0) := by
    unfold classSum
    apply Finset.sum_congr rfl
    intro x hx
    split <;> simp [*]
  rw [he,LTIntRelease.LTInt.P01R.sum_ind_fst]

theorem role_snd_classSum (f : U×V→ℝ) (v : V) :
    classSum Prod.snd f v=∑ u,f (u,v) := by
  classical
  have he : classSum Prod.snd f v=
      ∑ x,f x*(if x.2=v then 1 else 0) := by
    unfold classSum
    apply Finset.sum_congr rfl
    intro x hx
    split <;> simp [*]
  rw [he,LTIntRelease.LTInt.P01R.sum_ind_snd]

/- Paper statement 339 (partial). -/
theorem genuine_combination_D27_roles
    (sigma : U×V→S) (mu : U×V→ℝ) (hmu1 : ∑ x,mu x=1)
    (hH0 : ∀ phi : S→ℝ,InH0 mu
      (fun x=>phi (sigma x)-∑ y,mu y*phi (sigma y))) :
    ClassIndependentRole sigma Prod.fst mu ∧
      ClassIndependentRole sigma Prod.snd mu := by
  constructor
  · intro phi u
    have h := (mem_H0sub mu _).mp ((inH0_iff mu hmu1 _).mp (hH0 phi))
    have h0 := h.1 u
    simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul] at h0
    unfold classMass
    rw [role_fst_classSum,role_fst_classSum]
    linarith
  · intro phi v
    have h := (mem_H0sub mu _).mp ((inH0_iff mu hmu1 _).mp (hH0 phi))
    have h0 := h.2 v
    simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul] at h0
    unfold classMass
    rw [role_snd_classSum,role_snd_classSum]
    linarith

end D27

section S2Combination

variable {X S U E I J K : Type*}
  [Fintype X] [Fintype S] [DecidableEq S] [Fintype U] [DecidableEq U]
  [Fintype E] [Fintype I] [Fintype J] [Fintype K]

/- Paper statement 339 (partial). -/
theorem S2v_unnormalized_roles (sigma : X→S) (role : X→U)
    (P : X→ℝ) (hT : 0<zoneTotal P)
    (D : S→I→ℝ) (a : U→J→ℝ) (da : U→J→K→ℝ) (A : I→J→ℝ)
    (hind : ClassIndependentRole sigma role (zoneWeight P)) :
    let w := zoneWeight P
    (∀ i j,∑ x,P x*(D (sigma x) i-∑ y,w y*D (sigma y) i)*a (role x) j=0) ∧
    (∀ k,∑ x,∑ i,P x*(D (sigma x) i-∑ y,w y*D (sigma y) i)*
      (∑ j,A i j*da (role x) j k)=0) := by
  dsimp only
  let w := zoneWeight P
  have hw := zoneWeight_total P hT.ne'
  have hp (x : X) : P x=zoneTotal P*w x := by
    unfold w zoneWeight
    field_simp [hT.ne']
  constructor
  · intro i j
    have hz := congrFun (congrFun (single_role_class_force sigma role w D a hw hind) i) j
    change (∑ x,w x*(D (sigma x) i-∑ y,w y*D (sigma y) i)*a (role x) j)=0 at hz
    calc
      _ = zoneTotal P*(∑ x,w x*(D (sigma x) i-∑ y,w y*D (sigma y) i)*a (role x) j) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro x hx
        conv_lhs => rw [hp x]
        ring
      _=0 := by rw [hz,mul_zero]
  · intro k
    have hz := single_role_setting_force sigma role w D
      (fun u i k=>∑ j,A i j*da u j k) hw hind k
    calc
      _ = zoneTotal P*(∑ x,∑ i,w x*(D (sigma x) i-∑ y,w y*D (sigma y) i)*
          (∑ j,A i j*da (role x) j k)) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro x hx
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i hi
        conv_lhs => rw [hp x]
        ring
      _=0 := by rw [hz,mul_zero]

/- Paper statement 339 (partial). -/
theorem S2v_sum_elements (force : E→I→J→ℝ) (setting : E→K→ℝ)
    (hF : ∀ e i j,force e i j=0) (hS : ∀ e k,setting e k=0) :
    (∀ i j,∑ e,force e i j=0) ∧ (∀ k,∑ e,setting e k=0) := by
  exact ⟨fun i j=>by simp [hF],fun k=>by simp [hS]⟩

end S2Combination

section LastBoundary

variable {X S A I : Type*} [Fintype X] [Fintype S] [DecidableEq S]
  [Fintype A] [Fintype I]

/- Paper statement 340 (partial). -/
theorem last_boundary_class_force (sigma : X→S) (P : X→ℝ)
    (p q : X→A→ℝ) (W : A→I→ℝ)
    (s : S) (i : I) (hm : classMass sigma P s≠0) :
    classSum sigma (fun x=>P x*∑ a,W a i*(q x a-p x a)) s=
      classMass sigma P s*∑ a,W a i*
        (classMean sigma P (fun x=>q x a) s-
          classMean sigma P (fun x=>p x a) s) := by
  calc
    _=∑ a,W a i*(classSum sigma (fun x=>P x*q x a) s-
        classSum sigma (fun x=>P x*p x a) s) := by
      unfold classSum
      simp only [← Finset.sum_filter,Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro a ha
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x hx
      ring
    _=_ := by
      simp_rw [← classMean_mass sigma P _ s hm]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a ha
      ring

end LastBoundary

section Activation

variable {X I J : Type*} [Fintype X] [DecidableEq X]
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

/- Paper statement 331 (partial). -/
theorem inactive_matrix_step_nonzero (M : I→J→ℝ) (η : ℝ)
    (hη : 0<η) (hm : ∃ i j,M i j≠0) :
    (fun i j=>-η*M i j)≠(0:I→J→ℝ) := by
  obtain ⟨i,j,hij⟩ := hm
  intro hz
  have h := congrFun (congrFun hz i) j
  change -η*M i j=0 at h
  exact (mul_ne_zero (neg_ne_zero.mpr hη.ne') hij) h

/- Paper statements 330 (full), 331 (partial). -/
theorem inactive_step_frobenius_bound (R : (X→I→ℝ)→ℝ) (b : X→I→ℝ)
    (a : X→J→ℝ) (L : (X→I→ℝ)→L[ℝ] ℝ)
    (hR : HasFDerivAt R L b) (hm : ∃ i j,matrixSignal L a i j≠0)
    (η Λ : ℝ) (hη : 0<η) (hΛ : 0≤Λ) (hstep : Λ*η≤1)
    (f' : ℝ→ℝ)
    (hd : ∀ t∈Icc (0:ℝ) (η*frobeniusNorm (matrixSignal L a)),
      HasDerivAt (inactiveFrobeniusCurve R b a L) (f' t) t)
    (hlip : ∀ t∈Icc (0:ℝ) (η*frobeniusNorm (matrixSignal L a)),
      |f' t-f' 0|≤Λ*t) :
    R (slotTable b (fun i j=>-η*matrixSignal L a i j) a)≤
      R b-η/2*(frobeniusNorm (matrixSignal L a))^2 := by
  let M := matrixSignal L a
  let n := frobeniusNorm M
  have hn : 0<n := frobeniusNorm_pos M hm
  have hτ : 0≤η*n := mul_nonneg hη.le hn.le
  have h0 : f' 0= -n := (hd 0 ⟨le_rfl,hτ⟩).deriv.symm.trans
    (actual_inactive_matrix_variation R b a L hR hm).deriv
  have H := inactive_descent_bound (inactiveFrobeniusCurve R b a L) f'
    n Λ (η*n) hτ hΛ h0 hd hlip
  rw [inactive_frobenius_curve_zero] at H
  have he : inactiveFrobeniusCurve R b a L (η*n)=
      R (slotTable b (fun i j=>-η*M i j) a) := by
    unfold inactiveFrobeniusCurve
    apply congrArg R
    apply congrArg (fun B => slotTable b B a)
    funext i j
    change (η*n)*(-M i j/n)= -η*M i j
    field_simp [hn.ne']
    <;> ring
  rw [he] at H
  have hs : Λ*(η*n)^2/2≤η*n^2/2 := by
    have hmul := mul_le_mul_of_nonneg_right hstep (mul_nonneg hη.le (sq_nonneg n))
    nlinarith
  change _≤R b-η/2*n^2
  nlinarith

end Activation

end

end LTIntRelease.LTInt.P05

