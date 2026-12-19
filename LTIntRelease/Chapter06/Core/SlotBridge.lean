/- Formation and reuse of semantic structures.
Related numbered paper statements: 321, 322, 328, 329, 331, 332, 333. -/
import LTIntRelease.Chapter06.Core.InactiveStep

import LTIntRelease.Chapter06.Core.LanguageSignal

import Mathlib.Analysis.Calculus.LocalExtr.Basic

namespace LTIntRelease.LTInt.P05

open Finset Set Filter

open scoped BigOperators Topology

noncomputable section

section Coordinate

variable {X I : Type*} [Fintype X] [Fintype I] [DecidableEq X] [DecidableEq I]

def tableBasis (k : X×I) : X → I → ℝ :=
  fun x i => if (x,i)=k then 1 else 0

/- Paper statement 321 (partial). -/
def boundarySensitivity (L : (X → I → ℝ) →L[ℝ] ℝ) (x : X) (i : I) : ℝ :=
  L (tableBasis (x,i))

theorem table_basis_decomposition (v : X → I → ℝ) :
    v=∑ k : X×I,v k.1 k.2 • tableBasis k := by
  classical
  funext x i
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,tableBasis,mul_ite,mul_one,mul_zero]
  rw [Finset.sum_eq_single (x,i)]
  · simp
  · intro k hk hne
    simp [Ne.symm hne]
  · intro hn
    exact (hn (mem_univ _)).elim

-- Delta is the actual derivative evaluated on a physical coordinate, not
-- an additional vector supplied independently of the differentiated risk.

/- Paper statements 321 (partial), 322 (full). -/
theorem boundary_covector_eq (L : (X → I → ℝ) →L[ℝ] ℝ)
    (v : X → I → ℝ) :
    L v=∑ x,∑ i,boundarySensitivity L x i*v x i := by
  classical
  calc
    _ = L (∑ k : X×I,v k.1 k.2 • tableBasis k) :=
      congrArg L (table_basis_decomposition v)
    _ = ∑ k : X×I,v k.1 k.2*boundarySensitivity L k.1 k.2 := by
      simp [map_sum,map_smul,boundarySensitivity,smul_eq_mul]
    _ = _ := by
      rw [Fintype.sum_prod_type]
      simp_rw [mul_comm]

end Coordinate

section Slot

variable {X I J : Type*} [Fintype X] [Fintype I] [Fintype J]
  [DecidableEq X] [DecidableEq I] [DecidableEq J]

def matrixSignal (L : (X → I → ℝ) →L[ℝ] ℝ)
    (a : X → J → ℝ) (i : I) (j : J) : ℝ :=
  ∑ x,boundarySensitivity L x i*a x j

-- The derivative bound follows by differentiating the actual independent
-- slot and composing with the derivative of the actual boundary risk.

/- Paper statements 328 (partial), 329 (full), 331 (partial). -/
theorem slot_matrix_direction (R : (X → I → ℝ) → ℝ)
    (b : X → I → ℝ) (A dA : I → J → ℝ) (a : X → J → ℝ)
    (L : (X → I → ℝ) →L[ℝ] ℝ)
    (hR : HasFDerivAt R L (slotTable b A a)) :
    HasDerivAt (fun t : ℝ => R (slotTable b (A+t • dA) a))
      (∑ i,∑ j,matrixSignal L a i j*dA i j) 0 := by
  have hA : ∀ i j,HasDerivAt (fun t : ℝ => (A+t • dA) i j) (dA i j) 0 := by
    intro i j
    simpa [Pi.add_apply,Pi.smul_apply,smul_eq_mul] using
      ((hasDerivAt_id (0:ℝ)).mul_const (dA i j)).const_add (A i j)
  have ha : ∀ x j,HasDerivAt (fun _ : ℝ => a x j) (0:ℝ) 0 :=
    fun x j => hasDerivAt_const _ _
  have hc := slotTable_curve_derivative b (fun t : ℝ => A+t • dA)
    (fun _ => a) dA (fun _ _ => 0) 0 hA ha
  have hc' : HasDerivAt (fun t : ℝ => slotTable b (A+t • dA) a)
      (fun x i => ∑ j,dA i j*a x j) 0 := by
    simpa using hc
  have hR' : HasFDerivAt R L (slotTable b (A+(0:ℝ) • dA) a) := by
    simpa using hR
  have H := hR'.comp_hasDerivAt 0 hc'
  rw [boundary_covector_eq] at H
  rw [matrix_direction_pairing] at H
  exact H

-- Settings may have an arbitrary differentiable curve; the feature
-- derivative is produced by the actual a along that curve.

/- Paper statements 328 (partial), 329 (full). -/
theorem slot_setting_direction (R : (X → I → ℝ) → ℝ)
    (b : X → I → ℝ) (A : I → J → ℝ)
    (a : ℝ → X → J → ℝ) (da : X → J → ℝ)
    (L : (X → I → ℝ) →L[ℝ] ℝ)
    (hR : HasFDerivAt R L (slotTable b A (a 0)))
    (ha : ∀ x j,HasDerivAt (fun t => a t x j) (da x j) 0) :
    HasDerivAt (fun t : ℝ => R (slotTable b A (a t)))
      (∑ x,∑ i,boundarySensitivity L x i*∑ j,A i j*da x j) 0 := by
  have hA : ∀ i j,HasDerivAt (fun _ : ℝ => A i j) (0:ℝ) 0 :=
    fun i j => hasDerivAt_const _ _
  have hc := slotTable_curve_derivative b (fun _ : ℝ => A) a
    (fun _ _ => 0) da 0 hA ha
  have hc' : HasDerivAt (fun t : ℝ => slotTable b A (a t))
      (fun x i => ∑ j,A i j*da x j) 0 := by simpa using hc
  have H := hR.comp_hasDerivAt 0 hc'
  rw [boundary_covector_eq] at H
  exact H

-- Local minimum of the WHOLE risk restricted to a real independent slot.
-- No stationarity of the risk on an individual semantic zone is assumed.

theorem slot_matrix_local_balance (R : (X → I → ℝ) → ℝ)
    (b : X → I → ℝ) (A : I → J → ℝ) (a : X → J → ℝ)
    (L : (X → I → ℝ) →L[ℝ] ℝ)
    (hR : HasFDerivAt R L (slotTable b A a))
    (hmin : IsLocalMin (fun A' => R (slotTable b A' a)) A) :
    ∀ i j,matrixSignal L a i j=0 := by
  intro i j
  let dA : I → J → ℝ := tableBasis (i,j)
  let path : ℝ → I → J → ℝ := fun t => A+t • dA
  have hp : Continuous path := continuous_const.add (continuous_id.smul continuous_const)
  have hmin' : IsLocalMin (fun A' => R (slotTable b A' a)) (path 0) := by
    simpa [path] using hmin
  have hline : IsLocalMin (fun t : ℝ => R (slotTable b (path t) a)) 0 :=
    hmin'.comp_continuous hp.continuousAt
  have H := hline.hasDerivAt_eq_zero (slot_matrix_direction R b A dA a L hR)
  have he : (∑ u,∑ v,matrixSignal L a u v*dA u v)=matrixSignal L a i j := by
    classical
    dsimp [dA,tableBasis]
    simp [Prod.mk.injEq,mul_ite, ite_and]
  rwa [he] at H

theorem slot_setting_local_balance (R : (X → I → ℝ) → ℝ)
    (b : X → I → ℝ) (A : I → J → ℝ)
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (feature : W → X → J → ℝ) (w0 : W) (path : ℝ → W)
    (hpath0 : path 0=w0) (hp : ContinuousAt path 0)
    (da : X → J → ℝ) (L : (X → I → ℝ) →L[ℝ] ℝ)
    (ha : ∀ x j,HasDerivAt (fun t => feature (path t) x j) (da x j) 0)
    (hR : HasFDerivAt R L (slotTable b A (feature w0)))
    (hmin : IsLocalMin (fun w => R (slotTable b A (feature w))) w0) :
    (∑ x,∑ i,boundarySensitivity L x i*∑ j,A i j*da x j)=0 := by
  have hmin' : IsLocalMin (fun w => R (slotTable b A (feature w))) (path 0) := by
    rwa [hpath0]
  have hline : IsLocalMin (fun t => R (slotTable b A (feature (path t)))) 0 :=
    hmin'.comp_continuous hp
  have hR' : HasFDerivAt R L (slotTable b A (feature (path 0))) := by
    rwa [hpath0]
  exact hline.hasDerivAt_eq_zero
    (slot_setting_direction R b A (feature ∘ path) da L hR' ha)

end Slot

section Working

variable {X U I J W : Type*} [Fintype X] [Fintype U] [DecidableEq U]
  [Fintype I] [Fintype J]

-- B(a): the entire parameter setting family must span all reached input
-- tables. This does not equate one feature vector to all possible inputs.

/- Paper statements 328 (partial), 332 (partial), 333 (full). -/
theorem grouped_visibility_iff (u : X → U) (delta : X → I → ℝ)
    (a : W → U → J → ℝ)
    (hspan : Submodule.span ℝ
        (Set.range (fun wj : W×J => fun v => a wj.1 v wj.2))=⊤) :
    (∀ w i j,∑ x,delta x i*a w (u x) j=0) ↔
      ∀ v i,classSum u (fun x => delta x i) v=0 := by
  constructor
  · intro h v i
    apply (invisible_iff_fiber_zero (fun v => classSum u (fun x => delta x i) v)
      (fun wj : W×J => fun v => a wj.1 v wj.2) hspan).mp
    · intro wj
      rw [← classSum_mul_right u (fun x => delta x i) (fun v => a wj.1 v wj.2)]
      exact h wj.1 i wj.2
  · intro h w i j
    rw [classSum_mul_right u (fun x => delta x i) (fun v => a w v j)]
    simp [h]

/- Paper statements 332 (partial), 333 (full). -/
theorem injective_input_fiber (u : X → U) (hu : Function.Injective u)
    (delta : X → I → ℝ) (x : X) (i : I) :
    classSum u (fun y => delta y i) (u x)=delta x i := by
  classical
  unfold classSum
  simp_rw [hu.eq_iff]
  simp

-- B(a,b) imply an actual nonzero coordinate of M whenever δ is nonzero.

/- Paper statement 333 (full). -/
theorem visible_of_nonzero_sensitivity (u : X → U) (hu : Function.Injective u)
    (delta : X → I → ℝ) (a : W → U → J → ℝ)
    (hspan : Submodule.span ℝ
      (Set.range (fun wj : W×J => fun v => a wj.1 v wj.2))=⊤)
    (hn : ∃ x i,delta x i≠0) :
    ∃ w i j,(∑ x,delta x i*a w (u x) j)≠0 := by
  classical
  by_contra h
  push_neg at h
  have hb := (grouped_visibility_iff u delta a hspan).mp h
  obtain ⟨x,i,hi⟩ := hn
  exact hi ((injective_input_fiber u hu delta x i).symm.trans (hb (u x) i))

end Working

end

end LTIntRelease.LTInt.P05

