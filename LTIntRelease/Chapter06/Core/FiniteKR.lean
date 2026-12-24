/- Formation and reuse of semantic structures.
In the paper: Section 6.7.
Related paper statements: Theorem 639. -/
import LTIntRelease.Chapter06.Core.FiniteFarkas
import LTIntRelease.Chapter06.Core.FiniteTransport

namespace LTIntRelease.LTInt.P05
open Finset Set
open scoped BigOperators
noncomputable section

section IndexedFarkas
variable {R V : Type*} [Fintype R] [Fintype V]

-- Relabel BOTH the rows and variables using finite equivalences.
-- This also removes the universe restriction of the core induction.
theorem finite_farkas_indexed (A : R→V→ℝ) (b : R→ℝ)
    (hf : ¬∃ x : V→ℝ,∀ r,(∑ v,A r v*x v)≤b r) :
    ∃ w : R→ℝ,(∀ r,0≤w r) ∧ (∀ v,∑ r,w r*A r v=0) ∧
      (∑ r,w r*b r)<0 := by
  classical
  let er := Fintype.equivFin R
  let ev := Fintype.equivFin V
  let A' : Fin (Fintype.card R)→Fin (Fintype.card V)→ℝ :=
    fun r v=>A (er.symm r) (ev.symm v)
  let b' : Fin (Fintype.card R)→ℝ := fun r=>b (er.symm r)
  have h' : ¬LinearFeasible A' b' := by
    rintro ⟨x,hx⟩
    apply hf
    refine ⟨fun v=>x (ev v),?_⟩
    intro r
    have hh := hx (er r)
    have he := ev.sum_comp (fun j=>A r (ev.symm j)*x j)
    simp only [Equiv.symm_apply_apply] at he
    rw [he]
    simpa [A',b'] using hh
  obtain ⟨w,hw⟩ := finite_farkas_infeasible (Fintype.card V)
    (Fin (Fintype.card R)) A' b' h'
  refine ⟨fun r=>w (er r),fun r=>hw.1 (er r),?_,?_⟩
  · intro v
    have hh := er.sum_comp (fun r=>w r*A (er.symm r) v)
    simp only [Equiv.symm_apply_apply] at hh
    rw [hh]
    simpa [A'] using hw.2.1 (ev v)
  · have hh := er.sum_comp (fun r=>w r*b (er.symm r))
    simp only [Equiv.symm_apply_apply] at hh
    rw [hh]
    exact hw.2.2

end IndexedFarkas

section TransportDual
variable {I J E : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  [PseudoMetricSpace E]

def dualObjective (p : I→ℝ) (q : J→ℝ) (a : I→ℝ) (b : J→ℝ) : ℝ :=
  (∑ i,p i*a i)+(∑ j,q j*b j)

def dualTransportRow (p : I→ℝ) (q : J→ℝ) :
    Option (I×J)→Sum I J→ℝ
  | none,.inl i => -p i
  | none,.inr j => -q j
  | some (i,j),.inl k => if k=i then 1 else 0
  | some (i,j),.inr k => if k=j then 1 else 0

def dualTransportRhs (x : I→E) (y : J→E) (v : ℝ) : Option (I×J)→ℝ
  | none => -v
  | some (i,j) => dist (x i) (y j)

theorem dual_transport_row_sum (p : I→ℝ) (q : J→ℝ)
    (v : Sum I J→ℝ) (i : I) (j : J) :
    (∑ k,dualTransportRow p q (some (i,j)) k*v k)=v (.inl i)+v (.inr j) := by
  classical
  rw [Fintype.sum_sum_type]
  simp [dualTransportRow,ite_mul]

theorem dual_transport_objective_row (p : I→ℝ) (q : J→ℝ) (v : Sum I J→ℝ) :
    (∑ k,dualTransportRow p q none k*v k)=
      -dualObjective p q (fun i=>v (.inl i)) (fun j=>v (.inr j)) := by
  rw [Fintype.sum_sum_type]
  simp [dualTransportRow,dualObjective,neg_mul,Finset.sum_neg_distrib,neg_add,add_comm]

theorem dual_transport_left_certificate (p : I→ℝ) (q : J→ℝ)
    (w : Option (I×J)→ℝ) (i : I) :
    (∑ r,w r*dualTransportRow p q r (.inl i))=
      -w none*p i+∑ j,w (some (i,j)) := by
  classical
  rw [Fintype.sum_option,Fintype.sum_prod_type]
  simp only [dualTransportRow]
  have he : (∑ k,∑ j,w (some (k,j))*(if i=k then 1 else 0))=
      ∑ j,w (some (i,j)) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j hj
    simp [mul_ite,eq_comm]
  rw [he]
  ring

theorem dual_transport_right_certificate (p : I→ℝ) (q : J→ℝ)
    (w : Option (I×J)→ℝ) (j : J) :
    (∑ r,w r*dualTransportRow p q r (.inr j))=
      -w none*q j+∑ i,w (some (i,j)) := by
  classical
  rw [Fintype.sum_option,Fintype.sum_prod_type]
  simp only [dualTransportRow]
  have he : (∑ i,∑ k,w (some (i,k))*(if j=k then 1 else 0))=
      ∑ i,w (some (i,j)) := by
    apply Finset.sum_congr rfl
    intro i hi
    simp [mul_ite,eq_comm]
  rw [he]
  ring

theorem dual_transport_rhs_sum (x : I→E) (y : J→E)
    (w : Option (I×J)→ℝ) (v : ℝ) :
    (∑ r,w r*dualTransportRhs x y v r)=
      -w none*v+∑ i,∑ j,w (some (i,j))*dist (x i) (y j) := by
  rw [Fintype.sum_option,Fintype.sum_prod_type]
  simp [dualTransportRhs,mul_neg,neg_mul]

theorem coupling_cost_above_inf (p : I→ℝ) (q : J→ℝ) (x : I→E) (y : J→E)
    (c : FiniteCoupling p q) :
    finiteW1 p q x y≤couplingCost c x y := by
  unfold finiteW1
  apply csInf_le
  · refine ⟨0,?_⟩
    rintro z ⟨d,rfl⟩
    exact couplingCost_nonneg d x y
  · exact ⟨c,rfl⟩

theorem transport_dual_weak (p : I→ℝ) (q : J→ℝ) (x : I→E) (y : J→E)
    (c0 : FiniteCoupling p q) (a : I→ℝ) (b : J→ℝ)
    (h : ∀ i j,a i+b j≤dist (x i) (y j)) :
    dualObjective p q a b≤finiteW1 p q x y := by
  unfold finiteW1
  apply le_csInf
  · exact ⟨_, c0, rfl⟩
  rintro z ⟨c,rfl⟩
  have he : dualObjective p q a b=
      ∑ i,∑ j,c.mass i j*(a i+b j) := by
    unfold dualObjective
    simp only [mul_add,Finset.sum_add_distrib]
    congr 1
    · apply Finset.sum_congr rfl
      intro i hi
      rw [← Finset.sum_mul,c.left i]
    · rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j hj
      rw [← Finset.sum_mul,c.right j]
  rw [he]
  exact Finset.sum_le_sum (fun i _=>Finset.sum_le_sum
    (fun j _=>mul_le_mul_of_nonneg_left (h i j) (c.nonneg i j)))

-- Strong finite transportation duality. An infeasible dual at the
-- primal infimum would give an actual cheaper coupling via Farkas.
-- No primal optimum, compactness or imported LP theorem is assumed.
theorem transport_dual_attained (p : I→ℝ) (q : J→ℝ) (x : I→E) (y : J→E)
    (c0 : FiniteCoupling p q) :
    ∃ a : I→ℝ,∃ b : J→ℝ,
      (∀ i j,a i+b j≤dist (x i) (y j)) ∧
      dualObjective p q a b=finiteW1 p q x y := by
  classical
  let W := finiteW1 p q x y
  let A := dualTransportRow p q
  let B := dualTransportRhs x y W
  have hfeas : ∃ v : Sum I J→ℝ,∀ r,(∑ k,A r k*v k)≤B r := by
    by_contra hf
    obtain ⟨w,hw,hzero,hneg⟩ := finite_farkas_indexed A B hf
    have hneg' : -w none*W+∑ i,∑ j,w (some (i,j))*dist (x i) (y j)<0 := by
      change (∑ r,w r*dualTransportRhs x y W r)<0 at hneg
      rwa [dual_transport_rhs_sum] at hneg
    have hn : 0<w none := by
      by_contra hn
      have hz : w none=0 := le_antisymm (le_of_not_gt hn) (hw none)
      rw [hz,neg_zero,zero_mul,zero_add] at hneg'
      have hnon : 0≤∑ i,∑ j,w (some (i,j))*dist (x i) (y j) :=
        Finset.sum_nonneg (fun i _=>Finset.sum_nonneg
          (fun j _=>mul_nonneg (hw (some (i,j))) dist_nonneg))
      linarith
    have hleft : ∀ i,∑ j,w (some (i,j))=w none*p i := by
      intro i
      have hh := hzero (Sum.inl i)
      change (∑ r,w r*dualTransportRow p q r (.inl i))=0 at hh
      rw [dual_transport_left_certificate] at hh
      linarith
    have hright : ∀ j,∑ i,w (some (i,j))=w none*q j := by
      intro j
      have hh := hzero (Sum.inr j)
      change (∑ r,w r*dualTransportRow p q r (.inr j))=0 at hh
      rw [dual_transport_right_certificate] at hh
      linarith
    let c : FiniteCoupling p q :=
      { mass := fun i j=>w (some (i,j))/w none
        nonneg := fun i j=>div_nonneg (hw (some (i,j))) hn.le
        left := fun i=>by rw [← Finset.sum_div,hleft i]; field_simp [hn.ne']
        right := fun j=>by rw [← Finset.sum_div,hright j]; field_simp [hn.ne'] }
    have hcost : couplingCost c x y=
        (∑ i,∑ j,w (some (i,j))*dist (x i) (y j))/w none := by
      unfold couplingCost
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro j hj
      dsimp [c]
      ring
    have hh : couplingCost c x y<W := by
      rw [hcost]
      apply (div_lt_iff₀ hn).mpr
      linarith
    exact (not_lt_of_ge (coupling_cost_above_inf p q x y c)) hh
  obtain ⟨v,hv⟩ := hfeas
  let a := fun i=>v (Sum.inl i)
  let b := fun j=>v (Sum.inr j)
  have hab : ∀ i j,a i+b j≤dist (x i) (y j) := by
    intro i j
    have h := hv (some (i,j))
    change (∑ k,dualTransportRow p q (some (i,j)) k*v k)≤dist (x i) (y j) at h
    rw [dual_transport_row_sum] at h
    exact h
  have hw : W≤dualObjective p q a b := by
    have h := hv none
    change (∑ k,dualTransportRow p q none k*v k)≤-W at h
    rw [dual_transport_objective_row] at h
    linarith
  exact ⟨a,b,hab,le_antisymm (transport_dual_weak p q x y c0 a b hab) hw⟩

end TransportDual

section MetricDual
variable {D E : Type*} [Fintype D] [DecidableEq D] [Nonempty D]
  [PseudoMetricSpace E]

def metricPotential (e : D→E) (b : D→ℝ) (i : D) : ℝ := by
  classical
  exact ((Finset.univ : Finset D).image (fun j=>dist (e i) (e j)-b j)).min'
    ((Finset.univ_nonempty : (Finset.univ : Finset D).Nonempty).image _)

theorem metricPotential_le (e : D→E) (b : D→ℝ) (i j : D) :
    metricPotential e b i≤dist (e i) (e j)-b j := by
  classical
  unfold metricPotential
  exact Finset.min'_le _ _ (Finset.mem_image.mpr ⟨j,mem_univ _,rfl⟩)

theorem metricPotential_attained (e : D→E) (b : D→ℝ) (i : D) :
    ∃ j,metricPotential e b i=dist (e i) (e j)-b j := by
  classical
  have hm : metricPotential e b i∈
      (Finset.univ : Finset D).image (fun j=>dist (e i) (e j)-b j) := by
    unfold metricPotential
    exact Finset.min'_mem _ _
  obtain ⟨j,_,hj⟩ := Finset.mem_image.mp hm
  exact ⟨j,hj.symm⟩

theorem metricPotential_lipschitz (e : D→E) (b : D→ℝ) (i j : D) :
    |metricPotential e b i-metricPotential e b j|≤dist (e i) (e j) := by
  have h : ∀ u v,metricPotential e b u-metricPotential e b v≤dist (e u) (e v) := by
    intro u v
    obtain ⟨k,hk⟩ := metricPotential_attained e b v
    have h1 := metricPotential_le e b u k
    have h2 := dist_triangle (e u) (e v) (e k)
    linarith
  apply abs_le.mpr
  refine ⟨?_,h i j⟩
  have hh := h j i
  rw [dist_comm] at hh
  linarith

-- Finite KR duality with an attaining potential for arbitrary finite
-- measures of equal mass admitting a coupling, including zero mass.
/- Paper: Theorem 639 "Repeated recognition after deletion" (Section 6.7). -/
theorem finite_KR_attained (p q : D→ℝ) (e : D→E)
    (hp : ∀ i,0≤p i) (hq : ∀ i,0≤q i) (c0 : FiniteCoupling p q) :
    ∃ phi : D→ℝ,(∀ i j,|phi i-phi j|≤dist (e i) (e j)) ∧
      (∑ i,(p i-q i)*phi i)=finiteW1 p q e e := by
  obtain ⟨a,b,hab,hw⟩ := transport_dual_attained p q e e c0
  let phi := metricPotential e b
  have ha : ∀ i,a i≤phi i := by
    intro i
    obtain ⟨j,hj⟩ := metricPotential_attained e b i
    change a i≤ metricPotential e b i
    rw [hj]
    linarith [hab i j]
  have hb : ∀ i,b i≤-phi i := by
    intro i
    have hh := metricPotential_le e b i i
    rw [dist_self,zero_sub] at hh
    linarith
  have hobj : dualObjective p q a b≤dualObjective p q phi (fun i=>-phi i) :=
    add_le_add (Finset.sum_le_sum (fun i _=>mul_le_mul_of_nonneg_left (ha i) (hp i)))
      (Finset.sum_le_sum (fun i _=>mul_le_mul_of_nonneg_left (hb i) (hq i)))
  have hd := transport_dual_weak p q e e c0 phi (fun i=>-phi i)
    (fun i j=>by
      have h := metricPotential_lipschitz e b i j
      simpa [sub_eq_add_neg] using (le_abs_self (phi i-phi j)).trans h)
  have he : dualObjective p q phi (fun i=>-phi i)=
      ∑ i,(p i-q i)*phi i := by
    unfold dualObjective
    simp only [sub_mul, Finset.sum_sub_distrib, mul_neg, Finset.sum_neg_distrib, sub_eq_add_neg, add_mul, neg_mul, Finset.sum_add_distrib]
  refine ⟨phi,metricPotential_lipschitz e b,?_⟩
  rw [hw,he] at hobj
  rw [he] at hd
  exact le_antisymm hd hobj

end MetricDual
end
end LTIntRelease.LTInt.P05
