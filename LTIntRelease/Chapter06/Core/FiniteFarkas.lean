/- Formation and reuse of semantic structures. -/
/- Formation and reuse of semantic structures. -/
/- Formation and reuse of semantic structures. -/
import Mathlib

namespace LTIntRelease.LTInt.P05
open Finset
open scoped BigOperators
noncomputable section

section FiniteInterval
variable {I : Type*} [Fintype I] [DecidableEq I]

-- Existence of a scalar satisfying finitely many one-dimensional
-- inequalities. No compactness of an unbounded feasible set is needed.
theorem finite_interval_feasible (a d : I→ℝ)
    (hzero : ∀ i,a i=0→0≤d i)
    (hpair : ∀ i j,0<a i→a j<0→d j/a j≤d i/a i) :
    ∃ z:ℝ,∀ i,a i*z≤d i := by
  classical
  let lo := (univ.filter (fun i=>a i<0)).image (fun i=>d i/a i)
  let hi := (univ.filter (fun i=>0<a i)).image (fun i=>d i/a i)
  by_cases hl : lo.Nonempty
  · let z := lo.max' hl
    have hzm : z∈lo := Finset.max'_mem lo hl
    obtain ⟨j,hj,hzj⟩ := Finset.mem_image.mp hzm
    have hjneg : a j<0 := (Finset.mem_filter.mp hj).2
    refine ⟨z,?_⟩
    intro i
    rcases lt_trichotomy (a i) 0 with hn|hz|hp
    · have hm : d i/a i∈lo :=
        Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨mem_univ _,hn⟩,rfl⟩
      have hh : d i/a i≤z := Finset.le_max' lo _ hm
      have ht := (div_le_iff_of_neg hn).mp hh
      linarith
    · rw [hz,zero_mul]
      exact hzero i hz
    · have hh : z≤d i/a i := by rw [← hzj]; exact hpair i j hp hjneg
      have ht := (le_div_iff₀ hp).mp hh
      linarith
  · by_cases hu : hi.Nonempty
    · let z := hi.min' hu
      refine ⟨z,?_⟩
      intro i
      rcases lt_trichotomy (a i) 0 with hn|hz|hp
      · exfalso
        apply hl
        exact ⟨d i/a i,Finset.mem_image.mpr
          ⟨i,Finset.mem_filter.mpr ⟨mem_univ _,hn⟩,rfl⟩⟩
      · rw [hz,zero_mul]
        exact hzero i hz
      · have hh : d i/a i∈hi :=
          Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨mem_univ _,hp⟩,rfl⟩
        have ht := (le_div_iff₀ hp).mp (Finset.min'_le hi _ hh)
        linarith
    · refine ⟨0,?_⟩
      intro i
      have hz : a i=0 := by
        rcases lt_trichotomy (a i) 0 with hn|hz|hp
        · exact False.elim (hl ⟨d i/a i,Finset.mem_image.mpr
            ⟨i,Finset.mem_filter.mpr ⟨mem_univ _,hn⟩,rfl⟩⟩)
        · exact hz
        · exact False.elim (hu ⟨d i/a i,Finset.mem_image.mpr
            ⟨i,Finset.mem_filter.mpr ⟨mem_univ _,hp⟩,rfl⟩⟩)
      rw [mul_zero]
      exact hzero i hz

end FiniteInterval

section Eliminate
variable {I : Type*} [Fintype I] [DecidableEq I]

def unitRow (i j : I) : ℝ := if j=i then 1 else 0

theorem unitRow_dot (i : I) (f : I→ℝ) :
    ∑ j,unitRow i j*f j=f i := by
  classical
  simp [unitRow,ite_mul]

-- Fourier-Motzkin rows: zero-coefficient rows plus nonnegative
-- combinations of a positive row with a negative row. Invalid rows
-- are represented by zero. This avoids a changing finite subtype.
abbrev ElimRows (I : Type*) := Sum I (I×I)

def elimWeight (a : I→ℝ) (r : ElimRows I) (j : I) : ℝ :=
  match r with
  | .inl i => if a i=0 then unitRow i j else 0
  | .inr (i,k) =>
    if 0<a i ∧ a k<0 then (-a k)*unitRow i j+a i*unitRow k j else 0

theorem elimWeight_nonneg (a : I→ℝ) (r : ElimRows I) (j : I) :
    0≤elimWeight a r j := by
  cases r with
  | inl i =>
    unfold elimWeight unitRow
    by_cases h : a i=0 <;> simp [h] <;> split <;> norm_num
  | inr p =>
    obtain ⟨i,k⟩ := p
    simp only [elimWeight]
    split
    · rename_i hp
      have hunit : ∀ t,0≤unitRow t j := by intro t; simp [unitRow]; split <;> norm_num
      exact add_nonneg (mul_nonneg (by linarith [hp.2]) (hunit i))
        (mul_nonneg hp.1.le (hunit k))
    · norm_num

theorem elimWeight_dot (a f : I→ℝ) (r : ElimRows I) :
    (∑ j,elimWeight a r j*f j)=
      match r with
      | .inl i => if a i=0 then f i else 0
      | .inr (i,k) => if 0<a i ∧ a k<0 then (-a k)*f i+a i*f k else 0 := by
  cases r with
  | inl i =>
    by_cases h : a i=0
    · simp [elimWeight,h,unitRow_dot]
    · simp [elimWeight,h]
  | inr p =>
    obtain ⟨i,k⟩ := p
    by_cases h : 0<a i ∧ a k<0
    · simp only [elimWeight,h,and_self,if_true,add_mul,Finset.sum_add_distrib]
      have h1 : (∑ j,(-a k)*unitRow i j*f j)=(-a k)*f i := by
        simp_rw [mul_assoc]
        rw [← Finset.mul_sum,unitRow_dot]
      have h2 : (∑ j,a i*unitRow k j*f j)=a i*f k := by
        simp_rw [mul_assoc]
        rw [← Finset.mul_sum,unitRow_dot]
      rw [h1,h2]
    · simp [elimWeight,h]

theorem elimWeight_cancels (a : I→ℝ) (r : ElimRows I) :
    ∑ j,elimWeight a r j*a j=0 := by
  rw [elimWeight_dot]
  cases r with
  | inl i => split <;> simp_all
  | inr p => obtain ⟨i,k⟩ := p; simp only; split <;> ring

-- A finite system of linear inequalities in n real variables.
def LinearFeasible {n : ℕ} (A : I→Fin n→ℝ) (b : I→ℝ) : Prop :=
  ∃ x : Fin n→ℝ,∀ i,(∑ j,A i j*x j)≤b i

def elimA {n : ℕ} (A : I→Fin (n+1)→ℝ) (r : ElimRows I) (j : Fin n) : ℝ :=
  ∑ i,elimWeight (fun i=>A i 0) r i*A i j.succ

def elimb {n : ℕ} (A : I→Fin (n+1)→ℝ) (b : I→ℝ) (r : ElimRows I) : ℝ :=
  ∑ i,elimWeight (fun i=>A i 0) r i*b i

theorem elim_dot_commute {n : ℕ} (A : I→Fin (n+1)→ℝ)
    (v : Fin n→ℝ) (r : ElimRows I) :
    (∑ i,elimWeight (fun i=>A i 0) r i*(∑ j,A i j.succ*v j))=
      ∑ j,elimA A r j*v j := by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  unfold elimA
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  ring

-- Exact equivalence, including absence of lower or upper bounds.
theorem linearFeasible_elimination {n : ℕ}
    (A : I→Fin (n+1)→ℝ) (b : I→ℝ) :
    LinearFeasible A b ↔ LinearFeasible (elimA A) (elimb A b) := by
  classical
  let a := fun i=>A i 0
  constructor
  · rintro ⟨v,hv⟩
    let u : Fin n→ℝ := fun j=>v j.succ
    refine ⟨u,?_⟩
    intro r
    have hh : (∑ i,elimWeight a r i*(∑ j,A i j*v j))≤
        ∑ i,elimWeight a r i*b i :=
      Finset.sum_le_sum (fun i _=>mul_le_mul_of_nonneg_left (hv i)
        (elimWeight_nonneg a r i))
    simp_rw [Fin.sum_univ_succ,mul_add,Finset.sum_add_distrib,← mul_assoc] at hh
    have hz : (∑ i,(elimWeight a r i*a i)*v 0)=0 := by
      rw [← Finset.sum_mul,elimWeight_cancels,zero_mul]
    rw [hz,zero_add] at hh
    rw [elim_dot_commute A u r] at hh
    exact hh
  · rintro ⟨v,hv⟩
    let d := fun i=>b i-∑ j,A i j.succ*v j
    have hrows : ∀ r : ElimRows I,0≤∑ i,elimWeight a r i*d i := by
      intro r
      dsimp [d]
      simp_rw [mul_sub,Finset.sum_sub_distrib]
      rw [elim_dot_commute A v r]
      exact sub_nonneg.mpr (hv r)
    have hzero : ∀ i,a i=0→0≤d i := by
      intro i hi
      have hh := hrows (Sum.inl i)
      rw [elimWeight_dot] at hh
      simpa [hi] using hh
    have hpairs : ∀ i k,0<a i→a k<0→d k/a k≤d i/a i := by
      intro i k hi hk
      have hh := hrows (Sum.inr (i,k))
      rw [elimWeight_dot] at hh
      simp only [hi,hk,and_self,if_true] at hh
      apply (le_div_iff₀ hi).mpr
      rw [div_mul_eq_mul_div]
      apply (div_le_iff_of_neg hk).mpr
      linarith
    obtain ⟨z,hz⟩ := finite_interval_feasible a d hzero hpairs
    refine ⟨Fin.cons z v,?_⟩
    intro i
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero,Fin.cons_succ]
    have hh := hz i
    dsimp [a,d] at hh
    linarith

end Eliminate

section Farkas
variable {I : Type*} [Fintype I] [DecidableEq I]

def FarkasWitness {n : ℕ} (A : I→Fin n→ℝ) (b : I→ℝ) (w : I→ℝ) : Prop :=
  (∀ i,0≤w i) ∧ (∀ j,∑ i,w i*A i j=0) ∧ (∑ i,w i*b i)<0

-- Weak alternative, derived from the actual row combinations.
theorem farkas_witness_infeasible {n : ℕ} (A : I→Fin n→ℝ) (b : I→ℝ)
    (w : I→ℝ) (hw : FarkasWitness A b w) : ¬LinearFeasible A b := by
  rintro ⟨x,hx⟩
  have hh : (∑ i,w i*(∑ j,A i j*x j))≤∑ i,w i*b i :=
    Finset.sum_le_sum (fun i _=>mul_le_mul_of_nonneg_left (hx i) (hw.1 i))
  have hz : (∑ i,w i*(∑ j,A i j*x j))=0 := by
    simp_rw [Finset.mul_sum,← mul_assoc]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul,hw.2.1,zero_mul]
    simp
  rw [hz] at hh
  exact (not_lt_of_ge hh) hw.2.2

def liftElimWitness {n : ℕ} (A : I→Fin (n+1)→ℝ)
    (v : ElimRows I→ℝ) (i : I) : ℝ :=
  ∑ r,v r*elimWeight (fun i=>A i 0) r i

theorem liftElimWitness_dot {n : ℕ} (A : I→Fin (n+1)→ℝ)
    (v : ElimRows I→ℝ) (f : I→ℝ) :
    (∑ i,liftElimWitness A v i*f i)=
      ∑ r,v r*(∑ i,elimWeight (fun i=>A i 0) r i*f i) := by
  unfold liftElimWitness
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro r hr
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  ring

theorem liftElimWitness_valid {n : ℕ} (A : I→Fin (n+1)→ℝ) (b : I→ℝ)
    (v : ElimRows I→ℝ) (hv : FarkasWitness (elimA A) (elimb A b) v) :
    FarkasWitness A b (liftElimWitness A v) := by
  refine ⟨?_,?_,?_⟩
  · intro i
    unfold liftElimWitness
    exact Finset.sum_nonneg (fun r _=>mul_nonneg (hv.1 r) (elimWeight_nonneg _ r i))
  · intro j
    rw [liftElimWitness_dot]
    refine Fin.cases ?_ (fun k=>?_) j
    · simp_rw [elimWeight_cancels, mul_zero]
      simp
    · exact hv.2.1 k
  · rw [liftElimWitness_dot]
    exact hv.2.2

-- Finite Farkas alternative with arbitrary finite row set at every
-- induction level. No imported LP duality or new axiom.
theorem finite_farkas_infeasible (n : ℕ) :
    ∀ (J : Type) [Fintype J] [DecidableEq J]
      (A : J→Fin n→ℝ) (b : J→ℝ),
      ¬LinearFeasible A b→∃ w:J→ℝ,FarkasWitness A b w := by
  classical
  induction n with
  | zero =>
    intro J _ _ A b hf
    have hb : ∃ j,b j<0 := by
      by_contra h
      push_neg at h
      apply hf
      refine ⟨fun j=>Fin.elim0 j,?_⟩
      intro j
      simpa using h j
    obtain ⟨j,hj⟩ := hb
    refine ⟨unitRow j,?_,?_,?_⟩
    · intro i
      unfold unitRow
      split <;> norm_num
    · intro i
      exact Fin.elim0 i
    · rw [unitRow_dot]
      exact hj
  | succ n ih =>
    intro J _ _ A b hf
    have h' : ¬LinearFeasible (elimA A) (elimb A b) :=
      fun h=>hf ((linearFeasible_elimination A b).mpr h)
    obtain ⟨v,hv⟩ := ih (ElimRows J) (elimA A) (elimb A b) h'
    exact ⟨liftElimWitness A v,liftElimWitness_valid A b v hv⟩

end Farkas
end
end LTIntRelease.LTInt.P05
