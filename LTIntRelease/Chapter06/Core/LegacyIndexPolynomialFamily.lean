/- Formation and reuse of semantic structures. -/
/- Formation and reuse of semantic structures. -/
/- Formation and reuse of semantic structures. -/
/- Formation and reuse of semantic structures.
Auxiliary declarations required by the selected proofs and their elaboration context. -/
import LTIntRelease.Chapter06.Core.LegacyIndexPhysicalCoefficients

namespace LTIntRelease.LTInt.P05

open Finset LTIntRelease.Literature.ModernCausal

open AnchorSimulation LocalMaps

open scoped BigOperators

noncomputable section

-- Fixed eta; the bound is uniform over the integer family n≥2.
-- This is an upper bound on nonnegative quantities, not an assertion
-- that they are exactly polynomials.

def IndexPoly (f : ℕ→ℝ) : Prop :=
  ∃ C:ℝ,0≤C ∧ ∃ p:ℕ,∀ n≥2,0≤f n ∧ f n≤C*(n:ℝ)^p

theorem index_poly_const (C : ℝ) (hC : 0≤C) : IndexPoly (fun _=>C) :=
  ⟨C,hC,0,fun n _=>⟨hC,by simp⟩⟩

theorem index_poly_size : IndexPoly (fun n=>(n:ℝ)) :=
  ⟨1,zero_le_one,1,fun n _=>⟨by positivity,by simp⟩⟩

theorem index_poly_mono {f g : ℕ→ℝ} (hg : IndexPoly g)
    (h : ∀ n≥2,0≤f n ∧ f n≤g n) : IndexPoly f := by
  obtain ⟨C,hC,p,hg⟩ := hg
  exact ⟨C,hC,p,fun n hn=>⟨(h n hn).1,(h n hn).2.trans (hg n hn).2⟩⟩

theorem index_poly_add {f g : ℕ→ℝ} (hf : IndexPoly f) (hg : IndexPoly g) :
    IndexPoly (fun n=>f n+g n) := by
  obtain ⟨C,hC,p,hf⟩ := hf
  obtain ⟨D,hD,q,hg⟩ := hg
  refine ⟨C+D,add_nonneg hC hD,p+q,?_⟩
  intro n hn
  have hn' : 1≤(n:ℝ) := by exact_mod_cast (show 1≤n by omega)
  have hp : 1≤(n:ℝ)^p := one_le_pow₀ hn'
  have hq : 1≤(n:ℝ)^q := one_le_pow₀ hn'
  have h1 := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hq (show 0≤(n:ℝ)^p by positivity)) hC
  have h2 := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hp (show 0≤(n:ℝ)^q by positivity)) hD
  constructor
  · exact add_nonneg (hf n hn).1 (hg n hn).1
  · rw [pow_add,add_mul]
    exact (add_le_add (hf n hn).2 (hg n hn).2).trans
      (add_le_add (by simpa using h1) (by simpa using h2))

theorem index_poly_mul {f g : ℕ→ℝ} (hf : IndexPoly f) (hg : IndexPoly g) :
    IndexPoly (fun n=>f n*g n) := by
  obtain ⟨C,hC,p,hf⟩ := hf
  obtain ⟨D,hD,q,hg⟩ := hg
  refine ⟨C*D,mul_nonneg hC hD,p+q,?_⟩
  intro n hn
  refine ⟨mul_nonneg (hf n hn).1 (hg n hn).1,?_⟩
  calc
    _≤(C*(n:ℝ)^p)*(D*(n:ℝ)^q) :=
      mul_le_mul (hf n hn).2 (hg n hn).2 (hg n hn).1 (by positivity)
    _=_ := by rw [pow_add]; ring

theorem index_poly_pow {f : ℕ→ℝ} (hf : IndexPoly f) (p : ℕ) :
    IndexPoly (fun n=>f n^p) := by
  induction p with
  | zero=>simpa using index_poly_const 1 zero_le_one
  | succ p ih=>simpa only [pow_succ] using index_poly_mul ih hf

theorem index_poly_sqrt {f : ℕ→ℝ} (hf : IndexPoly f) :
    IndexPoly (fun n=>Real.sqrt (f n)) := by
  obtain ⟨C,hC,p,h⟩ := hf
  apply index_poly_mono (index_poly_add (index_poly_const 1 zero_le_one) (show IndexPoly f from ⟨C,hC,p,h⟩))
  intro n hn
  have hf0 := (h n hn).1
  have hs := Real.sq_sqrt hf0
  exact ⟨Real.sqrt_nonneg _,by nlinarith [sq_nonneg (Real.sqrt (f n)-1)]⟩

theorem index_poly_prediction_count : IndexPoly (fun n=>(indexPredictionCount n:ℝ)) := by
  apply index_poly_mono (index_poly_mul (index_poly_const 30 (by norm_num))
    (index_poly_pow index_poly_size 2))
  intro n hn
  exact ⟨by positivity,by exact_mod_cast index_cap_polynomial n (by omega)⟩

theorem index_poly_vocabulary : IndexPoly (fun n=>(Fintype.card (IndexFullToken n):ℝ)) := by
  apply index_poly_mono (index_poly_mul (index_poly_const 33 (by norm_num))
    (index_poly_pow index_poly_size 2))
  intro n hn
  exact ⟨by positivity,by exact_mod_cast index_vocabulary_polynomial n (by omega)⟩

theorem index_poly_code_width : IndexPoly (fun n=>(indexCodeWidth n:ℝ)) := by
  apply index_poly_mono index_poly_size
  exact fun n _=>⟨by positivity,by exact_mod_cast index_clog_nat_upper n⟩

theorem index_poly_joint_width : IndexPoly (fun n=>(Fintype.card (JointCoordinates n):ℝ)) := by
  apply index_poly_mono (index_poly_mul (index_poly_const 2 (by norm_num)) index_poly_code_width)
  intro n hn
  rw [index_joint_dimension]
  push_cast
  exact ⟨by positivity,le_rfl⟩

theorem index_poly_out_width : IndexPoly (fun n=>(indexOutWidth n:ℝ)) := by
  apply index_poly_mono index_poly_vocabulary
  exact fun n _=>⟨by positivity,by exact_mod_cast index_clog_nat_upper (Fintype.card (IndexFullToken n))⟩

theorem index_poly_physical_width : IndexPoly (fun n=>(IndexPhysicalWidth n:ℝ)) := by
  apply index_poly_mono (index_poly_add
    (index_poly_add (index_poly_mul (index_poly_const 6 (by norm_num)) index_poly_code_width)
      index_poly_out_width) (index_poly_const 11 (by norm_num)))
  intro n hn
  rw [index_model_dimension]
  push_cast
  exact ⟨by positivity,le_rfl⟩

theorem index_poly_query_width : IndexPoly (fun n=>(indexQWidth n:ℝ)) := by
  apply index_poly_mono (index_poly_add
    (index_poly_mul (index_poly_const 2 (by norm_num)) index_poly_code_width)
    (index_poly_const 1 zero_le_one))
  intro n hn
  rw [index_q_width]
  push_cast
  exact ⟨by positivity,le_rfl⟩

-- Apply the explicit estimates of packet 100 to actual numeric plans.

theorem index_numeric_family_poly (N V K W : ℕ→ℝ) (C G eta : ℝ)
    (hN : ∀ n≥2,1≤N n) (hV : ∀ n≥2,1≤V n)
    (hK : ∀ n≥2,0≤K n) (hW : ∀ n≥2,0≤W n)
    (pN : IndexPoly N) (pV : IndexPoly V) (pK : IndexPoly K) (pW : IndexPoly W)
    (hC : 0≤C) (hG : 0≤G) (hEta : 0<eta) :
    let a := fun n=>indexTolerancePlan (N n) (V n) (K n) (W n) C G eta
    IndexPoly (fun n=>(a n).marker) ∧
    IndexPoly (fun n=>(a n).joint) ∧
    IndexPoly (fun n=>(a n).suppress) ∧
    IndexPoly (fun n=>1/(a n).scale) := by
  dsimp only
  let a := fun n=>indexTolerancePlan (N n) (V n) (K n) (W n) C G eta
  let t := min 1 eta
  have ht : 0<t := lt_min zero_lt_one hEta
  have hbounds (n : ℕ) (hn : 2≤n) :=
    index_numeric_plan_bounds (N n) (V n) (K n) (W n) C G eta
      (hN n hn) (hV n hn) (hK n hn) (hW n hn) hC hG hEta
  have hpos (n : ℕ) (hn : 2≤n) :=
    index_numeric_tolerance_plan (N n) (V n) (K n) (W n) C G eta
      (hN n hn) (hV n hn) (hK n hn) (hW n hn) hC hG hEta
  have p1 := index_poly_const 1 zero_le_one
  have p2 := index_poly_const 2 (by norm_num)
  have p3 := index_poly_const 3 (by norm_num)
  have pt := index_poly_const (1/t) (by positivity)
  have pM : IndexPoly (fun n=>4*N n*V n/t) := by
    have h := index_poly_mul
      (index_poly_mul (index_poly_mul (index_poly_const 4 (by norm_num)) pN) pV) pt
    simpa [div_eq_mul_inv] using h
  refine ⟨?_,?_,?_,?_⟩
  · apply index_poly_mono (index_poly_mul
      (index_poly_mul (index_poly_const 64 (by norm_num)) pN) (index_poly_add pK p1))
    intro n hn
    exact ⟨(hpos n hn).1,(hbounds n hn).1⟩
  · have h := index_poly_mul (index_poly_mul
      (index_poly_mul (index_poly_const 32 (by norm_num)) (index_poly_pow pN 2))
      (index_poly_const (1+C) (by linarith))) pt
    apply index_poly_mono (show IndexPoly (fun n=>32*(N n)^2*(1+C)/t) by
      simpa [div_eq_mul_inv] using h)
    intro n hn
    exact ⟨(hpos n hn).2.1,(hbounds n hn).2.1⟩
  · apply index_poly_mono pM
    intro n hn
    exact ⟨(hpos n hn).2.2.1,(hbounds n hn).2.2.1⟩
  · have h := index_poly_mul
      (index_poly_mul (index_poly_mul (index_poly_mul (index_poly_const 32 (by norm_num)) pN)
        (index_poly_add pK p2))
        (index_poly_add (index_poly_add p1 (index_poly_mul pM (index_poly_add pW p3)))
          (index_poly_const (C*(1+G)) (by positivity)))) pt
    apply index_poly_mono (show IndexPoly
      (fun n=>32*N n*(K n+2)*(1+(4*N n*V n/t)*(W n+3)+C*(1+G))/t) by
      simpa [div_eq_mul_inv] using h)
    intro n hn
    exact ⟨div_nonneg zero_le_one (hpos n hn).2.2.2.1.le,(hbounds n hn).2.2.2⟩

theorem index_concrete_family_poly (eta : ℝ) (he : 0<eta) :
    IndexPoly (fun n=>(indexConcretePlan n eta).marker) ∧
    IndexPoly (fun n=>(indexConcretePlan n eta).joint) ∧
    IndexPoly (fun n=>(indexConcretePlan n eta).suppress) ∧
    IndexPoly (fun n=>1/(indexConcretePlan n eta).scale) := by
  unfold indexConcretePlan
  apply index_numeric_family_poly
  · intro n hn
    exact_mod_cast (show 1≤ indexPredictionCount n by unfold indexPredictionCount; omega)
  · intro n hn
    exact_mod_cast (show 1≤Fintype.card (IndexFullToken n) from Fintype.card_pos)
  · intros; positivity
  · intros; positivity
  · exact index_poly_prediction_count
  · exact index_poly_vocabulary
  · exact index_poly_joint_width
  · exact index_poly_out_width
  · positivity
  · unfold indexSilu; positivity
  · exact he

end

end LTIntRelease.LTInt.P05

