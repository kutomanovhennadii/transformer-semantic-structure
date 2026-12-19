/- Formation and reuse of semantic structures. -/
/- Formation and reuse of semantic structures. -/
/- Formation and reuse of semantic structures. -/
/- Formation and reuse of semantic structures.
Auxiliary declarations required by the selected proofs and their elaboration context. -/
import LTIntRelease.Chapter06.Core.LegacyIndexPolynomialMaps

namespace LTIntRelease.LTInt.P05

open Finset LTIntRelease.Literature.ModernCausal

open AnchorSimulation LocalMaps DenseHeads DenseDecoder

open scoped BigOperators

noncomputable section

theorem index_poly_sum {J : Type*} [Fintype J] (f : J→ℕ→ℝ)
    (hf : ∀ j,IndexPoly (f j)) : IndexPoly (fun n=>∑ j,f j n) := by
  classical
  suffices h : ∀ S:Finset J,IndexPoly (fun n=>∑ j∈S,f j n) from h univ
  intro S
  induction S using Finset.induction_on with
  | empty=>simpa using index_poly_const 0 le_rfl
  | @insert a S ha ih=>simpa [Finset.sum_insert ha] using index_poly_add (hf a) ih

theorem index_poly_lift_read {d : ℕ→ℕ} {J : ℕ→Type*}
    [∀ n,Fintype (J n)]
    (W : ∀ n,J n→Fin (d n)→ℝ) (b : ∀ n,J n→ℝ)
    (s B : ℕ→ℝ) (hB : IndexPoly B)
    (hs : ∀ n≥2,0<s n ∧ s n≤1) (ps : IndexPoly (fun n=>1/s n))
    (hd : IndexPoly (fun n=>((d n+1:ℕ):ℝ)))
    (hJ : IndexPoly (fun n=>(Fintype.card (J n):ℝ)))
    (hw : ∀ n≥2,∀ j k,|W n j k|≤B n)
    (hb : ∀ n≥2,∀ j,|b n j|≤B n) :
    IndexPolyMap (fun n=>liftRead (s n) (baseDen (d n) 1) (W n) (b n)) := by
  unfold liftRead
  apply index_poly_map_affine _ _ (fun n=>2*B n/s n) (fun _=>0)
  · simpa [div_eq_mul_inv] using
      index_poly_mul (index_poly_mul (index_poly_const 2 (by norm_num)) hB) ps
  · exact index_poly_const 0 le_rfl
  · simpa using hd
  · exact hJ
  · intro n hn
    exact index_lift_read_coefficients (W n) (b n) (s n) (B n)
      (hs n hn).1 (hs n hn).2 (index_poly_nonnegative hB n hn) (hw n hn) (hb n hn)
  · intros; simp

theorem index_poly_lift_write {d : ℕ→ℕ} {J : ℕ→Type*}
    [∀ n,Fintype (J n)]
    (W : ∀ n,Fin (d n)→J n→ℝ) (s B : ℕ→ℝ) (hB : IndexPoly B)
    (hs : ∀ n≥2,0<s n ∧ s n≤1)
    (hd : IndexPoly (fun n=>((d n+1:ℕ):ℝ)))
    (hJ : IndexPoly (fun n=>(Fintype.card (J n):ℝ)))
    (hw : ∀ n≥2,∀ j k,|W n j k|≤B n) :
    IndexPolyMap (fun n=>affine (fun i=>Fin.cases (fun _ : J n=>0)
      (fun j k=>s n*W n j k) i) (fun _=>0)) := by
  apply index_poly_map_affine _ _ B (fun _=>0) hB (index_poly_const 0 le_rfl) hJ
    (by simpa using hd)
  · intro n hn
    exact index_lift_write_coefficients (W n) (s n) (B n)
      (hs n hn).1.le (hs n hn).2 (index_poly_nonnegative hB n hn) (hw n hn)
  · intros; simp

-- All dimensions, positional operator bounds, bias and affine maps.

structure IndexPolyHead {d : ℕ→ℕ} (H : ∀ n,Head (d n)) : Prop where
  qdim : IndexPoly (fun n=>((H n).qdim:ℝ))
  vdim : IndexPoly (fun n=>((H n).vdim:ℝ))
  qpos : IndexPoly (fun n=>(H n).qpos.bound)
  kpos : IndexPoly (fun n=>(H n).kpos.bound)
  bias : IndexPoly (fun n=>(H n).bias.bound)
  query : IndexPolyMap (fun n=>(H n).query)
  key : IndexPolyMap (fun n=>(H n).key)
  value : IndexPolyMap (fun n=>(H n).value)
  out : IndexPolyMap (fun n=>(H n).out)

theorem index_poly_physical_head {d : ℕ→ℕ}
    (H : ∀ n,IndexAffineHead (d n)) (s B : ℕ→ℝ) (hB : IndexPoly B)
    (hs : ∀ n≥2,0<s n ∧ s n≤1) (ps : IndexPoly (fun n=>1/s n))
    (hd : IndexPoly (fun n=>((d n+1:ℕ):ℝ)))
    (hq : IndexPoly (fun n=>((H n).qdim:ℝ)))
    (hv : IndexPoly (fun n=>((H n).vdim:ℝ)))
    (h : ∀ n≥2,IndexHeadBound (H n) (B n)) :
    IndexPolyHead (fun n=>physicalIndexHead (H n) 1 (s n)) := by
  refine ⟨hq,hv,index_poly_const 1 zero_le_one,index_poly_const 1 zero_le_one,
    index_poly_const 0 le_rfl,?_,?_,?_,?_⟩
  · exact index_poly_lift_read (fun n=>(H n).Q) (fun n=>(H n).bQ) s B hB hs ps hd
      (by simpa using hq) (fun n hn j k=>(h n hn).1 j k |>.1)
      (fun n hn j=>(h n hn).2.1 j |>.1)
  · exact index_poly_lift_read (fun n=>(H n).K) (fun n=>(H n).bK) s B hB hs ps hd
      (by simpa using hq) (fun n hn j k=>(h n hn).1 j k |>.2)
      (fun n hn j=>(h n hn).2.1 j |>.2)
  · exact index_poly_lift_read (fun n=>(H n).W) (fun n=>(H n).bV) s B hB hs ps hd
      (by simpa using hv) (fun n hn=>(h n hn).2.2.1) (fun n hn=>(h n hn).2.2.2.1)
  · exact index_poly_lift_write (fun n=>(H n).O) s B hB hs hd
      (by simpa using hv) (fun n hn=>(h n hn).2.2.2.2)

theorem index_poly_physical_ff {d : ℕ→ℕ}
    (F : ∀ n,IndexGatedFF (d n)) (s B : ℕ→ℝ) (hB : IndexPoly B)
    (hs : ∀ n≥2,0<s n ∧ s n≤1) (ps : IndexPoly (fun n=>1/s n))
    (hd : IndexPoly (fun n=>((d n+1:ℕ):ℝ)))
    (hf : IndexPoly (fun n=>((F n).width:ℝ)))
    (h : ∀ n≥2,IndexFFBound (F n) (B n)) :
    IndexPolyMap (fun n=>polynomialIndexFF (F n) 1 (s n)) := by
  unfold polynomialIndexFF
  have hw : IndexPoly (fun n=>(Fintype.card (Fin (F n).width):ℝ)) := by simpa using hf
  apply index_poly_map_swiglu
  · exact index_poly_lift_read (fun n=>(F n).G) (fun n=>(F n).bG) s B hB hs ps hd hw
      (fun n hn j k=>(h n hn).1 j k |>.1) (fun n hn j=>(h n hn).2.1 j |>.1)
  · exact index_poly_lift_read (fun n=>(F n).U) (fun n=>(F n).bU) s B hB hs ps hd hw
      (fun n hn j k=>(h n hn).1 j k |>.2) (fun n hn j=>(h n hn).2.1 j |>.2)
  · exact index_poly_lift_write (fun n=>(F n).O) s B hB hs hd hw (fun n hn=>(h n hn).2.2)
  · exact hw

theorem index_concrete_plan_signs (eta : ℝ) (he : 0<eta) (n : ℕ) (hn : 2≤n) :
    let a := indexConcretePlan n eta
    0≤a.marker ∧ 0≤a.joint ∧ 0≤a.suppress ∧ 0<a.scale ∧ a.scale≤1 := by
  have hN : 1≤(indexPredictionCount n:ℝ) := by
    exact_mod_cast (show 1≤ indexPredictionCount n by unfold indexPredictionCount; omega)
  have hV : 1≤(Fintype.card (IndexFullToken n):ℝ) := by
    exact_mod_cast (show 1≤Fintype.card (IndexFullToken n) from Fintype.card_pos)
  have h := index_numeric_tolerance_plan (indexPredictionCount n:ℝ)
    (Fintype.card (IndexFullToken n):ℝ) (Fintype.card (JointCoordinates n):ℝ)
    (indexOutWidth n:ℝ) (Real.log 3/2) (2+(5/4)/indexSilu 1) eta
    hN hV (by positivity) (by positivity) (by positivity)
    (by unfold indexSilu; positivity) he
  exact ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1⟩

def indexIdealCoefficientBudget (eta : ℝ) (n : ℕ) : ℝ :=
  let a := indexConcretePlan n eta
  1+a.marker+a.joint*Real.sqrt (indexQWidth n:ℝ)+
    (2*(indexCodeWidth n:ℝ)+2)+a.suppress+Real.log 3/2+|(indexSilu 1)⁻¹|

theorem index_ideal_coefficient_budget_poly (eta : ℝ) (he : 0<eta) :
    IndexPoly (indexIdealCoefficientBudget eta) := by
  obtain ⟨pA,pL,pM,ps⟩ := index_concrete_family_poly eta he
  unfold indexIdealCoefficientBudget
  exact index_poly_add
    (index_poly_add (index_poly_add (index_poly_add (index_poly_add
      (index_poly_add (index_poly_const 1 zero_le_one) pA)
        (index_poly_mul pL (index_poly_sqrt index_poly_query_width)))
        (index_poly_add (index_poly_mul (index_poly_const 2 (by norm_num)) index_poly_code_width)
          (index_poly_const 2 (by norm_num)))) pM)
      (index_poly_const (Real.log 3/2) (by positivity)))
    (index_poly_const _ (abs_nonneg _))

theorem index_ideal_budget_dominates (eta : ℝ) (he : 0<eta) (n : ℕ) (hn : 2≤n) :
    let a := indexConcretePlan n eta
    let B := indexIdealCoefficientBudget eta n
    1≤B ∧ |a.marker|≤B ∧ |a.joint| *Real.sqrt (indexQWidth n:ℝ)≤B ∧
      2*(indexCodeWidth n:ℝ)+2≤B ∧ |a.suppress|≤B ∧
      Real.log 3/2≤B ∧ |(indexSilu 1)⁻¹|≤B := by
  have h := index_concrete_plan_signs eta he n hn
  dsimp only [indexIdealCoefficientBudget]
  rw [abs_of_nonneg h.1,abs_of_nonneg h.2.1,abs_of_nonneg h.2.2.1]
  have h1 := mul_nonneg h.2.1 (Real.sqrt_nonneg (indexQWidth n:ℝ))
  have h2 : 0≤(indexCodeWidth n:ℝ) := by positivity
  have h3 : 0≤Real.log 3/2 := by positivity
  exact ⟨by linarith [h.1,h.2.2.1,abs_nonneg ((indexSilu 1)⁻¹)],
    by linarith [h.2.2.1,abs_nonneg ((indexSilu 1)⁻¹)],
    by linarith [h.1,h.2.2.1,abs_nonneg ((indexSilu 1)⁻¹)],
    by linarith [h.1,h.2.2.1,abs_nonneg ((indexSilu 1)⁻¹)],
    by linarith [h.1,abs_nonneg ((indexSilu 1)⁻¹)],
    by linarith [h.1,h.2.2.1,abs_nonneg ((indexSilu 1)⁻¹)],
    by linarith [h.1,h.2.2.1]⟩

theorem index_concrete_first_head_poly (eta : ℝ) (he : 0<eta) (b : Bool) :
    IndexPolyHead (fun n=>physicalIndexHead
      (firstIndexHead n (indexOutWidth n) b (indexConcretePlan n eta).marker)
      1 (indexConcretePlan n eta).scale) := by
  apply index_poly_physical_head (fun n => firstIndexHead n (indexOutWidth n) b (indexConcretePlan n eta).marker)
    (fun n => (indexConcretePlan n eta).scale) (indexIdealCoefficientBudget eta)
    (index_ideal_coefficient_budget_poly eta he)
    (fun n hn=>(index_concrete_plan_signs eta he n hn).2.2.2)
    (index_concrete_family_poly eta he).2.2.2 index_poly_physical_width
    (by simpa [firstIndexHead] using index_poly_const 1 zero_le_one) index_poly_code_width
  intro n hn
  have h := index_ideal_budget_dominates eta he n hn
  exact index_first_head_coefficients _ _ b _ _ h.1 h.2.1

theorem index_concrete_second_head_poly (eta : ℝ) (he : 0<eta) :
    IndexPolyHead (fun n=>physicalIndexHead
      (secondIndexHead n (indexOutWidth n) (indexConcretePlan n eta).joint)
      1 (indexConcretePlan n eta).scale) := by
  apply index_poly_physical_head (fun n => secondIndexHead n (indexOutWidth n) (indexConcretePlan n eta).joint)
    (fun n => (indexConcretePlan n eta).scale) (indexIdealCoefficientBudget eta)
    (index_ideal_coefficient_budget_poly eta he)
    (fun n hn=>(index_concrete_plan_signs eta he n hn).2.2.2)
    (index_concrete_family_poly eta he).2.2.2 index_poly_physical_width
    index_poly_query_width (by simpa [secondIndexHead] using index_poly_const 1 zero_le_one)
  intro n hn
  have h := index_ideal_budget_dominates eta he n hn
  exact index_second_head_coefficients _ _ _ _ h.1 h.2.2.1 h.2.2.2.1

theorem index_concrete_zero_ff_poly (eta : ℝ) (he : 0<eta) :
    IndexPolyMap (fun n=>polynomialIndexFF
      (zeroIndexFF (indexRegisterWidth n (indexOutWidth n))) 1 (indexConcretePlan n eta).scale) := by
  apply index_poly_physical_ff (fun n => zeroIndexFF (indexRegisterWidth n (indexOutWidth n)))
    (fun n => (indexConcretePlan n eta).scale) (indexIdealCoefficientBudget eta)
    (index_ideal_coefficient_budget_poly eta he)
    (fun n hn=>(index_concrete_plan_signs eta he n hn).2.2.2)
    (index_concrete_family_poly eta he).2.2.2 index_poly_physical_width
    (by simpa [zeroIndexFF] using index_poly_const 1 zero_le_one)
  exact fun n hn=>index_zero_ff_coefficients _ _
    (index_poly_nonnegative (index_ideal_coefficient_budget_poly eta he) n hn)

theorem index_concrete_final_ff_poly (eta : ℝ) (he : 0<eta) :
    IndexPolyMap (fun n=>polynomialIndexFF
      (finalIndexFF n (indexOutWidth n)) 1 (indexConcretePlan n eta).scale) := by
  apply index_poly_physical_ff (fun n => finalIndexFF n (indexOutWidth n))
    (fun n => (indexConcretePlan n eta).scale) (indexIdealCoefficientBudget eta)
    (index_ideal_coefficient_budget_poly eta he)
    (fun n hn=>(index_concrete_plan_signs eta he n hn).2.2.2)
    (index_concrete_family_poly eta he).2.2.2 index_poly_physical_width
    (by simpa [finalIndexFF] using index_poly_const 1 zero_le_one)
  intro n hn
  have h := index_ideal_budget_dominates eta he n hn
  exact index_final_ff_coefficients _ _ _ h.1 h.2.2.2.2.2.2

def indexConcreteReadout (eta : ℝ) (n : ℕ) :
    LocalMap (Fin (IndexPhysicalWidth n)) (IndexFullToken n) :=
  let a := indexConcretePlan n eta
  compose (liftRead a.scale (baseDen (indexRegisterWidth n (indexOutWidth n)) 1)
    (indexOutputMatrix n a.suppress) (fun _=>0)) (rms (fun _=>1) 1 (by norm_num))

theorem index_concrete_readout_poly (eta : ℝ) (he : 0<eta) :
    IndexPolyMap (indexConcreteReadout eta) := by
  unfold indexConcreteReadout
  apply index_poly_map_compose
  · apply index_poly_map_rms
    simpa using index_poly_physical_width
  · apply index_poly_lift_read _ _ _ (indexIdealCoefficientBudget eta)
      (index_ideal_coefficient_budget_poly eta he)
      (fun n hn=>(index_concrete_plan_signs eta he n hn).2.2.2)
      (index_concrete_family_poly eta he).2.2.2 index_poly_physical_width index_poly_vocabulary
    · intro n hn
      have h := index_ideal_budget_dominates eta he n hn
      exact index_readout_coefficients _ _ _ (le_trans zero_le_one h.1)
        h.2.2.2.2.1 h.2.2.2.2.2.1
    · intro n hn t
      simpa using index_poly_nonnegative (index_ideal_coefficient_budget_poly eta he) n hn

end

end LTIntRelease.LTInt.P05

