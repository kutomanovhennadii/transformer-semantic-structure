/- Formation and reuse of semantic structures. -/
/- Formation and reuse of semantic structures. -/
/- Formation and reuse of semantic structures. -/
/- Formation and reuse of semantic structures.
Auxiliary declarations required by the selected proofs and their elaboration context. -/
import LTIntRelease.Chapter06.Core.LegacyDensePortCover

namespace LTIntRelease.LTInt.P05

open Finset LTIntRelease.Literature.ModernCausal

open AnchorSimulation LocalMaps DenseHeads DenseDecoder

open scoped BigOperators

noncomputable section

-- One common finite coefficient bound, including biases.

def IndexHeadBound {d : ℕ} (H : IndexAffineHead d) (B : ℝ) : Prop :=
  (∀ j k, |H.Q j k|≤B ∧ |H.K j k|≤B) ∧
  (∀ j, |H.bQ j|≤B ∧ |H.bK j|≤B) ∧
  (∀ j k, |H.W j k|≤B) ∧ (∀ j, |H.bV j|≤B) ∧
  (∀ j k, |H.O j k|≤B)

def IndexFFBound {d : ℕ} (F : IndexGatedFF d) (B : ℝ) : Prop :=
  (∀ j k, |F.G j k|≤B ∧ |F.U j k|≤B) ∧
  (∀ j, |F.bG j|≤B ∧ |F.bU j|≤B) ∧
  (∀ j k, |F.O j k|≤B)

theorem index_reg_selector_abs_le {n w : ℕ} (r : IndexRegisters n w)
    (j : Fin (indexRegisterWidth n w)) : |regSelector r j|≤1 := by
  unfold regSelector
  split <;> norm_num

theorem index_first_head_coefficients (n w : ℕ) (b : Bool) (A B : ℝ)
    (hB : 1≤B) (hA : |A|≤B) : IndexHeadBound (firstIndexHead n w b A) B := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro j k
    exact ⟨by simpa [firstIndexHead] using (show 0≤B by linarith),
      (index_reg_selector_abs_le _ _).trans hB⟩
  · intro j
    exact ⟨hA,by simpa [firstIndexHead] using (show 0≤B by linarith)⟩
  · intro j k
    exact (index_reg_selector_abs_le _ _).trans hB
  · intro j
    simpa [firstIndexHead] using (show 0≤B by linarith)
  · intro j k
    change |if j=indexRegEquiv n w (codeReg (if b then 5 else 4) k) then (1:ℝ) else 0|≤B
    cases b <;> split_ifs <;> norm_num <;> linarith

theorem index_second_head_coefficients (n w : ℕ) (lam B : ℝ)
    (hB : 1≤B) (hL : |lam| *Real.sqrt (indexQWidth n:ℝ)≤B)
    (hk : (2*indexCodeWidth n:ℝ)+2≤B) :
    IndexHeadBound (secondIndexHead n w lam) B := by
  have h0 : 0≤B := by linarith
  have hprod (r : IndexRegisters n w) (j : Fin (indexRegisterWidth n w)) :
      |lam*Real.sqrt (indexQWidth n:ℝ)*regSelector r j|≤B := by
    rw [abs_mul,abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)]
    exact (mul_le_of_le_one_right (by positivity) (index_reg_selector_abs_le r j)).trans hL
  have hpen (r : IndexRegisters n w) (j : Fin (indexRegisterWidth n w)) :
      |(-((2*indexCodeWidth n:ℕ):ℝ)-2)*regSelector r j|≤B := by
    have hnonpos : -((2*indexCodeWidth n:ℕ):ℝ)-2≤0 := by
      have h : 0≤((2*indexCodeWidth n:ℕ):ℝ) := by positivity
      linarith
    rw [abs_mul,abs_of_nonpos hnonpos]
    apply (mul_le_of_le_one_right (neg_nonneg.mpr hnonpos) (index_reg_selector_abs_le r j)).trans
    push_cast
    linarith
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro j k
    rcases h : (indexQEquiv n).symm j with a|a
    · rcases a with a|a <;>
        simp only [secondIndexHead,h] <;>
        exact ⟨hprod _ _,(index_reg_selector_abs_le _ _).trans hB⟩
    · simp only [secondIndexHead,h,abs_zero]
      exact ⟨h0,hpen _ _⟩
  · intro j
    rcases h : (indexQEquiv n).symm j with a|a
    · rcases a with a|a <;> simp [secondIndexHead,h,h0]
    · simp only [secondIndexHead,h,abs_zero,abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)]
      exact ⟨hL,h0⟩
  · intro j k
    exact (index_reg_selector_abs_le _ _).trans hB
  · intro j
    simpa [secondIndexHead] using h0
  · intro j k
    change |if j=indexRegEquiv n w (scalarReg 8) then (1:ℝ) else 0|≤B
    split <;> simp <;> linarith

theorem index_zero_ff_coefficients (d : ℕ) (B : ℝ) (hB : 0≤B) :
    IndexFFBound (zeroIndexFF d) B := by
  simp [IndexFFBound,zeroIndexFF,hB]

theorem index_final_ff_coefficients (n w : ℕ) (B : ℝ)
    (hB : 1≤B) (hS : |(indexSilu 1)⁻¹|≤B) :
    IndexFFBound (finalIndexFF n w) B := by
  refine ⟨?_,?_,?_⟩
  · intro j k
    exact ⟨(index_reg_selector_abs_le _ _).trans hB,(index_reg_selector_abs_le _ _).trans hB⟩
  · intro j
    simp [finalIndexFF,show 0≤B by linarith]
  · intro j k
    change |if j=indexRegEquiv n w (scalarReg 9) then (indexSilu 1)⁻¹ else 0|≤B
    split <;> simp_all <;> linarith

theorem index_readout_coefficients (n : ℕ) (M B : ℝ)
    (hB : 0≤B) (hM : |M|≤B) (hC : Real.log 3/2≤B) :
    ∀ t j,|indexOutputMatrix n M t j|≤B := by
  intro t j
  unfold indexOutputMatrix
  rcases (indexRegEquiv n (indexOutWidth n)).symm j with a|a
  · simpa [indexOutputRegisterWeight] using hB
  · rcases a with k|k
    · simpa [indexOutputRegisterWeight,abs_mul,address_sign_abs] using hM
    · simp only [indexOutputRegisterWeight, indexOutputCategoryWeight]
      split_ifs <;> simp [hB, hM, (index_output_bit_weight_bound t).trans hC]

theorem index_anchor_base_bound (d : ℕ) : 0≤baseDen d 1 ∧ baseDen d 1≤2 := by
  unfold baseDen
  refine ⟨Real.sqrt_nonneg _,?_⟩
  have h : 1/((d:ℝ)+1)≤1 := by
    apply (div_le_iff₀ (by positivity : 0<(d:ℝ)+1)).mpr
    linarith
  have h' := Real.sqrt_le_sqrt (show 1/((d:ℝ)+1)+1≤4 by linarith)
  exact h'.trans (by norm_num)

-- Actual affine matrix in liftRead, anchor column included.

theorem index_lift_read_coefficients {d : ℕ} {J : Type*}
    (W : J→Fin d→ℝ) (b : J→ℝ) (s B : ℝ)
    (hs : 0<s) (hs1 : s≤1) (hB : 0≤B)
    (hW : ∀ j k,|W j k|≤B) (hb : ∀ j,|b j|≤B) :
    ∀ j k,|Fin.cases (baseDen d 1*b j)
      (fun i=>baseDen d 1/s*W j i) k|≤2*B/s := by
  intro j k
  have hbase := index_anchor_base_bound d
  refine Fin.cases ?_ (fun i=>?_) k
  · rw [Fin.cases_zero,abs_mul,abs_of_nonneg hbase.1]
    have H := mul_le_mul hbase.2 (hb j) (abs_nonneg _) (by norm_num : (0:ℝ)≤2)
    apply H.trans
    apply (le_div_iff₀ hs).mpr
    nlinarith [mul_nonneg hB (sub_nonneg.mpr hs1)]
  · rw [Fin.cases_succ,abs_mul,abs_div,abs_of_nonneg hbase.1,abs_of_pos hs]
    have H := mul_le_mul (div_le_div_of_nonneg_right hbase.2 hs.le)
      (hW j i) (abs_nonneg _) (by positivity)
    exact H.trans_eq (by ring)

-- Actual output / down matrix, including the zero anchor row.

theorem index_lift_write_coefficients {d : ℕ} {J : Type*}
    (W : Fin d→J→ℝ) (s B : ℝ) (hs : 0≤s) (hs1 : s≤1)
    (hB : 0≤B) (hW : ∀ j k,|W j k|≤B) :
    ∀ j k,|Fin.cases (fun _ : J=>0) (fun i l=>s*W i l) j k|≤B := by
  intro j k
  refine Fin.cases ?_ (fun i=>?_) j
  · simp [hB]
  · rw [Fin.cases_succ,abs_mul,abs_of_nonneg hs]
    exact (mul_le_of_le_one_left (abs_nonneg _) hs1).trans (hW i k)

end

end LTIntRelease.LTInt.P05

