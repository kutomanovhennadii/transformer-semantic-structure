/- Formation and reuse of semantic structures.
In the paper: Appendix G.5.
Related paper statements: Proposition 844. -/
import LTIntRelease.Chapter06.Core.LegacyIndexMatrices

namespace LTIntRelease.LTInt.P05

open Finset LTIntRelease.Literature.ModernCausal

open LocalMaps DenseHeads DenseDecoder AnchorSimulation HeadKernel

open scoped BigOperators

noncomputable section

variable {n kOut : ℕ}

abbrev IndexState (n kOut : ℕ) := State (indexRegisterWidth n kOut)

def firstDecodedState (A eps s : ℝ) (u : IndexState n kOut) :
    IndexState n kOut :=
  decodedIndexBlock (count:=2)
    (fun j=>firstIndexHead n kOut (decide (j.val=1)) A)
    (zeroIndexFF (indexRegisterWidth n kOut)) eps s u

def secondAttState (lam eps s : ℝ) (u : IndexState n kOut) :
    IndexState n kOut :=
  decodedIndexAfterAtt (count:=1) (fun _=>secondIndexHead n kOut lam) eps s u

def secondDecodedState (lam eps s : ℝ) (u : IndexState n kOut) :
    IndexState n kOut :=
  decodedIndexBlock (count:=1) (fun _=>secondIndexHead n kOut lam)
    (finalIndexFF n kOut) eps s u

theorem zero_index_ff_exact (d : ℕ) (eps s : ℝ) (x : V d) :
    decodedIndexFF (zeroIndexFF d) eps s x=0 := by
  funext j
  simp [decodedIndexFF,zeroIndexFF]

theorem first_index_write_support (which : Bool) (A eps s : ℝ)
    (u : IndexState n kOut) (i : ℕ) (r : IndexRegisters n kOut)
    (hr : ∀ k,r≠codeReg (if which then 5 else 4) k) :
    readReg (decodedIndexWrite (firstIndexHead n kOut which A) eps s u i) r=0 := by
  unfold readReg decodedIndexWrite firstIndexHead
  apply Finset.sum_eq_zero
  intro k hk
  simp [show indexRegEquiv n kOut r≠
    indexRegEquiv n kOut (codeReg (if which then 5 else 4) k)
    from fun h=>hr k ((indexRegEquiv n kOut).injective h)]

theorem first_index_write_value (which : Bool) (A eps s : ℝ)
    (u : IndexState n kOut) (i : ℕ) (k : Fin (indexCodeWidth n)) :
    readReg (decodedIndexWrite (firstIndexHead n kOut which A) eps s u i)
      (codeReg (if which then 5 else 4) k)=
      decodedIndexHead (firstIndexHead n kOut which A) eps s u i k := by
  unfold readReg decodedIndexWrite firstIndexHead
  rw [Finset.sum_eq_single k]
  · simp
  · intro j hj hne
    have h : indexRegEquiv n kOut (codeReg (if which then 5 else 4) k)≠
        indexRegEquiv n kOut (codeReg (if which then 5 else 4) j) := by
      intro he
      have H := (indexRegEquiv n kOut).injective he
      exact hne (by simpa [codeReg] using H.symm)
    simp [h]
  · simp

theorem first_decoded_nonwork (A eps s : ℝ) (u : IndexState n kOut) (i : ℕ)
    (r : IndexRegisters n kOut)
    (hr4 : ∀ k,r≠codeReg 4 k) (hr5 : ∀ k,r≠codeReg 5 k) :
    readReg (firstDecodedState A eps s u i) r=readReg (u i) r := by
  unfold firstDecodedState decodedIndexBlock
  dsimp only
  rw [zero_index_ff_exact,add_zero]
  unfold decodedIndexAfterAtt readReg
  dsimp only
  rw [Fin.sum_univ_two]
  have h4 := first_index_write_support false A eps s u i r hr4
  have h5 := first_index_write_support true A eps s u i r hr5
  simp only [readReg] at h4 h5
  simpa using congrArg (fun z : ℝ=>u i (indexRegEquiv n kOut r)+z)
    (show decodedIndexWrite (firstIndexHead n kOut false A) eps s u i
        (indexRegEquiv n kOut r)+
      decodedIndexWrite (firstIndexHead n kOut true A) eps s u i
        (indexRegEquiv n kOut r)=0 by rw [h4,h5,add_zero])

theorem first_decoded_work (which : Bool) (A eps s : ℝ)
    (u : IndexState n kOut) (i : ℕ) (k : Fin (indexCodeWidth n))
    (hz : readReg (u i) (codeReg (if which then 5 else 4) k)=0) :
    readReg (firstDecodedState A eps s u i)
      (codeReg (if which then 5 else 4) k)=
      decodedIndexHead (firstIndexHead n kOut which A) eps s u i k := by
  unfold firstDecodedState decodedIndexBlock
  dsimp only
  rw [zero_index_ff_exact,add_zero]
  unfold decodedIndexAfterAtt
  change readReg (u i) _+
      ∑ j:Fin 2,readReg (decodedIndexWrite
        (firstIndexHead n kOut (decide (j.val=1)) A) eps s u i) _=_
  rw [hz,zero_add,Fin.sum_univ_two]
  cases which
  · have h1 := first_index_write_value false A eps s u i k
    have h2 := first_index_write_support true A eps s u i (codeReg 4 k)
      (fun j=>by simp [codeReg])
    simpa using (show readReg (decodedIndexWrite (firstIndexHead n kOut false A) eps s u i)
      (codeReg 4 k)+readReg (decodedIndexWrite (firstIndexHead n kOut true A) eps s u i)
      (codeReg 4 k)=_ by rw [h2,add_zero]; exact h1)
  · have h1 := first_index_write_support false A eps s u i (codeReg 5 k)
      (fun j=>by simp [codeReg])
    have h2 := first_index_write_value true A eps s u i k
    simpa using (show readReg (decodedIndexWrite (firstIndexHead n kOut false A) eps s u i)
      (codeReg 5 k)+readReg (decodedIndexWrite (firstIndexHead n kOut true A) eps s u i)
      (codeReg 5 k)=_ by rw [h1,zero_add]; exact h2)

/- Paper: Proposition 844 "Two attention blocks" (Appendix G.5). -/
theorem second_att_register (lam eps s : ℝ) (u : IndexState n kOut)
    (i : ℕ) (r : IndexRegisters n kOut) :
    readReg (secondAttState lam eps s u i) r=
      readReg (u i) r+(if r=scalarReg 8 then
        decodedIndexHead (secondIndexHead n kOut lam) eps s u i (0 : Fin 1) else 0) := by
  unfold secondAttState decodedIndexAfterAtt readReg decodedIndexWrite secondIndexHead
  simp [Fin.sum_univ_one,ite_mul]

theorem second_ff_register (lam eps s : ℝ) (u : IndexState n kOut)
    (i : ℕ) (r : IndexRegisters n kOut) :
    let x := secondAttState lam eps s u i
    readReg (secondDecodedState lam eps s u i) r=
      readReg x r+(if r=scalarReg 9 then
        (siluValue (rho eps s x*readReg x (scalarReg 3)) /
          indexSilu 1)*(rho eps s x*readReg x (scalarReg 8)) else 0) := by
  unfold secondDecodedState decodedIndexBlock
  dsimp only
  change readReg (secondAttState lam eps s u i) r+
      readReg (decodedIndexFF (finalIndexFF n kOut) eps s
        (secondAttState lam eps s u i)) r=_
  unfold readReg decodedIndexFF finalIndexFF
  simp only [Fin.sum_univ_one]
  rw [index_reg_selector,index_reg_selector]
  by_cases h : r=scalarReg 9
  · subst r
    simp [div_eq_mul_inv,readReg]
    ring
  · have he : indexRegEquiv n kOut r≠indexRegEquiv n kOut (scalarReg 9) :=
      fun hh=>h ((indexRegEquiv n kOut).injective hh)
    simp [h,he]

-- Neither gate nor final norm adds bit influence at nonfinal positions.

theorem index_gate_zero_exact (lam eps s : ℝ) (u : IndexState n kOut) (i : ℕ)
    (hmark : readReg (u i) (scalarReg 3)=0)
    (hz : readReg (u i) (scalarReg 9)=0) :
    readReg (secondDecodedState lam eps s u i) (scalarReg 9)=0 := by
  rw [second_ff_register]
  rw [second_att_register,second_att_register]
  simp [scalarReg] at hmark hz
  simp [scalarReg,hmark,hz,siluValue]

-- Absolute bound for the value at each actually decoded head.

theorem index_decoded_value_bound (H : IndexAffineHead d) (eps s : ℝ)
    (heps : 0<eps) (u : State d) (i : ℕ) (c : Fin H.vdim)
    (B : ℝ) (hB : 0≤B)
    (hval : ∀ j∈Hardy.mask i,|affineValue (H.W c) (H.bV c) (u j)|≤B) :
    |decodedIndexHead H eps s u i c|≤B := by
  unfold decodedIndexHead headVector
  apply head_coord_bounded
  · rw [Hardy.card_mask]
    exact Hardy.N_pos i
  · intro j hj
    have H := rho_range eps s heps (u j)
    rw [abs_mul,abs_of_pos H.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) H.2).trans (hval j hj)

theorem index_silu_unit_range (x : ℝ) (hx : 0≤x ∧ x≤1) :
    0≤siluValue x ∧ siluValue x≤ indexSilu 1 := by
  unfold siluValue indexSilu
  constructor
  · exact div_nonneg hx.1 (by positivity)
  · have hE : Real.exp (-1)≤Real.exp (-x) := Real.exp_le_exp.mpr (by linarith)
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    have H := mul_le_mul_of_nonneg_right hx.2
      (show 0≤1+Real.exp (-1) by positivity)
    linarith

theorem index_gate_unit_bound (rho' z : ℝ)
    (hρ : 0≤rho' ∧ rho'≤1) (hz : |z|≤1) :
    |siluValue rho'/indexSilu 1*(rho'*z)|≤1 := by
  have hS := index_silu_unit_range rho' hρ
  have hden : 0< indexSilu 1 := by unfold indexSilu; positivity
  have hs : 0≤siluValue rho'/indexSilu 1 ∧ siluValue rho'/indexSilu 1≤1 :=
    ⟨div_nonneg hS.1 hden.le,(div_le_iff₀ hden).mpr (by simpa using hS.2)⟩
  rw [abs_mul,abs_of_nonneg hs.1,abs_mul,abs_of_nonneg hρ.1]
  have H : rho'*|z|≤1 := (mul_le_of_le_one_left (abs_nonneg z) hρ.2).trans hz
  exact (mul_le_of_le_one_left (mul_nonneg hρ.1 (abs_nonneg _)) hs.2).trans H

-- Uniform unit cube for the first residual: old slots unchanged,
-- work slots replaced from bounded normalized token values.

theorem index_first_cube (A eps s : ℝ) (heps : 0<eps)
    (u : IndexState n kOut) (hu : ∀ i,Cube 1 (u i))
    (hz : ∀ i k,readReg (u i) (codeReg 4 k)=0 ∧ readReg (u i) (codeReg 5 k)=0) :
    ∀ i,Cube 1 (firstDecodedState A eps s u i) := by
  intro i j
  obtain ⟨r,rfl⟩ := (indexRegEquiv n kOut).surjective j
  change |readReg (firstDecodedState A eps s u i) r|≤1
  by_cases h4 : ∃ k,r=codeReg 4 k
  · obtain ⟨k,rfl⟩ := h4
    have he := first_decoded_work false A eps s u i k (hz i k).1
    simp only [Bool.false_eq_true,if_false] at he
    rw [he]
    apply index_decoded_value_bound _ _ _ heps _ _ _ 1 (by norm_num)
    intro t ht
    rw [first_index_value_exact]
    exact hu t _
  · by_cases h5 : ∃ k,r=codeReg 5 k
    · obtain ⟨k,rfl⟩ := h5
      have he := first_decoded_work true A eps s u i k (hz i k).2
      simp only [if_true] at he
      rw [he]
      apply index_decoded_value_bound _ _ _ heps _ _ _ 1 (by norm_num)
      intro t ht
      rw [first_index_value_exact]
      exact hu t _
    · rw [first_decoded_nonwork A eps s u i r
        (fun k h=>h4 ⟨k,h⟩) (fun k h=>h5 ⟨k,h⟩)]
      exact hu i _

theorem index_second_att_cube (lam eps s : ℝ) (heps : 0<eps)
    (u : IndexState n kOut) (hu : ∀ i,Cube 1 (u i))
    (hz : ∀ i,readReg (u i) (scalarReg 8)=0) :
    ∀ i,Cube 1 (secondAttState lam eps s u i) := by
  intro i j
  obtain ⟨r,rfl⟩ := (indexRegEquiv n kOut).surjective j
  change |readReg (secondAttState lam eps s u i) r|≤1
  rw [second_att_register]
  by_cases h : r=scalarReg 8
  · subst r
    rw [hz,if_pos rfl,zero_add]
    apply index_decoded_value_bound _ _ _ heps _ _ _ 1 (by norm_num)
    intro t ht
    change |affineValue (regSelector (scalarReg 7)) 0 (u t)|≤1
    rw [index_reg_selector]
    exact hu t _
  · simp [h]
    exact hu i _

theorem index_second_cube (lam eps s : ℝ) (heps : 0<eps)
    (u : IndexState n kOut) (hu : ∀ i,Cube 1 (u i))
    (hz8 : ∀ i,readReg (u i) (scalarReg 8)=0)
    (hz9 : ∀ i,readReg (u i) (scalarReg 9)=0)
    (hmark : ∀ i,readReg (u i) (scalarReg 3)=0 ∨ readReg (u i) (scalarReg 3)=1) :
    ∀ i,Cube 1 (secondDecodedState lam eps s u i) := by
  intro i j
  obtain ⟨r,rfl⟩ := (indexRegEquiv n kOut).surjective j
  let x := secondAttState lam eps s u i
  have hx := index_second_att_cube lam eps s heps u hu hz8 i
  change |readReg (secondDecodedState lam eps s u i) r|≤1
  rw [second_ff_register]
  change |readReg x r+(if r=scalarReg 9 then _ else 0)|≤1
  by_cases hr : r=scalarReg 9
  · subst r
    have h0 : readReg x (scalarReg 9)=0 := by
      rw [show x=secondAttState lam eps s u i from rfl,second_att_register,hz9]
      simp [scalarReg]
    have hm : readReg x (scalarReg 3)=readReg (u i) (scalarReg 3) := by
      rw [show x=secondAttState lam eps s u i from rfl,second_att_register]
      simp [scalarReg]
    rw [h0,zero_add,if_pos rfl,hm]
    rcases hmark i with h|h
    · simp [h,siluValue]
    · rw [h,mul_one]
      have H := rho_range eps s heps x
      exact index_gate_unit_bound _ _ ⟨H.1.le,H.2⟩ (hx _)
  · simp [hr]
    exact hx _

end

end LTIntRelease.LTInt.P05

