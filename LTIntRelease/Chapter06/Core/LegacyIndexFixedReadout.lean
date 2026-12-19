/- Formation and reuse of semantic structures. -/
/- Formation and reuse of semantic structures. -/
/- Formation and reuse of semantic structures. -/
/- Formation and reuse of semantic structures.
Auxiliary declarations required by the selected proofs and their elaboration context. -/
import LTIntRelease.Chapter06.Core.LegacyIndexOutputSchedule

namespace LTIntRelease.LTInt.P05

open Finset LTIntRelease.LTInt.P01

open LTIntRelease.Literature.ModernCausal

open AnchorSimulation LocalMaps

open scoped BigOperators

noncomputable section

variable {n : ℕ}

def indexOutputBitWeight (t : IndexFullToken n) : ℝ :=
  match t with
  | .lex (.name (.y b)) => Real.log 3/2*addressSign b
  | _ => 0

def indexOutputCategoryWeight (n : ℕ) (M : ℝ) (t : IndexFullToken n)
    (j : Fin 3) : ℝ :=
  if t∈indexCategory n j then 0 else -M

def indexOutputRegisterWeight (n : ℕ) (M : ℝ) (t : IndexFullToken n) :
    IndexRegisters n (indexOutWidth n) → ℝ
  | .inl _ => 0
  | .inr (.inl k) => M*addressSign (indexOutCode n t k)
  | .inr (.inr j) =>
    if j=4 then indexOutputCategoryWeight n M t 0
    else if j=5 then indexOutputCategoryWeight n M t 1
    else if j=6 then indexOutputCategoryWeight n M t 2
    else if j=9 then indexOutputBitWeight t else 0

def indexOutputMatrix (n : ℕ) (M : ℝ) (t : IndexFullToken n) :
    Fin (indexRegisterWidth n (indexOutWidth n)) → ℝ :=
  fun j=>indexOutputRegisterWeight n M t ((indexRegEquiv n (indexOutWidth n)).symm j)

def indexDecodedLogit (n : ℕ) (M : ℝ) (x : RegVec n (indexOutWidth n))
    (t : IndexFullToken n) : ℝ :=
  affineValue (indexOutputMatrix n M t) 0 x

theorem index_decoded_logit_expansion (n : ℕ) (M : ℝ)
    (x : RegVec n (indexOutWidth n)) (t : IndexFullToken n) :
    indexDecodedLogit n M x t=
      (∑ k:Fin (indexOutWidth n),
        M*addressSign (indexOutCode n t k)*readReg x (outputCodeReg k))+
      indexOutputCategoryWeight n M t 0*readReg x (scalarReg 4)+
      indexOutputCategoryWeight n M t 1*readReg x (scalarReg 5)+
      indexOutputCategoryWeight n M t 2*readReg x (scalarReg 6)+
      indexOutputBitWeight t*readReg x (scalarReg 9) := by
  unfold indexDecodedLogit affineValue indexOutputMatrix
  rw [zero_add]
  have h := Fintype.sum_equiv (indexRegEquiv n (indexOutWidth n)).symm
    (fun j=>indexOutputRegisterWeight n M t
      ((indexRegEquiv n (indexOutWidth n)).symm j)*x j)
    (fun r=>indexOutputRegisterWeight n M t r*readReg x r)
    (fun j=>by simp [readReg])
  rw [h,Fintype.sum_sum_type,Fintype.sum_sum_type]
  simp only [indexOutputRegisterWeight,zero_mul,Finset.sum_const_zero,zero_add]
  simp +decide [Fin.sum_univ_succ,outputCodeReg,scalarReg]
  <;> ring

-- Only banks 4/5 and scalars 8/9 are ever written by the blocks.

theorem index_output_register_preserved (A lam eps s : ℝ)
    (u : IndexState n (indexOutWidth n)) (i : ℕ)
    (r : IndexRegisters n (indexOutWidth n))
    (h4 : ∀ k,r≠codeReg 4 k) (h5 : ∀ k,r≠codeReg 5 k)
    (h8 : r≠scalarReg 8) (h9 : r≠scalarReg 9) :
    readReg (secondDecodedState lam eps s (firstDecodedState A eps s u) i) r=
      readReg (u i) r := by
  rw [second_ff_register]
  rw [if_neg h9,add_zero,second_att_register,if_neg h8,add_zero]
  exact first_decoded_nonwork A eps s u i r h4 h5

def scheduledIndexState (n : ℕ) (hn : 0<n) (B : IndexBits n)
    (u v : Fin n) (b : Bool) : IndexState n (indexOutWidth n) :=
  naturalIndexState B u v b (indexOutputSchedule n hn) (indexCategorySchedule n hn)

def scheduledBitRead (n : ℕ) (hn : 0<n) (B : IndexBits n)
    (u v : Fin n) (b : Bool) (A lam eps s : ℝ) (i : ℕ) : ℝ :=
  readReg (secondDecodedState lam eps s
    (firstDecodedState A eps s (scheduledIndexState n hn B u v b)) i) (scalarReg 9)

theorem scheduled_index_nonfinal_gate (n : ℕ) (hn : 0<n) (B : IndexBits n)
    (u v : Fin n) (b : Bool) (A lam eps s : ℝ) (i : ℕ)
    (hi : i≠indexFinalReadPos n) :
    scheduledBitRead n hn B u v b A lam eps s i=0 := by
  unfold scheduledBitRead
  apply index_gate_zero_exact
  · rw [first_decoded_nonwork _ _ _ _ _ _ (fun _=>by simp [scalarReg,codeReg])
      (fun _=>by simp [scalarReg,codeReg])]
    unfold scheduledIndexState
    rw [natural_index_final_marker,if_neg hi]
  · rw [first_decoded_nonwork _ _ _ _ _ _ (fun _=>by simp [scalarReg,codeReg])
      (fun _=>by simp [scalarReg,codeReg])]
    exact ((natural_index_zero_slots B u v b _ _).2 i).2

def scheduledBaseLogit (n : ℕ) (hn : 0<n) (M : ℝ) (i : ℕ)
    (t : IndexFullToken n) : ℝ :=
  (∑ k:Fin (indexOutWidth n),M*addressSign (indexOutCode n t k)*
    indexOutputSchedule n hn i k)+
  ∑ j:Fin 3,indexOutputCategoryWeight n M t j*indexCategorySchedule n hn i j

theorem scheduled_index_decoded_logit (n : ℕ) (hn : 0<n) (B : IndexBits n)
    (u v : Fin n) (b : Bool) (A lam eps s M : ℝ) (i : ℕ) (t : IndexFullToken n) :
    indexDecodedLogit n M
      (secondDecodedState lam eps s
        (firstDecodedState A eps s (scheduledIndexState n hn B u v b)) i) t=
      scheduledBaseLogit n hn M i t+
        indexOutputBitWeight t*scheduledBitRead n hn B u v b A lam eps s i := by
  rw [index_decoded_logit_expansion]
  have hout (k : Fin (indexOutWidth n)) :=
    index_output_register_preserved A lam eps s (scheduledIndexState n hn B u v b)
      i (outputCodeReg k) (fun _=>by simp [outputCodeReg,codeReg])
      (fun _=>by simp [outputCodeReg,codeReg])
      (by simp [outputCodeReg,scalarReg]) (by simp [outputCodeReg,scalarReg])
  simp_rw [hout]
  have hcat (j : Fin 3) :
      readReg (secondDecodedState lam eps s
        (firstDecodedState A eps s (scheduledIndexState n hn B u v b)) i)
        (scalarReg ⟨j.val+4,by omega⟩)=indexCategorySchedule n hn i j := by
    rw [index_output_register_preserved _ _ _ _ _ _ (scalarReg ⟨j.val+4,by omega⟩)
      (fun _=>by simp [scalarReg,codeReg]) (fun _=>by simp [scalarReg,codeReg])
      (by
        intro he
        have hv := congrArg Fin.val (Sum.inr.inj (Sum.inr.inj he))
        change j.val+4=8 at hv
        omega)
      (by
        intro he
        have hv := congrArg Fin.val (Sum.inr.inj (Sum.inr.inj he))
        change j.val+4=9 at hv
        omega)]
    unfold scheduledIndexState naturalIndexState
    rw [initial_index_register]
    fin_cases j <;> simp [indexInputRegister,scalarReg]
  have hout' (k : Fin (indexOutWidth n)) :
      readReg (scheduledIndexState n hn B u v b i) (outputCodeReg k)=
        indexOutputSchedule n hn i k := by
    unfold scheduledIndexState naturalIndexState
    rw [initial_index_register]
    rfl
  simp_rw [hout']
  rw [show scalarReg (4:Fin 10)=scalarReg ⟨(0:Fin 3).val+4,by decide⟩ from rfl,
      show scalarReg (5:Fin 10)=scalarReg ⟨(1:Fin 3).val+4,by decide⟩ from rfl,
      show scalarReg (6:Fin 10)=scalarReg ⟨(2:Fin 3).val+4,by decide⟩ from rfl,
      hcat,hcat,hcat]
  unfold scheduledBaseLogit scheduledBitRead
  simp [Fin.sum_univ_succ]
  ring

def actualScheduledLogit (n : ℕ) (hn : 0<n) (B : IndexBits n)
    (u v : Fin n) (b : Bool) (A lam eps s M : ℝ) (he : 0<eps)
    (i : ℕ) (t : IndexFullToken n) : ℝ :=
  evalMap (liftRead s (baseDen (indexRegisterWidth n (indexOutWidth n)) eps)
    (indexOutputMatrix n M) (fun _=>0))
    (evalMap (rms (fun _=>1) eps he)
      (actualIndexTwoBlocks n (indexOutWidth n) A lam eps s he
        (scheduledIndexState n hn B u v b) i)) t

-- Use the existing RMS evaluation of the packed final state.
-- At a later stage reconcile definitional equality of evalMap rms and normPack.

theorem scheduled_physical_logit_factor (n : ℕ) (hn : 0<n) (B : IndexBits n)
    (u v : Fin n) (b : Bool) (A lam eps s M : ℝ) (he : 0<eps)
    (hs : 0<s) (i : ℕ) (t : IndexFullToken n) :
    let x := secondDecodedState lam eps s
      (firstDecodedState A eps s (scheduledIndexState n hn B u v b)) i
    actualScheduledLogit n hn B u v b A lam eps s M he i t=
      rho eps s x*(scheduledBaseLogit n hn M i t+
        indexOutputBitWeight t*scheduledBitRead n hn B u v b A lam eps s i) := by
  dsimp only
  unfold actualScheduledLogit
  rw [actual_index_two_blocks_decoded _ _ _ _ _ _ he hs]
  change evalMap (liftRead s _ (indexOutputMatrix n M) (fun _=>0))
    (normPack eps he s (secondDecodedState lam eps s
      (firstDecodedState A eps s (scheduledIndexState n hn B u v b)) i)) t=_
  rw [lifted_index_readout_exact _ _ _ _ he hs]
  rw [← indexDecodedLogit,scheduled_index_decoded_logit]

-- This estimate accounts for both gate error and the final RMS factor.
-- No extra readout or position-dependent learned parameters.

theorem index_final_rms_logit_error (rho' E Bc w z z' eta : ℝ)
    (hr : 0≤rho' ∧ rho'≤1 ∧ 1-rho'≤E)
    (hB : |Bc+w*z|≤|Bc|+|w|)
    (hz : |z|≤1) (he : |z-z'|≤eta) :
    |rho'*(Bc+w*z)-(Bc+w*z')|≤E*(|Bc|+|w|)+|w| *eta := by
  have hsplit : rho'*(Bc+w*z)-(Bc+w*z')=
    (rho'-1)*(Bc+w*z)+w*(z-z') := by ring
  rw [hsplit]
  apply (abs_add _ _).trans
  rw [abs_mul,abs_mul,abs_of_nonpos (by linarith [hr.2.1] : rho'-1≤0),neg_sub]
  have hE : 0≤E := by linarith [hr.2.1,hr.2.2]
  exact add_le_add
    (mul_le_mul hr.2.2 hB (abs_nonneg _) hE)
    (mul_le_mul_of_nonneg_left he (abs_nonneg _))

end

end LTIntRelease.LTInt.P05

