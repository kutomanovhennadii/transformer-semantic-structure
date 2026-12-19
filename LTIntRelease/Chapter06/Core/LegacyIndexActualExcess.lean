/- Formation and reuse of semantic structures. -/
/- Formation and reuse of semantic structures. -/
/- Formation and reuse of semantic structures. -/
/- Formation and reuse of semantic structures.
Auxiliary declarations required by the selected proofs and their elaboration context. -/
import LTIntRelease.Chapter06.Core.LegacyIndexLogitContract

namespace LTIntRelease.LTInt.P05

open Finset LTIntRelease.LTInt.P01 LTIntRelease.LTInt.P01R

open LTIntRelease.Literature.ModernCausal

open AnchorSimulation DenseDecoder LocalMaps

open scoped BigOperators

noncomputable section

variable {n : ℕ}

def scheduledDecodedState (n : ℕ) (hn : 0<n) (B : IndexBits n)
    (u v : Fin n) (b : Bool) (A lam eps s : ℝ) : IndexState n (indexOutWidth n) :=
  secondDecodedState lam eps s
    (firstDecodedState A eps s (scheduledIndexState n hn B u v b))

theorem scheduled_final_cube (hn : 0<n) (B : IndexBits n) (u v : Fin n)
    (b : Bool) (A lam eps s : ℝ) (he : 0<eps) :
    ∀ i,Cube 1 (scheduledDecodedState n hn B u v b A lam eps s i) := by
  let x := scheduledIndexState n hn B u v b
  let y := firstDecodedState A eps s x
  have hx := natural_index_state_cube B u v b (indexOutputSchedule n hn)
    (indexCategorySchedule n hn) (index_output_schedule_bounded n hn)
    (index_category_schedule_bounded n hn)
  have hz := natural_index_zero_slots B u v b (indexOutputSchedule n hn)
    (indexCategorySchedule n hn)
  have hy := index_first_cube A eps s he x hx hz.1
  have hr (i : ℕ) (j : Fin 10) :
      readReg (y i) (scalarReg j)=readReg (x i) (scalarReg j) :=
    first_decoded_nonwork A eps s x i _ (fun _=>by simp [scalarReg,codeReg])
      (fun _=>by simp [scalarReg,codeReg])
  exact index_second_cube lam eps s he y hy
    (fun i=> (hr i 8).trans (hz.2 i).1)
    (fun i=> (hr i 9).trans (hz.2 i).2)
    (fun i=>by
      rw [hr i 3]
      change readReg (naturalIndexState B u v b _ _ i) (scalarReg 3)=0 ∨
        readReg (naturalIndexState B u v b _ _ i) (scalarReg 3)=1
      rw [natural_index_final_marker]
      split <;> simp)

def indexReadTolerance (eps s delta' : ℝ) : ℝ :=
  2*delta'+(2+(5/4)/indexSilu 1)*(s^2/eps)

def indexLogitTolerance (n : ℕ) (M eps s delta' : ℝ) : ℝ :=
  (s^2/eps)*(M*((indexOutWidth n:ℝ)+3)+Real.log 3/2)+
    (Real.log 3/2)*indexReadTolerance eps s delta'

theorem index_read_tolerance_nonneg (eps s delta' : ℝ)
    (he : 0<eps) (hd : 0≤delta') :
    0≤ indexReadTolerance eps s delta' := by
  unfold indexReadTolerance indexSilu
  positivity

theorem index_logit_tolerance_nonneg (n : ℕ) (M eps s delta' : ℝ)
    (he : 0<eps) (hM : 0≤M) (hd : 0≤delta') :
    0≤ indexLogitTolerance n M eps s delta' := by
  have h := index_read_tolerance_nonneg eps s delta' he hd
  unfold indexLogitTolerance
  positivity

theorem scheduled_gate_reference_error (hn : 0<n)
    (B : IndexBits n) (u v : Fin n) (b : Bool)
    (A lam eps s delta delta' N : ℝ)
    (he : 0<eps) (hA : 0≤A) (hlam : 0≤lam)
    (hd : 0<delta) (hd' : 0<delta') (hN : 0<N)
    (hE : s^2/eps≤1/4)
    (hsmall : 2*(Fintype.card (JointCoordinates n):ℝ)*(2*delta+s^2/eps)≤1)
    (hsmall' : 4*(s^2/eps)*((Fintype.card (JointCoordinates n):ℝ)+2)≤1/2)
    (hcard : ((naturalIndexLayout n).mask.card:ℝ)≤N)
    (hscale : Real.log (N/delta)≤A/2) (hscale' : Real.log (N/delta')≤lam/2)
    (i : ℕ) :
    |scheduledBitRead n hn B u v b A lam eps s i-
      indexReferenceGate (n:=n) i (B u v)|≤ indexReadTolerance eps s delta' := by
  by_cases hi : i=indexFinalReadPos n
  · subst i
    rw [indexReferenceGate,if_pos rfl]
    exact actual_physical_index_bit B u v b (indexOutputSchedule n hn)
      (indexCategorySchedule n hn) A lam eps s delta delta' N he hA hlam hd hd' hN
      (index_output_schedule_bounded n hn) (index_category_schedule_bounded n hn)
      hE hsmall hsmall' hcard hscale hscale'
  · rw [scheduled_index_nonfinal_gate n hn B u v b A lam eps s i hi,
      indexReferenceGate,if_neg hi,sub_zero,abs_zero]
    exact index_read_tolerance_nonneg eps s delta' he hd'.le

-- Perturbation of the full vocabulary, with the same two actual blocks
-- at every position. The final RMS scaling contributes once.

theorem scheduled_physical_reference_error (hn : 0<n)
    (B : IndexBits n) (u v : Fin n) (b : Bool)
    (A lam eps s M delta delta' N : ℝ)
    (he : 0<eps) (hs : 0<s) (hM : 0≤M)
    (hA : 0≤A) (hlam : 0≤lam)
    (hd : 0<delta) (hd' : 0<delta') (hN : 0<N)
    (hE : s^2/eps≤1/4)
    (hsmall : 2*(Fintype.card (JointCoordinates n):ℝ)*(2*delta+s^2/eps)≤1)
    (hsmall' : 4*(s^2/eps)*((Fintype.card (JointCoordinates n):ℝ)+2)≤1/2)
    (hcard : ((naturalIndexLayout n).mask.card:ℝ)≤N)
    (hscale : Real.log (N/delta)≤A/2) (hscale' : Real.log (N/delta')≤lam/2)
    (i : ℕ) (t : IndexFullToken n) :
    |actualScheduledLogit n hn B u v b A lam eps s M he i t-
      indexReferenceLogit n hn M i (B u v) t|≤ indexLogitTolerance n M eps s delta' := by
  let x := scheduledDecodedState n hn B u v b A lam eps s i
  let E := s^2/eps
  let z := scheduledBitRead n hn B u v b A lam eps s i
  let z' := indexReferenceGate (n:=n) i (B u v)
  let w := indexOutputBitWeight t
  let L := scheduledBaseLogit n hn M i t
  have hx := scheduled_final_cube hn B u v b A lam eps s he i
  have hρ := index_rho_unit_error eps s he x hx
  have hz : |z|≤1 := hx _
  have hclose := scheduled_gate_reference_error hn B u v b A lam eps s delta delta' N
    he hA hlam hd hd' hN hE hsmall hsmall' hcard hscale hscale' i
  have hL := index_base_logit_bound hn M hM i t
  have hw := index_output_bit_weight_bound t
  rw [scheduled_physical_logit_factor n hn B u v b A lam eps s M he hs,
    indexReferenceLogit]
  change |rho eps s x*(L+w*z)-(L+w*z')|≤_
  have hsum : |L+w*z|≤|L|+|w| := by
    apply (abs_add_le _ _).trans
    rw [abs_mul]
    exact add_le_add_left (mul_le_of_le_one_right (abs_nonneg w) hz) _
  have H := index_final_rms_logit_error (rho eps s x) E L w z z'
    (indexReadTolerance eps s delta') ⟨hρ.1.le,hρ.2⟩ hsum hz hclose
  apply H.trans
  unfold indexLogitTolerance
  exact add_le_add (mul_le_mul_of_nonneg_left (add_le_add hL hw)
    (by dsimp [E]; positivity))
    (mul_le_mul_of_nonneg_right hw (index_read_tolerance_nonneg eps s delta' he hd'.le))

-- Causality on actual token prefixes; later hidden variables are not
-- fed to the model despite their use in external world enumeration.

theorem scheduled_actual_prefix_causal (hn : 0<n) (A lam eps s M : ℝ)
    (he : 0<eps) (i : ℕ) (w w' : IndexLawWorld n)
    (hp : indexPrefixAt i w=indexPrefixAt i w') :
    ∀ t,actualScheduledLogit n hn w.1 w.2.1 w.2.2.1 w.2.2.2
        A lam eps s M he i t=
      actualScheduledLogit n hn w'.1 w'.2.1 w'.2.2.1 w'.2.2.2
        A lam eps s M he i t := by
  let x := scheduledIndexState n hn w.1 w.2.1 w.2.2.1 w.2.2.2
  let y := scheduledIndexState n hn w'.1 w'.2.1 w'.2.2.1 w'.2.2.2
  have hxy : ∀ j≤ i,x j=y j := by
    intro j hj
    have h := congrFun hp ⟨j,by omega⟩
    unfold x y scheduledIndexState naturalIndexState initialIndexState
    change indexFullStream w.1 w.2.1 w.2.2.1 w.2.2.2 j=
      indexFullStream w'.1 w'.2.1 w'.2.2.1 w'.2.2.2 j at h
    rw [h]
  have hfirst : ∀ j≤ i,
      blockEval (indexFirstBlock n (indexOutWidth n) A eps s he) (fun k=>pack s (x k)) j=
      blockEval (indexFirstBlock n (indexOutWidth n) A eps s he) (fun k=>pack s (y k)) j := by
    intro j hj
    apply block_prefix
    intro k hk
    rw [hxy k (hk.trans hj)]
  have hsecond :
      actualIndexTwoBlocks n (indexOutWidth n) A lam eps s he x i=
      actualIndexTwoBlocks n (indexOutWidth n) A lam eps s he y i := by
    unfold actualIndexTwoBlocks
    exact block_prefix _ _ _ _ hfirst
  intro t
  unfold actualScheduledLogit
  change evalMap _ (evalMap _ (actualIndexTwoBlocks n _ A lam eps s he x i)) t=
    evalMap _ (evalMap _ (actualIndexTwoBlocks n _ A lam eps s he y i)) t
  rw [hsecond]

def actualIndexExcess (hn : 0<n) (A lam eps s M : ℝ)
    (he : 0<eps) (i : ℕ) (w : IndexLawWorld n) : ℝ :=
  indexOrdinaryExcess (indexActualLaw i w)
    (actualScheduledLogit n hn w.1 w.2.1 w.2.2.1 w.2.2.2 A lam eps s M he i)

theorem actual_index_excess_from_close (hn : 0<n) (A lam eps s M e : ℝ)
    (he : 0<eps) (hM : 0≤M) (herr : 0≤e)
    (i : ℕ) (w : IndexLawWorld n)
    (hclose : ∀ t,|actualScheduledLogit n hn w.1 w.2.1 w.2.2.1 w.2.2.2
      A lam eps s M he i t-indexReferenceLogit n hn M i (w.1 w.2.1 w.2.2.1) t|≤e) :
    actualIndexExcess hn A lam eps s M he i w≤2*e+
      (Fintype.card (IndexFullToken n):ℝ)*Real.exp (-M) := by
  have h := index_reference_logit_contract hn M hM i (w.1 w.2.1 w.2.2.1)
  unfold actualIndexExcess
  have hsupport (t : IndexFullToken n) (ht : 0< indexActualLaw i w t) :
      |indexReferenceLogit n hn M i (w.1 w.2.1 w.2.2.1) t-
        (indexReferenceShift n hn M i+Real.log (indexActualLaw i w t))|≤0 := by
    rw [index_actual_scheduled_law hn i w t] at ht ⊢
    rw [h.1 t ht,sub_self,abs_zero]
  have hoff (t : IndexFullToken n) (ht : indexActualLaw i w t=0) :
      indexReferenceLogit n hn M i (w.1 w.2.1 w.2.2.1) t≤
        indexReferenceShift n hn M i-M+0 := by
    rw [index_actual_scheduled_law hn i w t] at ht
    simpa using h.2 t ht
  have H := full_vocab_excess_perturbation (indexActualLaw i w)
    (indexReferenceLogit n hn M i (w.1 w.2.1 w.2.2.1))
    (actualScheduledLogit n hn w.1 w.2.1 w.2.2.1 w.2.2.2 A lam eps s M he i)
    (indexReferenceShift n hn M i) 0 M e
    (index_actual_law_nonnegative hn i w) (index_actual_law_mass hn i w)
    le_rfl herr hsupport hoff hclose
  simpa using H

-- Fixed number of lexical tokens plus EOS predictions, starting at BOS.

def indexPredictionCount (n : ℕ) := 15*(n*n)+15

def indexOrdinarySequenceExcess (hn : 0<n) (A lam eps s M : ℝ)
    (he : 0<eps) : ℝ :=
  ∑ i:Fin (indexPredictionCount n),∑ w:IndexLawWorld n,
    indexWorldMass n w*actualIndexExcess hn A lam eps s M he i.val w

theorem actual_index_sequence_excess_bound (hn : 0<n) (A lam eps s M e : ℝ)
    (he : 0<eps) (hM : 0≤M) (herr : 0≤e)
    (hclose : ∀ i (w : IndexLawWorld n) t,
      |actualScheduledLogit n hn w.1 w.2.1 w.2.2.1 w.2.2.2 A lam eps s M he i t-
        indexReferenceLogit n hn M i (w.1 w.2.1 w.2.2.1) t|≤e) :
    indexOrdinarySequenceExcess hn A lam eps s M he≤
      (indexPredictionCount n:ℝ)*
        (2*e+(Fintype.card (IndexFullToken n):ℝ)*Real.exp (-M)) := by
  unfold indexOrdinarySequenceExcess
  let K := 2*e+(Fintype.card (IndexFullToken n):ℝ)*Real.exp (-M)
  have H (i : Fin (indexPredictionCount n)) :
      ∑ w:IndexLawWorld n,indexWorldMass n w*actualIndexExcess hn A lam eps s M he i.val w≤K := by
    calc
      _≤∑ w:IndexLawWorld n,indexWorldMass n w*K :=
        Finset.sum_le_sum (fun w _=>mul_le_mul_of_nonneg_left
          (actual_index_excess_from_close hn A lam eps s M e he hM herr i.val w
            (hclose i.val w)) (index_world_nonnegative w))
      _=K := by rw [← Finset.sum_mul,index_world_total n hn,one_mul]
  calc
    _≤∑ _i:Fin (indexPredictionCount n),K:=Finset.sum_le_sum (fun i _=>H i)
    _=_ := by simp [K,nsmul_eq_mul,mul_add]

end

end LTIntRelease.LTInt.P05

