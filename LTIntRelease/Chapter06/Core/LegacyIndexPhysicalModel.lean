/- Formation and reuse of semantic structures.
In the paper: Appendix G.5.
Related paper statements: Proposition 844. -/
import LTIntRelease.Chapter06.Core.LegacyIndexTolerances

namespace LTIntRelease.LTInt.P05

open Finset LTIntRelease.LTInt.P01

open LTIntRelease.Literature.ModernCausal

open DenseHeads AnchorSimulation DenseDecoder LocalMaps

open scoped BigOperators

noncomputable section

variable {n : ℕ}

def indexTokenRegister (tok : IndexFullToken n) :
    IndexRegisters n (indexOutWidth n)→ℝ
  | .inl (b,k)=>
    if b=0 then firstRoleFeature (lexicalFeatureView tok) k
    else if b=1 then secondRoleFeature (lexicalFeatureView tok) k
    else 0
  | .inr (.inl _)=>0
  | .inr (.inr j)=>if j=7 then tableBitFeature (lexicalFeatureView tok) else 0

def indexPositionRegister (n : ℕ) (hn : 0<n) (i : ℕ) :
    IndexRegisters n (indexOutWidth n)→ℝ :=
  indexInputRegister (IndexFullToken.bos (n:=n)) i
    (indexOutputSchedule n hn) (indexCategorySchedule n hn)

theorem index_token_position_split (hn : 0<n) (tok : IndexFullToken n)
    (i : ℕ) (r : IndexRegisters n (indexOutWidth n)) :
    indexInputRegister tok i (indexOutputSchedule n hn) (indexCategorySchedule n hn) r=
      indexTokenRegister tok r+indexPositionRegister n hn i r := by
  cases r with
  | inl bk=>
    rcases bk with ⟨b,k⟩
    fin_cases b <;> simp [indexInputRegister,indexTokenRegister,indexPositionRegister,
      lexicalFeatureView,firstRoleFeature,secondRoleFeature]
  | inr r=>
    cases r with
    | inl k=>simp [indexInputRegister,indexTokenRegister,indexPositionRegister]
    | inr j=>fin_cases j <;> simp [indexInputRegister,indexTokenRegister,
        indexPositionRegister,lexicalFeatureView,tableBitFeature]

theorem index_token_register_bound (tok : IndexFullToken n)
    (r : IndexRegisters n (indexOutWidth n)) : |indexTokenRegister tok r|≤1 := by
  cases r with
  | inl bk=>
    rcases bk with ⟨b,k⟩
    fin_cases b <;> simp [indexTokenRegister,first_role_feature_bounded,
      second_role_feature_bounded]
  | inr r=>
    cases r with
    | inl k=>simp [indexTokenRegister]
    | inr j=>fin_cases j <;> simp [indexTokenRegister,table_bit_feature_bounded]

theorem index_position_register_bound (hn : 0<n) (i : ℕ)
    (r : IndexRegisters n (indexOutWidth n)) :
    |indexPositionRegister n hn i r|≤1 := by
  unfold indexPositionRegister
  cases r with
  | inl bk=>
    rcases bk with ⟨b,k⟩
    fin_cases b <;> simp [indexInputRegister,lexicalFeatureView,
      firstRoleFeature,secondRoleFeature]
    all_goals split <;> simp [address_sign_abs]
  | inr r=>
    cases r with
    | inl k=>exact index_output_schedule_bounded n hn i k
    | inr j=>
      fin_cases j <;> simp [indexInputRegister,lexicalFeatureView,
        tableBitFeature,index_category_schedule_bounded]
      all_goals split <;> norm_num

abbrev IndexPhysicalWidth (n : ℕ) := indexRegisterWidth n (indexOutWidth n)+1

def indexPhysicalEmbedding (n : ℕ) (s : ℝ)
    (tok : IndexFullToken n) : V (IndexPhysicalWidth n) :=
  Fin.cases 1 (fun j=>s*indexTokenRegister tok ((indexRegEquiv n (indexOutWidth n)).symm j))

-- Finite absolute position table: outside its actual cap, zero extension.

def indexPhysicalPosition (n : ℕ) (hn : 0<n) (s : ℝ) (i : ℕ) :
    V (IndexPhysicalWidth n) :=
  if i< indexPredictionCount n then
    Fin.cases 0 (fun j=>s*indexPositionRegister n hn i
      ((indexRegEquiv n (indexOutWidth n)).symm j))
  else 0

theorem index_physical_position_bound (hn : 0<n) (s : ℝ) (i : ℕ) :
    Cube |s| (indexPhysicalPosition n hn s i) := by
  intro j
  unfold indexPhysicalPosition
  split
  · refine Fin.cases ?_ (fun j=>?_) j
    · simp
    · simp only [Fin.cases_succ,abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (index_position_register_bound hn i _)
  · simp

theorem index_physical_embed_bound (s : ℝ) (tok : IndexFullToken n) :
    Cube (max 1 |s|) (indexPhysicalEmbedding n s tok) := by
  intro j
  unfold indexPhysicalEmbedding
  refine Fin.cases ?_ (fun j=>?_) j
  · simpa using (le_max_left (1:ℝ) |s|)
  · simp only [Fin.cases_succ,abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (index_token_register_bound tok _)).trans
      (le_max_right _ _)

def indexPhysicalModel (n : ℕ) (hn : 0<n) (A lam eps s M : ℝ) (he : 0<eps) :
    Model (IndexFullToken n) (IndexFullToken n) (IndexPhysicalWidth n) where
  depth := 2
  blocks := fun l=>Fin.cases (indexFirstBlock n (indexOutWidth n) A eps s he)
    (fun _=>indexSecondBlock n (indexOutWidth n) lam eps s he) l
  embed := indexPhysicalEmbedding n s
  pos := indexPhysicalPosition n hn s
  posBound := |s|
  posBound_nonneg := abs_nonneg _
  pos_bounded := index_physical_position_bound hn s
  readout := compose
    (liftRead s (baseDen (indexRegisterWidth n (indexOutWidth n)) eps)
      (indexOutputMatrix n M) (fun _=>0))
    (rms (fun _=>1) eps he)

theorem index_model_input_exact (hn : 0<n) (A lam eps s M : ℝ) (he : 0<eps)
    (tok : ℕ→IndexFullToken n) (i : ℕ) (hi : i< indexPredictionCount n) :
    input (indexPhysicalModel n hn A lam eps s M he) tok i=
      pack s (initialIndexState tok (indexOutputSchedule n hn)
        (indexCategorySchedule n hn) i) := by
  funext j
  dsimp only [input,indexPhysicalModel,indexPhysicalPosition,indexPhysicalEmbedding]
  rw [if_pos hi]
  refine Fin.cases ?_ (fun j=>?_) j
  · simp
  · simp only [Fin.cases_succ,pack_succ]
    unfold initialIndexState
    rw [index_token_position_split]
    ring

/- Paper: Proposition 844 "Two attention blocks" (Appendix G.5). -/
theorem index_model_logits_exact (hn : 0<n) (B : IndexBits n)
    (u v : Fin n) (b : Bool) (A lam eps s M : ℝ) (he : 0<eps)
    (i : ℕ) (hi : i< indexPredictionCount n) (t : IndexFullToken n) :
    logits (indexPhysicalModel n hn A lam eps s M he) (indexFullStream B u v b) i t=
      actualScheduledLogit n hn B u v b A lam eps s M he i t := by
  let model := indexPhysicalModel n hn A lam eps s M he
  let tok := indexFullStream B u v b
  let x := scheduledIndexState n hn B u v b
  have hinput : ∀ j≤ i,input model tok j=pack s (x j) := by
    intro j hj
    exact index_model_input_exact hn A lam eps s M he tok j (lt_of_le_of_lt hj hi)
  have hfirst : ∀ j≤ i,states model tok 1 j=
      blockEval (indexFirstBlock n (indexOutWidth n) A eps s he)
        (fun k=>pack s (x k)) j := by
    intro j hj
    change blockEval (indexFirstBlock n (indexOutWidth n) A eps s he) (input model tok) j=_
    exact block_prefix _ _ _ _ (fun k hk=>hinput k (hk.trans hj))
  have hsecond : states model tok 2 i=actualIndexTwoBlocks n (indexOutWidth n)
      A lam eps s he x i := by
    change blockEval (indexSecondBlock n (indexOutWidth n) lam eps s he) (states model tok 1) i=_
    unfold actualIndexTwoBlocks
    exact block_prefix _ _ _ _ hfirst
  change evalMap model.readout (states model tok 2 i) t=_
  rw [hsecond]
  rfl

theorem index_model_dimension (n : ℕ) :
    IndexPhysicalWidth n=6*indexCodeWidth n+indexOutWidth n+11 := by
  unfold IndexPhysicalWidth
  rw [index_register_width]

end

end LTIntRelease.LTInt.P05

