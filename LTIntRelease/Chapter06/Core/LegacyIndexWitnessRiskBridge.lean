/- Formation and reuse of semantic structures.
In the paper: Appendix G.5.
Related paper statements: Proposition 844. -/
import LTIntRelease.Chapter06.Core.LegacyIndexCollectiveRisk

namespace LTIntRelease.LTInt.P05

open Finset LTIntRelease.LTInt.P01R LTIntRelease.Literature.ModernCausal

open DenseHeads DenseDecoder LocalMaps

open scoped BigOperators

noncomputable section

variable {n : ℕ}

theorem index_final_risk_world_identity (n : ℕ) (hn : 0<n)
    (z : IndexBits n→Fin n×Fin n→IndexFullToken n→ℝ) :
    indexFinalRisk n hn z=
      ∑ w:IndexLawWorld n,indexWorldMass n w*
        indexOrdinaryExcess (indexFinalLaw (w.1 w.2.1 w.2.2.1))
          (z w.1 (w.2.1,w.2.2.1)) := by
  classical
  let f := fun (B:IndexBits n) (u v:Fin n)=>
    indexOrdinaryExcess (indexFinalLaw (B u v)) (z B (u,v))
  have hsum (B : IndexBits n) (u v : Fin n) :
      ∑ b:Bool,indexJointLaw n B u v b*f B u v=
        1/((Fintype.card (IndexBits n):ℝ)*(n:ℝ)^2)*f B u v := by
    rw [← Finset.sum_mul,index_joint_address_mass]
  have henum : (∑ i∈range (n*n),∑ B:IndexBits n,indexTableMass n B*
      f B (indexAddressAt n hn i).1 (indexAddressAt n hn i).2)=
        ∑ a:Fin n×Fin n,∑ B:IndexBits n,indexTableMass n B*f B a.1 a.2 := by
    rw [← Fin.sum_univ_eq_sum_range]
    apply Fintype.sum_equiv (addressEnumeration n)
    intro i
    simp [indexAddressAt,i.isLt]
  unfold indexFinalRisk indexEnumeratedBit
  change (∑ i∈range (n*n),∑ B:IndexBits n,indexTableMass n B*
    f B (indexAddressAt n hn i).1 (indexAddressAt n hn i).2)/((n*n:ℕ):ℝ)=_
  rw [henum]
  simp only [IndexLawWorld,Fintype.sum_prod_type,indexWorldMass]
  change (∑ u:Fin n,∑ v:Fin n,∑ B:IndexBits n,indexTableMass n B*f B u v)/
    ((n*n:ℕ):ℝ)=∑ B:IndexBits n,∑ u:Fin n,∑ v:Fin n,∑ b:Bool,
      indexJointLaw n B u v b*f B u v
  simp_rw [hsum]
  have hinner (u : Fin n) :
      (∑ v:Fin n,∑ B:IndexBits n,indexTableMass n B*f B u v)=
        ∑ B:IndexBits n,∑ v:Fin n,indexTableMass n B*f B u v := Finset.sum_comm
  -- Swap the finite sums so both sides enumerate the same array/address pairs.
  have hswap :
      (∑ u:Fin n,∑ v:Fin n,∑ B:IndexBits n,indexTableMass n B*f B u v)=
        ∑ B:IndexBits n,∑ u:Fin n,∑ v:Fin n,indexTableMass n B*f B u v := by
    simp_rw [hinner]
    exact Finset.sum_comm
  -- The uniform address factor is exactly 1/n².
  have hnR : (n:ℝ)≠0 := by exact_mod_cast hn.ne'
  have hc : (Fintype.card (IndexBits n):ℝ)≠0 := by exact_mod_cast Fintype.card_ne_zero
  -- Use the unswapped form rather than a new distribution.
  rw [hswap]
  simp_rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro B _
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro v _
  unfold indexTableMass
  push_cast
  field_simp [hnR,hc]
  <;> ring <;> simp

def indexWitnessModel (n : ℕ) (hn : 0<n) (eta : ℝ) :=
  let a := indexConcretePlan n eta
  indexPhysicalModel n hn a.marker a.joint 1 a.scale a.suppress (by norm_num)

def indexWitnessFinalLogits (n : ℕ) (hn : 0<n) (eta : ℝ)
    (B : IndexBits n) (x : Fin n×Fin n) : IndexFullToken n→ℝ :=
  logits (indexWitnessModel n hn eta) (indexFullStream B x.1 x.2 false) (indexFinalReadPos n)

theorem index_witness_input_cube (n : ℕ) (hn : 0<n) (eta : ℝ) (he : 0<eta) (h2 : 2≤n)
    (B : IndexBits n) (x : Fin n×Fin n) :
    ∀ i,Cube 2 (denseIndexInput (indexWitnessModel n hn eta).embed
      (indexWitnessModel n hn eta).pos B x i) := by
  intro i c
  let a := indexConcretePlan n eta
  have hs := (index_concrete_plan_signs eta he n h2).2.2.2
  have hemb := index_physical_embed_bound a.scale (indexFullStream B x.1 x.2 false i) c
  have hpos := index_physical_position_bound hn a.scale i c
  rw [abs_of_pos hs.1,max_eq_left hs.2] at hemb
  rw [abs_of_pos hs.1] at hpos
  change |indexPhysicalEmbedding n a.scale (indexFullStream B x.1 x.2 false i) c+
    indexPhysicalPosition n hn a.scale i c|≤2
  exact (abs_add_le _ _).trans (by linarith)

theorem index_witness_certified_states (n : ℕ) (hn : 0<n) (eta : ℝ)
    (B : IndexBits n) (x : Fin n×Fin n) :
    denseNaturalStack (indexCertifiedLayers eta n)
      (denseIndexInput (indexWitnessModel n hn eta).embed (indexWitnessModel n hn eta).pos B x) 2=
      states (indexWitnessModel n hn eta) (indexFullStream B x.1 x.2 false) 2 := by
  rw [dense_index_input_is_model]
  change blockEval (indexCertifiedSecond eta n)
    (blockEval (indexCertifiedFirst eta n) (input (indexWitnessModel n hn eta)
      (indexFullStream B x.1 x.2 false)))=_
  rw [index_certified_first_forward,index_certified_second_forward]
  rfl

theorem index_witness_ports_exact (n : ℕ) (hn : 0<n) (eta : ℝ)
    (B : IndexBits n) (x : Fin n×Fin n) :
    denseIndexRebuiltLogits (indexCertifiedLayers eta n) (indexWitnessModel n hn eta).embed
      (indexWitnessModel n hn eta).pos (indexConcreteReadout eta n) 2 x
      (denseIndexPorts (indexCertifiedLayers eta n) (indexWitnessModel n hn eta).embed
        (indexWitnessModel n hn eta).pos 2 B x)=indexWitnessFinalLogits n hn eta B x := by
  rw [dense_index_rebuilt_logits_actual,index_witness_certified_states]
  rfl

theorem index_witness_port_radius (n : ℕ) (hn : 0<n) (eta : ℝ) (he : 0<eta) (h2 : 2≤n) :
    ∀ B x a,‖denseIndexPorts (indexCertifiedLayers eta n) (indexWitnessModel n hn eta).embed
      (indexWitnessModel n hn eta).pos 2 B x a‖≤
        indexCertifiedPortRadius eta n (denseIndexPortEquiv (indexCertifiedLayers eta n) 2 a).1.val := by
  apply dense_index_flat_port_bounds
  intro B x l j a
  exact dense_natural_transcript_radius_valid (indexCertifiedLayers eta) (fun _=>2)
    indexOldLength n indexSuffixLength 2 (by norm_num) (by unfold indexOldLength; omega)
    _ (index_witness_input_cube n hn eta he h2 B x) l j a

theorem index_witness_final_actual_logit (n : ℕ) (hn : 0<n) (eta : ℝ)
    (w : IndexLawWorld n) :
    indexWitnessFinalLogits n hn eta w.1 (w.2.1,w.2.2.1)=
      actualScheduledLogit n hn w.1 w.2.1 w.2.2.1 w.2.2.2
        (indexConcretePlan n eta).marker (indexConcretePlan n eta).joint
        1 (indexConcretePlan n eta).scale (indexConcretePlan n eta).suppress (by norm_num)
        (indexFinalReadPos n) := by
  let a := indexConcretePlan n eta
  let w' : IndexLawWorld n := (w.1,w.2.1,w.2.2.1,false)
  have hprefix : indexPrefixAt (indexFinalReadPos n) w'=
      indexPrefixAt (indexFinalReadPos n) w := by
    funext j
    exact natural_index_no_future_answer _ _ _ _ _ j.val
      (by simpa [naturalIndexLayout] using j.isLt)
  funext t
  unfold indexWitnessFinalLogits indexWitnessModel
  dsimp only
  rw [index_model_logits_exact hn _ _ _ _ _ _ _ _ _ _ (indexFinalReadPos n) (by
    unfold indexFinalReadPos indexPredictionCount; omega)]
  exact scheduled_actual_prefix_causal hn a.marker a.joint 1 a.scale a.suppress
    (by norm_num) (indexFinalReadPos n) w' w hprefix t

theorem index_witness_final_le_sequence (n : ℕ) (hn : 0<n) (eta : ℝ) :
    let a := indexConcretePlan n eta
    indexFinalRisk n hn (indexWitnessFinalLogits n hn eta)≤
      indexOrdinarySequenceExcess hn a.marker a.joint 1 a.scale a.suppress (by norm_num) := by
  dsimp only
  let a := indexConcretePlan n eta
  let i : Fin (indexPredictionCount n) := ⟨indexFinalReadPos n,by
    unfold indexPredictionCount indexFinalReadPos; omega⟩
  rw [index_final_risk_world_identity]
  have he (w : IndexLawWorld n) :
      indexOrdinaryExcess (indexFinalLaw (w.1 w.2.1 w.2.2.1))
        (indexWitnessFinalLogits n hn eta w.1 (w.2.1,w.2.2.1))=
      actualIndexExcess hn a.marker a.joint 1 a.scale a.suppress (by norm_num) i.val w := by
    unfold actualIndexExcess
    have hp : indexActualLaw i.val w=indexFinalLaw (w.1 w.2.1 w.2.2.1) := by
      funext t
      exact index_actual_final_full_law hn w t
    rw [hp,index_witness_final_actual_logit]
  simp_rw [he]
  unfold indexOrdinarySequenceExcess
  apply Finset.single_le_sum (f := fun j : Fin (indexPredictionCount n) =>
    ∑ w : IndexLawWorld n, indexWorldMass n w *
      actualIndexExcess hn a.marker a.joint 1 a.scale a.suppress (by norm_num) j.val w) _ (mem_univ i)
  intro j _
  apply Finset.sum_nonneg
  intro w _
  exact mul_nonneg (index_world_nonnegative w)
    (index_ordinary_excess_nonnegative _ _ (index_actual_law_nonnegative hn j.val w)
      (index_actual_law_mass hn j.val w))

/- Paper: Proposition 844 "Two attention blocks" (Appendix G.5). -/
theorem index_witness_final_risk_small (n : ℕ) (hn : 0<n) (eta : ℝ) (he : 0<eta) :
    indexFinalRisk n hn (indexWitnessFinalLogits n hn eta)<eta := by
  let a := indexConcretePlan n eta
  have h := index_actual_two_block_nll_witness n hn eta he
  have H := index_witness_final_le_sequence n hn eta
  dsimp only at H
  rw [← index_ordinary_nll_identity hn a.marker a.joint 1 a.scale a.suppress (by norm_num)] at H
  exact H.trans_lt h.2

end

end LTIntRelease.LTInt.P05

