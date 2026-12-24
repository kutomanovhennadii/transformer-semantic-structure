/- Formation and reuse of semantic structures.
In the paper: Appendix G.5.
Related paper statements: Corollary 841, Proposition 844. -/
import LTIntRelease.Chapter06.Core.LegacyIndexResourceEnvelope

namespace LTIntRelease.LTInt.P05

open Finset LTIntRelease.Literature.ModernCausal

open DenseHeads DenseDecoder LocalMaps

open scoped BigOperators

noncomputable section

abbrev IndexWitnessJ (eta : ℝ) (n : ℕ) :=
  Fintype.card (DenseIndexPortIndex (indexCertifiedLayers eta n) 2)

abbrev IndexWitnessY (eta : ℝ) (n : ℕ) (j : Fin (IndexWitnessJ eta n)) :=
  DenseIndexPortType (indexCertifiedLayers eta n) 2 j

def indexWitnessS (n : ℕ) (hn : 0<n) (eta : ℝ)
    (j : Fin (IndexWitnessJ eta n)) (B : IndexBits n) (x : Fin n×Fin n) :
    IndexWitnessY eta n j :=
  denseIndexPorts (indexCertifiedLayers eta n) (indexWitnessModel n hn eta).embed
    (indexWitnessModel n hn eta).pos 2 B x j

def indexWitnessH (n : ℕ) (hn : 0<n) (eta : ℝ)
    (x : Fin n×Fin n) (m : ∀ j,IndexWitnessY eta n j) : IndexFullToken n→ℝ :=
  denseIndexRebuiltLogits (indexCertifiedLayers eta n) (indexWitnessModel n hn eta).embed
    (indexWitnessModel n hn eta).pos (indexConcreteReadout eta n) 2 x m

theorem index_witness_port_logits_eq (n : ℕ) (hn : 0<n) (eta : ℝ) :
    indexPortLogits (indexWitnessH n hn eta) (indexWitnessS n hn eta)=
      indexWitnessFinalLogits n hn eta := by
  funext B x
  exact index_witness_ports_exact n hn eta B x

theorem index_witness_port_stable (n : ℕ) (hn : 0<n) (h2 : 2≤n) (eta gamma : ℝ)
    (he : 0<eta) (hg : 0<gamma) (x : Fin n×Fin n)
    (a b : ∀ j,IndexWitnessY eta n j)
    (ha : ∀ j,‖a j‖≤ indexWitnessPortRadius eta n j)
    (hb : ∀ j,‖b j‖≤ indexWitnessPortRadius eta n j)
    (hab : ∀ j,dist (a j) (b j)≤2*indexUniformPortEps gamma (indexCertifiedLip eta n)) :
    |indexLogitContrast (indexWitnessH n hn eta x a)-
      indexLogitContrast (indexWitnessH n hn eta x b)|<gamma := by
  have hM (l : ℕ) : 0≤ indexCertifiedPortRadius eta n l :=
    index_poly_nonnegative (index_certified_port_radius_poly eta he l) n h2
  have hL := index_poly_nonnegative (index_certified_lip_poly eta he) n h2
  have h := dense_index_flat_contrast_stability (indexCertifiedLayers eta n)
    (indexWitnessModel n hn eta).embed (indexWitnessModel n hn eta).pos
    (indexConcreteReadout eta n) 2 (indexCertifiedPortRadius eta n) 2
    (2*indexUniformPortEps gamma (indexCertifiedLip eta n)) hM (by norm_num) x
    (fun j=>index_witness_input_cube n hn eta he h2 (fun _ _=>false) x _) a b ha hb hab
  exact h.trans_lt (index_uniform_port_eps_strict gamma (indexCertifiedLip eta n) hg hL).2

theorem index_witness_quantizers (n : ℕ) (h2 : 2≤n) (eta gamma : ℝ)
    (he : 0<eta) (hg : 0<gamma) :
    ∃ (cap : Fin (IndexWitnessJ eta n)→ℕ)
      (quant : ∀ j,IndexWitnessY eta n j→Fin (cap j)),
      (∀ j,0<cap j) ∧
      (∀ j,Real.log (cap j:ℝ)≤ indexWitnessPortCost eta gamma n j*Real.log 2) ∧
      (∀ j a b,‖a‖≤ indexWitnessPortRadius eta n j→
        ‖b‖≤ indexWitnessPortRadius eta n j→quant j a=quant j b→
        dist a b≤2*indexUniformPortEps gamma (indexCertifiedLip eta n)) := by
  have hM (l : ℕ) : 0≤ indexCertifiedPortRadius eta n l :=
    index_poly_nonnegative (index_certified_port_radius_poly eta he l) n h2
  have hL := index_poly_nonnegative (index_certified_lip_poly eta he) n h2
  have hE := (index_uniform_port_eps_strict gamma (indexCertifiedLip eta n) hg hL).1
  obtain ⟨cap,quant,hcap,hcost,hdiam⟩ := dense_index_all_fin_quantizers
    (indexCertifiedLayers eta n) 2 (indexCertifiedPortRadius eta n)
    (indexUniformPortEps gamma (indexCertifiedLip eta n)) hM hE
  refine ⟨cap,quant,hcap,?_,hdiam⟩
  intro j
  unfold indexWitnessPortCost indexWitnessPortRadius
  have h2' : Real.log 2≠0 := (Real.log_pos (by norm_num)).ne'
  rw [div_mul_cancel₀ _ h2']
  exact hcost j

/- Paper: Corollary 841 "Joint distinction" (Appendix G.5). -/
theorem index_witness_T97_at_size (n : ℕ) (hn : 0<n) (h2 : 2≤n)
    (eta gamma : ℝ) (he : 0<eta) (hg : 0<gamma) (hg3 : gamma<Real.log 3)
    (heta : eta< indexMarginPrice gamma/4)
    (hbudget : indexPortBudget n (IndexWitnessJ eta n) (indexWitnessPortCost eta gamma n)<
      ((n*n:ℕ):ℝ)*(1-binaryEntropyNats (1/4)/Real.log 2)) :
    (∃ B j,¬∃ r:Fin 3,roleSep ⟨0,hn⟩ (indexWitnessS n hn eta) j B r) ∧
      indexFinalRisk n hn (indexWitnessFinalLogits n hn eta)<
        indexFinalRisk n hn (indexPortLogits (indexWitnessH n hn eta)
          (fun j B x=>collectivelySeparate ⟨0,hn⟩ (indexWitnessS n hn eta) B j x)) := by
  obtain ⟨cap,quant,hcap,hc,hcover⟩ := index_witness_quantizers n h2 eta gamma he hg
  have hS : ∀ j B x,‖indexWitnessS n hn eta j B x‖≤ indexWitnessPortRadius eta n j :=
    fun j B x=>index_witness_port_radius n hn eta he h2 B x j
  have hlow : indexFinalRisk n hn
      (indexPortLogits (indexWitnessH n hn eta) (indexWitnessS n hn eta))<
      indexMarginPrice gamma*(1/4) := by
    rw [index_witness_port_logits_eq]
    exact (index_witness_final_risk_small n hn eta he).trans (by simpa [div_eq_mul_inv] using heta)
  have H := index_T97_actual_collective_gap hn ⟨0,hn⟩ (indexWitnessH n hn eta)
    (indexWitnessS n hn eta) (indexWitnessPortRadius eta n)
    (fun _=>indexUniformPortEps gamma (indexCertifiedLip eta n)) gamma (1/4)
    hg3 (by norm_num) cap quant (indexWitnessPortCost eta gamma n) hcap hc hS hcover
    (index_witness_port_stable n hn h2 eta gamma he hg) hbudget hlow
  rw [index_witness_port_logits_eq] at H
  exact H

-- A fixed positive margin threshold and eta suffice. The same
-- original model at each n has finite parameters and ordinary NLL.

/- Paper: Corollary 841 "Joint distinction" (Appendix G.5). -/
theorem index_witness_T97_eventual (gamma eta : ℝ)
    (hg : 0<gamma) (hg3 : gamma<Real.log 3) (he : 0<eta)
    (heta : eta< indexMarginPrice gamma/4) :
    ∃ N:ℕ,∀ n (hn : 0<n),max N 2≤n →
      (∃ B j,¬∃ r:Fin 3,roleSep ⟨0,hn⟩ (indexWitnessS n hn eta) j B r) ∧
      indexFinalRisk n hn (indexWitnessFinalLogits n hn eta)<
        indexFinalRisk n hn (indexPortLogits (indexWitnessH n hn eta)
          (fun j B x=>collectivelySeparate ⟨0,hn⟩ (indexWitnessS n hn eta) B j x)) := by
  obtain ⟨A,B,hA,hB,hC⟩ := index_witness_resource_envelope eta gamma he hg
  let C := fun n=>indexPortBudget n (IndexWitnessJ eta n) (indexWitnessPortCost eta gamma n)
  obtain ⟨N,hN⟩ := index_family_resource_eventual C A B
    (1-binaryEntropyNats (1/4)/Real.log 2) hA hB index_entropy_quarter_fraction_pos hC
  exact ⟨N,fun n hn hbig=>index_witness_T97_at_size n hn
    ((le_max_right _ _).trans hbig) eta gamma he hg hg3 heta (by rw [mul_comm]; exact hN n hbig)⟩

-- Comparison against any completely separate competitor in the
-- declared common resource class. The bound hbudget is obtained
-- uniformly from packet 118, not from the competitor's risk.

/- Paper: Proposition 844 "Two attention blocks" (Appendix G.5). -/
theorem index_T98_strict_separate_comparison {n J : ℕ} {Y : Fin J→Type*}
    [∀ j,NormedAddCommGroup (Y j)] (hn : 0<n) (u0 : Fin n)
    (H : (Fin n×Fin n)→(∀ j,Y j)→IndexFullToken n→ℝ)
    (S : ∀ j,IndexBits n→Fin n×Fin n→Y j)
    (R eps : Fin J→ℝ) (gamma eta : ℝ) (hg3 : gamma<Real.log 3)
    (he : 0<eta) (heta : eta< indexMarginPrice gamma/4)
    (cap : Fin J→ℕ) (quant : ∀ j,Y j→Fin (cap j))
    (c : Fin J→ℝ) (hcap : ∀ j,0<cap j)
    (hc : ∀ j,Real.log (cap j:ℝ)≤c j*Real.log 2)
    (hS : ∀ j B x,‖S j B x‖≤R j)
    (hcover : ∀ j a b,‖a‖≤R j→‖b‖≤R j→quant j a=quant j b→dist a b≤2*eps j)
    (hstable : ∀ x (a b : ∀ j,Y j),
      (∀ j,‖a j‖≤R j)→(∀ j,‖b j‖≤R j)→
      (∀ j,dist (a j) (b j)≤2*eps j)→
      |indexLogitContrast (H x a)-indexLogitContrast (H x b)|<gamma)
    (hbudget : indexPortBudget n J c<
      ((n*n:ℕ):ℝ)*(1-binaryEntropyNats (1/4)/Real.log 2))
    (hsep : ∀ B,sepWorld u0 S B) :
    let a := indexConcretePlan n eta
    indexObservedNLL hn a.marker a.joint 1 a.scale a.suppress (by norm_num)-
      indexBayesNLL n< indexFinalRisk n hn (indexPortLogits H S) := by
  dsimp only
  have H' := index_T95_separate_risk_lower hn u0 H S R eps gamma (1/4) hg3
    (by norm_num) cap quant c hcap hc hS hcover hstable hbudget hsep
  have h := (index_actual_two_block_nll_witness n hn eta he).2
  apply h.trans
  exact lt_of_lt_of_le (by linarith only [heta]) H'

end

end LTIntRelease.LTInt.P05

