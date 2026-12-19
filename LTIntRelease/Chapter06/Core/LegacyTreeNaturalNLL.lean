/- Formation and reuse of semantic structures. -/
/- Formation and reuse of semantic structures. -/
/- Formation and reuse of semantic structures. -/
/- Formation and reuse of semantic structures.
Auxiliary declarations required by the selected proofs and their elaboration context. -/
import LTIntRelease.Chapter06.Core.LegacyTreeFiniteAllocation

import LTIntRelease.Chapter06.Core.SoftmaxScore

namespace LTIntRelease.LTInt.P05

open Finset LTIntRelease.Literature.ModernCausal

open LocalMaps DenseDecoder

open scoped BigOperators

noncomputable section

def treeIdealLogit {m : ℕ} (u : ℝ) (a : LearnedToken m) : ℝ :=
  Real.log (1+bitSign a.1*u)

theorem tree_ideal_exp_total (m : ℕ) (hm : 0< m) (u : ℝ) (hu : |u|<1) :
    letI : Nonempty (LearnedToken m) := ⟨(false,⟨0,hm⟩)⟩
    expTotal (treeIdealLogit (m:=m) u)=2*(m:ℝ) := by
  letI : Nonempty (LearnedToken m) := ⟨(false,⟨0,hm⟩)⟩
  have h (b : Bool) : 0<1+bitSign b*u := by
    cases b <;> simp [bitSign] <;> linarith [(abs_lt.mp hu).1,(abs_lt.mp hu).2]
  unfold expTotal treeIdealLogit
  simp_rw [Real.exp_log (h _)]
  rw [Fintype.sum_prod_type,Fintype.sum_bool]
  simp [bitSign,nsmul_eq_mul]
  ring

theorem tree_ideal_softmax_exact (m : ℕ) (hm : 0< m) (u : ℝ) (hu : |u|<1)
    (a : LearnedToken m) :
    letI : Nonempty (LearnedToken m) := ⟨(false,⟨0,hm⟩)⟩
    softmaxLaw (treeIdealLogit u) a=treeTokenProb m u a := by
  letI : Nonempty (LearnedToken m) := ⟨(false,⟨0,hm⟩)⟩
  have h : 0<1+bitSign a.1*u := by
    cases a.1 <;> simp [bitSign] <;> linarith [(abs_lt.mp hu).1,(abs_lt.mp hu).2]
  unfold softmaxLaw
  rw [tree_ideal_exp_total m hm u hu]
  unfold treeIdealLogit treeTokenProb
  rw [Real.exp_log h]

theorem tree_logsumexp_shift_bound {A : Type*} [Fintype A] [Nonempty A]
    (z w : A→ℝ) (eta : ℝ) (h : ∀ a,|z a-w a|≤eta) :
    |Real.log (expTotal z)-Real.log (expTotal w)|≤eta := by
  have H (z w : A→ℝ) (h : ∀ a,z a≤w a+eta) :
      Real.log (expTotal z)≤Real.log (expTotal w)+eta := by
    have hs : expTotal z≤expTotal w*Real.exp eta := by
      unfold expTotal
      rw [Finset.sum_mul]
      apply Finset.sum_le_sum
      intro a ha
      rw [←Real.exp_add]
      exact Real.exp_le_exp.mpr (h a)
    have hp:=expTotal_pos w
    have hlog:=Real.log_le_log (expTotal_pos z) hs
    rwa [Real.log_mul hp.ne' (Real.exp_pos eta).ne',Real.log_exp] at hlog
  apply abs_le.mpr
  have h1:=H z w (fun a=>by linarith [(abs_le.mp (h a)).2])
  have h2:=H w z (fun a=>by linarith [(abs_le.mp (h a)).1])
  exact ⟨by linarith,by linarith⟩

theorem tree_softmax_nll_delta {A : Type*} [Fintype A] [Nonempty A]
    (z w : A→ℝ) (eta : ℝ) (h : ∀ a,|z a-w a|≤eta) (a : A) :
    |(-Real.log (softmaxLaw z a))-(-Real.log (softmaxLaw w a))|≤2*eta := by
  unfold softmaxLaw
  rw [Real.log_div (Real.exp_pos _).ne' (expTotal_pos z).ne',
      Real.log_div (Real.exp_pos _).ne' (expTotal_pos w).ne',
      Real.log_exp,Real.log_exp]
  have H':=tree_logsumexp_shift_bound z w eta h
  rw [show -(z a-Real.log (expTotal z))- -(w a-Real.log (expTotal w))=
    (Real.log (expTotal z)-Real.log (expTotal w))-(z a-w a) by ring]
  apply (abs_sub_le _ 0 _).trans
  rw [sub_zero,zero_sub,abs_neg]
  linarith [h a]

def treeActualLogits {m : ℕ} (t : LearnedTree) (R rho : ℝ) (hR : 0≤R∧R<1)
    (fs : List (TreeReluStage (treeFullDim t R hR)))
    (i : Fin (learnedLeafCount t)) (x : LearnedText t m) : LearnedToken m→ℝ :=
  evalMap (treeLogitReadout t R hR)
    (treePhysicalProgram (learnedLeafCount t) fs
      (blockEval (treePrefixBlock (learnedLeafCount t) (treeExtra t R hR+1))
        (learnedTreeInput (learnedLeafCount t) (treeExtra t R hR) m rho x)) i.val)

def treeActualTextNLL {m : ℕ} (hm : 0< m) (t : LearnedTree) (R rho : ℝ)
    (hR : 0≤R∧R<1) (fs : List (TreeReluStage (treeFullDim t R hR)))
    (x : LearnedText t m) : ℝ :=
  letI : Nonempty (LearnedToken m) := ⟨(false,⟨0,hm⟩)⟩
  ∑ i, -Real.log (softmaxLaw (treeActualLogits t R rho hR fs i x) (x i))

theorem tree_natural_nll_identity {m : ℕ} (hm : 0< m) (t : LearnedTree) (rho : ℝ)
    (hr : 0≤rho∧rho<1) (x : LearnedText t m) :
    -Real.log (learnedTextMass t m rho x)=
      ∑ i,-Real.log (learnedCausalPrediction t m rho i x (x i)) := by
  rw [learned_autoregressive_text_law t m hm rho hr]
  have hp (i : Fin (learnedLeafCount t)) : 0<learnedCausalPrediction t m rho i x (x i) := by
    unfold learnedCausalPrediction
    have h:=learned_prediction_mean_bound t m hm rho 0 hr (by simpa using hr.1)
      (learnedPrefixObservation t i.val x) (learnedLeafAddress t i)
    unfold treeTokenProb
    have H: |learnedPredictionMean m rho t (learnedPrefixObservation t i.val x)
        (learnedLeafAddress t i) 0|<1:=h.trans_lt hr.2
    apply div_pos _ (by positivity)
    cases (x i).1 <;> simp [bitSign] <;> linarith [(abs_lt.mp H).1,(abs_lt.mp H).2]
  rw [Real.log_prod Finset.univ (fun i => learnedCausalPrediction t m rho i x (x i))
    (fun i _=>(hp i).ne'),Finset.sum_neg_distrib]

end

end LTIntRelease.LTInt.P05

