/- Formation and reuse of semantic structures.
In the paper: Appendix G.5.
Related paper statements: Theorem 840, Corollary 841. -/
import LTIntRelease.Chapter06.Core.LegacyIndexStrictWitness

import Mathlib.Topology.Order.IntermediateValue

namespace LTIntRelease.LTInt.P05

open Finset Set LTIntRelease.Literature.ModernCausal

open DenseHeads DenseDecoder LocalMaps

open scoped BigOperators

noncomputable section

/- Paper: Theorem 840 "Price of separate responses" (Appendix G.5). -/
theorem index_inverse_entropy_exists_unique (m C : ℝ) (hm : 0< m)
    (hC : 0≤C ∧ C≤ m) :
    ∃! r:ℝ,r∈Set.Icc 0 (1/2) ∧ binaryEntropyNats r=(1-C/m)*Real.log 2 := by
  let y := (1-C/m)*Real.log 2
  have hlog := Real.log_pos (by norm_num : (1:ℝ)<2)
  have hc : 0≤C/m ∧ C/m≤1 :=
    ⟨div_nonneg hC.1 hm.le,(div_le_iff₀ hm).mpr (by simpa using hC.2)⟩
  have hy : y∈Set.Icc (Real.binEntropy 0) (Real.binEntropy (1/2)) := by
    rw [Real.binEntropy_zero,show (1/2:ℝ)=2⁻¹ by norm_num,Real.binEntropy_two_inv]
    exact ⟨mul_nonneg (sub_nonneg.mpr hc.2) hlog.le,
      mul_le_of_le_one_left hlog.le (by linarith [hc.1])⟩
  obtain ⟨r,hr,hr'⟩ := intermediate_value_Icc (by norm_num : (0:ℝ)≤1/2)
    Real.binEntropy_continuous.continuousOn hy
  refine ⟨r,⟨hr,by simpa [binary_entropy_mathlib,y] using hr'⟩,?_⟩
  intro r' h
  apply Real.binEntropy_strictMonoOn.injOn
  · simpa [one_div] using h.1
  · simpa [one_div] using hr
  · rw [← binary_entropy_mathlib,← binary_entropy_mathlib,h.2]
    simpa [binary_entropy_mathlib,y] using hr'.symm

variable {n d : ℕ} (layers : ℕ→Block d)

-- A fixed old B gives precisely the same prefix tokens for every
-- query address and every future answer.

theorem index_old_stream_independent (B : IndexBits n) (x y : Fin n×Fin n)
    (b b' : Bool) (i : ℕ) (hi : i< indexOldLength n) :
    indexFullStream B x.1 x.2 b i=indexFullStream B y.1 y.2 b' i := by
  by_cases h : i=0
  · simp [indexFullStream,h]
  · have htable : i-1<(n*n)*15 := by unfold indexOldLength at hi; omega
    simp [indexFullStream,h,htable]

theorem dense_index_old_input_independent
    (embed : IndexFullToken n→V d) (pos : ℕ→V d)
    (B : IndexBits n) (x y : Fin n×Fin n) :
    ∀ i< indexOldLength n,denseIndexInput embed pos B x i=denseIndexInput embed pos B y i := by
  intro i hi
  unfold denseIndexInput
  rw [index_old_stream_independent B x y false false i hi]

-- Actual post-position Q, not the complete hidden state or a
-- hypothetical alternative classifier.

def denseOldQScore (H : Head d) (old : State d) (q : V H.qdim) (i j : ℕ) : ℝ :=
  scoreScale H*(∑ c,q c*kvec H j (old j) c)+H.bias.eval i j

def denseOldQResponse (H : Head d) (old : State d) (q : V H.qdim)
    (p i : ℕ) : DensePort H :=
  (prefixPortLogMass (range p) (denseOldQScore H old q i),
    prefixPortValue (range p) (denseOldQScore H old q i) (denseHeadValues H old))

theorem dense_old_Q_response_actual (H : Head d) (x : State d) (p i : ℕ) :
    denseActualPort H x p i=denseOldQResponse H x (qvec H i (x i)) p i := rfl

theorem dense_old_Q_response_prefix (H : Head d) (x y : State d) (q : V H.qdim)
    (p i : ℕ) (h : ∀ j<p,x j=y j) :
    denseOldQResponse H x q p i=denseOldQResponse H y q p i := by
  have hs : ∀ j∈range p,denseOldQScore H x q i j=denseOldQScore H y q i j := by
    intro j hj
    unfold denseOldQScore
    rw [h j (mem_range.mp hj)]
  have hm : prefixPortMass (range p) (denseOldQScore H x q i)=
      prefixPortMass (range p) (denseOldQScore H y q i) := by
    unfold prefixPortMass
    exact Finset.sum_congr rfl (fun j hj=>by rw [hs j hj])
  unfold denseOldQResponse prefixPortLogMass
  rw [hm]
  congr 1
  unfold prefixPortValue
  rw [hm]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  rw [hs j hj,denseHeadValues,denseHeadValues,h j (mem_range.mp hj)]

def denseIndexQType (K : ℕ) (a : Fin (Fintype.card (DenseIndexPortIndex layers K))) :=
  V ((layers (denseIndexPortEquiv layers K a).1.val).heads
    (denseIndexPortEquiv layers K a).2.2).qdim

def denseIndexActualQuery (embed : IndexFullToken n→V d) (pos : ℕ→V d)
    (K : ℕ) (a : Fin (Fintype.card (DenseIndexPortIndex layers K)))
    (B : IndexBits n) (x : Fin n×Fin n) : denseIndexQType layers K a :=
  let j := denseIndexPortEquiv layers K a
  let L := layers j.1.val
  let i := indexOldLength n+j.2.1.val
  qvec (L.heads j.2.2) i
    (normalized L (denseNaturalStack layers (denseIndexInput embed pos B x) j.1.val) i)

def denseIndexOldReader (embed : IndexFullToken n→V d) (pos : ℕ→V d)
    (K : ℕ) (a : Fin (Fintype.card (DenseIndexPortIndex layers K)))
    (B : IndexBits n) (x0 : Fin n×Fin n) (q : denseIndexQType layers K a) :
    DenseIndexPortType layers K a :=
  let j := denseIndexPortEquiv layers K a
  let L := layers j.1.val
  denseOldQResponse (L.heads j.2.2)
    (normalized L (denseNaturalStack layers (denseIndexInput embed pos B x0) j.1.val))
    q (indexOldLength n) (indexOldLength n+j.2.1.val)

/- Paper: Corollary 841 "Joint distinction" (Appendix G.5). -/
theorem dense_index_actual_Q_factor
    (embed : IndexFullToken n→V d) (pos : ℕ→V d)
    (K : ℕ) (a : Fin (Fintype.card (DenseIndexPortIndex layers K)))
    (B : IndexBits n) (x x0 : Fin n×Fin n) :
    denseIndexPorts layers embed pos K B x a=
      denseIndexOldReader layers embed pos K a B x0
        (denseIndexActualQuery layers embed pos K a B x) := by
  let j := denseIndexPortEquiv layers K a
  let L := layers j.1.val
  let i := indexOldLength n+j.2.1.val
  let X := normalized L (denseNaturalStack layers (denseIndexInput embed pos B x) j.1.val)
  let X0 := normalized L (denseNaturalStack layers (denseIndexInput embed pos B x0) j.1.val)
  have h : ∀ l< indexOldLength n,X l=X0 l := by
    intro l hl
    unfold X X0 normalized
    rw [dense_old_stack_prefix layers (indexOldLength n) j.1.val _ _
      (dense_index_old_input_independent embed pos B x x0) l hl]
  change denseActualPort (L.heads j.2.2) X (indexOldLength n) i=
    denseOldQResponse (L.heads j.2.2) X0 (qvec (L.heads j.2.2) i (X i))
      (indexOldLength n) i
  rw [dense_old_Q_response_actual]
  exact dense_old_Q_response_prefix _ _ _ _ _ _ h

/- Paper: Corollary 841 "Joint distinction" (Appendix G.5). -/
theorem dense_index_joint_response_requires_actual_Q
    (embed : IndexFullToken n→V d) (pos : ℕ→V d) (K : ℕ)
    (u0 : Fin n) (B : IndexBits n)
    (a : Fin (Fintype.card (DenseIndexPortIndex layers K)))
    (hjoint : ¬∃ r:Fin 3,roleSep u0
      (fun j B x=>denseIndexPorts layers embed pos K B x j) a B r) :
    ¬∃ r:Fin 3,∀ x,denseIndexActualQuery layers embed pos K a B x=
      denseIndexActualQuery layers embed pos K a B (roleAddress u0 r (roleIndex u0 r x)) := by
  exact joint_response_forces_joint_query u0 (fun j B x=>denseIndexPorts layers embed pos K B x j)
    a B (denseIndexActualQuery layers embed pos K a B)
    (denseIndexOldReader layers embed pos K a B (u0,u0))
    (fun x=>dense_index_actual_Q_factor layers embed pos K a B x (u0,u0)) hjoint

end

end LTIntRelease.LTInt.P05

