/- Formation and reuse of semantic structures.
In the paper: Appendix G.5.
Related paper statements: Lemma 839. -/
import LTIntRelease.Chapter06.Core.LegacyIndexWidthScale

import LTIntRelease.Chapter06.Core.LegacyActivePorts

namespace LTIntRelease.LTInt.P05

open Finset LTIntRelease.LTabs.A04

open LTIntRelease.Literature.ModernCausal

open DenseHeads DenseDecoder LocalMaps HeadKernel

open scoped BigOperators

noncomputable section

variable {d : ℕ}

def denseHeadScores (H : Head d) (x : State d) (i : ℕ) : ℕ→ℝ :=
  fun j=>score H i j (x i) (x j)

def denseHeadValues (H : Head d) (x : State d) : ℕ→V H.vdim :=
  fun j=>evalMap H.value (x j)

abbrev DensePort (H : Head d) := ℝ×V H.vdim

-- The old side is read through its actual K/V and the attained
-- normalized query state. The old side is not assumed compressed.

def denseOldResponse (H : Head d) (old : State d) (q : V d)
    (p i : ℕ) : DensePort H :=
  (prefixPortLogMass (range p) (fun j=>score H i j q (old j)),
   prefixPortValue (range p) (fun j=>score H i j q (old j)) (denseHeadValues H old))

def denseActualPort (H : Head d) (x : State d) (p i : ℕ) : DensePort H :=
  denseOldResponse H x (x i) p i

def denseSuffixMask (p i : ℕ) : Finset ℕ := Ico p (i+1)

theorem dense_mask_partition (p i : ℕ) (hi : p≤ i) :
    Disjoint (range p) (denseSuffixMask p i) ∧
      range p∪denseSuffixMask p i=Hardy.mask i := by
  constructor
  · apply Finset.disjoint_left.mpr
    intro j hj hk
    exact (not_le_of_gt (mem_range.mp hj)) (mem_Ico.mp hk).1
  · ext j
    simp [denseSuffixMask,Hardy.mask]
    omega

theorem dense_prefix_value_coordinates (H : Head d) (J : Finset ℕ)
    (s : ℕ→ℝ) (v : ℕ→V H.vdim) :
    prefixPortValue J s v=headVector J s v := by
  funext c
  change prefixPortValue J s v c=
    headCoord J s (fun j=>v j c)
  rw [modern_head_coordinate_A04,← prefix_value_is_A04]
  simp only [prefixPortValue,Pi.smul_apply,Finset.sum_apply]

def denseRebuiltRaw (H : Head d) (y : State d) (p i : ℕ) (m : DensePort H) : V H.vdim :=
  let S := denseSuffixMask p i
  prefixMix m.1 (prefixPortLogMass S (denseHeadScores H y i)) m.2
    (prefixPortValue S (denseHeadScores H y i) (denseHeadValues H y))

theorem dense_rebuilt_raw_exact (H : Head d) (x : State d) (p i : ℕ)
    (hp : 0<p) (hi : p≤ i) :
    denseRebuiltRaw H x p i (denseActualPort H x p i)=rawHead H x i := by
  obtain ⟨hdis,hpart⟩ := dense_mask_partition p i hi
  have hpn : (range p).Nonempty := ⟨0,mem_range.mpr hp⟩
  have hsn : (denseSuffixMask p i).Nonempty := ⟨i,mem_Ico.mpr ⟨hi,by omega⟩⟩
  unfold rawHead
  change denseRebuiltRaw H x p i (denseActualPort H x p i)=
    headVector (Hardy.mask i) (denseHeadScores H x i) (denseHeadValues H x)
  rw [← dense_prefix_value_coordinates H,← hpart,actual_prefix_port_split _ _ _ _ hdis hpn hsn]
  rfl

theorem dense_rebuilt_raw_suffix (H : Head d) (x y : State d) (p i : ℕ)
    (hi : p≤ i) (hs : ∀ j,p≤j→j≤ i→x j=y j) (m : DensePort H) :
    denseRebuiltRaw H x p i m=denseRebuiltRaw H y p i m := by
  let S := denseSuffixMask p i
  have hmass : prefixPortMass S (denseHeadScores H x i)=
      prefixPortMass S (denseHeadScores H y i) := by
    unfold prefixPortMass
    apply Finset.sum_congr rfl
    intro j hj
    have hj' := mem_Ico.mp hj
    unfold denseHeadScores
    rw [hs i hi le_rfl,hs j hj'.1 (by omega)]
  have hval : prefixPortValue S (denseHeadScores H x i) (denseHeadValues H x)=
      prefixPortValue S (denseHeadScores H y i) (denseHeadValues H y) := by
    unfold prefixPortValue
    rw [hmass]
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    have hj' := mem_Ico.mp hj
    unfold denseHeadScores denseHeadValues
    rw [hs i hi le_rfl,hs j hj'.1 (by omega)]
  unfold denseRebuiltRaw prefixPortLogMass
  change prefixMix m.1 (Real.log (prefixPortMass S _)) m.2 (prefixPortValue S _ _)=_
  rw [hmass,hval]

-- Finite suffix state of k positions; its extension is used only
-- on the suffix mask and never as a reconstructed old cache.

abbrev DenseSuffix (d k : ℕ) := Fin k→V d

def denseSuffixExtract (p k : ℕ) (x : State d) : DenseSuffix d k :=
  fun j=>x (p+j.val)

def denseSuffixExtend {k : ℕ} (p : ℕ) (x : DenseSuffix d k) : State d :=
  fun j=>if h:p≤j ∧ j<p+k then x ⟨j-p,by omega⟩ else 0

theorem dense_suffix_extend_exact {k : ℕ} (p : ℕ) (x : State d)
    (j : ℕ) (hj : p≤j) (hj' : j<p+k) :
    denseSuffixExtend p (denseSuffixExtract p k x) j=x j := by
  unfold denseSuffixExtend denseSuffixExtract
  rw [dif_pos ⟨hj,hj'⟩]
  dsimp only
  rw [Nat.add_sub_of_le hj]

abbrev DenseLayerPorts (B : Block d) (k : ℕ) :=
  ∀ j:Fin k,∀ a:Fin B.count,DensePort (B.heads a)

def denseLayerActualPorts (B : Block d) (p k : ℕ) (x : State d) : DenseLayerPorts B k :=
  fun j a=>denseActualPort (B.heads a) (normalized B x) p (p+j.val)

def denseSuffixRebuildLayer (B : Block d) (p k : ℕ) (y : DenseSuffix d k)
    (m : DenseLayerPorts B k) : DenseSuffix d k :=
  fun j=>evalMap (postMap B) (fun c=>y j c+
    (∑ a:Fin B.count,evalMap (B.heads a).out
      (denseRebuiltRaw (B.heads a) (normalized B (denseSuffixExtend p y))
        p (p+j.val) (m j a)) c)+B.attBias c)

theorem dense_suffix_layer_exact (B : Block d) (p k : ℕ) (hp : 0<p)
    (x : State d) :
    denseSuffixRebuildLayer B p k (denseSuffixExtract p k x)
      (denseLayerActualPorts B p k x)=denseSuffixExtract p k (blockEval B x) := by
  funext j
  unfold denseSuffixRebuildLayer denseSuffixExtract blockEval
  apply congrArg (evalMap (postMap B))
  funext c
  dsimp only [attResidual,headSum]
  congr 1
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  have h : denseRebuiltRaw (B.heads a)
      (normalized B (denseSuffixExtend p (denseSuffixExtract p k x))) p (p+j.val)
      (denseActualPort (B.heads a) (normalized B x) p (p+j.val))=
      rawHead (B.heads a) (normalized B x) (p+j.val) := by
    rw [dense_rebuilt_raw_suffix _ _ (normalized B x) _ _ (by omega)
      (fun l hl hl'=>by
        unfold normalized
        rw [dense_suffix_extend_exact p x l hl (by have hj:=j.isLt; omega)])]
    exact dense_rebuilt_raw_exact _ _ _ _ hp (by omega)
  exact congrArg (fun v=>evalMap (B.heads a).out v c) h

variable (layers : ℕ→Block d)

def denseNaturalStack (x : State d) : ℕ→State d
  | 0=>x
  | l+1=>blockEval (layers l) (denseNaturalStack x l)

def denseActualTranscript (p k K : ℕ) (x : State d) :=
  fun l:Fin K=>denseLayerActualPorts (layers l.val) p k (denseNaturalStack layers x l.val)

def denseSuffixReconstruction (p k : ℕ) (y : DenseSuffix d k) :
    (K : ℕ)→(∀ l:Fin K,DenseLayerPorts (layers l.val) k)→DenseSuffix d k
  | 0,_=>y
  | K+1,m=>denseSuffixRebuildLayer (layers K) p k
      (denseSuffixReconstruction p k y K (fun l=>m l.castSucc))
      (m (Fin.last K))

/- Paper: Lemma 839 "What must be transmitted across the memory boundary" (Appendix G.5). -/
theorem dense_actual_stack_suffix_exact (p k K : ℕ) (hp : 0<p)
    (x : State d) :
    denseSuffixReconstruction layers p k (denseSuffixExtract p k x) K
      (denseActualTranscript layers p k K x)=
      denseSuffixExtract p k (denseNaturalStack layers x K) := by
  induction K with
  | zero=>rfl
  | succ K ih=>
    change denseSuffixRebuildLayer (layers K) p k
      (denseSuffixReconstruction layers p k (denseSuffixExtract p k x) K
        (denseActualTranscript layers p k K x))
      (denseLayerActualPorts (layers K) p k (denseNaturalStack layers x K))=_
    rw [ih]
    exact dense_suffix_layer_exact (layers K) p k hp _

theorem dense_old_stack_prefix (p K : ℕ) (x y : State d)
    (h : ∀ j<p,x j=y j) :
    ∀ j<p,denseNaturalStack layers x K j=denseNaturalStack layers y K j := by
  induction K with
  | zero=>exact h
  | succ K ih=>
    intro j hj
    apply block_prefix
    intro l hl
    exact ih l (lt_of_le_of_lt hl hj)

/- Paper: Lemma 839 "What must be transmitted across the memory boundary" (Appendix G.5). -/
theorem dense_actual_readout_factor (p k K : ℕ) (hp : 0<p) (x : State d)
    (j : Fin k) {Y : Type*} (out : V d→Y) :
    out (denseNaturalStack layers x K (p+j.val))=
      out (denseSuffixReconstruction layers p k (denseSuffixExtract p k x) K
        (denseActualTranscript layers p k K x) j) :=
  congrArg out (congrFun (dense_actual_stack_suffix_exact layers p k K hp x) j).symm

theorem dense_transcript_port_count (k K : ℕ) :
    Fintype.card (Σ l:Fin K,Fin k×Fin (layers l.val).count)=
      k*∑ l:Fin K,(layers l.val).count := by
  simp [Fintype.card_sigma,Fintype.card_prod,Finset.mul_sum]

end

end LTIntRelease.LTInt.P05

