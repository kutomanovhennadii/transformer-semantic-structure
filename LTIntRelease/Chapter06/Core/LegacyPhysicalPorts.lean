/- Formation and reuse of semantic structures.
In the paper: Appendix G.3.
Related paper statements: Corollary 829. -/
import LTIntRelease.Chapter06.Core.LegacyPrefixPorts

import LTIntRelease.Chapter06.Core.LegacyResourceOrder

import LTIntRelease.Support.LTabs.A04.ImplementationBridges

namespace LTIntRelease.LTInt.P05

open Finset LTIntRelease.LTabs.A04 LTIntRelease.LTabs.A02.Modern

open scoped BigOperators

noncomputable section

section Split

variable {I F : Type*} [DecidableEq I] [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem prefix_value_is_A04 (J : Finset I) (s : I→ℝ) (v : I→F) :
    prefixPortValue J s v=attend J s v := by
  unfold prefixPortValue prefixPortMass attend avg soft LTabs.A04.weight LTabs.A04.mass
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [smul_smul]
  congr 1
  rw [div_eq_mul_inv,mul_comm]

theorem physical_mask_partition {n : ℕ} (J : Finset (Fin n)) (p : ℕ) :
    Disjoint (J.filter (fun i=>i.val<p)) (J.filter (fun i=>p≤ i.val)) ∧
      J.filter (fun i=>i.val<p) ∪ J.filter (fun i=>p≤ i.val)=J := by
  constructor
  · apply Finset.disjoint_left.mpr
    intro i hi hj
    exact (not_le_of_gt (Finset.mem_filter.mp hi).2) (Finset.mem_filter.mp hj).2
  · ext i
    simp only [Finset.mem_union,Finset.mem_filter]
    by_cases hi : i∈J <;> simp [hi] <;> omega

end Split

section Trace

variable {n d q v h g : ℕ}

variable (cfg : AttentionConfig n q h g) (P : AttentionParams d q v h g)
  (N : NormSpec d) (p : ℕ)

def oldMask (i : Fin n) : Finset (Fin n) := (cfg.allowed i).filter (fun j=>j.val<p)

def newMask (i : Fin n) : Finset (Fin n) := (cfg.allowed i).filter (fun j=>p≤j.val)

def actualOldPort (x : Stream n d) (i : Fin n) (a : Fin h) : ℝ×Vec v :=
  let t := attentionTrace cfg P N x
  (prefixPortLogMass (oldMask cfg p i) (t.S a i),
    prefixPortValue (oldMask cfg p i) (t.S a i) (t.V (cfg.group a)))

-- No old response is consumed when the old mask is empty. If the new
-- mask is empty, only the old normalized mean is consumed.

def rebuildPhysicalHead (x : Stream n d) (i : Fin n) (a : Fin h)
    (m : ℝ×Vec v) : Vec v :=
  let t := attentionTrace cfg P N x
  let S := newMask cfg p i
  let z := prefixPortValue S (t.S a i) (t.V (cfg.group a))
  if (oldMask cfg p i).Nonempty then
    if S.Nonempty then
      prefixMix m.1 (prefixPortLogMass S (t.S a i)) m.2 z
    else m.2
  else z

theorem actual_trace_prefix_port (x : Stream n d) (i : Fin n) (a : Fin h) :
    rebuildPhysicalHead cfg P N p x i a (actualOldPort cfg P N p x i a)=
      (attentionTrace cfg P N x).Z i a := by
  classical
  have ⟨hd,hu⟩ := physical_mask_partition (cfg.allowed i) p
  change Disjoint (oldMask cfg p i) (newMask cfg p i) at hd
  change oldMask cfg p i ∪ newMask cfg p i=cfg.allowed i at hu
  rw [trace_value_bridge,← prefix_value_is_A04,← hu]
  by_cases ho : (oldMask cfg p i).Nonempty
  · by_cases hs : (newMask cfg p i).Nonempty
    · simp only [rebuildPhysicalHead,actualOldPort,ho,hs,if_true]
      exact (actual_prefix_port_split _ _ _ _ hd ho hs).symm
    · have he : newMask cfg p i=∅ := Finset.not_nonempty_iff_eq_empty.mp hs
      simp [rebuildPhysicalHead,actualOldPort,ho,hs,he]
  · have he : oldMask cfg p i=∅ := Finset.not_nonempty_iff_eq_empty.mp ho
    simp [rebuildPhysicalHead,ho,he]

-- Values and scores on the new mask depend only on local query and
-- local suffix key/value at that layer. This is a statement about
-- the trace definition, not a new independence axiom.

theorem trace_suffix_score_value (x y : Stream n d)
    (hs : ∀ j : Fin n,p≤j.val→x j=y j)
    (i j : Fin n) (hi : p≤ i.val) (hj : p≤j.val) (a : Fin h) :
    (attentionTrace cfg P N x).S a i j=(attentionTrace cfg P N y).S a i j ∧
    (attentionTrace cfg P N x).V (cfg.group a) j=
      (attentionTrace cfg P N y).V (cfg.group a) j := by
  simp [attentionTrace,evalTrace,hs i hi,hs j hj]

theorem trace_suffix_head_congr (x y : Stream n d)
    (hs : ∀ j : Fin n,p≤j.val→x j=y j)
    (i : Fin n) (hi : p≤ i.val) (a : Fin h) (m : ℝ×Vec v) :
    rebuildPhysicalHead cfg P N p x i a m=
      rebuildPhysicalHead cfg P N p y i a m := by
  let tx := attentionTrace cfg P N x
  let ty := attentionTrace cfg P N y
  have hscore : ∀ j∈newMask cfg p i,tx.S a i j=ty.S a i j := by
    intro j hj
    exact (trace_suffix_score_value cfg P N p x y hs i j hi
      (Finset.mem_filter.mp hj).2 a).1
  have hval : ∀ j∈newMask cfg p i,tx.V (cfg.group a) j=ty.V (cfg.group a) j := by
    intro j hj
    exact (trace_suffix_score_value cfg P N p x y hs i j hi
      (Finset.mem_filter.mp hj).2 a).2
  have hm : prefixPortMass (newMask cfg p i) (tx.S a i)=
      prefixPortMass (newMask cfg p i) (ty.S a i) := by
    unfold prefixPortMass
    exact Finset.sum_congr rfl (fun j hj=>congrArg Real.exp (hscore j hj))
  have hz : prefixPortValue (newMask cfg p i) (tx.S a i) (tx.V (cfg.group a))=
      prefixPortValue (newMask cfg p i) (ty.S a i) (ty.V (cfg.group a)) := by
    unfold prefixPortValue
    rw [hm]
    congr 1
    exact Finset.sum_congr rfl (fun j hj=>by rw [hscore j hj,hval j hj])
  have hl : prefixPortLogMass (newMask cfg p i) (tx.S a i)=
      prefixPortLogMass (newMask cfg p i) (ty.S a i) := congrArg Real.log hm
  unfold rebuildPhysicalHead
  dsimp only
  change (if (oldMask cfg p i).Nonempty then
    if (newMask cfg p i).Nonempty then prefixMix m.1
      (prefixPortLogMass (newMask cfg p i) (tx.S a i)) m.2
      (prefixPortValue (newMask cfg p i) (tx.S a i) (tx.V (cfg.group a)))
    else m.2 else prefixPortValue (newMask cfg p i) (tx.S a i) (tx.V (cfg.group a)))=_
  rw [hl,hz]

-- Old K,V do not read future suffix inputs. This is exact for the
-- actual trace including positional Q/K transformations.

theorem trace_old_cache_congr (x y : Stream n d)
    (hs : ∀ j : Fin n,j.val<p→x j=y j)
    (j : Fin n) (hj : j.val<p) (a : Fin g) :
    (attentionTrace cfg P N x).K a j=(attentionTrace cfg P N y).K a j ∧
    (attentionTrace cfg P N x).V a j=(attentionTrace cfg P N y).V a j := by
  simp [attentionTrace,evalTrace,hs j hj]

end Trace

section Stack
-- Fixed parameter block, arbitrary (possibly position-dependent)
-- local FFN/residual finish. The actual finish is a special case.

structure PrefixPhysicalLayer (n d : ℕ) where
  q : ℕ
  v : ℕ
  h : ℕ
  g : ℕ
  cfg : AttentionConfig n q h g
  params : AttentionParams d q v h g
  norm : NormSpec d
  finish : Fin n→Vec d→Vec d

variable {n d : ℕ}

def physicalLayer (L : PrefixPhysicalLayer n d) (x : Stream n d) : Stream n d :=
  fun i=>L.finish i (attentionResidual L.cfg L.params L.norm x i)

def physicalLayerPorts (L : PrefixPhysicalLayer n d) (p : ℕ) (x : Stream n d) :
    Fin n→Fin L.h→ℝ×Vec L.v :=
  actualOldPort L.cfg L.params L.norm p x

def rebuiltLayer (L : PrefixPhysicalLayer n d) (p : ℕ)
    (x : Stream n d) (m : Fin n→Fin L.h→ℝ×Vec L.v) : Stream n d :=
  fun i=>L.finish i (x i+L.params.output.eval
    (fun a=>rebuildPhysicalHead L.cfg L.params L.norm p x i a (m i a)))

theorem physical_layer_prefix_consistent (L : PrefixPhysicalLayer n d)
    (p : ℕ) (x y : Stream n d) (hs : ∀ i : Fin n,i.val<p→x i=y i) :
    ∀ i : Fin n,i.val<p→physicalLayer L x i=physicalLayer L y i := by
  intro i hi
  have h := trace_prefix_interface L.cfg L.params L.norm x y i
    (fun j hj=>hs j (lt_of_le_of_lt hj hi))
  unfold physicalLayer attentionResidual
  rw [hs i hi,h]

variable (layers : ℕ→PrefixPhysicalLayer n d)

def naturalPrefixStack (x : Stream n d) : ℕ→Stream n d
  | 0=>x
  | k+1=>physicalLayer (layers k) (naturalPrefixStack x k)

theorem actual_stack_old_prefix (p : ℕ) (x y : Stream n d)
    (hs : ∀ i : Fin n,i.val<p→x i=y i) (k : ℕ) :
    ∀ i : Fin n,i.val<p→naturalPrefixStack layers x k i=
      naturalPrefixStack layers y k i := by
  induction k with
  | zero=>exact hs
  | succ k ih=>exact physical_layer_prefix_consistent (layers k) p _ _ ih

/- Paper: Corollary 829 "First access to old memory" (Appendix G.3). -/
theorem actual_stack_old_kv (p : ℕ) (x y : Stream n d)
    (hs : ∀ i : Fin n,i.val<p→x i=y i) (k : ℕ)
    (j : Fin n) (hj : j.val<p) (a : Fin (layers k).g) :
    let L := layers k
    (attentionTrace L.cfg L.params L.norm (naturalPrefixStack layers x k)).K a j=
      (attentionTrace L.cfg L.params L.norm (naturalPrefixStack layers y k)).K a j ∧
    (attentionTrace L.cfg L.params L.norm (naturalPrefixStack layers x k)).V a j=
      (attentionTrace L.cfg L.params L.norm (naturalPrefixStack layers y k)).V a j := by
  exact trace_old_cache_congr _ _ _ p _ _
    (actual_stack_old_prefix layers p x y hs k) j hj a

end Stack

end

end LTIntRelease.LTInt.P05

