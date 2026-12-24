/- Formation and reuse of semantic structures.
In the paper: Appendix G.5.
Related paper statements: Lemma 839. -/
import LTIntRelease.Chapter06.Core.LegacyPhysicalPorts

import Mathlib.LinearAlgebra.Dimension.Constructions

namespace LTIntRelease.LTInt.P05

open Finset LTIntRelease.LTabs.A02.Modern

open scoped BigOperators

noncomputable section

variable {n d : ℕ}

def ActiveOldPort (L : PrefixPhysicalLayer n d) (p : ℕ) :=
  {ia : Fin n×Fin L.h // p≤ ia.1.val ∧ (oldMask L.cfg p ia.1).Nonempty}

instance activeOldPortFintype (L : PrefixPhysicalLayer n d) (p : ℕ) :
    Fintype (ActiveOldPort L p) := by
  classical
  unfold ActiveOldPort
  infer_instance

def activePortTable (L : PrefixPhysicalLayer n d) (p : ℕ) :=
  ActiveOldPort L p→ℝ×Vec L.v

def actualActiveTable (L : PrefixPhysicalLayer n d) (p : ℕ)
    (x : Stream n d) : activePortTable L p :=
  fun a=>physicalLayerPorts L p x a.val.1 a.val.2

def extendActiveTable (L : PrefixPhysicalLayer n d) (p : ℕ)
    (m : activePortTable L p) (i : Fin n) (a : Fin L.h) : ℝ×Vec L.v :=
  if h : p≤ i.val ∧ (oldMask L.cfg p i).Nonempty then
    m ⟨(i,a),h⟩ else 0

theorem inactive_port_irrelevant (L : PrefixPhysicalLayer n d) (p : ℕ)
    (x : Stream n d) (i : Fin n) (a : Fin L.h)
    (he : ¬(oldMask L.cfg p i).Nonempty) (m m' : ℝ×Vec L.v) :
    rebuildPhysicalHead L.cfg L.params L.norm p x i a m=
      rebuildPhysicalHead L.cfg L.params L.norm p x i a m' := by
  simp [rebuildPhysicalHead,he]

theorem extend_active_actual_head (L : PrefixPhysicalLayer n d) (p : ℕ)
    (x : Stream n d) (i : Fin n) (hi : p≤ i.val) (a : Fin L.h) :
    rebuildPhysicalHead L.cfg L.params L.norm p x i a
      (extendActiveTable L p (actualActiveTable L p x) i a)=
      (attentionTrace L.cfg L.params L.norm x).Z i a := by
  classical
  by_cases ho : (oldMask L.cfg p i).Nonempty
  · rw [extendActiveTable,dif_pos ⟨hi,ho⟩]
    exact actual_trace_prefix_port L.cfg L.params L.norm p x i a
  · rw [inactive_port_irrelevant L p x i a ho _
      (physicalLayerPorts L p x i a)]
    exact actual_trace_prefix_port L.cfg L.params L.norm p x i a

theorem rebuilt_active_layer (L : PrefixPhysicalLayer n d) (p : ℕ)
    (x y : Stream n d) (hs : ∀ i : Fin n,p≤ i.val→y i=x i) :
    ∀ i : Fin n,p≤ i.val→
      rebuiltLayer L p y (extendActiveTable L p (actualActiveTable L p x)) i=
      physicalLayer L x i := by
  intro i hi
  unfold rebuiltLayer physicalLayer attentionResidual
  rw [hs i hi]
  have hh : (fun a=>rebuildPhysicalHead L.cfg L.params L.norm p y i a
      (extendActiveTable L p (actualActiveTable L p x) i a))=
      (attentionTrace L.cfg L.params L.norm x).Z i := by
    funext a
    rw [trace_suffix_head_congr L.cfg L.params L.norm p y x hs i hi a]
    exact extend_active_actual_head L p x i hi a
  rw [hh]

variable (layers : ℕ→PrefixPhysicalLayer n d)

def physicalActiveTranscript (p K : ℕ) (x : Stream n d) :=
  fun j : Fin K=>actualActiveTable (layers j.val) p
    (naturalPrefixStack layers x j.val)

-- Finite input type, not a stream of infinitely many messages.

def finiteActiveReconstruction (p : ℕ) (y : Stream n d) :
    (K : ℕ)→(∀ j:Fin K,activePortTable (layers j.val) p)→Stream n d
  | 0,_=>y
  | K+1,m=>rebuiltLayer (layers K) p
      (finiteActiveReconstruction p y K (fun j=>m j.castSucc))
      (extendActiveTable (layers K) p (m (Fin.last K)))

/- Paper: Lemma 839 "What must be transmitted across the memory boundary" (Appendix G.5). -/
theorem active_stack_reconstruction (p : ℕ) (x y : Stream n d)
    (hs : ∀ i : Fin n,p≤ i.val→y i=x i) (K : ℕ) :
    ∀ i : Fin n,p≤ i.val→finiteActiveReconstruction layers p y K
      (physicalActiveTranscript layers p K x) i=naturalPrefixStack layers x K i := by
  induction K with
  | zero=>exact hs
  | succ K ih=>
    exact rebuilt_active_layer (layers K) p _ _ ih

-- Actual fixed readout, all routes of old-prefix influence included.

end

end LTIntRelease.LTInt.P05

