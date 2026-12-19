/- Formation and reuse of semantic structures. -/
/- Formation and reuse of semantic structures. -/
/- Formation and reuse of semantic structures. -/
/- Formation and reuse of semantic structures.
Auxiliary declarations required by the selected proofs and their elaboration context. -/
import LTIntRelease.Chapter06.Core.LegacyTreeCommonGridModels

namespace LTIntRelease.LTInt.P05

open Finset LTIntRelease.Literature.ModernCausal

open DenseHeads DenseDecoder LocalMaps AnchorSimulation

open scoped BigOperators

noncomputable section

-- A cut is performed on the actual written coordinate, immediately
-- after its producing block. No other coordinate is changed.

def treeWriteCut {d : ℕ} (c : TreeCut d) (dst : Fin d) : TreeCut d :=
  fun i=>if i=dst then c i else none

theorem tree_write_cut_inside {d : ℕ} (c : TreeCut d) (dst : Fin d) (x : V d) :
    treeApplyCut (treeWriteCut c dst) x dst=(c dst).getD (x dst) := by
  simp [treeApplyCut,treeWriteCut]

theorem tree_write_cut_outside {d : ℕ} (c : TreeCut d) (dst i : Fin d) (x : V d)
    (h : i≠dst) : treeApplyCut (treeWriteCut c dst) x i=x i := by
  simp [treeApplyCut,treeWriteCut,h]

theorem tree_write_cut_bound {d : ℕ} (c : TreeCut d) (dst : Fin d) (R : ℝ)
    (h : TreeCutBound R c) : TreeCutBound R (treeWriteCut c dst) := by
  intro i a ha
  by_cases hi:i=dst
  · exact h i a (by simpa [treeWriteCut,hi] using ha)
  · simp [treeWriteCut,hi] at ha

def treeRunCut {d : ℕ} (ss : List (TreeStage d)) (x : V d) (c : TreeCut d) : V d :=
  ss.foldl (fun y s=>treeApplyCut (treeWriteCut c s.dst) (s.eval y)) x

def treeRunReluCut {d : ℕ} (ss : List (TreeReluStage d)) (x : V d) (c : TreeCut d) : V d :=
  ss.foldl (fun y s=>treeApplyCut (treeWriteCut c s.dst) (s.eval y)) x

theorem tree_run_cut_append {d : ℕ} (a b : List (TreeStage d)) (x : V d) (c : TreeCut d) :
    treeRunCut (a++b) x c=treeRunCut b (treeRunCut a x c) c := by
  simp [treeRunCut,List.foldl_append]

theorem tree_run_cut_outside {d : ℕ} (ss : List (TreeStage d)) (x : V d)
    (c : TreeCut d) (i : Fin d) (hi : ∀ s∈ss,s.dst≠i) :
    treeRunCut ss x c i=x i := by
  induction ss generalizing x with
  | nil=>rfl
  | cons s ss ih=>
    change treeRunCut ss (treeApplyCut (treeWriteCut c s.dst) (s.eval x)) c i=_
    rw [ih _ (fun q hq=>hi q (List.mem_cons_of_mem _ hq))]
    have h : i≠s.dst := Ne.symm (hi s (by simp))
    rw [tree_write_cut_outside _ _ _ _ h]
    simp [TreeStage.eval,h]

theorem tree_cut_compiler_preserves {d : ℕ} (e : TreeArithmetic (Fin d))
    (s : List Bool→Fin d) (x : V d) (c : TreeCut d) (i : Fin d) (hi : i∉e.writes s) :
    treeRunCut (treeCompileArithmetic e s) x c i=x i := by
  apply tree_run_cut_outside
  intro q hq he
  apply hi
  rw [←tree_compiler_writes_exact]
  exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨q,hq,he⟩)

-- Index schedule used by the uniform physical approximation theorem.

def treeWriteSchedule {d : ℕ} (ss : List (TreeStage d)) (c : TreeCut d) (k : ℕ) : TreeCut d :=
  if h:k<ss.length then treeWriteCut c (ss[k].dst) else fun _=>none

theorem tree_write_schedule_bound {d : ℕ} (ss : List (TreeStage d))
    (c : TreeCut d) (R : ℝ) (hc : TreeCutBound R c) :
    ∀ k,TreeCutBound R (treeWriteSchedule ss c k) := by
  intro k
  unfold treeWriteSchedule
  split
  · exact tree_write_cut_bound _ _ _ hc
  · intro i a ha
    simp at ha

theorem tree_run_cut_schedule {d : ℕ} (ss : List (TreeStage d)) (x : V d) (c : TreeCut d) :
    treeRunCut ss x c=treeIdealProgram ss x (treeWriteSchedule ss c) := by
  induction ss generalizing x with
  | nil=>rfl
  | cons s ss ih=>
    have h0 : treeWriteSchedule (s::ss) c 0=treeWriteCut c s.dst := by
      simp [treeWriteSchedule]
    have hs (k : ℕ) : treeWriteSchedule (s::ss) c (k+1)=treeWriteSchedule ss c k := by
      by_cases h:k<ss.length
      · simp [treeWriteSchedule,h]
      · simp [treeWriteSchedule,h]
    change treeRunCut ss (treeApplyCut (treeWriteCut c s.dst) (s.eval x)) c=_
    rw [ih,treeIdealProgram,h0]
    simp_rw [hs]

theorem tree_relu_cut_schedule {d : ℕ} (ss : List (TreeStage d))
    (fs : List (TreeReluStage d)) (h : List.Forall₂ treeStageMatches ss fs)
    (x : V d) (c : TreeCut d) :
    treeRunReluCut fs x c=treeReluProgram fs x (treeWriteSchedule ss c) := by
  induction h generalizing x with
  | nil=>rfl
  | @cons s f ss fs hf ht ih=>
    have h0 : treeWriteSchedule (s::ss) c 0=treeWriteCut c f.dst := by
      simp [treeWriteSchedule,hf.1]
    have hs (k : ℕ) : treeWriteSchedule (s::ss) c (k+1)=treeWriteSchedule ss c k := by
      by_cases h:k<ss.length <;> simp [treeWriteSchedule,h]
    change treeRunReluCut fs (treeApplyCut (treeWriteCut c f.dst) (f.eval x)) c=_
    rw [ih,treeReluProgram,h0]
    simp_rw [hs]

-- Uniformly the SAME compiled blocks implement every permissible
-- choice of the grouped intervention. No extra trained network.

theorem tree_compile_write_cut_accuracy {d : ℕ} (ss : List (TreeStage d))
    (R eta : ℝ) (hR : 0<R) (he : 0<eta) :
    ∃ fs : List (TreeReluStage d),List.Forall₂ treeStageMatches ss fs ∧
      ∀ x : V d,∀ c : TreeCut d,Cube R x→TreeCutBound R c→
        TreeStateClose eta (treeRunCut ss x c) (treeRunReluCut fs x c) := by
  obtain ⟨fs,hfs,H⟩:=tree_compile_program_accuracy ss R eta hR he
  refine ⟨fs,hfs,?_⟩
  intro x c hx hc
  rw [tree_run_cut_schedule,tree_relu_cut_schedule ss fs hfs]
  exact H x (treeWriteSchedule ss c) hx (tree_write_schedule_bound ss c R hc)

def treePhysicalWriteCut {d : ℕ} (N : ℕ) :
    List (TreeReluStage d)→State d→(ℕ→TreeCut d)→State d
  | [],x,_=>x
  | s::ss,x,c=>treePhysicalWriteCut N ss
      (fun i=>treeApplyCut (treeWriteCut (c i) s.dst) (blockEval (s.block N) x i)) c

theorem tree_physical_write_cut_eval {d : ℕ} (N : ℕ)
    (fs : List (TreeReluStage d)) (x : State d) (c : ℕ→TreeCut d) (i : ℕ) :
    treePhysicalWriteCut N fs x c i=treeRunReluCut fs (x i) (c i) := by
  induction fs generalizing x with
  | nil=>rfl
  | cons s ss ih=>
    rw [treePhysicalWriteCut,ih,tree_stage_physical_eval]
    rfl

-- Padding the intervention to the SAME stage's physical output
-- coordinate. This is a coordinate substitution, not a weight edit.

def treePadCut {d D : ℕ} (e : Fin d↪Fin D) (c : TreeCut d) : TreeCut D :=
  fun j=>if h:∃ i,e i=j then c (Classical.choose h) else none

theorem tree_pad_cut_inside {d D : ℕ} (e : Fin d↪Fin D) (c : TreeCut d) (i : Fin d) :
    treePadCut e c (e i)=c i := by
  unfold treePadCut
  let h : ∃ j,e j=e i := ⟨i,rfl⟩
  rw [dif_pos h,e.injective (Classical.choose_spec h)]

theorem tree_pad_cut_restrict {d D : ℕ} (e : Fin d↪Fin D) (c : TreeCut d)
    (dst : Fin d) (y : V D) :
    treeRestrictVector e (treeApplyCut (treeWriteCut (treePadCut e c) (e dst)) y)=
      treeApplyCut (treeWriteCut c dst) (treeRestrictVector e y) := by
  funext i
  unfold treeRestrictVector treeApplyCut treeWriteCut
  simp [e.injective.eq_iff,tree_pad_cut_inside]

theorem tree_padded_write_cut_restrict {d D : ℕ} (e : Fin d↪Fin D) (W : ℕ)
    (fs : List (TreeReluStage d)) (h : ∀ s∈fs,s.ff.width≤W)
    (y : V D) (c : TreeCut d) :
    treeRestrictVector e (treeRunReluCut (treePadStages e W fs h) y (treePadCut e c))=
      treeRunReluCut fs (treeRestrictVector e y) c := by
  induction fs generalizing y with
  | nil=>rfl
  | cons s ss ih=>
    change treeRestrictVector e (treeRunReluCut
      (treePadStages e W ss (fun q hq=>h q (List.mem_cons_of_mem _ hq)))
      (treeApplyCut (treeWriteCut (treePadCut e c) (e s.dst))
        ((treePadStage e s W (h s (by simp))).eval y)) (treePadCut e c))=_
    rw [ih,tree_pad_cut_restrict,tree_pad_stage_restrict]
    rfl

end

end LTIntRelease.LTInt.P05

