/- Formation and reuse of semantic structures. -/
/- Formation and reuse of semantic structures. -/
/- Formation and reuse of semantic structures. -/
/- Formation and reuse of semantic structures.
Auxiliary declarations required by the selected proofs and their elaboration context. -/
import LTIntRelease.Chapter06.Core.LegacyTreeAlmostSureSelection

namespace LTIntRelease.LTInt.P05

open Finset LTIntRelease.Literature.ModernCausal

open DenseHeads DenseDecoder LocalMaps AnchorSimulation

open scoped BigOperators

noncomputable section

def treeFinEmbed {d D : ℕ} (h : d≤D) : Fin d↪Fin D :=
  ⟨Fin.castLE h,fun a b he=>Fin.ext (congrArg (fun z : Fin D => z.val) he)⟩

def treePadVector {d D : ℕ} (e : Fin d↪Fin D) (x : V d) : V D :=
  fun j=>if h:∃ i,e i=j then x (Classical.choose h) else 0

theorem tree_pad_vector_inside {d D : ℕ} (e : Fin d↪Fin D) (x : V d) (i : Fin d) :
    treePadVector e x (e i)=x i := by
  unfold treePadVector
  let h : ∃ j,e j=e i := ⟨i,rfl⟩
  rw [dif_pos h]
  rw [e.injective (Classical.choose_spec h)]

theorem tree_pad_vector_outside {d D : ℕ} (e : Fin d↪Fin D) (x : V d) (j : Fin D)
    (hj : ¬∃ i,e i=j) : treePadVector e x j=0 := by
  simp [treePadVector,hj]

def treeRestrictVector {d D : ℕ} (e : Fin d↪Fin D) (x : V D) : V d :=
  fun i=>x (e i)

theorem tree_padded_sum {d D : ℕ} (e : Fin d↪Fin D) (f : Fin D→ℝ)
    (h : ∀ j,(¬∃ i,e i=j)→f j=0) :
    ∑ j,f j=∑ i,f (e i) := by
  classical
  calc
    _=∑ j∈(univ:Finset (Fin d)).map e,f j := by
      symm
      apply Finset.sum_subset (subset_univ _)
      intro j hj hnot
      apply h j
      rintro ⟨i,rfl⟩
      exact hnot (Finset.mem_map.mpr ⟨i,mem_univ i,rfl⟩)
    _=_ := by rw [Finset.sum_map]

theorem tree_pad_affine_value {d D : ℕ} (e : Fin d↪Fin D)
    (W : V d) (b : ℝ) (y : V D) :
    affineValue (treePadVector e W) b y=
      affineValue W b (treeRestrictVector e y) := by
  unfold affineValue
  rw [tree_padded_sum e (fun j=>treePadVector e W j*y j)
    (fun j hj=>by dsimp only; rw [tree_pad_vector_outside e W j hj,zero_mul])]
  simp_rw [tree_pad_vector_inside,treeRestrictVector]

-- Zero pad both the input coordinates and the hidden units, with no
-- change to any original coefficient or activation.

def treePadReluSpec {d D : ℕ} (e : Fin d↪Fin D) (F : TreeReluSpec d)
    (W : ℕ) (hW : F.width≤W) : TreeReluSpec D where
  width := W
  W := fun j=>if h:∃ i,treeFinEmbed hW i=j then
      treePadVector e (F.W (Classical.choose h)) else 0
  b := treePadVector (treeFinEmbed hW) F.b
  c := treePadVector (treeFinEmbed hW) F.c
  bias := F.bias

theorem tree_pad_spec_value {d D : ℕ} (e : Fin d↪Fin D) (F : TreeReluSpec d)
    (W : ℕ) (hW : F.width≤W) (y : V D) :
    (treePadReluSpec e F W hW).value y=F.value (treeRestrictVector e y) := by
  let E := treeFinEmbed hW
  let G := treePadReluSpec e F W hW
  have hrow (i : Fin F.width) : G.W (E i)=treePadVector e (F.W i) := by
    dsimp only [G,treePadReluSpec]
    let h : ∃ j,E j=E i := ⟨i,rfl⟩
    rw [dif_pos h,E.injective (Classical.choose_spec h)]
  unfold TreeReluSpec.value
  change F.bias+∑ j:Fin W,G.c j*max 0 (affineValue (G.W j) (G.b j) y)=_
  rw [tree_padded_sum E (fun j=>G.c j*max 0 (affineValue (G.W j) (G.b j) y))
    (fun j hj=>by change treePadVector E F.c j*_=0; rw [tree_pad_vector_outside E F.c j hj,zero_mul])]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  rw [hrow]
  change treePadVector E F.c (E i)*max 0
    (affineValue (treePadVector e (F.W i)) (treePadVector E F.b (E i)) y)=_
  rw [tree_pad_vector_inside,tree_pad_vector_inside,tree_pad_affine_value]

def treePadStage {d D : ℕ} (e : Fin d↪Fin D) (s : TreeReluStage d)
    (W : ℕ) (hW : s.ff.width≤W) : TreeReluStage D :=
  ⟨e s.dst,treePadReluSpec e s.ff W hW⟩

theorem tree_pad_stage_restrict {d D : ℕ} (e : Fin d↪Fin D) (s : TreeReluStage d)
    (W : ℕ) (hW : s.ff.width≤W) (y : V D) :
    treeRestrictVector e ((treePadStage e s W hW).eval y)=
      s.eval (treeRestrictVector e y) := by
  funext i
  unfold treeRestrictVector TreeReluStage.eval treePadStage
  rw [tree_pad_spec_value]
  simp [e.injective.eq_iff]
  rfl

def treeIdleStage (D W : ℕ) (hD : 0<D) : TreeReluStage D :=
  ⟨⟨0,hD⟩,⟨W,fun _ _=>0,fun _=>0,fun _=>0,0⟩⟩

theorem tree_idle_stage_eval (D W : ℕ) (hD : 0<D) (y : V D) :
    (treeIdleStage D W hD).eval y=y := by
  funext i
  simp [treeIdleStage,TreeReluStage.eval,TreeReluSpec.value]

def treePadStages {d D : ℕ} (e : Fin d↪Fin D) (W : ℕ) :
    (fs : List (TreeReluStage d))→(∀ s∈fs,s.ff.width≤W)→List (TreeReluStage D)
  | [],_=>[]
  | s::ss,h=>treePadStage e s W (h s (by simp))::
    treePadStages e W ss (fun q hq=>h q (List.mem_cons_of_mem _ hq))

theorem tree_pad_stages_length {d D : ℕ} (e : Fin d↪Fin D) (W : ℕ)
    (fs : List (TreeReluStage d)) (h : ∀ s∈fs,s.ff.width≤W) :
    (treePadStages e W fs h).length=fs.length := by
  induction fs with
  | nil=>rfl
  | cons s ss ih=>simp [treePadStages,ih]

theorem tree_pad_stages_width {d D : ℕ} (e : Fin d↪Fin D) (W : ℕ)
    (fs : List (TreeReluStage d)) (h : ∀ s∈fs,s.ff.width≤W) :
    ∀ s∈treePadStages e W fs h,s.ff.width=W := by
  induction fs with
  | nil=>simp [treePadStages]
  | cons s ss ih=>
    intro a ha
    simp only [treePadStages,List.mem_cons] at ha
    rcases ha with rfl|ha
    · rfl
    · exact ih _ _ ha

theorem tree_pad_physical_program_restrict {d D : ℕ} (N W : ℕ)
    (e : Fin d↪Fin D) (fs : List (TreeReluStage d)) (h : ∀ s∈fs,s.ff.width≤W)
    (y : State D) (x : State d) (hy : ∀ i,treeRestrictVector e (y i)=x i) :
    ∀ i,treeRestrictVector e (treePhysicalProgram N (treePadStages e W fs h) y i)=
      treePhysicalProgram N fs x i := by
  induction fs generalizing y x with
  | nil=>exact hy
  | cons s ss ih=>
    unfold treePadStages treePhysicalProgram
    apply ih
    intro i
    rw [tree_stage_physical_eval,tree_stage_physical_eval,tree_pad_stage_restrict,hy]

theorem tree_physical_append {d : ℕ} (N : ℕ) (a b : List (TreeReluStage d)) (x : State d) :
    treePhysicalProgram N (a++b) x=treePhysicalProgram N b (treePhysicalProgram N a x) := by
  induction a generalizing x with
  | nil=>rfl
  | cons s ss ih=>simp only [List.cons_append,treePhysicalProgram,ih]

theorem tree_physical_idle_tail (D N W L : ℕ) (hD : 0<D) (x : State D) :
    treePhysicalProgram N (List.replicate L (treeIdleStage D W hD)) x=x := by
  induction L generalizing x with
  | zero=>rfl
  | succ L ih=>
    rw [List.replicate_succ,treePhysicalProgram,ih]
    funext i
    rw [tree_stage_physical_eval,tree_idle_stage_eval]

end

end LTIntRelease.LTInt.P05

