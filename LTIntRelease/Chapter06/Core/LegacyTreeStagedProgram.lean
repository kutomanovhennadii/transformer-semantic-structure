/- Formation and reuse of semantic structures. -/
/- Formation and reuse of semantic structures. -/
/- Formation and reuse of semantic structures. -/
/- Formation and reuse of semantic structures.
Auxiliary declarations required by the selected proofs and their elaboration context. -/
import LTIntRelease.Chapter06.Core.LegacyTreePrimitives

namespace LTIntRelease.LTInt.P05

open Finset LTIntRelease.Literature.ModernCausal

open DenseHeads LocalMaps DenseDecoder

noncomputable section

structure TreeStage (d : ℕ) where
  dst : Fin d
  op : TreePrimitive d

structure TreeReluStage (d : ℕ) where
  dst : Fin d
  ff : TreeReluSpec d

def TreeStage.eval {d : ℕ} (s : TreeStage d) (x : V d) : V d :=
  fun i=>x i+(if i=s.dst then s.op.eval x else 0)

def TreeReluStage.eval {d : ℕ} (s : TreeReluStage d) (x : V d) : V d :=
  fun i=>x i+(if i=s.dst then s.ff.value x else 0)

def TreeReluStage.block {d : ℕ} (N : ℕ) (s : TreeReluStage d) : Block d :=
  treeReluBlock N s.ff s.dst

theorem tree_stage_physical_eval {d : ℕ} (N : ℕ) (s : TreeReluStage d)
    (x : State d) (i : ℕ) :
    blockEval (s.block N) x i=s.eval (x i) := by
  funext j
  exact tree_relu_block_eval N s.ff s.dst x i j

def TreeCut (d : ℕ) := Fin d→Option ℝ

def treeApplyCut {d : ℕ} (c : TreeCut d) (x : V d) : V d :=
  fun i=>(c i).getD (x i)

def TreeCutBound {d : ℕ} (R : ℝ) (c : TreeCut d) : Prop :=
  ∀ i a,c i=some a→|a|≤R

def TreeStateClose {d : ℕ} (e : ℝ) (x y : V d) : Prop :=
  ∀ i,|x i-y i|≤e

theorem tree_cut_cube {d : ℕ} (R : ℝ) (c : TreeCut d) (x : V d)
    (hc : TreeCutBound R c) (hx : Cube R x) : Cube R (treeApplyCut c x) := by
  intro i
  unfold treeApplyCut
  cases h : c i with
  | none=>exact hx i
  | some a=>exact hc i a h

theorem tree_cut_close {d : ℕ} (e : ℝ) (he : 0≤e) (c : TreeCut d)
    (x y : V d) (h : TreeStateClose e x y) :
    TreeStateClose e (treeApplyCut c x) (treeApplyCut c y) := by
  intro i
  unfold treeApplyCut
  cases h' : c i with
  | none=>exact h i
  | some a=>simpa using he

def treeStageRadius {d : ℕ} (s : TreeStage d) (R : ℝ) : ℝ :=
  R+s.op.radius R+1

def treeStageError {d : ℕ} (s : TreeStage d) (R D eps : ℝ) : ℝ :=
  (1+s.op.lip R)*D+eps

theorem tree_stage_radius_ge {d : ℕ} (s : TreeStage d) (R : ℝ) (hR : 0≤R) :
    R≤treeStageRadius s R := by
  unfold treeStageRadius
  linarith [tree_primitive_radius_nonneg s.op R hR]

theorem tree_ideal_stage_bound {d : ℕ} (s : TreeStage d) (R : ℝ)
    (hR : 0≤R) (x : V d) (hx : Cube R x) : Cube (treeStageRadius s R) (s.eval x) := by
  intro i
  unfold TreeStage.eval treeStageRadius
  by_cases hi : i=s.dst
  · rw [if_pos hi]
    exact (abs_add_le _ _).trans (by linarith [hx i,tree_primitive_bound s.op R hR x hx])
  · rw [if_neg hi,add_zero]
    exact (hx i).trans (tree_stage_radius_ge s R hR)

theorem tree_relu_stage_bound {d : ℕ} (s : TreeStage d) (F : TreeReluSpec d)
    (R eps : ℝ) (hR : 0≤R) (he : eps≤1) (x : V d) (hx : Cube R x)
    (hF : ∀ z:V d,Cube R z→|F.value z-s.op.eval z|≤eps) :
    Cube (treeStageRadius s R) ((TreeReluStage.mk s.dst F).eval x) := by
  intro i
  unfold TreeReluStage.eval treeStageRadius
  by_cases hi : i=s.dst
  · rw [if_pos hi]
    have H : |F.value x|≤|F.value x-s.op.eval x|+|s.op.eval x| := by
      simpa using abs_add_le (F.value x-s.op.eval x) (s.op.eval x)
    apply (abs_add_le _ _).trans
    change |x i| + |F.value x| ≤ _
    linarith [hx i, hF x hx, tree_primitive_bound s.op R hR x hx]
  · rw [if_neg hi,add_zero]
    exact (hx i).trans (tree_stage_radius_ge s R hR)

theorem tree_staged_one_error {d : ℕ} (s : TreeStage d) (F : TreeReluSpec d)
    (R D eps : ℝ) (hR : 0≤R) (hD : 0≤D) (he : 0≤eps)
    (x y : V d) (hx : Cube R x) (hy : Cube R y) (hxy : TreeStateClose D x y)
    (hF : ∀ z:V d,Cube R z→|F.value z-s.op.eval z|≤eps) :
    TreeStateClose (treeStageError s R D eps)
      (s.eval x) ((TreeReluStage.mk s.dst F).eval y) := by
  intro i
  unfold TreeStage.eval TreeReluStage.eval treeStageError
  by_cases hi : i=s.dst
  · rw [if_pos hi,if_pos hi]
    rw [show x i+s.op.eval x-(y i+F.value y)=
      (x i-y i)+((s.op.eval x-s.op.eval y)+(s.op.eval y-F.value y)) by ring]
    have H := tree_primitive_delta s.op R D hR hD x y hx hy hxy
    have H' := hF y hy
    rw [abs_sub_comm] at H'
    exact (abs_add_le _ _).trans (by
      have h := abs_add_le (s.op.eval x-s.op.eval y) (s.op.eval y-F.value y)
      nlinarith only [h,hxy i,H,H'])
  · rw [if_neg hi,if_neg hi,add_zero,add_zero]
    exact (hxy i).trans (by nlinarith [mul_nonneg (tree_primitive_lip_nonneg s.op R hR) hD])

def treeProgramRadius {d : ℕ} : List (TreeStage d)→ℝ→ℝ
  | [],R=>R
  | s::ss,R=>treeProgramRadius ss (treeStageRadius s R)

def treeProgramError {d : ℕ} : List (TreeStage d)→ℝ→ℝ→ℝ→ℝ
  | [],_,D,_=>D
  | s::ss,R,D,eps=>treeProgramError ss (treeStageRadius s R) (treeStageError s R D eps) eps

def treeIdealProgram {d : ℕ} : List (TreeStage d)→V d→(ℕ→TreeCut d)→V d
  | [],x,_=>x
  | s::ss,x,c=>treeIdealProgram ss (treeApplyCut (c 0) (s.eval x)) (fun k=>c (k+1))

def treeReluProgram {d : ℕ} : List (TreeReluStage d)→V d→(ℕ→TreeCut d)→V d
  | [],x,_=>x
  | s::ss,x,c=>treeReluProgram ss (treeApplyCut (c 0) (s.eval x)) (fun k=>c (k+1))

def treeStageMatches {d : ℕ} (s : TreeStage d) (f : TreeReluStage d) : Prop :=
  f.dst=s.dst ∧ TreeReluReads f.ff s.op.reads

theorem tree_program_error_homogeneous {d : ℕ} (ss : List (TreeStage d))
    (R D eps a : ℝ) :
    treeProgramError ss R (a*D) (a*eps)=a*treeProgramError ss R D eps := by
  induction ss generalizing R D with
  | nil=>rfl
  | cons s ss ih=>
    unfold treeProgramError
    have h : treeStageError s R (a*D) (a*eps)=a*treeStageError s R D eps := by
      unfold treeStageError
      ring
    rw [h,ih]

theorem tree_program_error_nonnegative {d : ℕ} (ss : List (TreeStage d))
    (R D eps : ℝ) (hR : 0≤R) (hD : 0≤D) (he : 0≤eps) :
    0≤treeProgramError ss R D eps := by
  induction ss generalizing R D with
  | nil=>exact hD
  | cons s ss ih=>
    apply ih _ _ (hR.trans (tree_stage_radius_ge s R hR)) _
    unfold treeStageError
    exact add_nonneg (mul_nonneg (by linarith [tree_primitive_lip_nonneg s.op R hR]) hD) he

-- Same finite compiled weights for every permitted initial state and
-- every bounded cut. The selected gates are independent of x,y,c.

theorem tree_compile_program_uniform {d : ℕ} (ss : List (TreeStage d))
    (R eps : ℝ) (hR : 0<R) (he : 0<eps) (he1 : eps≤1) :
    ∃ fs : List (TreeReluStage d),List.Forall₂ treeStageMatches ss fs ∧
      ∀ (x y : V d) (D : ℝ) (c : ℕ→TreeCut d),0≤D→
        Cube R x→Cube R y→TreeStateClose D x y→(∀ k,TreeCutBound R (c k))→
        Cube (treeProgramRadius ss R) (treeIdealProgram ss x c) ∧
        Cube (treeProgramRadius ss R) (treeReluProgram fs y c) ∧
        TreeStateClose (treeProgramError ss R D eps)
          (treeIdealProgram ss x c) (treeReluProgram fs y c) := by
  induction ss generalizing R with
  | nil=>
    refine ⟨[],List.Forall₂.nil,?_⟩
    intro x y D c hD hx hy hxy hc
    exact ⟨hx,hy,hxy⟩
  | cons s ss ih=>
    obtain ⟨F,hF,H⟩:=tree_primitive_relu_approx s.op R eps hR he
    let R' := treeStageRadius s R
    have hRR : R≤R' := tree_stage_radius_ge s R hR.le
    obtain ⟨fs,hfs,Hfs⟩:=ih R' (hR.trans_le hRR)
    refine ⟨⟨s.dst,F⟩::fs,List.Forall₂.cons ⟨rfl,hF⟩ hfs,?_⟩
    intro x y D c hD hx hy hxy hc
    let f : TreeReluStage d := ⟨s.dst,F⟩
    let x' := treeApplyCut (c 0) (s.eval x)
    let y' := treeApplyCut (c 0) (f.eval y)
    have hc' (k : ℕ) : TreeCutBound R' (c k) :=
      fun i a ha=>(hc k i a ha).trans hRR
    have hX := tree_cut_cube R' (c 0) _ (hc' 0) (tree_ideal_stage_bound s R hR.le x hx)
    have hY := tree_cut_cube R' (c 0) _ (hc' 0) (tree_relu_stage_bound s F R eps hR.le he1 y hy H)
    have hD' : 0≤treeStageError s R D eps := by
      unfold treeStageError
      have := tree_primitive_lip_nonneg s.op R hR.le
      positivity
    have hxy' := tree_cut_close _ hD' (c 0) _ _
      (tree_staged_one_error s F R D eps hR.le hD he.le x y hx hy hxy H)
    exact Hfs x' y' (treeStageError s R D eps) (fun k=>c (k+1))
      hD' hX hY hxy' (fun k=>hc' (k+1))

theorem tree_compile_program_accuracy {d : ℕ} (ss : List (TreeStage d))
    (R eta : ℝ) (hR : 0<R) (heta : 0<eta) :
    ∃ fs : List (TreeReluStage d),List.Forall₂ treeStageMatches ss fs ∧
      ∀ (x : V d) (c : ℕ→TreeCut d),Cube R x→(∀ k,TreeCutBound R (c k))→
        TreeStateClose eta (treeIdealProgram ss x c) (treeReluProgram fs x c) := by
  let C := treeProgramError ss R 0 1
  have hC : 0≤C := tree_program_error_nonnegative ss R 0 1 hR.le le_rfl zero_le_one
  let eps := min 1 (eta/(1+C))
  have he : 0<eps := lt_min zero_lt_one (div_pos heta (by linarith))
  have he1 : eps≤1 := min_le_left _ _
  obtain ⟨fs,hfs,H⟩:=tree_compile_program_uniform ss R eps hR he he1
  refine ⟨fs,hfs,?_⟩
  intro x c hx hc i
  have h0 : TreeStateClose 0 x x := by intro j; simp
  have H' := (H x x 0 c le_rfl hx hx h0 hc).2.2 i
  have hscale := tree_program_error_homogeneous ss R 0 1 eps
  simp only [mul_zero,mul_one] at hscale
  rw [hscale] at H'
  have hBound : eps*C≤eta := by
    have h := mul_le_mul_of_nonneg_right (min_le_right 1 (eta/(1+C))) hC
    have h' : eta/(1+C)*C≤eta := by
      rw [div_mul_eq_mul_div]
      exact (div_le_iff₀ (by linarith)).mpr (by nlinarith)
    exact h.trans h'
  exact H'.trans hBound

def treePhysicalProgram {d : ℕ} (N : ℕ) :
    List (TreeReluStage d)→State d→State d
  | [],x=>x
  | s::ss,x=>treePhysicalProgram N ss (blockEval (s.block N) x)

end

end LTIntRelease.LTInt.P05

