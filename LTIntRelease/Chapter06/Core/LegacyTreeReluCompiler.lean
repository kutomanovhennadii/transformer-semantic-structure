/- Formation and reuse of semantic structures. -/
/- Formation and reuse of semantic structures. -/
/- Formation and reuse of semantic structures. -/
/- Formation and reuse of semantic structures.
Auxiliary declarations required by the selected proofs and their elaboration context. -/
import LTIntRelease.Chapter06.Core.LegacyTreeReluInterpolation

namespace LTIntRelease.LTInt.P05

open Finset

open LTIntRelease.Literature.ModernCausal

open DenseHeads DenseDecoder LocalMaps HeadKernel AnchorSimulation

open scoped BigOperators

noncomputable section

structure TreeReluSpec (d : ℕ) where
  width : ℕ
  W : Fin width→Fin d→ℝ
  b : Fin width→ℝ
  c : Fin width→ℝ
  bias : ℝ

def TreeReluSpec.value {d : ℕ} (F : TreeReluSpec d) (x : V d) : ℝ :=
  F.bias+∑ j,F.c j*max 0 (affineValue (F.W j) (F.b j) x)

def treeReluFamily {d : ℕ} {I : Type*} [Fintype I]
    (W : I→Fin d→ℝ) (b c : I→ℝ) (bias : ℝ) : TreeReluSpec d :=
  let e := (Fintype.equivFin I).symm
  ⟨Fintype.card I,fun j=>W (e j),fun j=>b (e j),fun j=>c (e j),bias⟩

theorem tree_relu_family_eval {d : ℕ} {I : Type*} [Fintype I]
    (W : I→Fin d→ℝ) (b c : I→ℝ) (bias : ℝ) (x : V d) :
    (treeReluFamily W b c bias).value x=
      bias+∑ j:I,c j*max 0 (affineValue (W j) (b j) x) := by
  unfold TreeReluSpec.value treeReluFamily
  congr 1
  exact Fintype.sum_equiv (Fintype.equivFin I).symm _ _ (fun _=>rfl)

def treeReluAffine {d : ℕ} (w : Fin d→ℝ) (b : ℝ) : TreeReluSpec d :=
  treeReluFamily (fun s:Bool=>fun i=>bitSign s*w i)
    (fun s=>bitSign s*b) bitSign 0

theorem tree_affine_value_scale {d : ℕ} (w : Fin d→ℝ) (b a : ℝ) (x : V d) :
    affineValue (fun i=>a*w i) (a*b) x=a*affineValue w b x := by
  unfold affineValue
  simp only [mul_add, Finset.mul_sum, mul_assoc]

theorem tree_relu_affine_eval {d : ℕ} (w : Fin d→ℝ) (b : ℝ) (x : V d) :
    (treeReluAffine w b).value x=affineValue w b x := by
  rw [treeReluAffine,tree_relu_family_eval,Fintype.sum_bool]
  simp_rw [tree_affine_value_scale]
  simp only [bitSign,if_true,if_false,Bool.false_eq_true,zero_add,one_mul,neg_one_mul]
  by_cases h : 0≤affineValue w b x
  · rw [max_eq_right h, max_eq_left (neg_nonpos.mpr h)]
    ring
  · rw [max_eq_left (le_of_not_ge h),max_eq_right (neg_nonneg.mpr (le_of_not_ge h))]
    ring

def treeReluScale {d : ℕ} (a : ℝ) (F : TreeReluSpec d) : TreeReluSpec d :=
  {F with c:=fun j=>a*F.c j,bias:=a*F.bias}

theorem tree_relu_scale_eval {d : ℕ} (a : ℝ) (F : TreeReluSpec d) (x : V d) :
    (treeReluScale a F).value x=a*F.value x := by
  unfold treeReluScale TreeReluSpec.value
  simp only [Finset.mul_sum,mul_add,mul_assoc]

def treeReluAdd {d : ℕ} (F G : TreeReluSpec d) : TreeReluSpec d :=
  treeReluFamily (Sum.elim F.W G.W) (Sum.elim F.b G.b) (Sum.elim F.c G.c) (F.bias+G.bias)

theorem tree_relu_add_eval {d : ℕ} (F G : TreeReluSpec d) (x : V d) :
    (treeReluAdd F G).value x=F.value x+G.value x := by
  rw [treeReluAdd,tree_relu_family_eval,Fintype.sum_sum_type]
  unfold TreeReluSpec.value
  simp
  ring

-- Spline applied to an affine reading. Each cell uses two ReLUs:
-- max(0,(z-a-kh)/h) - max(0,(z-a-kh)/h-1).

def treeReluSpline {d : ℕ} (f : ℝ→ℝ) (a h : ℝ) (M : ℕ)
    (w : Fin d→ℝ) (b : ℝ) : TreeReluSpec d :=
  treeReluFamily
    (fun _ : Fin M×Bool=>fun i=>w i/h)
    (fun j=>(b-a-(j.1.val:ℝ)*h)/h-(if j.2 then 0 else 1))
    (fun j=>bitSign j.2*(f (a+(j.1.val+1:ℕ)*h)-f (a+(j.1.val:ℝ)*h))) (f a)

theorem tree_relu_spline_eval {d : ℕ} (f : ℝ→ℝ) (a h : ℝ) (M : ℕ)
    (hh : h≠0) (w : Fin d→ℝ) (b : ℝ) (x : V d) :
    (treeReluSpline f a h M w b).value x=treeSpline f a h M (affineValue w b x) := by
  rw [treeReluSpline,tree_relu_family_eval,Fintype.sum_prod_type]
  have H (j : Fin M) (s : Bool) :
      affineValue (fun i=>w i/h) ((b-a-(j.val:ℝ)*h)/h-(if s then 0 else 1)) x=
        (affineValue w b x-a-(j.val:ℝ)*h)/h-(if s then 0 else 1) := by
    unfold affineValue
    simp_rw [div_mul_eq_mul_div]
    rw [← Finset.sum_div]
    field_simp [hh]
    ring
  simp_rw [H,Fintype.sum_bool]
  simp only [bitSign,if_true,if_false,Bool.false_eq_true,sub_zero,one_mul,neg_one_mul]
  unfold treeSpline treeRamp
  congr 1
  rw [← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro j _
  ring

def treeReluWrite {d : ℕ} (F : TreeReluSpec d) (dst : Fin d) : LocalMap (Fin d) (Fin d) :=
  compose
    (affine (fun i j=>if i=dst then F.c j else 0)
      (fun i=>if i=dst then F.bias else 0))
    (fun j=>reluMap (affine F.W F.b j))

theorem tree_relu_write_eval {d : ℕ} (F : TreeReluSpec d) (dst : Fin d)
    (x : V d) (i : Fin d) :
    evalMap (treeReluWrite F dst) x i=if i=dst then F.value x else 0 := by
  change evalMap (affine (fun i j=>if i=dst then F.c j else 0)
      (fun i=>if i=dst then F.bias else 0))
    (fun j=>max 0 (evalMap (affine F.W F.b) x j)) i=_
  rw [affine_eval]
  by_cases h : i=dst
  · subst i
    simp only [if_pos rfl,affine_eval]
    rfl
  · simp [h]

def treeZeroHead (d : ℕ) : Head d :=
  affineHead d 1 1 (by decide) (fun _ _=>0) (fun _ _=>0) (fun _=>0) (fun _=>0)
    (fun _ _=>0) (fun _=>0) (fun _ _=>0) (posIdentity 1) (posIdentity 1) zeroBias

theorem tree_zero_head_eval (d : ℕ) (x : State d) (i : ℕ) :
    headEval (treeZeroHead d) x i=0 := by
  funext j
  unfold headEval treeZeroHead affineHead
  rw [affine_eval]
  simp

def treeReluBlock {d : ℕ} (N : ℕ) (F : TreeReluSpec d) (dst : Fin d) : Block d where
  count := N
  heads := fun _=>treeZeroHead d
  attNorm := identity
  attBias := fun _=>0
  afterAtt := identity
  ffNorm := identity
  ff := treeReluWrite F dst
  afterFF := identity

theorem tree_relu_block_eval {d : ℕ} (N : ℕ) (F : TreeReluSpec d) (dst : Fin d)
    (x : State d) (i : ℕ) (j : Fin d) :
    blockEval (treeReluBlock N F dst) x i j=
      x i j+(if j=dst then F.value (x i) else 0) := by
  have h : attResidual (treeReluBlock N F dst) x i=x i := by
    funext c
    unfold attResidual headSum treeReluBlock
    simp [tree_zero_head_eval]
  unfold blockEval
  rw [h]
  change x i j+evalMap (treeReluWrite F dst) (x i) j=_
  rw [tree_relu_write_eval]

end

end LTIntRelease.LTInt.P05

