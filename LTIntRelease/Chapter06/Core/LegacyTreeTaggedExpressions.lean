/- Formation and reuse of semantic structures. -/
/- Formation and reuse of semantic structures. -/
/- Formation and reuse of semantic structures. -/
/- Formation and reuse of semantic structures.
Auxiliary declarations required by the selected proofs and their elaboration context. -/
import LTIntRelease.Chapter06.Core.LegacyTreeCutCompiler

namespace LTIntRelease.LTInt.P05

open Finset

open scoped BigOperators

noncomputable section

-- Pure occurrence-path semantics. The slot compiler is connected to
-- this evaluator below, after accounting for coordinate injection.

def treePathEval {A : Type} (v : A→ℝ) :
    TreeArithmetic A→(List Bool→Option ℝ)→ℝ
  | .input a,c=>(c []).getD (v a)
  | .const a,c=>(c []).getD a
  | .add a b,c=>(c []).getD (treePathEval v a (fun p=>c (false::p))+
      treePathEval v b (fun p=>c (true::p)))
  | .mul a b,c=>(c []).getD (treePathEval v a (fun p=>c (false::p))*
      treePathEval v b (fun p=>c (true::p)))
  | .inv a l _,c=>(c []).getD (1/max l (treePathEval v a (fun p=>c (false::p))))
  | .log a l _,c=>(c []).getD (Real.log (max l (treePathEval v a (fun p=>c (false::p)))))
  | .clip a lo hi _,c=>(c []).getD (treeClip lo hi (treePathEval v a (fun p=>c (false::p))))

theorem tree_path_eval_congr {A : Type} (v : A→ℝ) (e : TreeArithmetic A)
    (c c' : List Bool→Option ℝ) (h : ∀ p∈e.paths,c p=c' p) :
    treePathEval v e c=treePathEval v e c' := by
  induction e generalizing c c' <;> simp_all [treePathEval,TreeArithmetic.paths]
  case add a b iha ihb | mul a b iha ihb =>
    rw [iha (fun p => c (false::p)) (fun p => c' (false::p)) (fun p hp => h.2 _ (Or.inl ⟨p,hp,rfl⟩)),
        ihb (fun p => c (true::p)) (fun p => c' (true::p)) (fun p hp => h.2 _ (Or.inr ⟨p,hp,rfl⟩))]
  all_goals
    rename_i ih
    rw [ih (fun p => c (false::p)) (fun p => c' (false::p)) h.2]

theorem tree_path_eval_uncut {A : Type} (v : A→ℝ) (e : TreeArithmetic A) :
    treePathEval v e (fun _=>none)=e.eval v := by
  induction e <;> simp [treePathEval,TreeArithmetic.eval, *]

theorem tree_path_eval_rename {A B : Type} (v : B→ℝ) (f : A→B)
    (e : TreeArithmetic A) (c : List Bool→Option ℝ) :
    treePathEval v (e.rename f) c=treePathEval (fun a=>v (f a)) e c := by
  induction e generalizing c <;> simp [treePathEval,TreeArithmetic.rename, *]

theorem tree_slot_path_eval_exact {d : ℕ} (e : TreeArithmetic (Fin d))
    (s : List Bool→Fin d) (x : Fin d→ℝ) (c : TreeCut d) :
    treeSlotEval x c e s=treePathEval x e (fun p=>c (s p)) := by
  induction e generalizing s <;> simp [treeSlotEval,treePathEval, *]

-- Tagging is metadata: erasing it returns the original expression.
-- The finite set contains every physical occurrence, not just a
-- semantic equivalence class or one representative expression.

structure TreeTagged (A : Type) where
  expr : TreeArithmetic A
  marks : Finset (List Bool)

def TreeTagged.plain {A : Type} (e : TreeArithmetic A) : TreeTagged A := ⟨e,∅⟩

def TreeTagged.root {A : Type} (e : TreeTagged A) : TreeTagged A :=
  ⟨e.expr,insert [] e.marks⟩

def TreeTagged.add {A : Type} (a b : TreeTagged A) : TreeTagged A :=
  ⟨.add a.expr b.expr,a.marks.image (List.cons false)∪b.marks.image (List.cons true)⟩

def TreeTagged.mul {A : Type} (a b : TreeTagged A) : TreeTagged A :=
  ⟨.mul a.expr b.expr,a.marks.image (List.cons false)∪b.marks.image (List.cons true)⟩

def TreeTagged.inv {A : Type} (a : TreeTagged A) (l : ℝ) (h : 0<l) : TreeTagged A :=
  ⟨.inv a.expr l h,a.marks.image (List.cons false)⟩

def TreeTagged.log {A : Type} (a : TreeTagged A) (l : ℝ) (h : 0<l) : TreeTagged A :=
  ⟨.log a.expr l h,a.marks.image (List.cons false)⟩

def TreeTagged.clip {A : Type} (a : TreeTagged A) (lo hi : ℝ) (h : lo≤hi) : TreeTagged A :=
  ⟨.clip a.expr lo hi h,a.marks.image (List.cons false)⟩

def TreeTagged.Valid {A : Type} (a : TreeTagged A) : Prop := a.marks⊆a.expr.paths

def TreeTagged.eval {A : Type} (a : TreeTagged A) (v : A→ℝ) (z : ℝ) : ℝ :=
  treePathEval v a.expr (fun p=>if p∈a.marks then some z else none)

theorem tree_tag_plain_valid {A : Type} (e : TreeArithmetic A) :
    (TreeTagged.plain e).Valid := by simp [TreeTagged.Valid,TreeTagged.plain]

theorem tree_tag_root_valid {A : Type} (e : TreeTagged A) (h : e.Valid) :
    e.root.Valid := by
  intro p hp
  simp only [TreeTagged.root,mem_insert] at hp
  rcases hp with rfl|hp
  · exact tree_arith_root_mem e.expr
  · exact h hp

theorem tree_tag_add_valid {A : Type} (a b : TreeTagged A) (ha : a.Valid) (hb : b.Valid) :
    (a.add b).Valid := by
  unfold TreeTagged.Valid TreeTagged.add TreeArithmetic.paths
  exact (Finset.union_subset_union (Finset.image_subset_image ha)
    (Finset.image_subset_image hb)).trans (Finset.subset_insert _ _)

theorem tree_tag_mul_valid {A : Type} (a b : TreeTagged A) (ha : a.Valid) (hb : b.Valid) :
    (a.mul b).Valid := by
  unfold TreeTagged.Valid TreeTagged.mul TreeArithmetic.paths
  exact (Finset.union_subset_union (Finset.image_subset_image ha)
    (Finset.image_subset_image hb)).trans (Finset.subset_insert _ _)

theorem tree_tag_inv_valid {A : Type} (a : TreeTagged A) (ha : a.Valid) (l : ℝ) (h : 0<l) :
    (a.inv l h).Valid := by
  exact (Finset.image_subset_image ha).trans (Finset.subset_insert _ _)

theorem tree_tag_log_valid {A : Type} (a : TreeTagged A) (ha : a.Valid) (l : ℝ) (h : 0<l) :
    (a.log l h).Valid := by
  exact (Finset.image_subset_image ha).trans (Finset.subset_insert _ _)

theorem tree_tag_clip_valid {A : Type} (a : TreeTagged A) (ha : a.Valid) (lo hi : ℝ) (h : lo≤hi) :
    (a.clip lo hi h).Valid := by
  exact (Finset.image_subset_image ha).trans (Finset.subset_insert _ _)

theorem tree_tag_plain_eval {A : Type} (e : TreeArithmetic A) (v : A→ℝ) (z : ℝ) :
    (TreeTagged.plain e).eval v z=e.eval v := by
  simp [TreeTagged.eval,TreeTagged.plain,tree_path_eval_uncut]

theorem tree_tag_root_eval {A : Type} (a : TreeTagged A) (v : A→ℝ) (z : ℝ) :
    a.root.eval v z=z := by
  unfold TreeTagged.eval TreeTagged.root
  cases he : a.expr <;> simp [treePathEval, he]

theorem tree_tag_add_eval {A : Type} (a b : TreeTagged A) (v : A→ℝ) (z : ℝ) :
    (a.add b).eval v z=a.eval v z+b.eval v z := by
  simp [TreeTagged.eval,TreeTagged.add,treePathEval,Finset.mem_image,List.cons.injEq]

theorem tree_tag_mul_eval {A : Type} (a b : TreeTagged A) (v : A→ℝ) (z : ℝ) :
    (a.mul b).eval v z=a.eval v z*b.eval v z := by
  simp [TreeTagged.eval,TreeTagged.mul,treePathEval,Finset.mem_image,List.cons.injEq]

theorem tree_tag_inv_eval {A : Type} (a : TreeTagged A) (v : A→ℝ) (z l : ℝ) (h : 0<l) :
    (a.inv l h).eval v z=1/max l (a.eval v z) := by
  simp [TreeTagged.eval,TreeTagged.inv,treePathEval,Finset.mem_image,List.cons.injEq]

theorem tree_tag_log_eval {A : Type} (a : TreeTagged A) (v : A→ℝ) (z l : ℝ) (h : 0<l) :
    (a.log l h).eval v z=Real.log (max l (a.eval v z)) := by
  simp [TreeTagged.eval,TreeTagged.log,treePathEval,Finset.mem_image,List.cons.injEq]

theorem tree_tag_clip_eval {A : Type} (a : TreeTagged A) (v : A→ℝ) (z lo hi : ℝ) (h : lo≤hi) :
    (a.clip lo hi h).eval v z=treeClip lo hi (a.eval v z) := by
  simp [TreeTagged.eval,TreeTagged.clip,treePathEval,Finset.mem_image,List.cons.injEq]

def treeTagPhi {A : Type} (R : ℝ) (hR : 0≤R∧R<1) (r a b : TreeTagged A) : TreeTagged A :=
  .clip (.mul (.mul r (.add a b))
    (.inv (.add (.plain (.const 1)) (.mul (.mul r r) (.mul a b)))
      (1-R^2) (by nlinarith [sq_nonneg R]))) (-1) 1 (by norm_num)

def treeTagPsi {A : Type} (R : ℝ) (hR : 0≤R∧R<1) (r u a : TreeTagged A) : TreeTagged A :=
  .clip (.mul (.mul r (.add u (.mul r a)))
    (.inv (.add (.plain (.const 1)) (.mul r (.mul u a)))
      (1-R^2) (by nlinarith [sq_nonneg R]))) (-R) R (by linarith [hR.1])

def treeTagLogit {A : Type} (R : ℝ) (hR : 0≤R∧R<1) (s : Bool) (u : TreeTagged A) : TreeTagged A :=
  .log (.add (.plain (.const 1)) (.mul (.plain (.const (bitSign s))) u))
    (1-R) (by linarith [hR.2])

theorem tree_tag_phi_erase {A : Type} (R : ℝ) (hR : 0≤R∧R<1) (r a b : TreeTagged A) :
    (treeTagPhi R hR r a b).expr=tree_arith_phi R hR r.expr a.expr b.expr := rfl

theorem tree_tag_psi_erase {A : Type} (R : ℝ) (hR : 0≤R∧R<1) (r u a : TreeTagged A) :
    (treeTagPsi R hR r u a).expr=tree_arith_psi R hR r.expr u.expr a.expr := rfl

theorem tree_tag_logit_erase {A : Type} (R : ℝ) (hR : 0≤R∧R<1) (s : Bool) (u : TreeTagged A) :
    (treeTagLogit R hR s u).expr=tree_arith_logit R hR s u.expr := rfl

theorem tree_tag_phi_valid {A : Type} (R : ℝ) (hR : 0≤R∧R<1) (r a b : TreeTagged A)
    (hr : r.Valid) (ha : a.Valid) (hb : b.Valid) : (treeTagPhi R hR r a b).Valid := by
  unfold treeTagPhi
  repeat' first | apply tree_tag_clip_valid | apply tree_tag_mul_valid | apply tree_tag_add_valid |
    apply tree_tag_inv_valid | apply tree_tag_plain_valid | assumption
  all_goals nlinarith [hR.1, hR.2]

theorem tree_tag_psi_valid {A : Type} (R : ℝ) (hR : 0≤R∧R<1) (r u a : TreeTagged A)
    (hr : r.Valid) (hu : u.Valid) (ha : a.Valid) : (treeTagPsi R hR r u a).Valid := by
  unfold treeTagPsi
  repeat' first | apply tree_tag_clip_valid | apply tree_tag_mul_valid | apply tree_tag_add_valid |
    apply tree_tag_inv_valid | apply tree_tag_plain_valid | assumption
  all_goals nlinarith [hR.1, hR.2]

theorem tree_tag_logit_valid {A : Type} (R : ℝ) (hR : 0≤R∧R<1) (s : Bool) (u : TreeTagged A)
    (hu : u.Valid) : (treeTagLogit R hR s u).Valid := by
  unfold treeTagLogit
  repeat' first | apply tree_tag_log_valid | apply tree_tag_mul_valid | apply tree_tag_add_valid |
    apply tree_tag_plain_valid | assumption

theorem tree_tag_phi_eval {A : Type} (v : A→ℝ) (z R : ℝ) (hR : 0≤R∧R<1)
    (r a b : TreeTagged A) (hr : 0≤r.eval v z∧r.eval v z≤R)
    (ha : |a.eval v z|≤1) (hb : |b.eval v z|≤1) :
    (treeTagPhi R hR r a b).eval v z=treePhi (r.eval v z) (a.eval v z) (b.eval v z) := by
  have H:=tree_arith_phi_exact (fun _ : Unit=>0) R hR
    (.const (r.eval v z)) (.const (a.eval v z)) (.const (b.eval v z)) hr ha hb
  simp only [treeTagPhi,tree_tag_clip_eval,tree_tag_mul_eval,tree_tag_add_eval,tree_tag_inv_eval,
    tree_tag_plain_eval,TreeArithmetic.eval]
  simpa [tree_arith_phi,TreeArithmetic.eval] using H

theorem tree_tag_psi_eval {A : Type} (v : A→ℝ) (z R : ℝ) (hR : 0≤R∧R<1)
    (r u a : TreeTagged A) (hr : 0≤r.eval v z∧r.eval v z≤R)
    (hu : |u.eval v z|≤r.eval v z) (ha : |a.eval v z|≤1) :
    (treeTagPsi R hR r u a).eval v z=treePsi (r.eval v z) (u.eval v z) (a.eval v z) := by
  have H:=tree_arith_psi_exact (fun _ : Unit=>0) R hR
    (.const (r.eval v z)) (.const (u.eval v z)) (.const (a.eval v z)) hr hu ha
  simp only [treeTagPsi,tree_tag_clip_eval,tree_tag_mul_eval,tree_tag_add_eval,tree_tag_inv_eval,
    tree_tag_plain_eval,TreeArithmetic.eval]
  simpa [tree_arith_psi,TreeArithmetic.eval] using H

theorem tree_tag_logit_eval {A : Type} (v : A→ℝ) (z R : ℝ) (hR : 0≤R∧R<1)
    (s : Bool) (u : TreeTagged A) (hu : |u.eval v z|≤R) :
    (treeTagLogit R hR s u).eval v z=Real.log (1+bitSign s*u.eval v z) := by
  have H:=tree_arith_logit_exact (fun _ : Unit=>0) R hR s (.const (u.eval v z)) hu
  simp only [treeTagLogit,tree_tag_log_eval,tree_tag_add_eval,tree_tag_mul_eval,
    tree_tag_plain_eval,TreeArithmetic.eval]
  simpa [tree_arith_logit,TreeArithmetic.eval] using H

end

end LTIntRelease.LTInt.P05

