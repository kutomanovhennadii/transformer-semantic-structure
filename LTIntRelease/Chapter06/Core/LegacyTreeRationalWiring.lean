/- Formation and reuse of semantic structures. -/
/- Formation and reuse of semantic structures. -/
/- Formation and reuse of semantic structures. -/
/- Formation and reuse of semantic structures.
Auxiliary declarations required by the selected proofs and their elaboration context. -/
import LTIntRelease.Chapter06.Core.LegacyTreeStagedProgram

namespace LTIntRelease.LTInt.P05

open Finset

noncomputable section

inductive TreeArithmetic (A : Type)
  | input (a : A)
  | const (c : ℝ)
  | add (x y : TreeArithmetic A)
  | mul (x y : TreeArithmetic A)
  | inv (x : TreeArithmetic A) (c : ℝ) (hc : 0<c)
  | log (x : TreeArithmetic A) (c : ℝ) (hc : 0<c)
  | clip (x : TreeArithmetic A) (a b : ℝ) (hab : a≤b)

def TreeArithmetic.eval {A : Type} (v : A→ℝ) : TreeArithmetic A→ℝ
  | .input a=>v a
  | .const c=>c
  | .add x y=>x.eval v+y.eval v
  | .mul x y=>x.eval v*y.eval v
  | .inv x c _=>1/max c (x.eval v)
  | .log x c _=>Real.log (max c (x.eval v))
  | .clip x a b _=>treeClip a b (x.eval v)

def tree_arith_phi {A : Type} (R : ℝ) (hR : 0≤R ∧ R<1)
    (r a b : TreeArithmetic A) : TreeArithmetic A :=
  .clip (.mul (.mul r (.add a b))
    (.inv (.add (.const 1) (.mul (.mul r r) (.mul a b)))
      (1-R^2) (by nlinarith [sq_nonneg R]))) (-1) 1 (by norm_num)

def tree_arith_psi {A : Type} (R : ℝ) (hR : 0≤R ∧ R<1)
    (r u a : TreeArithmetic A) : TreeArithmetic A :=
  .clip (.mul (.mul r (.add u (.mul r a)))
    (.inv (.add (.const 1) (.mul r (.mul u a)))
      (1-R^2) (by nlinarith [sq_nonneg R]))) (-R) R (by linarith [hR.1])

theorem tree_arith_phi_exact {A : Type} (v : A→ℝ)
    (R : ℝ) (hR : 0≤R ∧ R<1) (r a b : TreeArithmetic A)
    (hr : 0≤r.eval v ∧ r.eval v≤R)
    (ha : |a.eval v|≤1) (hb : |b.eval v|≤1) :
    (tree_arith_phi R hR r a b).eval v=
      treePhi (r.eval v) (a.eval v) (b.eval v) := by
  let ρ:=r.eval v
  let x:=a.eval v
  let y:=b.eval v
  have hρ : 0≤ρ ∧ ρ<1 := ⟨hr.1,hr.2.trans_lt hR.2⟩
  have hxy : |x*y|≤1 := by
    rw [abs_mul]
    exact mul_le_one₀ ha (abs_nonneg _) hb
  have hrr : ρ^2≤R^2 := by nlinarith [hr.1,hr.2,hR.1]
  have hden : 1-R^2≤1+ρ^2*(x*y) := by
    nlinarith [mul_nonneg (sq_nonneg ρ) (show 0≤x*y+1 by linarith [(abs_le.mp hxy).1])]
  have hval:=tree_phi_range ρ x y hρ ha hb
  change treeClip (-1) 1 (ρ*(x+y)*(1/max (1-R^2) (1+ρ*ρ*(x*y))))=_
  rw [show ρ*ρ*(x*y)=ρ^2*(x*y) by ring,max_eq_right hden]
  rw [show ρ*(x+y)*(1/(1+ρ^2*(x*y)))=treePhi ρ x y by
    unfold treePhi binaryCombine; ring]
  exact tree_clip_inside _ _ _ (abs_le.mp hval)

theorem tree_arith_psi_exact {A : Type} (v : A→ℝ)
    (R : ℝ) (hR : 0≤R ∧ R<1) (r u a : TreeArithmetic A)
    (hr : 0≤r.eval v ∧ r.eval v≤R)
    (hu : |u.eval v|≤r.eval v) (ha : |a.eval v|≤1) :
    (tree_arith_psi R hR r u a).eval v=
      treePsi (r.eval v) (u.eval v) (a.eval v) := by
  let ρ:=r.eval v
  let x:=u.eval v
  let y:=a.eval v
  have hρ : 0≤ρ ∧ ρ<1 := ⟨hr.1,hr.2.trans_lt hR.2⟩
  have hprod : |x*y|≤ρ := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_right hu (abs_nonneg _)).trans
      (by simpa using mul_le_mul_of_nonneg_left ha hr.1)
  have hden : 1-R^2≤1+ρ*(x*y) := by
    have H:=mul_nonneg hr.1 (show 0≤x*y+ρ by linarith [(abs_le.mp hprod).1])
    nlinarith [H,show ρ^2≤R^2 by nlinarith [hr.1,hr.2,hR.1]]
  have hval: |treePsi ρ x y|≤R := (tree_psi_range ρ x y hρ hu ha).trans hr.2
  change treeClip (-R) R (ρ*(x+ρ*y)*(1/max (1-R^2) (1+ρ*(x*y))))=_
  rw [max_eq_right hden]
  rw [show ρ*(x+ρ*y)*(1/(1+ρ*(x*y)))=treePsi ρ x y by unfold treePsi binaryCombine; ring]
  exact tree_clip_inside _ _ _ (abs_le.mp hval)

def tree_arith_logit {A : Type} (R : ℝ) (hR : 0≤R ∧ R<1)
    (s : Bool) (u : TreeArithmetic A) : TreeArithmetic A :=
  .log (.add (.const 1) (.mul (.const (bitSign s)) u))
    (1-R) (by linarith [hR.2])

theorem tree_arith_logit_exact {A : Type} (v : A→ℝ)
    (R : ℝ) (hR : 0≤R ∧ R<1) (s : Bool) (u : TreeArithmetic A)
    (hu : |u.eval v|≤R) :
    (tree_arith_logit R hR s u).eval v=Real.log (1+bitSign s*u.eval v) := by
  change Real.log (max (1-R) (1+bitSign s*u.eval v))=_
  congr 1
  apply max_eq_right
  cases s <;> simp [bitSign] <;> linarith [(abs_le.mp hu).1,(abs_le.mp hu).2]

def tree_arith_up {A : Type} (R : ℝ) (hR : 0≤R ∧ R<1)
    (r : TreeArithmetic A) :
    LearnedTree→(List Bool→TreeArithmetic A)→TreeArithmetic A
  | .leaf,o=>o []
  | .fork l t,o=>tree_arith_phi R hR r
      (tree_arith_up R hR r l (fun p=>o (false::p)))
      (tree_arith_up R hR r t (fun p=>o (true::p)))

theorem tree_arith_up_exact {A : Type} {m : ℕ} (v : A→ℝ)
    (R : ℝ) (hR : 0≤R ∧ R<1) (r : TreeArithmetic A)
    (hr : 0≤r.eval v ∧ r.eval v≤R) (t : LearnedTree)
    (o : List Bool→TreeArithmetic A) (obs : List Bool→Option (LearnedToken m))
    (ho : ∀ p,(o p).eval v=learnedObservedSign (obs p)) :
    (tree_arith_up R hR r t o).eval v=learnedUp (r.eval v) t obs := by
  induction t generalizing o obs with
  | leaf=>exact ho []
  | fork l t ihl ihr=>
    have Hρ : 0≤r.eval v ∧ r.eval v<1:=⟨hr.1,hr.2.trans_lt hR.2⟩
    have HL:=ihl (fun p=>o (false::p)) (fun p=>obs (false::p)) (fun p=>ho _)
    have HT:=ihr (fun p=>o (true::p)) (fun p=>obs (true::p)) (fun p=>ho _)
    rw [tree_arith_up,learnedUp,tree_arith_phi_exact v R hR r _ _ hr
      (by rw [HL];exact learned_up_range l _ Hρ _)
      (by rw [HT];exact learned_up_range t _ Hρ _),HL,HT]

def tree_arith_down {A : Type} (R : ℝ) (hR : 0≤R ∧ R<1)
    (r : TreeArithmetic A) :
    LearnedTree→(List Bool→TreeArithmetic A)→List Bool→TreeArithmetic A→TreeArithmetic A
  | .leaf,_,_,u=>u
  | .fork l t,o,false::p,u=>tree_arith_down R hR r l (fun q=>o (false::q)) p
      (tree_arith_psi R hR r u (tree_arith_up R hR r t (fun q=>o (true::q))))
  | .fork l t,o,true::p,u=>tree_arith_down R hR r t (fun q=>o (true::q)) p
      (tree_arith_psi R hR r u (tree_arith_up R hR r l (fun q=>o (false::q))))
  | .fork _ _,_,[],u=>u

theorem tree_arith_down_exact {A : Type} {m : ℕ} (v : A→ℝ)
    (R : ℝ) (hR : 0≤R ∧ R<1) (r : TreeArithmetic A)
    (hr : 0≤r.eval v ∧ r.eval v≤R) (t : LearnedTree)
    (o : List Bool→TreeArithmetic A) (obs : List Bool→Option (LearnedToken m))
    (ho : ∀ p,(o p).eval v=learnedObservedSign (obs p))
    (p : List Bool) (u : TreeArithmetic A) (hu : |u.eval v|≤r.eval v) :
    (tree_arith_down R hR r t o p u).eval v=learnedDown (r.eval v) t obs p (u.eval v) := by
  have Hρ : 0≤r.eval v ∧ r.eval v<1:=⟨hr.1,hr.2.trans_lt hR.2⟩
  induction t generalizing o obs p u with
  | leaf=>rfl
  | fork l t ihl ihr=>
    cases p with
    | nil=>rfl
    | cons s p=>
      cases s
      · have H:=tree_arith_up_exact v R hR r hr t (fun q=>o (true::q)) (fun q=>obs (true::q)) (fun q=>ho _)
        have Ha:=learned_up_range t _ Hρ (fun q=>obs (true::q))
        have HP:=tree_arith_psi_exact v R hR r u _ hr hu (by rw [H];exact Ha)
        rw [H] at HP
        rw [tree_arith_down,learnedDown,ihl _ _ (fun q=>ho _) _ _
          (by rw [HP];exact tree_psi_range _ _ _ Hρ hu Ha),HP]
      · have H:=tree_arith_up_exact v R hR r hr l (fun q=>o (false::q)) (fun q=>obs (false::q)) (fun q=>ho _)
        have Ha:=learned_up_range l _ Hρ (fun q=>obs (false::q))
        have HP:=tree_arith_psi_exact v R hR r u _ hr hu (by rw [H];exact Ha)
        rw [H] at HP
        rw [tree_arith_down,learnedDown,ihr _ _ (fun q=>ho _) _ _
          (by rw [HP];exact tree_psi_range _ _ _ Hρ hu Ha),HP]

end

end LTIntRelease.LTInt.P05

