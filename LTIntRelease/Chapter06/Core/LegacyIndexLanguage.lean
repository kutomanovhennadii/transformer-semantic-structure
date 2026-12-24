/- Formation and reuse of semantic structures.
In the paper: Appendix G.5.
Related paper statements: Definition 838. -/
import LTIntRelease.Chapter06.Core.LegacyFixedRole

import LTIntRelease.Chapter02.Core.Grammar

namespace LTIntRelease.LTInt.P05

open Finset LTIntRelease.LTInt.P01

open scoped BigOperators

noncomputable section

inductive IndexObj (n : ℕ)
  | a : Fin n→IndexObj n
  | p : Fin n→Fin n→IndexObj n
  | y : Bool→IndexObj n
  deriving DecidableEq

abbrev IndexBase (n : ℕ) := Unit⊕Fin n

abbrev IndexBits (n : ℕ) := Fin n→Fin n→Bool

def indexBaseRel (B : IndexBits n) (b : IndexBase n)
    (x z : IndexObj n) : Prop :=
  match b with
  | .inl _=>∃ u v,x=IndexObj.p u v ∧ z=IndexObj.y (B u v)
  | .inr v=>∃ u,x=IndexObj.a u ∧ z=IndexObj.p u v

def indexWorld (B : IndexBits n) : World (IndexObj n) (IndexBase n) where
  base := indexBaseRel B
  unknown := relComp (indexBaseRel B (.inl ())) (indexBaseRel B (.inl ()))

theorem index_base_world (B : IndexBits n) :
    BaseWorld (indexWorld B) (.inl ()) 2 := by
  unfold BaseWorld
  refine ⟨Or.inl rfl,?_⟩
  simp [indexWorld,wordDen,relComp_id_right]

def indexDescription (u v : Fin n) : ObjExpr (IndexObj n) (IndexBase n) 3 :=
  (IndexObj.a u,⟨[(Sum.inr v,true)],by simp⟩)

def indexAtom (u v : Fin n) (b : Bool) : Atom (IndexObj n) (IndexBase n) 3 3 :=
  ⟨indexDescription u v,.base (.inl ()),namedObj (.y b)⟩

/- Paper: Definition 838 "Language of the Table" (Appendix G.5). -/
theorem index_description_denotation (B : IndexBits n) (u v : Fin n) :
    denObj (indexWorld B) (indexDescription u v)={IndexObj.p u v} := by
  ext z
  simp [indexDescription,denObj,applyStep,indexWorld,indexBaseRel]

theorem index_description_distinct (B : IndexBits n) (u v u' v' : Fin n) :
    denObj (indexWorld B) (indexDescription u v)=
      denObj (indexWorld B) (indexDescription u' v') ↔ u=u' ∧ v=v' := by
  rw [index_description_denotation,index_description_denotation]
  simp

/- Paper: Definition 838 "Language of the Table" (Appendix G.5). -/
theorem index_atom_truth (B : IndexBits n) (u v : Fin n) (b : Bool) :
    TrueAtom (indexWorld B) (indexAtom u v b) ↔ B u v=b := by
  unfold TrueAtom indexAtom
  rw [index_description_denotation]
  simp [namedObj,denObj,denRel,indexWorld,indexBaseRel,eq_comm]

theorem index_description_append (u v : Fin n) :
    appendObj (namedObj (J:=3) (IndexObj.a u)) (Sum.inr v,true)=
      some (indexDescription u v) := by
  simp [appendObj,namedObj,indexDescription]

-- Exact grammar constructor for the lower description. A full PROP and the
-- conjunction use Rule.propDirect / Rule.conjMore.

theorem index_description_rule (u v : Fin n) (aliasA aliasD : IndexObj n) (D : ℕ)
    (hD : 1≤D) :
    Rule (K:=3) (J:=3) (D:=D) (.inl ()) aliasA aliasD (by decide) hD
      (.np (indexDescription u v))
      [.inl .successors,.inl .po,.inr (.base (.inr v)),.inl .ot,
        .inr (.np (namedObj (.a u)))] := by
  exact Rule.npNext _ _ _ (index_description_append u v)

def indexBitKernel (truth b : Bool) : ℝ := if truth=b then 3/4 else 1/4

theorem index_bit_kernel_mass (b : Bool) :
    ∑ y:Bool,indexBitKernel b y=1 := by
  cases b <;> norm_num [Fintype.sum_bool,indexBitKernel]

theorem index_bit_kernel_positive (truth b : Bool) :
    0< indexBitKernel truth b := by
  unfold indexBitKernel
  split <;> norm_num

theorem index_bit_kernel_true (b : Bool) :
    indexBitKernel b b=3/4 ∧ indexBitKernel b (!b)=1/4 := by
  cases b <;> norm_num [indexBitKernel]

-- Exact independent uniform property table and two address choices.
-- Use a canonical enumerated array only for the external law, not as
-- an internal transformer input. B,u,v are reconstructed from tokens.

def indexJointLaw (n : ℕ) (B : IndexBits n) (u v : Fin n) (b : Bool) : ℝ :=
  indexBitKernel (B u v) b/
    ((Fintype.card (IndexBits n):ℝ)*(n:ℝ)^2)

theorem index_joint_address_mass (n : ℕ) (B : IndexBits n) (u v : Fin n) :
    ∑ b:Bool,indexJointLaw n B u v b=
      1/((Fintype.card (IndexBits n):ℝ)*(n:ℝ)^2) := by
  unfold indexJointLaw
  rw [← Finset.sum_div,index_bit_kernel_mass]

theorem index_joint_table_mass (n : ℕ) (hn : 0<n) (B : IndexBits n) :
    ∑ u:Fin n,∑ v:Fin n,∑ b:Bool,indexJointLaw n B u v b=
      1/(Fintype.card (IndexBits n):ℝ) := by
  simp_rw [index_joint_address_mass]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  have hnR : (n:ℝ)≠0 := by exact_mod_cast hn.ne'
  have hc : (Fintype.card (IndexBits n):ℝ)≠0 := by
    exact_mod_cast Fintype.card_ne_zero
  field_simp [hnR,hc] <;> ring

theorem index_joint_total (n : ℕ) (hn : 0<n) :
    ∑ B:IndexBits n,∑ u:Fin n,∑ v:Fin n,∑ b:Bool,indexJointLaw n B u v b=1 := by
  classical
  simp_rw [index_joint_table_mass n hn]
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  have hc : (Fintype.card (IndexBits n):ℝ)≠0 := by
    exact_mod_cast Fintype.card_ne_zero
  field_simp [hc]

theorem index_table_card (n : ℕ) :
    Fintype.card (IndexBits n)=2^(n*n) := by
  unfold IndexBits
  simp [Fintype.card_fun,pow_mul]

theorem index_next_token_conditional (n : ℕ) (hn : 0<n)
    (B : IndexBits n) (u v : Fin n) (b : Bool) :
    indexJointLaw n B u v b/(∑ c:Bool,indexJointLaw n B u v c)=
      indexBitKernel (B u v) b := by
  rw [index_joint_address_mass]
  unfold indexJointLaw
  have hd : (Fintype.card (IndexBits n):ℝ)*(n:ℝ)^2≠0 := by
    have hnR : (n:ℝ)≠0 := by exact_mod_cast hn.ne'
    have hc : (Fintype.card (IndexBits n):ℝ)≠0 := by
      exact_mod_cast Fintype.card_ne_zero
    exact mul_ne_zero hc (pow_ne_zero _ hnR)
  field_simp [hd]

end

end LTIntRelease.LTInt.P05

