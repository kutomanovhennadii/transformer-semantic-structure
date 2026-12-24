/- Formation and reuse of semantic structures.
In the paper: Appendix G.5.
Related paper statements: Definition 838. -/
import LTIntRelease.Chapter06.Core.LegacyIndexSchedule

import LTIntRelease.Chapter02.Revised.Demand

namespace LTIntRelease.LTInt.P05

open Finset LTIntRelease.LTInt.P01 LTIntRelease.LTInt.P01R

open scoped BigOperators

noncomputable section

abbrev IndexNT (n D : ℕ) := NT (IndexObj n) (IndexBase n) 3 3 D

abbrev indexB2 (n D : ℕ) (hD : 1≤D) :
    IndexNT n D→List (Sym (IndexObj n) (IndexBase n) 3 3 D)→Prop :=
  Rule (.inl ()) (.y false) (.y true) (by decide) hD

section Syntax

variable {n D : ℕ} (hD : 1≤D)

theorem index_name_derived (a : IndexObj n) :
    Derives (indexB2 n D hD) (.name a) [.name a] :=
  Derives.rule (Rule.nameCanon a) (DerivesSeq.terminal DerivesSeq.nil)

theorem index_base_derived (b : IndexBase n) :
    Derives (indexB2 n D hD) (.base b) [.base b] :=
  Derives.rule (Rule.base b) (DerivesSeq.terminal DerivesSeq.nil)

theorem index_named_np_derived (a : IndexObj n) :
    Derives (indexB2 n D hD) (.np (namedObj a)) [.name a] := by
  refine Derives.rule (Rule.npName a) ?_
  simpa using DerivesSeq.nonterminal (index_name_derived hD a) DerivesSeq.nil

theorem index_base_rel_derived (b : IndexBase n) :
    Derives (indexB2 n D hD) (.rel (.base b)) [.base b] := by
  refine Derives.rule (Rule.relBase b) ?_
  simpa using DerivesSeq.nonterminal (index_base_derived hD b) DerivesSeq.nil

theorem index_np_derived (u v : Fin n) :
    Derives (indexB2 n D hD) (.np (indexDescription u v))
      [.successors,.po,.base (.inr v),.ot,.name (.a u)] := by
  refine Derives.rule (Rule.npNext (.inr v) (namedObj (.a u))
    (indexDescription u v) (index_description_append u v)) ?_
  exact DerivesSeq.terminal (DerivesSeq.terminal
    (DerivesSeq.nonterminal (index_base_derived hD (.inr v))
      (DerivesSeq.terminal
        (DerivesSeq.nonterminal (index_named_np_derived hD (.a u)) DerivesSeq.nil))))

theorem index_prop_derived (u v : Fin n) (b : Bool) :
    Derives (indexB2 n D hD) (.prop (indexAtom u v b)) (indexPropList u v b) := by
  rw [index_prop_tokens]
  refine Derives.rule (Rule.propDirect (indexDescription u v)
    (namedObj (.y b)) (.base (.inl ()))) ?_
  exact DerivesSeq.terminal (DerivesSeq.terminal
    (DerivesSeq.nonterminal (index_np_derived hD u v)
      (DerivesSeq.terminal (DerivesSeq.terminal
        (DerivesSeq.nonterminal (index_base_rel_derived hD (.inl ()))
          (DerivesSeq.terminal (DerivesSeq.terminal (DerivesSeq.terminal
            (DerivesSeq.nonterminal (index_named_np_derived hD (.y b))
              DerivesSeq.nil)))))))))

-- Repeated atoms are legal; only the union cardinality is bounded.

theorem index_conjunction_derived
    (ps : List (Atom (IndexObj n) (IndexBase n) 3 3))
    (hne : ps≠[]) (hlen : ps.length≤D)
    (hp : ∀ p∈ps,Derives (indexB2 n D hD) (.prop p) (canonProp p)) :
    ∃ z : Conj (IndexObj n) (IndexBase n) 3 3 D,
      z.val.card≤ps.length ∧
      (∀ p,p∈z.val↔p∈ps) ∧
      Derives (indexB2 n D hD) (.conj z) (canonConjList ps) := by
  classical
  induction ps with
  | nil => exact (hne rfl).elim
  | cons a ps ih =>
    have ha := hp a (List.mem_cons_self)
    let one := singletonConj hD a
    have hone : Derives (indexB2 n D hD) (.conj one) (canonProp a) := by
      refine Derives.rule (Rule.conjOne a) ?_
      simpa using DerivesSeq.nonterminal ha DerivesSeq.nil
    by_cases he : ps=[]
    · subst ps
      refine ⟨one,by simp [one,singletonConj],?_,?_⟩
      · intro p
        simp [one,singletonConj]
      · simpa [canonConjList] using hone
    · have htlen : ps.length≤D := by simp at hlen; omega
      obtain ⟨tail,hcard,hmem,hder⟩ := ih he htlen
        (fun p hp'=>hp p (List.mem_cons_of_mem a hp'))
      have hbound : (one.val∪tail.val).card≤(a::ps).length := by
        apply (Finset.card_union_le _ _).trans
        have h1 : one.val.card=1 := by simp [one,singletonConj]
        simp only [h1,List.length_cons]
        omega
      let out : Conj (IndexObj n) (IndexBase n) 3 3 D :=
        ⟨one.val∪tail.val,⟨by
          exact ⟨a,Finset.mem_union_left _ (by simp [one,singletonConj])⟩,
          hbound.trans hlen⟩⟩
      have hj : joinConj one tail=some out := by
        unfold joinConj
        rw [dif_pos (hbound.trans hlen)]
      refine ⟨out,hbound,?_,?_⟩
      · intro p
        simp [out,one,singletonConj,hmem]
      · have hseq : DerivesSeq (indexB2 n D hD)
          [.inr (.conj one),.inl .andWord,.inr (.conj tail)]
          (canonProp a++(.andWord::canonConjList ps)) := by
          exact DerivesSeq.nonterminal hone (DerivesSeq.terminal
            (by simpa only [List.append_nil] using DerivesSeq.nonterminal hder DerivesSeq.nil))
        have hd : Derives (indexB2 n D hD) (.conj out)
            (canonProp a++(.andWord::canonConjList ps)) :=
          Derives.rule (Rule.conjMore one tail out hj) hseq
        simpa [canonConjList,List.isEmpty_iff,he] using hd

theorem index_atoms_length (B : IndexBits n) (u v : Fin n) (b : Bool) :
    (indexAtoms B u v b).length=n*n+1 := by
  simp [indexAtoms]

/- Paper: Definition 838 "Language of the Table" (Appendix G.5). -/
theorem index_full_B2_segment (B : IndexBits n) (u v : Fin n) (b : Bool)
    (hD' : n*n+1≤D) (cap : ℕ) (hcap : 15*(n*n)+14≤cap) :
    ∃ z : Conj (IndexObj n) (IndexBase n) 3 3 D,
      Segment (indexB2 n D hD) cap (.conj z)
        (canonConjList (indexAtoms B u v b)) := by
  have hlen := index_atoms_length B u v b
  have hne : indexAtoms B u v b≠[] := by
    intro h
    rw [h] at hlen
    simp at hlen
  have hp (p : Atom (IndexObj n) (IndexBase n) 3 3)
      (hp : p∈indexAtoms B u v b) :
      Derives (indexB2 n D hD) (.prop p) (canonProp p) := by
    unfold indexAtoms at hp
    rcases List.mem_append.mp hp with h|h
    · obtain ⟨r,hr⟩ := List.mem_ofFn.mp h
      rw [← hr]
      exact index_prop_derived hD _ _ _
    · have he : p=indexAtom u v b := by simpa using h
      subst p
      exact index_prop_derived hD u v b
  obtain ⟨z,_,_,hd⟩ := index_conjunction_derived hD
    (indexAtoms B u v b) hne (by simpa [hlen] using hD') hp
  refine ⟨z,?_,hd⟩
  rw [index_complete_lexical_length]
  exact hcap

end Syntax

section PrefixLaw

variable {n : ℕ}

abbrev IndexLawWorld (n : ℕ) := IndexBits n × Fin n × Fin n × Bool

def indexWorldMass (n : ℕ) (w : IndexLawWorld n) : ℝ :=
  indexJointLaw n w.1 w.2.1 w.2.2.1 w.2.2.2

def indexReachedPrefix (w : IndexLawWorld n) :
    Fin (indexFinalReadPos n+1)→IndexFullToken n :=
  fun i=>indexFullStream w.1 w.2.1 w.2.2.1 w.2.2.2 i.val

def indexVisibleData (w : IndexLawWorld n) : IndexBits n×Fin n×Fin n :=
  (w.1,w.2.1,w.2.2.1)

theorem index_prefix_fiber_iff (w w' : IndexLawWorld n) :
    indexReachedPrefix w=indexReachedPrefix w'↔indexVisibleData w=indexVisibleData w' := by
  constructor
  · intro h
    have H := natural_index_prefix_injective w.1 w'.1 w.2.1 w.2.2.1
      w'.2.1 w'.2.2.1 w.2.2.2 w'.2.2.2
      (fun i hi=>congrFun h ⟨i,by simpa [naturalIndexLayout] using hi⟩)
    simpa [indexVisibleData,Prod.mk.injEq] using H
  · intro h
    rcases w with ⟨B,u,v,b⟩
    rcases w' with ⟨C,u',v',b'⟩
    simp only [indexVisibleData,Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl⟩
    funext i
    exact natural_index_no_future_answer B u v b b' i.val
      (by simpa [naturalIndexLayout] using i.isLt)

/- Paper: Definition 838 "Language of the Table" (Appendix G.5). -/
theorem index_world_total (n : ℕ) (hn : 0<n) :
    ∑ w:IndexLawWorld n,indexWorldMass n w=1 := by
  simp only [IndexLawWorld,Fintype.sum_prod_type,indexWorldMass]
  exact index_joint_total n hn

theorem index_world_nonnegative (w : IndexLawWorld n) :
    0≤ indexWorldMass n w := by
  unfold indexWorldMass indexJointLaw
  exact div_nonneg (index_bit_kernel_positive _ _).le (by positivity)

-- Exact final conditional probability on the actually observed prefix.
-- The fiber consists of the two possible future names, not all arrays.

open scoped Classical

/- Paper: Definition 838 "Language of the Table" (Appendix G.5). -/
theorem index_actual_prefix_joint (w : IndexLawWorld n) (b : Bool) :
    prb (indexWorldMass n)
      (fun z:IndexLawWorld n=>(indexReachedPrefix z,z.2.2.2))
      (indexReachedPrefix w,b)=indexJointLaw n w.1 w.2.1 w.2.2.1 b := by
  classical
  have hf : (univ : Finset (IndexLawWorld n)).filter
      (fun z=>(indexReachedPrefix z,z.2.2.2)=(indexReachedPrefix w,b))=
      {(w.1,w.2.1,w.2.2.1,b)} := by
    ext z
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton,
      Prod.mk.injEq,index_prefix_fiber_iff,indexVisibleData]
    rcases z with ⟨Z,i,j,c⟩
    rcases w with ⟨W,u,v,d⟩
    simp [and_assoc,eq_comm]
    <;> tauto
  unfold prb
  rw [hf,Finset.sum_singleton]
  rfl

/- Paper: Definition 838 "Language of the Table" (Appendix G.5). -/
theorem index_actual_prefix_mass (w : IndexLawWorld n) :
    prb (indexWorldMass n) indexReachedPrefix (indexReachedPrefix w)=
      ∑ b:Bool,indexJointLaw n w.1 w.2.1 w.2.2.1 b := by
  classical
  have hf : (univ : Finset (IndexLawWorld n)).filter
      (fun z=>indexReachedPrefix z=indexReachedPrefix w)=
      (univ : Finset Bool).image (fun b=>(w.1,w.2.1,w.2.2.1,b)) := by
    ext z
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_image,
      index_prefix_fiber_iff,indexVisibleData,Prod.mk.injEq]
    rcases z with ⟨Z,i,j,c⟩
    rcases w with ⟨W,u,v,d⟩
    simp [and_assoc,eq_comm]
    <;> tauto
  unfold prb
  rw [hf,Finset.sum_image]
  · rfl
  · intro a ha b hb h
    exact congrArg (fun z:IndexLawWorld n=>z.2.2.2) h

/- Paper: Definition 838 "Language of the Table" (Appendix G.5). -/
theorem index_actual_next_token_law (hn : 0<n) (w : IndexLawWorld n) (b : Bool) :
    prb (indexWorldMass n)
      (fun z:IndexLawWorld n=>(indexReachedPrefix z,z.2.2.2))
      (indexReachedPrefix w,b) /
        prb (indexWorldMass n) indexReachedPrefix (indexReachedPrefix w)=
      indexBitKernel (w.1 w.2.1 w.2.2.1) b := by
  classical
  rw [index_actual_prefix_joint,index_actual_prefix_mass]
  exact index_next_token_conditional n hn w.1 w.2.1 w.2.2.1 b

end PrefixLaw

end

end LTIntRelease.LTInt.P05

