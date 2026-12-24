/- Formation and reuse of semantic structures.
In the paper: Appendix G.5.
Related paper statements: Definition 838. -/
import LTIntRelease.Chapter06.Core.LegacyTwoStageIndex

import Mathlib.Logic.Equiv.Fin.Basic

import Mathlib.Data.List.OfFn

namespace LTIntRelease.LTInt.P05

open Finset LTIntRelease.LTInt.P01

open scoped BigOperators

noncomputable section

def indexPropList {n : ℕ} (u v : Fin n) (b : Bool) : List (IndexToken n) :=
  canonProp (indexAtom u v b)

theorem index_prop_tokens {n : ℕ} (u v : Fin n) (b : Bool) :
    indexPropList u v b=
      [.someWord,.iz,.successors,.po,.base (.inr v),.ot,.name (.a u),
       .linked,.po,.base (.inl ()),.sWord,.someOblique,.iz,.name (.y b)] := by
  rfl

theorem index_prop_length {n : ℕ} (u v : Fin n) (b : Bool) :
    (indexPropList u v b).length=14 := by rw [index_prop_tokens]; rfl

def indexRowToken {n : ℕ} (u v : Fin n) (b : Bool) (col : ℕ) : IndexToken n :=
  match col with
  | 0=>.someWord
  | 1=>.iz
  | 2=>.successors
  | 3=>.po
  | 4=>.base (.inr v)
  | 5=>.ot
  | 6=>.name (.a u)
  | 7=>.linked
  | 8=>.po
  | 9=>.base (.inl ())
  | 10=>.sWord
  | 11=>.someOblique
  | 12=>.iz
  | 13=>.name (.y b)
  | _=>.andWord

theorem index_table_row_ofFn {n : ℕ} (u v : Fin n) (b : Bool) :
    List.ofFn (fun i : Fin 15=>indexRowToken u v b i.val)=
      indexPropList u v b++[.andWord] := by
  rw [index_prop_tokens]
  simp [List.ofFn_succ,indexRowToken]

def addressEnumeration (n : ℕ) : Fin (n*n)≃(Fin n×Fin n) :=
  finProdFinEquiv.symm

def tableAtomAt {n : ℕ} (B : IndexBits n) (r : Fin (n*n)) :
    Atom (IndexObj n) (IndexBase n) 3 3 :=
  let a := addressEnumeration n r
  indexAtom a.1 a.2 (B a.1 a.2)

def indexAtoms {n : ℕ} (B : IndexBits n) (u v : Fin n) (b : Bool) :=
  List.ofFn (tableAtomAt B)++[indexAtom u v b]

def indexTableToken {n : ℕ} (B : IndexBits n) (i : Fin ((n*n)*15)) :
    IndexToken n :=
  let r : Fin (n*n) := ⟨i.val/15,by omega⟩
  let a := addressEnumeration n r
  indexRowToken a.1 a.2 (B a.1 a.2) (i.val%15)

theorem index_table_flatten {n : ℕ} (B : IndexBits n) :
    List.ofFn (indexTableToken B)=
      (List.ofFn (fun r : Fin (n*n)=>canonProp (tableAtomAt B r)++[.andWord])).flatten := by
  rw [List.ofFn_mul]
  congr 1
  apply congrArg List.ofFn
  funext r
  have he : (fun c : Fin 15=>indexTableToken B
      ⟨r.val*15+c.val,by omega⟩)=
      (fun c : Fin 15=>let a := addressEnumeration n r
        indexRowToken a.1 a.2 (B a.1 a.2) c.val) := by
    funext c
    unfold indexTableToken
    have hdiv : (r.val*15+c.val)/15=r.val := by omega
    have hmod : (r.val*15+c.val)%15=c.val := by omega
    simp [hdiv,hmod]
  rw [he]
  exact index_table_row_ofFn _ _ _

-- Repetition is permitted by the grammar rule; semantic
-- conjunction is a finite set but serialization is a list.

theorem canon_conj_append_single {U V : Type*} {J K : ℕ}
    (ps : List (Atom U V J K)) (p : Atom U V J K) :
    canonConjList (ps++[p])=
      (ps.map (fun a=>canonProp a++[.andWord])).flatten++canonProp p := by
  induction ps with
  | nil=>simp [canonConjList]
  | cons a ps ih=>
    have hn : (ps++[p]).isEmpty=false := by simp
    simp [canonConjList,hn,ih,List.append_assoc]

/- Paper: Definition 838 "Language of the Table" (Appendix G.5). -/
theorem index_complete_lexical_schedule {n : ℕ} (B : IndexBits n)
    (u v : Fin n) (b : Bool) :
    canonConjList (indexAtoms B u v b)=
      List.ofFn (indexTableToken B)++indexPropList u v b := by
  rw [indexAtoms,canon_conj_append_single,index_table_flatten,List.map_ofFn]
  rfl

theorem index_complete_lexical_length {n : ℕ} (B : IndexBits n)
    (u v : Fin n) (b : Bool) :
    (canonConjList (indexAtoms B u v b)).length=15*(n*n)+14 := by
  rw [index_complete_lexical_schedule,List.length_append,List.length_ofFn,index_prop_length]
  omega

-- Actual BOS/EOS are separate special symbols. They are not ordinary
-- lexical tokens or aliases. The three content feature readers use
-- zero for these symbols through the lexical projection below.

inductive IndexFullToken (n : ℕ)
  | bos
  | eos
  | lex : IndexToken n→IndexFullToken n

def indexFullStream {n : ℕ} (B : IndexBits n) (u v : Fin n) (b : Bool)
    (i : ℕ) : IndexFullToken n :=
  if i=0 then .bos else
  if h : i-1<(n*n)*15 then .lex (indexTableToken B ⟨i-1,h⟩) else
  if i-1<(n*n)*15+14 then .lex (indexRowToken u v b (i-1-(n*n)*15)) else .eos

def lexicalFeatureView {n : ℕ} : IndexFullToken n→IndexToken n
  | .lex t=>t
  | _=>.andWord

def indexFinalReadPos (n : ℕ) : ℕ := 1+15*(n*n)+12

def indexTablePosition (n : ℕ) : Fin n×Fin n↪ℕ :=
  ⟨fun a=>1+((addressEnumeration n).symm a).val*15+13,by
    intro a b h
    apply (addressEnumeration n).symm.injective
    apply Fin.ext
    dsimp at h
    omega⟩

def naturalIndexLayout (n : ℕ) : IndexReadLayout ℕ n where
  mask := Finset.range (indexFinalReadPos n+1)
  first := 1+15*(n*n)+6
  second := 1+15*(n*n)+4
  table := indexTablePosition n
  first_mem := by simp [indexFinalReadPos]
  second_mem := by simp [indexFinalReadPos]
  table_mem := by
    intro a
    have h := ((addressEnumeration n).symm a).isLt
    simp [indexTablePosition,indexFinalReadPos]
    omega

theorem natural_index_role_tokens {n : ℕ} (B : IndexBits n) (u v : Fin n) (b : Bool) :
    lexicalFeatureView (indexFullStream B u v b (naturalIndexLayout n).first)=.name (.a u) ∧
    lexicalFeatureView (indexFullStream B u v b (naturalIndexLayout n).second)=.base (.inr v) := by
  constructor <;> unfold indexFullStream naturalIndexLayout <;> dsimp only <;>
    rw [if_neg (by omega),dif_neg (by omega),if_pos (by omega)]
  · rw [show 1+15*(n*n)+6-1-n*n*15=6 by omega]
    rfl
  · rw [show 1+15*(n*n)+4-1-n*n*15=4 by omega]
    rfl

theorem natural_index_table_token {n : ℕ} (B : IndexBits n) (u v : Fin n) (b : Bool)
    (a : Fin n×Fin n) :
    lexicalFeatureView (indexFullStream B u v b ((naturalIndexLayout n).table a))=
      .name (.y (B a.1 a.2)) := by
  let r := (addressEnumeration n).symm a
  have hr := r.isLt
  change lexicalFeatureView (indexFullStream B u v b (1+r.val*15+13))=_
  unfold indexFullStream
  rw [if_neg (by omega : 1+r.val*15+13≠0),
    dif_pos (by omega : 1+r.val*15+13-1<(n*n)*15)]
  unfold lexicalFeatureView indexTableToken
  have he : (1+r.val*15+13-1)/15=r.val := by omega
  have hm : (1+r.val*15+13-1)%15=13 := by omega
  simp only [he,hm]
  simp [r,indexRowToken]

-- Final answer b is strictly beyond the read mask.

theorem natural_index_no_future_answer {n : ℕ} (B : IndexBits n)
    (u v : Fin n) (b b' : Bool) (i : ℕ) (hi : i∈(naturalIndexLayout n).mask) :
    indexFullStream B u v b i=indexFullStream B u v b' i := by
  have hpos : i<1+15*(n*n)+13 := by
    simpa [naturalIndexLayout,indexFinalReadPos] using hi
  unfold indexFullStream
  split
  · rfl
  · split
    · rfl
    · split
      · have hc : i-1-(n*n)*15<13 := by omega
        interval_cases h : i-1-(n*n)*15 <;> simp [indexRowToken,h]
      · rfl

-- Reading the ordinary prefix recovers the table and both roles.
-- This gives injectivity on (B,u,v), independent of the future b.

theorem natural_index_prefix_injective {n : ℕ} (B C : IndexBits n)
    (u v u' v' : Fin n) (b b' : Bool)
    (he : ∀ i∈(naturalIndexLayout n).mask,
      indexFullStream B u v b i=indexFullStream C u' v' b' i) :
    B=C ∧ u=u' ∧ v=v' := by
  have ht (a : Fin n×Fin n) :=
    congrArg lexicalFeatureView (he ((naturalIndexLayout n).table a)
      ((naturalIndexLayout n).table_mem a))
  have hb : B=C := by
    funext x y
    have H := ht (x,y)
    rw [natural_index_table_token,natural_index_table_token] at H
    simpa using H
  have h1 := congrArg lexicalFeatureView (he (naturalIndexLayout n).first
    (naturalIndexLayout n).first_mem)
  have h2 := congrArg lexicalFeatureView (he (naturalIndexLayout n).second
    (naturalIndexLayout n).second_mem)
  rw [(natural_index_role_tokens B u v b).1,(natural_index_role_tokens C u' v' b').1] at h1
  rw [(natural_index_role_tokens B u v b).2,(natural_index_role_tokens C u' v' b').2] at h2
  exact ⟨hb,by simpa using h1,by simpa using h2⟩

end

end LTIntRelease.LTInt.P05

