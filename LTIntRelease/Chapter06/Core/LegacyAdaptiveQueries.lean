/- Formation and reuse of semantic structures.
In the paper: Appendix G.5.
Related paper statements: Proposition 842. -/
import LTIntRelease.Chapter06.Core.LegacyIndex

import Mathlib.Data.Quot

namespace LTIntRelease.LTInt.P05

open Finset LTIntRelease.LTInt.P01R

open scoped BigOperators

noncomputable section

section Queries

variable {Ω C X Q R : Type*} [Fintype Ω] [Fintype C] [DecidableEq C]
  [Fintype X] [Fintype R] [DecidableEq R]

-- Only actual queries q(t,x) are represented. Distinct x may have the
-- same query or different queries with identical possible responses.

def adaptiveQuerySetoid (T : Ω→C) (q : C→X→Q) (read : Ω→Q→R) (t : C) :
    Setoid X where
  r := fun x y=>∀ w,T w=t→ read w (q t x)=read w (q t y)
  iseqv := ⟨fun x w _=>rfl,fun h w hw=>(h w hw).symm,
    fun h1 h2 w hw=>(h1 w hw).trans (h2 w hw)⟩

def adaptiveQueryCount (T : Ω→C) (q : C→X→Q) (read : Ω→Q→R) (t : C) : ℕ :=
  Nat.card (Quotient (adaptiveQuerySetoid T q read t))

theorem actual_query_representative
    (T : Ω→C) (q : C→X→Q) (read : Ω→Q→R)
    (t : C) (w : Ω) (hw : T w=t) (x : X) :
    read w (q t (Quotient.mk (adaptiveQuerySetoid T q read t) x).out)=
      read w (q t x) :=
  (Quotient.mk_out (s:=adaptiveQuerySetoid T q read t) x) w hw

/- Paper: Proposition 842 "How many queries must be distinguished" (Appendix G.5). -/
theorem query_representative_code_recovers
    (T : Ω→C) (q : C→X→Q) (read : Ω→Q→R)
    (t : C) (K : Type*) (code : Quotient (adaptiveQuerySetoid T q read t)→Ω→K)
    (hcode : ∀ k w v,T w=t→T v=t→code k w=code k v→
      read w (q t k.out)=read v (q t k.out))
    (w v : Ω) (hw : T w=t) (hv : T v=t)
    (he : (fun k=>code k w)=(fun k=>code k v)) :
    (fun x=>read w (q (T w) x))=(fun x=>read v (q (T v) x)) := by
  funext x
  rw [hw,hv]
  let k := Quotient.mk (adaptiveQuerySetoid T q read t) x
  calc
    _=read w (q t k.out) := (actual_query_representative T q read t w hw x).symm
    _=read v (q t k.out) := hcode k w v hw hv (congrFun he k)
    _=_ := actual_query_representative T q read t v hv x

theorem adaptive_round_entropy [DecidableEq X]
    (mu : Ω→ℝ) (hmu : ∀ w,0≤ mu w)
    (T : Ω→C) (q : C→X→Q) (read : Ω→Q→R)
    (cap : ℕ) (hcap : 0<cap)
    (code : ∀ t,Quotient (adaptiveQuerySetoid T q read t)→Ω→Fin cap)
    (hcode : ∀ t k w v,T w=t→T v=t→code t k w=code t k v→
      read w (q t k.out)=read v (q t k.out))
    (c : ℝ) (hc : Real.log (cap:ℝ)≤c*Real.log 2) :
    conditionalEnt mu (fun w x=>read w (q (T w) x)) T≤
      ∑ t,prb mu T t*((adaptiveQueryCount T q read t:ℝ)*c*Real.log 2) := by
  classical
  letI (t : C) : Fintype (Quotient (adaptiveQuerySetoid T q read t)) :=
    Fintype.ofFinite _
  letI : Nonempty (Fin cap) := ⟨⟨0,hcap⟩⟩
  let D := fun t=>Quotient (adaptiveQuerySetoid T q read t)→Fin cap
  have hker : ∀ t w v,T w=t→T v=t→
      (fun k=>code t k w)=(fun k=>code t k v)→
      (fun x=>read w (q (T w) x))=(fun x=>read v (q (T v) x)) := by
    intro t w v hw hv he
    exact query_representative_code_recovers T q read t (Fin cap) (code t)
      (hcode t) w v hw hv he
  apply history_entropy_card_bound mu hmu (fun w x=>read w (q (T w) x)) T D
    (fun t w k=>code t k w) hker
  intro t
  dsimp [D]
  rw [Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,Real.log_pow]
  have he : Fintype.card (Quotient (adaptiveQuerySetoid T q read t))=
      adaptiveQueryCount T q read t := by
    unfold adaptiveQueryCount
    rw [Nat.card_eq_fintype_card]
  rw [he]
  have H := mul_le_mul_of_nonneg_left hc
    (show 0≤(adaptiveQueryCount T q read t:ℝ) by positivity)
  nlinarith

-- If q depends only on one role, the quotient cannot have more classes
-- than the number of values of that role.

end Queries

section F1

variable {Ω X Q R : Type*} [Fintype Ω] [Fintype X] [DecidableEq X]
  [Fintype R] [DecidableEq R]

-- Each actual round is the complete table over all address pairs.
-- q_j is computed from precisely the previous actual tables.

/- Paper: Proposition 842 "How many queries must be distinguished" (Appendix G.5). -/
theorem actual_F1 (mu : Ω→ℝ) (hmu : ∀ w,0≤ mu w)
    (h1 : ∑ w,mu w=1) (m J : ℕ) (hm : 0< m)
    (B : ℕ→Ω→Bool)
    (hunif : ∀ b : Fin m→Bool,prb mu (pre B m) b=1/(2:ℝ)^m)
    (S : ℕ→Ω→X→R)
    (q : ∀ j,(Fin j→X→R)→X→Q) (read : ℕ→Ω→Q→R)
    (hS : ∀ j w x,S j w x=read j w (q j (pre S j w) x))
    (cap : ℕ→ℕ) (hcap : ∀ j,0<cap j)
    (c : ℕ→ℝ) (hc : ∀ j,Real.log (cap j:ℝ)≤c j*Real.log 2)
    (code : ∀ j t,Quotient (adaptiveQuerySetoid (pre S j) (q j) (read j) t)→Ω→Fin (cap j))
    (hcode : ∀ j t k w v,pre S j w=t→pre S j v=t→code j t k w=code j t k v→
      read j w (q j t k.out)=read j v (q j t k.out))
    (guess : ℕ→(Fin J→X→R)→Bool) (E : ℝ) (hE : E≤1/2)
    (herr : (∑ i∈range m,prb mu
      (fun w=>decide (B i w≠guess i (pre S J w))) true)/(m:ℝ)≤E) :
    (m:ℝ)*(1-binaryEntropyNats E/Real.log 2)≤
      ∑ j∈range J,c j*∑ t,prb mu (pre S j) t*
        (adaptiveQueryCount (pre S j) (q j) (read j) t:ℝ) := by
  have hl := index_transcript_lower mu hmu h1 m hm B hunif (pre S J) guess E hE herr
  have hupper (j : ℕ) : conditionalEnt mu (S j) (pre S j)≤
      ∑ t,prb mu (pre S j) t*
        ((adaptiveQueryCount (pre S j) (q j) (read j) t:ℝ)*c j*Real.log 2) := by
    have he : S j=(fun w x=>read j w (q j (pre S j w) x)) :=
      funext (fun w=>funext (hS j w))
    rw [he]
    exact adaptive_round_entropy mu hmu (pre S j) (q j) (read j)
      (cap j) (hcap j) (code j) (hcode j) (c j) (hc j)
  have H := Finset.sum_le_sum (fun j (_ : j∈range J)=>hupper j)
  rw [← ent_sequence_chain mu S h1 J] at H
  have hpos : 0<Real.log 2 := Real.log_pos (by norm_num)
  apply hl.trans
  apply (div_le_iff₀ hpos).mpr
  apply H.trans_eq
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro t ht
  ring

-- Numerical excess cannot be hidden by cancellation among rounds.

/- Paper: Proposition 842 "How many queries must be distinguished" (Appendix G.5). -/
theorem adaptive_some_round_above_roles {J : Type*} [Fintype J]
    (c EN : J→ℝ) (n demand : ℝ) (hc : ∀ j,0≤c j)
    (hbound : demand≤∑ j,c j*EN j) (hgap : n*(∑ j,c j)<demand) :
    ∃ j,n<EN j := by
  by_contra hn
  push_neg at hn
  have h := Finset.sum_le_sum (fun j (_ : j∈univ)=>
    mul_le_mul_of_nonneg_left (hn j) (hc j))
  rw [← Finset.sum_mul] at h
  linarith

end F1

end

end LTIntRelease.LTInt.P05

