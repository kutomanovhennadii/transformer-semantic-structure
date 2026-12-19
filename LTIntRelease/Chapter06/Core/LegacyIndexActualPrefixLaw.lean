/- Formation and reuse of semantic structures. -/
/- Formation and reuse of semantic structures. -/
/- Formation and reuse of semantic structures. -/
/- Formation and reuse of semantic structures.
Auxiliary declarations required by the selected proofs and their elaboration context. -/
import LTIntRelease.Chapter06.Core.LegacyIndexPrefixBalance

namespace LTIntRelease.LTInt.P05

open Finset LTIntRelease.LTInt.P01 LTIntRelease.LTInt.P01R

open scoped BigOperators

noncomputable section

variable {n : ℕ}

def indexPrefixAt (i : ℕ) (w : IndexLawWorld n) :
    Fin (i+1)→IndexFullToken n :=
  fun j=>indexFullStream w.1 w.2.1 w.2.2.1 w.2.2.2 j.val

def indexNextAt (i : ℕ) (w : IndexLawWorld n) : IndexFullToken n :=
  indexFullStream w.1 w.2.1 w.2.2.1 w.2.2.2 (i+1)

def indexEarlyPrefix (i : ℕ) (x : IndexEarlyWorld n) :
    Fin (i+1)→IndexFullToken n :=
  indexPrefixAt i (x.1,x.2.1,x.2.2,false)

def indexEarlyNext (i : ℕ) (x : IndexEarlyWorld n) : IndexFullToken n :=
  indexNextAt i (x.1,x.2.1,x.2.2,false)

def indexActualLaw (i : ℕ) (w : IndexLawWorld n) (t : IndexFullToken n) : ℝ :=
  prb (indexWorldMass n) (fun z=>(indexPrefixAt i z,indexNextAt i z))
    (indexPrefixAt i w,t)/prb (indexWorldMass n) (indexPrefixAt i) (indexPrefixAt i w)

theorem index_actual_prefix_positive (hn : 0<n) (i : ℕ) (w : IndexLawWorld n) :
    0<prb (indexWorldMass n) (indexPrefixAt i) (indexPrefixAt i w) := by
  classical
  have hm : 0< indexWorldMass n w := by
    unfold indexWorldMass indexJointLaw
    have hd : 0<(Fintype.card (IndexBits n):ℝ)*(n:ℝ)^2 := by
      have hc : 0<Fintype.card (IndexBits n) := Fintype.card_pos
      have hc' : 0<(Fintype.card (IndexBits n):ℝ) := by exact_mod_cast hc
      have hn' : 0<(n:ℝ) := by exact_mod_cast hn
      positivity
    exact div_pos (index_bit_kernel_positive _ _) hd
  apply hm.trans_le
  unfold prb
  exact Finset.single_le_sum (fun z _=>index_world_nonnegative z) (Finset.mem_filter.mpr ⟨mem_univ w,rfl⟩)

theorem index_early_prefix_positive (hn : 0<n) (i : ℕ) (x : IndexEarlyWorld n) :
    0<prb (indexEarlyMass n) (indexEarlyPrefix i) (indexEarlyPrefix i x) := by
  classical
  apply (index_early_mass_positive n hn x).trans_le
  unfold prb
  exact Finset.single_le_sum
    (fun z _=>(index_early_mass_positive n hn z).le) (Finset.mem_filter.mpr ⟨mem_univ x,rfl⟩)

-- The last future name does not occur at any earlier observed position.

theorem index_prefix_early_projection (i : ℕ) (hi : i≤ indexFinalReadPos n)
    (w : IndexLawWorld n) :
    indexPrefixAt i w=indexEarlyPrefix i (indexEarlyData w) := by
  funext j
  apply natural_index_no_future_answer
  change j.val∈(naturalIndexLayout n).mask
  simp [naturalIndexLayout]
  omega

theorem index_next_early_projection (i : ℕ) (hi : i< indexFinalReadPos n)
    (w : IndexLawWorld n) :
    indexNextAt i w=indexEarlyNext i (indexEarlyData w) := by
  apply natural_index_no_future_answer
  simp [naturalIndexLayout]
  omega

theorem index_actual_early_conditional (i : ℕ) (hi : i< indexFinalReadPos n)
    (w : IndexLawWorld n) (t : IndexFullToken n) :
    indexActualLaw i w t=
      prb (indexEarlyMass n)
        (fun x=>(indexEarlyPrefix i x,indexEarlyNext i x))
        (indexEarlyPrefix i (indexEarlyData w),t)/
      prb (indexEarlyMass n) (indexEarlyPrefix i)
        (indexEarlyPrefix i (indexEarlyData w)) := by
  classical
  unfold indexActualLaw
  simp_rw [index_prefix_early_projection i hi.le,index_next_early_projection i hi]
  rw [funext (index_prefix_early_projection i hi.le),
    index_early_pushforward (fun x : IndexEarlyWorld n=>(indexEarlyPrefix i x,indexEarlyNext i x)),
    index_early_pushforward (indexEarlyPrefix i)]

-- Exact prediction-time token formula (position i+1, not i).

theorem index_next_table_row (B : IndexBits n) (u v : Fin n) (b : Bool)
    (i : ℕ) (hi : i<15*(n*n)) :
    indexFullStream B u v b (i+1)=
      let a := addressEnumeration n ⟨i/15,by omega⟩
      .lex (indexRowToken a.1 a.2 (B a.1 a.2) (i%15)) := by
  unfold indexFullStream
  rw [if_neg (by omega : i+1≠0)]
  have h : i+1-1=i := by omega
  simp only [h]
  rw [dif_pos (by omega : i<(n*n)*15)]
  rfl

theorem index_next_request_row (B : IndexBits n) (u v : Fin n) (b : Bool)
    (i : ℕ) (h0 : 15*(n*n)≤ i) (h1 : i<15*(n*n)+14) :
    indexFullStream B u v b (i+1)=
      .lex (indexRowToken u v b (i-15*(n*n))) := by
  unfold indexFullStream
  rw [if_neg (by omega : i+1≠0)]
  have h : i+1-1=i := by omega
  simp only [h]
  rw [dif_neg (by omega : ¬i<(n*n)*15),if_pos (by omega : i<(n*n)*15+14)]
  rw [Nat.mul_comm 15]

theorem index_next_end (B : IndexBits n) (u v : Fin n) (b : Bool)
    (i : ℕ) (hi : 15*(n*n)+14≤ i) :
    indexFullStream B u v b (i+1)=.eos := by
  unfold indexFullStream
  rw [if_neg (by omega : i+1≠0)]
  have h : i+1-1=i := by omega
  simp only [h]
  rw [dif_neg (by omega : ¬i<(n*n)*15),if_neg (by omega : ¬i<(n*n)*15+14)]

theorem index_row_bit_independent (u v : Fin n) (b b' : Bool)
    (c : ℕ) (hc : c≠13) :
    indexRowToken u v b c=indexRowToken u v b' c := by
  by_cases h : c<15
  · interval_cases c <;> simp_all [indexRowToken]
  · have hc' : c≥15 := by omega
    unfold indexRowToken
    split <;> simp_all <;> omega

theorem index_row_roleA_independent (u u' v : Fin n) (b : Bool)
    (c : ℕ) (hc : c≠6) :
    indexRowToken u v b c=indexRowToken u' v b c := by
  by_cases h : c<15
  · interval_cases c <;> simp_all [indexRowToken]
  · unfold indexRowToken
    split <;> simp_all <;> omega

theorem index_row_roleB_independent (u v v' : Fin n) (b : Bool)
    (c : ℕ) (hc : c≠4) :
    indexRowToken u v b c=indexRowToken u v' b c := by
  by_cases h : c<15
  · interval_cases c <;> simp_all [indexRowToken]
  · unfold indexRowToken
    split <;> simp_all <;> omega

-- A table-bit prediction at i=15*r+13 has not seen this cell's bit.
-- A bijection may alter that bit without altering the actual prefix.

theorem index_table_swap_prefix (r : Fin (n*n)) (a b : Bool)
    (x : IndexEarlyWorld n) :
    indexEarlyPrefix (15*r.val+13)
      (indexEarlyTableSwap n (addressEnumeration n r).1 (addressEnumeration n r).2 a b x)=
    indexEarlyPrefix (15*r.val+13) x := by
  funext j
  rcases x with ⟨B,u,v⟩
  change indexFullStream (indexTableSwap n _ _ a b B) u v false j.val=
    indexFullStream B u v false j.val
  by_cases hj : j.val=0
  · simp [indexFullStream,hj]
  · let i := j.val-1
    have he : j.val=i+1 := by dsimp [i]; omega
    have hi : i<15*(n*n) := by
      have hr := r.isLt
      have hj' := j.isLt
      dsimp [i]
      omega
    rw [he,index_next_table_row _ _ _ _ _ hi,index_next_table_row _ _ _ _ _ hi]
    dsimp only
    let r' : Fin (n*n) := ⟨i/15,by omega⟩
    let p := addressEnumeration n r'
    let q := addressEnumeration n r
    change IndexFullToken.lex (indexRowToken p.1 p.2
      (indexTableSwap n q.1 q.2 a b B p.1 p.2) (i%15))=
      .lex (indexRowToken p.1 p.2 (B p.1 p.2) (i%15))
    by_cases hp : p=q
    · have hrr : r'=r := (addressEnumeration n).injective hp
      have hd : i/15=r.val := congrArg Fin.val hrr
      have hm : i%15≠13 := by
        have hj' := j.isLt
        dsimp [i] at *
        omega
      exact congrArg IndexFullToken.lex (index_row_bit_independent _ _ _ _ _ hm)
    · rw [index_table_swap_other n q.1 q.2 p.1 p.2 a b B hp]

theorem index_roleA_swap_prefix (a b : Fin n) (x : IndexEarlyWorld n) :
    indexEarlyPrefix (15*(n*n)+6) (indexEarlyRoleASwap n a b x)=
      indexEarlyPrefix (15*(n*n)+6) x := by
  funext j
  rcases x with ⟨B,u,v⟩
  change indexFullStream B (Equiv.swap a b u) v false j.val=
    indexFullStream B u v false j.val
  by_cases hj : j.val=0
  · simp [indexFullStream,hj]
  · let i := j.val-1
    have he : j.val=i+1 := by dsimp [i]; omega
    rw [he]
    by_cases hi : i<15*(n*n)
    · rw [index_next_table_row _ _ _ _ _ hi,index_next_table_row _ _ _ _ _ hi]
    · have h0 : 15*(n*n)≤ i := by omega
      have h1 : i<15*(n*n)+14 := by
        have hj' := j.isLt
        dsimp [i]
        omega
      rw [index_next_request_row _ _ _ _ _ h0 h1,
        index_next_request_row _ _ _ _ _ h0 h1]
      apply congrArg IndexFullToken.lex
      apply index_row_roleA_independent
      have hj' := j.isLt
      dsimp [i]
      omega

theorem index_roleB_swap_prefix (a b : Fin n) (x : IndexEarlyWorld n) :
    indexEarlyPrefix (15*(n*n)+4) (indexEarlyRoleBSwap n a b x)=
      indexEarlyPrefix (15*(n*n)+4) x := by
  funext j
  rcases x with ⟨B,u,v⟩
  change indexFullStream B u (Equiv.swap a b v) false j.val=
    indexFullStream B u v false j.val
  by_cases hj : j.val=0
  · simp [indexFullStream,hj]
  · let i := j.val-1
    have he : j.val=i+1 := by dsimp [i]; omega
    rw [he]
    by_cases hi : i<15*(n*n)
    · rw [index_next_table_row _ _ _ _ _ hi,index_next_table_row _ _ _ _ _ hi]
    · have h0 : 15*(n*n)≤ i := by omega
      have h1 : i<15*(n*n)+14 := by
        have hj' := j.isLt
        dsimp [i]
        omega
      rw [index_next_request_row _ _ _ _ _ h0 h1,
        index_next_request_row _ _ _ _ _ h0 h1]
      apply congrArg IndexFullToken.lex
      apply index_row_roleB_independent
      have hj' := j.isLt
      dsimp [i]
      omega

def indexBitEmission (n : ℕ) : Bool↪IndexFullToken n :=
  ⟨fun b=>.lex (.name (.y b)),by intro a b h; simpa using h⟩

def indexRoleAEmission (n : ℕ) : Fin n↪IndexFullToken n :=
  ⟨fun u=>.lex (.name (.a u)),by intro a b h; simpa using h⟩

def indexRoleBEmission (n : ℕ) : Fin n↪IndexFullToken n :=
  ⟨fun v=>.lex (.base (.inr v)),by intro a b h; simpa using h⟩

theorem index_early_table_next (r : Fin (n*n)) (x : IndexEarlyWorld n) :
    indexEarlyNext (15*r.val+13) x=
      indexBitEmission n (x.1 (addressEnumeration n r).1 (addressEnumeration n r).2) := by
  unfold indexEarlyNext indexNextAt
  rw [index_next_table_row _ _ _ _ _ (by have h:=r.isLt; omega)]
  have hd : (15*r.val+13)/15=r.val := by omega
  have hm : (15*r.val+13)%15=13 := by omega
  simp [hd,hm,indexRowToken,indexBitEmission]

theorem index_early_roleA_next (x : IndexEarlyWorld n) :
    indexEarlyNext (15*(n*n)+6) x=indexRoleAEmission n x.2.1 := by
  unfold indexEarlyNext indexNextAt
  rw [index_next_request_row _ _ _ _ _ (by omega) (by omega)]
  simp [indexRowToken,indexRoleAEmission]

theorem index_early_roleB_next (x : IndexEarlyWorld n) :
    indexEarlyNext (15*(n*n)+4) x=indexRoleBEmission n x.2.2 := by
  unfold indexEarlyNext indexNextAt
  rw [index_next_request_row _ _ _ _ _ (by omega) (by omega)]
  simp [indexRowToken,indexRoleBEmission]

theorem index_actual_table_conditional (hn : 0<n) (r : Fin (n*n))
    (w : IndexLawWorld n) (t : IndexFullToken n) :
    indexActualLaw (15*r.val+13) w t=categoryLaw (indexCategory n 2) t := by
  classical
  let i := 15*r.val+13
  let P := indexEarlyPrefix (n:=n) i
  let Q := fun x:IndexEarlyWorld n=>x.1 (addressEnumeration n r).1 (addressEnumeration n r).2
  let h := P (indexEarlyData w)
  have hi : i< indexFinalReadPos n := by
    have hr := r.isLt
    dsimp [i,indexFinalReadPos]
    omega
  rw [index_actual_early_conditional _ hi]
  change prb (indexEarlyMass n) (fun x=>(P x,indexEarlyNext i x)) (h,t)/
    prb (indexEarlyMass n) P h=_
  simp_rw [show ∀ x,indexEarlyNext i x=indexBitEmission n (Q x) from index_early_table_next r]
  have hc (c : Bool) := index_balanced_conditional (indexEarlyMass n) P Q h
    (index_early_prefix_positive hn i (indexEarlyData w))
    (fun a b=>⟨indexEarlyTableSwap n (addressEnumeration n r).1
      (addressEnumeration n r).2 a b,by intro x; rfl,index_table_swap_prefix r a b,
      fun x=>index_table_swap_target _ _ _ _ _ x.1⟩) c
  have H := index_conditional_injective_emission (indexEarlyMass n) P Q
    (indexBitEmission n) h hc t
  simpa [indexCategory,indexBitEmission] using H

theorem index_actual_roleA_conditional (hn : 0<n) (w : IndexLawWorld n)
    (t : IndexFullToken n) :
    indexActualLaw (15*(n*n)+6) w t=categoryLaw (indexCategory n 0) t := by
  classical
  let i := 15*(n*n)+6
  let P := indexEarlyPrefix (n:=n) i
  let Q := fun x:IndexEarlyWorld n=>x.2.1
  let h := P (indexEarlyData w)
  have hi : i< indexFinalReadPos n := by simp [i,indexFinalReadPos]; omega
  rw [index_actual_early_conditional _ hi]
  change prb (indexEarlyMass n) (fun x=>(P x,indexEarlyNext i x)) (h,t)/
    prb (indexEarlyMass n) P h=_
  simp_rw [show ∀ x,indexEarlyNext i x=indexRoleAEmission n (Q x) from index_early_roleA_next]
  letI : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  have hc (c : Fin n) := index_balanced_conditional (indexEarlyMass n) P Q h
    (index_early_prefix_positive hn i (indexEarlyData w))
    (fun a b=>⟨indexEarlyRoleASwap n a b,by intro x; rfl,index_roleA_swap_prefix a b,
      fun x=>rfl⟩) c
  simpa [indexCategory,indexRoleAEmission] using
    index_conditional_injective_emission (indexEarlyMass n) P Q (indexRoleAEmission n) h hc t

theorem index_actual_roleB_conditional (hn : 0<n) (w : IndexLawWorld n)
    (t : IndexFullToken n) :
    indexActualLaw (15*(n*n)+4) w t=categoryLaw (indexCategory n 1) t := by
  classical
  let i := 15*(n*n)+4
  let P := indexEarlyPrefix (n:=n) i
  let Q := fun x:IndexEarlyWorld n=>x.2.2
  let h := P (indexEarlyData w)
  have hi : i< indexFinalReadPos n := by simp [i,indexFinalReadPos]; omega
  rw [index_actual_early_conditional _ hi]
  change prb (indexEarlyMass n) (fun x=>(P x,indexEarlyNext i x)) (h,t)/
    prb (indexEarlyMass n) P h=_
  simp_rw [show ∀ x,indexEarlyNext i x=indexRoleBEmission n (Q x) from index_early_roleB_next]
  letI : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  have hc (c : Fin n) := index_balanced_conditional (indexEarlyMass n) P Q h
    (index_early_prefix_positive hn i (indexEarlyData w))
    (fun a b=>⟨indexEarlyRoleBSwap n a b,by intro x; rfl,index_roleB_swap_prefix a b,
      fun x=>rfl⟩) c
  simpa [indexCategory,indexRoleBEmission] using
    index_conditional_injective_emission (indexEarlyMass n) P Q (indexRoleBEmission n) h hc t

end

end LTIntRelease.LTInt.P05

