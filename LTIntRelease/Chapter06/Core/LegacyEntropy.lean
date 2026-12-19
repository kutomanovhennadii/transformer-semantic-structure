/- Formation and reuse of semantic structures. -/
/- Formation and reuse of semantic structures. -/
/- Formation and reuse of semantic structures. -/
/- Formation and reuse of semantic structures.
Auxiliary declarations required by the selected proofs and their elaboration context. -/
import LTIntRelease.Chapter02.Revised.Demand

import LTIntRelease.Chapter05.Core.LadderInformation

import Mathlib.Analysis.Convex.Jensen

namespace LTIntRelease.LTInt.P05

open Finset Set LTIntRelease.LTInt.P01R

open scoped BigOperators

noncomputable section

section Entropy

variable {Ω A B C : Type*} [Fintype Ω]
  [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C] [DecidableEq C]

def conditionalEnt (mu : Ω→ℝ) (X : Ω→A) (Z : Ω→C) : ℝ :=
  ent mu (fun w=>(X w,Z w))-ent mu Z

theorem ent_constant_normalized (mu : Ω→ℝ) (h1 : ∑ w,mu w=1) (a : A) :
    ent mu (fun _=>a)=0 := by
  classical
  rw [ent_eq_surprisal]
  have he : prb mu (fun _=>a) a=1 := by simp [prb,h1]
  simp [he]

theorem conditionalEnt_nonneg (mu : Ω→ℝ) (hmu : ∀ w,0 ≤ mu w)
    (X : Ω→A) (Z : Ω→C) : 0≤conditionalEnt mu X Z := by
  unfold conditionalEnt
  rw [sub_nonneg,ent_eq_surprisal,ent_eq_surprisal,neg_le_neg_iff]
  apply Finset.sum_le_sum
  intro w hw
  by_cases h : mu w=0
  · simp [h]
  · have hpos : 0 < mu w := lt_of_le_of_ne (hmu w) (Ne.symm h)
    have hj : mu w≤prb mu (fun v=>(X v,Z v)) (X w,Z w) := by
      unfold prb
      exact Finset.single_le_sum (fun v _=>hmu v) (by simp)
    have hle : prb mu (fun v=>(X v,Z v)) (X w,Z w)≤prb mu Z (Z w) :=
      prb_le_of_imp mu hmu _ _ _ _ (fun v hv=>congrArg Prod.snd hv)
    exact mul_le_mul_of_nonneg_left (Real.log_le_log (hpos.trans_le hj) hle) (hmu w)

theorem conditionalEnt_pair_chain (mu : Ω→ℝ) (X : Ω→A) (Y : Ω→B) (Z : Ω→C) :
    conditionalEnt mu (fun w=>(X w,Y w)) Z=
      conditionalEnt mu X Z+conditionalEnt mu Y (fun w=>(X w,Z w)) := by
  unfold conditionalEnt
  have h : ent mu (fun w=>((X w,Y w),Z w))=
      ent mu (fun w=>(Y w,X w,Z w)) :=
    ent_congr mu (fun w v=>by simp only [Prod.mk.injEq]; tauto)
  rw [h]
  ring

theorem conditioning_reduces_ent (mu : Ω→ℝ) (hmu : ∀ w,0 ≤ mu w)
    (X : Ω→A) (Y : Ω→B) (Z : Ω→C) :
    conditionalEnt mu X (fun w=>(Y w,Z w))≤conditionalEnt mu X Z := by
  have h := cmi_nonneg mu hmu X Y Z
  unfold conditionalEnt cmi at *
  linarith

theorem conditionalEnt_le_ent (mu : Ω→ℝ) (hmu : ∀ w,0 ≤ mu w)
    (h1 : ∑ w,mu w=1) (X : Ω→A) (Z : Ω→C) :
    conditionalEnt mu X Z≤ent mu X := by
  have h := conditioning_reduces_ent mu hmu X Z (fun _=>())
  have hXZ : ent mu (fun w=>(X w,Z w,()))=ent mu (fun w=>(X w,Z w)) :=
    ent_congr mu (fun w v=>by simp)
  have hZ : ent mu (fun w=>(Z w,()))=ent mu Z :=
    ent_congr mu (fun w v=>by simp)
  have hX : ent mu (fun w=>(X w,()))=ent mu X :=
    ent_congr mu (fun w v=>by simp)
  unfold conditionalEnt at h ⊢
  rwa [hXZ,hZ,hX,ent_constant_normalized mu h1 (),sub_zero] at h

theorem ent_card_bound (mu : Ω→ℝ) (hmu : ∀ w,0 ≤ mu w)
    (h1 : ∑ w,mu w=1) [Nonempty A] (X : Ω→A) :
    ent mu X≤Real.log (Fintype.card A) := by
  let n : ℝ := Fintype.card A
  have hn : 0<n := by unfold n; exact_mod_cast (Fintype.card_pos (α := A))
  have hw : ∑ _ : A,1/n=1 := by
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    change n*(1/n)=1
    field_simp [hn.ne']
  have hp : ∀ a,0≤prb mu X a := prb_nonneg mu hmu X
  have h := Real.concaveOn_negMulLog.le_map_sum
    (t:=Finset.univ) (w:=fun _ : A=>1/n) (p:=prb mu X)
    (fun _ _=>div_nonneg zero_le_one hn.le) hw (fun a _=>hp a)
  simp only [smul_eq_mul,← Finset.mul_sum] at h
  rw [sum_prb mu X,h1,mul_one] at h
  change (1/n)*ent mu X≤Real.negMulLog (1/n) at h
  have he : Real.negMulLog (1/n)=Real.log n/n := by
    rw [Real.negMulLog,Real.log_div one_ne_zero hn.ne',Real.log_one]
    ring
  rw [he] at h
  have hh : ent mu X/n≤Real.log n/n := by
    linarith [show (1/n)*ent mu X=ent mu X/n by ring]
  exact (div_le_div_iff_of_pos_right hn).mp hh

end Entropy

section Sequence

variable {Ω A C : Type*} [Fintype Ω] [Fintype A] [DecidableEq A]
  [Fintype C] [DecidableEq C]

variable (mu : Ω→ℝ) (Z : Ω→C) (S : ℕ→Ω→A)

theorem conditionalEnt_sequence_chain (m : ℕ) :
    conditionalEnt mu (pre S m) Z=
      ∑ i∈range m,conditionalEnt mu (S i) (fun w=>(pre S i w,Z w)) := by
  induction m with
  | zero =>
    have h : ent mu (fun w=>(pre S 0 w,Z w))=ent mu Z :=
      ent_congr mu (fun w v=>by
        have hpre : pre S 0 w=pre S 0 v := funext (fun j=>j.elim0)
        simp [hpre])
    simp [conditionalEnt,h]
  | succ m ih =>
    rw [Finset.sum_range_succ,← ih]
    have h : ent mu (fun w=>(pre S (m+1) w,Z w))=
        ent mu (fun w=>(S m w,pre S m w,Z w)) :=
      ent_congr mu (fun w v=>by simp only [Prod.mk.injEq,pre_succ_eq_iff]; tauto)
    unfold conditionalEnt
    rw [h]
    ring

theorem conditionalEnt_sequence_subadd (hmu : ∀ w,0 ≤ mu w) (m : ℕ) :
    conditionalEnt mu (pre S m) Z≤∑ i∈range m,conditionalEnt mu (S i) Z := by
  rw [conditionalEnt_sequence_chain]
  exact Finset.sum_le_sum (fun i _=>conditioning_reduces_ent mu hmu (S i) (pre S i) Z)

theorem ent_sequence_chain (h1 : ∑ w,mu w=1) (m : ℕ) :
    ent mu (pre S m)=∑ i∈range m,conditionalEnt mu (S i) (pre S i) := by
  have h := conditionalEnt_sequence_chain mu (fun _=>()) S m
  have he (i : ℕ) : conditionalEnt mu (S i) (fun w=>(pre S i w,()))=
      conditionalEnt mu (S i) (pre S i) := by
    unfold conditionalEnt
    rw [ent_congr mu (X:=fun w=>(S i w,pre S i w,()))
      (X':=fun w=>(S i w,pre S i w)) (fun w v=>by simp),
      ent_congr mu (X:=fun w=>(pre S i w,()))
        (X':=pre S i) (fun w v=>by simp)]
  unfold conditionalEnt at h
  rw [ent_congr mu (X:=fun w=>(pre S m w,()))
    (X':=pre S m) (fun w v=>by simp),ent_constant_normalized mu h1 (),sub_zero] at h
  change ent mu (pre S m)=∑ i∈range m,
    conditionalEnt mu (S i) (fun w=>(pre S i w,())) at h
  simp_rw [he] at h
  exact h

end Sequence

section Binary

variable {Ω T : Type*} [Fintype Ω] [Fintype T] [DecidableEq T]

def binaryEntropyNats (e : ℝ) : ℝ := Real.negMulLog e+Real.negMulLog (1-e)

theorem bit_error_entropy (mu : Ω→ℝ) (h1 : ∑ w,mu w=1)
    (B : Ω→Bool) (Tobs : Ω→T) (guess : T→Bool) :
    ent mu (fun w=>decide (B w≠guess (Tobs w)))=
      binaryEntropyNats (prb mu (fun w=>decide (B w≠guess (Tobs w))) true) := by
  let err : Ω→Bool := fun w=>decide (B w≠guess (Tobs w))
  have hp := sum_prb mu err
  rw [h1,Fintype.sum_bool] at hp
  have hf : prb mu err false=1-prb mu err true := by linarith
  change ent mu err=binaryEntropyNats (prb mu err true)
  unfold ent binaryEntropyNats
  rw [Fintype.sum_bool,hf]

-- Given the same observation, truth and binary error determine each
-- other. This is the binary (not multi-class) Fano inequality.

theorem conditional_bit_error_bound (mu : Ω→ℝ) (hmu : ∀ w,0 ≤ mu w)
    (h1 : ∑ w,mu w=1) (B : Ω→Bool) (Tobs : Ω→T) (guess : T→Bool) :
    conditionalEnt mu B Tobs≤
      binaryEntropyNats (prb mu (fun w=>decide (B w≠guess (Tobs w))) true) := by
  let err : Ω→Bool := fun w=>decide (B w≠guess (Tobs w))
  have he : ent mu (fun w=>(B w,Tobs w))=ent mu (fun w=>(err w,Tobs w)) := by
    apply ent_congr
    intro w v
    simp only [Prod.mk.injEq]
    constructor
    · rintro ⟨hB,hT⟩
      exact ⟨by simp [err,hB,hT],hT⟩
    · rintro ⟨hE,hT⟩
      refine ⟨?_,hT⟩
      unfold err at hE
      rw [hT] at hE
      revert hE
      cases B w <;> cases B v <;> cases guess (Tobs v) <;> simp
  have hc : conditionalEnt mu B Tobs=conditionalEnt mu err Tobs := by
    unfold conditionalEnt
    rw [he]
  rw [hc,← bit_error_entropy mu h1 B Tobs guess]
  exact conditionalEnt_le_ent mu hmu h1 err Tobs

theorem bit_table_conditional_bound (mu : Ω→ℝ) (hmu : ∀ w,0 ≤ mu w)
    (h1 : ∑ w,mu w=1) (m : ℕ) (B : ℕ→Ω→Bool)
    (Tobs : Ω→T) (guess : ℕ→T→Bool) :
    conditionalEnt mu (pre B m) Tobs≤
      ∑ i∈range m,binaryEntropyNats
        (prb mu (fun w=>decide (B i w≠guess i (Tobs w))) true) := by
  apply (conditionalEnt_sequence_subadd mu Tobs B hmu m).trans
  exact Finset.sum_le_sum (fun i _=>conditional_bit_error_bound mu hmu h1
    (B i) Tobs (guess i))

end Binary

end

end LTIntRelease.LTInt.P05

