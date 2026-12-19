/- Formation and reuse of semantic structures. -/
/- Formation and reuse of semantic structures. -/
/- Formation and reuse of semantic structures. -/
/- Formation and reuse of semantic structures.
Auxiliary declarations required by the selected proofs and their elaboration context. -/
import LTIntRelease.Chapter06.Core.LegacyEntropy

import Mathlib.Analysis.SpecialFunctions.BinaryEntropy

namespace LTIntRelease.LTInt.P05

open Finset LTIntRelease.LTInt.P01R

open scoped BigOperators

noncomputable section

section ConditionalHistory

variable {Ω A C : Type*} [Fintype Ω]
  [Fintype A] [DecidableEq A] [Fintype C] [DecidableEq C]

def historyWeight (mu : Ω→ℝ) (T : Ω→C) (t : C) (w : Ω) : ℝ :=
  if T w=t then mu w/prb mu T t else 0

theorem historyWeight_nonneg (mu : Ω→ℝ) (hmu : ∀ w,0≤ mu w)
    (T : Ω→C) (t : C) (w : Ω) : 0≤historyWeight mu T t w := by
  unfold historyWeight
  split_ifs
  · exact div_nonneg (hmu w) (prb_nonneg mu hmu T t)
  · exact le_rfl

theorem historyWeight_total (mu : Ω→ℝ) (T : Ω→C) (t : C)
    (ht : prb mu T t≠0) : ∑ w,historyWeight mu T t w=1 := by
  unfold historyWeight
  rw [← Finset.sum_filter,← Finset.sum_div]
  change prb mu T t/prb mu T t=1
  exact div_self ht

theorem historyWeight_joint (mu : Ω→ℝ) (X : Ω→A) (T : Ω→C)
    (a : A) (t : C) :
    prb (historyWeight mu T t) X a=
      prb mu (fun w=>(X w,T w)) (a,t)/prb mu T t := by
  unfold prb historyWeight
  rw [← Finset.sum_filter,← Finset.sum_div]
  congr 2
  ext w
  simp [Prod.mk.injEq,and_comm]

theorem joint_mass_factor_history (mu : Ω→ℝ) (hmu : ∀ w,0≤ mu w)
    (X : Ω→A) (T : Ω→C) (a : A) (t : C) :
    prb mu (fun w=>(X w,T w)) (a,t)=
      prb mu T t*prb (historyWeight mu T t) X a := by
  rw [historyWeight_joint]
  by_cases ht : prb mu T t=0
  · have hj := prb_le_of_imp mu hmu (fun w=>(X w,T w)) T (a,t) t
      (fun w hw=>congrArg Prod.snd hw)
    have hz : prb mu (fun w=>(X w,T w)) (a,t)=0 :=
      le_antisymm (hj.trans ht.le) (prb_nonneg mu hmu _ _)
    simp [ht,hz]
  · field_simp [ht]

theorem weighted_history_entropy (mu : Ω→ℝ) (hmu : ∀ w,0≤ mu w)
    (X : Ω→A) (T : Ω→C) :
    conditionalEnt mu X T=∑ t,prb mu T t*ent (historyWeight mu T t) X := by
  unfold conditionalEnt ent
  rw [Fintype.sum_prod_type,Finset.sum_comm]
  have h (t : C) :
      (∑ a,Real.negMulLog (prb mu (fun w=>(X w,T w)) (a,t)))=
        Real.negMulLog (prb mu T t)+
          prb mu T t*∑ a,Real.negMulLog (prb (historyWeight mu T t) X a) := by
    by_cases ht : prb mu T t=0
    · have hz (a : A) : prb mu (fun w=>(X w,T w)) (a,t)=0 := by
        rw [joint_mass_factor_history mu hmu X T a t,ht,zero_mul]
      simp [hz,ht]
    · simp_rw [joint_mass_factor_history mu hmu X T,Real.negMulLog_mul]
      rw [Finset.sum_add_distrib,← Finset.sum_mul,← Finset.mul_sum,
        sum_prb,historyWeight_total mu T t ht,one_mul]
  simp_rw [h,Finset.sum_add_distrib]
  ring

-- F1/F2 conditional upper budget: the actual per-history support code
-- determines X, but need not have the same codomain at each history.

theorem history_entropy_card_bound (mu : Ω→ℝ) (hmu : ∀ w,0≤ mu w)
    (X : Ω→A) (T : Ω→C) (D : C→Type*)
    [∀ t,Fintype (D t)] [∀ t,DecidableEq (D t)] [∀ t,Nonempty (D t)]
    (code : ∀ t,Ω→D t)
    (hker : ∀ t w v,T w=t→T v=t→code t w=code t v→X w=X v)
    (budget : C→ℝ) (hb : ∀ t,Real.log (Fintype.card (D t))≤budget t) :
    conditionalEnt mu X T≤∑ t,prb mu T t*budget t := by
  rw [weighted_history_entropy mu hmu X T]
  apply Finset.sum_le_sum
  intro t ht
  by_cases hp : prb mu T t=0
  · simp [hp]
  · apply mul_le_mul_of_nonneg_left _ (prb_nonneg mu hmu T t)
    -- Restrict to the actual history as a subtype. On it the code
    -- determines X on every point, including zero-weight points.
    let H := {w : Ω // T w=t}
    let wH : H→ℝ := fun w=>mu w.val/prb mu T t
    have hH1 : ∑ w : H,wH w=1 := by
      classical
      dsimp [wH]
      rw [← Finset.sum_div, ← Finset.sum_subtype (p := fun w => T w = t)
        (univ.filter fun w => T w = t) (by simp) mu]
      change prb mu T t/prb mu T t=1
      exact div_self hp
    have hH0 : ∀ w : H,0≤wH w :=
      fun w=>div_nonneg (hmu w.val) (prb_nonneg mu hmu T t)
    have hprb : ∀ a,prb (historyWeight mu T t) X a=
        prb wH (fun w : H=>X w.val) a := by
      intro a
      classical
      unfold prb historyWeight
      rw [← Finset.sum_filter]
      -- both sums are over {w | T w=t ∧ X w=a}
      rw [Finset.filter_filter]
      dsimp [wH]
      rw [Finset.sum_filter, Finset.sum_filter,
        ← Finset.sum_subtype (p := fun w => T w = t) (univ.filter fun w => T w = t)
          (by simp) (fun w => if X w = a then mu w / prb mu T t else 0)]
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro w hw
      by_cases hT : T w=t <;> by_cases hX : X w=a <;> simp [hT,hX]
    have hent : ent (historyWeight mu T t) X=ent wH (fun w : H=>X w.val) := by
      unfold ent
      simp_rw [hprb]
    have hdet : conditionalEnt wH (fun w : H=>X w.val) (fun w : H=>code t w.val)=0 := by
      unfold conditionalEnt
      have he : ent wH (fun w : H=>(X w.val,code t w.val))=
          ent wH (fun w : H=>code t w.val) :=
        ent_congr wH (fun w v=>by
          simp only [Prod.mk.injEq]
          exact ⟨And.right,fun h=>⟨hker t w.val v.val w.property v.property h,h⟩⟩)
      rw [he,sub_self]
    have hswap : ent wH (fun w : H=>(X w.val,code t w.val))=
        ent wH (fun w : H=>(code t w.val,X w.val)) :=
      ent_congr wH (fun w v=>by simp only [Prod.mk.injEq]; tauto)
    have hn := conditionalEnt_nonneg wH hH0 (fun w : H=>code t w.val)
      (fun w : H=>X w.val)
    unfold conditionalEnt at hdet hn
    rw [← hswap] at hn
    rw [hent]
    have hle : ent wH (fun w : H=>X w.val)≤ent wH (fun w : H=>code t w.val) := by
      linarith
    exact hle.trans ((ent_card_bound wH hH0 hH1 (fun w : H=>code t w.val)).trans (hb t))

end ConditionalHistory

section Index

variable {Ω T : Type*} [Fintype Ω] [Fintype T] [DecidableEq T]

theorem binary_entropy_mathlib (e : ℝ) : binaryEntropyNats e=Real.binEntropy e :=
  (Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub e).symm

theorem binary_entropy_mono_half (e E : ℝ) (he : 0≤e) (h : e≤E) (hE : E≤1/2) :
    binaryEntropyNats e≤binaryEntropyNats E := by
  rw [binary_entropy_mathlib,binary_entropy_mathlib]
  apply Real.binEntropy_strictMonoOn.monotoneOn _ _ h
  · exact ⟨he,by norm_num; linarith⟩
  · exact ⟨he.trans h,by norm_num; linarith⟩

theorem bit_error_rate_range (mu : Ω→ℝ) (hmu : ∀ w,0≤ mu w) (h1 : ∑ w,mu w=1)
    (B : Ω→Bool) (Tobs : Ω→T) (guess : T→Bool) :
    let e := prb mu (fun w=>decide (B w≠guess (Tobs w))) true
    0≤e ∧ e≤1 := by
  dsimp
  refine ⟨prb_nonneg mu hmu _ _,?_⟩
  unfold prb
  rw [← h1]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun w _ _=>hmu w)

theorem uniform_bit_table_entropy (mu : Ω→ℝ) (m : ℕ) (B : ℕ→Ω→Bool)
    (hunif : ∀ b : Fin m→Bool,prb mu (pre B m) b=1/(2:ℝ)^m) :
    ent mu (pre B m)=(m:ℝ)*Real.log 2 := by
  unfold ent
  simp_rw [hunif]
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Fintype.card_fun,
    Fintype.card_bool,Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat]
  have hp : (2:ℝ)^m≠0 := pow_ne_zero _ (by norm_num)
  rw [Real.negMulLog,Real.log_div one_ne_zero hp,Real.log_one,Real.log_pow]
  field_simp [hp]
  <;> ring

-- Lower bound for the complete m-bit table.

theorem index_transcript_lower (mu : Ω→ℝ) (hmu : ∀ w,0≤ mu w)
    (h1 : ∑ w,mu w=1) (m : ℕ) (hm : 0< m)
    (B : ℕ→Ω→Bool)
    (hunif : ∀ b : Fin m→Bool,prb mu (pre B m) b=1/(2:ℝ)^m)
    (Tobs : Ω→T) (guess : ℕ→T→Bool) (E : ℝ)
    (hE : E≤1/2)
    (herr : (∑ i∈range m,prb mu
      (fun w=>decide (B i w≠guess i (Tobs w))) true)/(m:ℝ)≤E) :
    (m:ℝ)*(1-binaryEntropyNats E/Real.log 2)≤ent mu Tobs/Real.log 2 := by
  let e := fun i=>prb mu (fun w=>decide (B i w≠guess i (Tobs w))) true
  let ebar := (∑ i∈range m,e i)/(m:ℝ)
  have hmR : (0:ℝ)< m := by exact_mod_cast hm
  have her (i : ℕ) : 0≤e i ∧ e i≤1 := bit_error_rate_range mu hmu h1 (B i) Tobs (guess i)
  have heb : 0≤ebar := div_nonneg (Finset.sum_nonneg (fun i _=>(her i).1)) hmR.le
  have hmono := binary_entropy_mono_half ebar E heb herr hE
  have hweights : ∑ i∈range m,1/(m:ℝ)=1 := by
    simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
    field_simp [hmR.ne']
  have hJ1 := Real.concaveOn_negMulLog.le_map_sum
    (t:=range m) (w:=fun _=>1/(m:ℝ)) (p:=e)
    (fun _ _=>div_nonneg zero_le_one hmR.le) hweights (fun i _=>(her i).1)
  have hJ2 := Real.concaveOn_negMulLog.le_map_sum
    (t:=range m) (w:=fun _=>1/(m:ℝ)) (p:=fun i=>1-e i)
    (fun _ _=>div_nonneg zero_le_one hmR.le) hweights (fun i _=>sub_nonneg.mpr (her i).2)
  simp only [smul_eq_mul,← Finset.mul_sum] at hJ1 hJ2
  have hbar : (1/(m:ℝ))*∑ i∈range m,e i=ebar := by unfold ebar; ring
  have hbar' : (1/(m:ℝ))*∑ i∈range m,(1-e i)=1-ebar := by
    rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one,
      mul_sub,hbar]
    field_simp [hmR.ne']
  rw [hbar] at hJ1
  rw [hbar'] at hJ2
  have hJ : (∑ i∈range m,binaryEntropyNats (e i))/(m:ℝ)≤binaryEntropyNats ebar := by
    unfold binaryEntropyNats
    rw [Finset.sum_add_distrib,add_div]
    linarith [show (1/(m:ℝ))*∑ i∈range m,Real.negMulLog (e i)=
      (∑ i∈range m,Real.negMulLog (e i))/(m:ℝ) by ring,
      show (1/(m:ℝ))*∑ i∈range m,Real.negMulLog (1-e i)=
      (∑ i∈range m,Real.negMulLog (1-e i))/(m:ℝ) by ring]
  have hbound := (div_le_iff₀ hmR).mp (hJ.trans hmono)
  have hF := bit_table_conditional_bound mu hmu h1 m B Tobs guess
  have hT := conditionalEnt_nonneg mu hmu Tobs (pre B m)
  have heq : ent mu (fun w=>(Tobs w,pre B m w))=ent mu (fun w=>(pre B m w,Tobs w)) :=
    ent_congr mu (fun w v=>by simp only [Prod.mk.injEq]; tauto)
  unfold conditionalEnt at hT hF
  rw [heq] at hT
  have hU := uniform_bit_table_entropy mu m B hunif
  have hlow : (m:ℝ)*Real.log 2-(m:ℝ)*binaryEntropyNats E≤ent mu Tobs := by
    change _≤∑ i∈range m,binaryEntropyNats (e i) at hF
    nlinarith
  have hl : 0<Real.log 2 := Real.log_pos (by norm_num)
  apply (le_div_iff₀ hl).mpr
  convert hlow using 1
  field_simp [hl.ne']
  <;> ring

end Index

end

end LTIntRelease.LTInt.P05

