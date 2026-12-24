/- Formation and reuse of semantic structures.
In the paper: Appendix G.5.
Related paper statements: Proposition 843. -/
import LTIntRelease.Chapter06.Core.LegacyAddressInformation

import LTIntRelease.Chapter05.Core.LadderInformation

namespace LTIntRelease.LTInt.P05

open Finset LTIntRelease.LTInt.P01R

open scoped BigOperators

noncomputable section

section Information

variable {Ω T : Type*} [Fintype Ω] [Fintype T] [DecidableEq T]

variable (mu : Ω→ℝ) (hmu : ∀ w,0≤ mu w) (h1 : ∑ w,mu w=1)

def addressMI (X : Ω→Bool) {A : Type*} [Fintype A] [DecidableEq A] (Y : Ω→A) : ℝ :=
  ent mu X-conditionalEnt mu X Y

include h1 in
/- Paper: Proposition 843 "Merging of addresses" (Appendix G.5). -/
theorem addressMI_canonical (X : Ω→Bool) (Y : Ω→T) :
    addressMI mu X Y=cmi mu X Y (fun _=>()) := by
  unfold addressMI conditionalEnt cmi
  rw [ent_congr mu (X:=fun w=>(X w,())) (X':=X) (fun w v=>by simp),
    ent_congr mu (X:=fun w=>(Y w,())) (X':=Y) (fun w v=>by simp),
    ent_congr mu (X:=fun w=>(X w,Y w,())) (X':=fun w=>(X w,Y w)) (fun w v=>by simp),
    ent_constant_normalized mu h1 ()]
  ring

include hmu h1

/- Paper: Proposition 843 "Merging of addresses" (Appendix G.5). -/
theorem actual_F4 (k : ℕ) (B : ℕ→Ω→Bool) (A : Ω→T)
    (c : ℝ) (hcap : ent mu A≤c*Real.log 2) (guess : ℕ→T→Bool) :
    ent mu (pre B k)≤c*Real.log 2+
      ∑ i∈range k,binaryEntropyNats
        (prb mu (fun w=>decide (B i w≠guess i (A w))) true) := by
  have hf := bit_table_conditional_bound mu hmu h1 k B A guess
  have hn := conditionalEnt_nonneg mu hmu A (pre B k)
  have he : ent mu (fun w=>(A w,pre B k w))=ent mu (fun w=>(pre B k w,A w)) :=
    ent_congr mu (fun w v=>by simp only [Prod.mk.injEq]; tauto)
  unfold conditionalEnt at hf hn
  rw [he] at hn
  linarith

/- Paper: Proposition 843 "Merging of addresses" (Appendix G.5). -/
theorem actual_F6 (X Y : Ω→Bool) (A : Ω→T) (c : ℝ)
    (hcap : ent mu A≤c*Real.log 2) (guess : T→Bool) :
    addressMI mu X A≤addressMI mu X Y+c*Real.log 2-ent mu Y+
      binaryEntropyNats (prb mu (fun w=>decide (Y w≠guess (A w))) true) := by
  have hp := conditionalEnt_pair_chain mu X A Y
  have hq := conditionalEnt_pair_chain mu A X Y
  have hswap : conditionalEnt mu (fun w=>(X w,A w)) Y=
      conditionalEnt mu (fun w=>(A w,X w)) Y := by
    unfold conditionalEnt
    rw [ent_congr mu (X:=fun w=>((X w,A w),Y w))
      (X':=fun w=>((A w,X w),Y w)) (fun w v=>by simp only [Prod.mk.injEq]; tauto)]
  rw [hswap,hq] at hp
  have hpos := conditionalEnt_nonneg mu hmu A (fun w=>(X w,Y w))
  have hred := conditioning_reduces_ent mu hmu X Y A
  have hxy : conditionalEnt mu X (fun w=>(A w,Y w))=
      conditionalEnt mu X (fun w=>(Y w,A w)) := by
    unfold conditionalEnt
    rw [ent_congr mu (X:=fun w=>(X w,A w,Y w))
      (X':=fun w=>(X w,Y w,A w)) (fun w v=>by simp only [Prod.mk.injEq]; tauto),
      ent_congr mu (X:=fun w=>(A w,Y w)) (X':=fun w=>(Y w,A w))
      (fun w v=>by simp only [Prod.mk.injEq]; tauto)]
  rw [hxy] at hp
  have hfan := conditional_bit_error_bound mu hmu h1 Y A guess
  have hAY : conditionalEnt mu A Y=
      ent mu A-ent mu Y+conditionalEnt mu Y A := by
    unfold conditionalEnt
    rw [ent_congr mu (X:=fun w=>(A w,Y w)) (X':=fun w=>(Y w,A w))
      (fun w v=>by simp only [Prod.mk.injEq]; tauto)]
    ring
  unfold addressMI
  linarith

end Information

section Posterior

variable {Ω T : Type*} [Fintype Ω] [Fintype T] [DecidableEq T]

variable (mu : Ω→ℝ) (hmu : ∀ w,0≤ mu w) (h1 : ∑ w,mu w=1)

def bitSign (b : Bool) : ℝ := if b then 1 else -1

/- Paper: Proposition 843 "Merging of addresses" (Appendix G.5). -/
theorem bitSign_sq (b : Bool) : bitSign b^2=1 := by cases b <;> norm_num [bitSign]

/- Paper: Proposition 843 "Merging of addresses" (Appendix G.5). -/
theorem bitSign_abs (b : Bool) : |bitSign b|=1 := by cases b <;> norm_num [bitSign]

-- Elementary weighted Cauchy from the nonnegative centered second
-- moment, also valid for zero weights.

/- Paper: Proposition 843 "Merging of addresses" (Appendix G.5). -/
theorem weighted_abs_sum_sq {I : Type*} [Fintype I] (p f : I→ℝ)
    (hp : ∀ i,0≤p i) (h1 : ∑ i,p i=1) :
    (∑ i,p i*|f i|)^2≤∑ i,p i*f i^2 := by
  let a := ∑ i,p i*|f i|
  have hn : 0≤∑ i,p i*(|f i|-a)^2 :=
    Finset.sum_nonneg (fun i _=>mul_nonneg (hp i) (sq_nonneg _))
  have he : (∑ i,p i*(|f i|-a)^2)=(∑ i,p i*f i^2)-a^2 := by
    calc
      _=∑ i,(p i*f i^2-2*a*(p i*|f i|)+a^2*p i) := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [← sq_abs (f i)]
        ring
      _=_ := by
        rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,
          ← Finset.mul_sum,h1,mul_one]
        change _-2*a*a+a^2=_-a^2
        ring
  rw [he] at hn
  exact sub_nonneg.mp hn

def posteriorSign (B : Ω→Bool) (A : Ω→T) (t : T) : ℝ :=
  2*prb (historyWeight mu A t) B true-1

include h1 in
/- Paper: Proposition 843 "Merging of addresses" (Appendix G.5). -/
theorem uniform_bit_entropy (B : Ω→Bool) (hb : prb mu B true=1/2) :
    ent mu B=Real.log 2 := by
  have hmass := sum_prb mu B
  rw [Fintype.sum_bool,h1,hb] at hmass
  have hf : prb mu B false=1/2 := by linarith
  unfold ent
  rw [Fintype.sum_bool,hb,hf]
  rw [Real.negMulLog,Real.log_div one_ne_zero (by norm_num : (2:ℝ)≠0),Real.log_one]
  ring

-- Apply the already proved finite Pinsker to the actual posterior law.

include hmu in
/- Paper: Proposition 843 "Merging of addresses" (Appendix G.5). -/
theorem posteriorSign_row_bound (B : Ω→Bool) (A : Ω→T) (t : T)
    (ht : prb mu A t≠0) :
    (posteriorSign mu B A t)^2 ≤
      2*(Real.log 2-ent (historyWeight mu A t) B) := by
  let p := fun b=>prb (historyWeight mu A t) B b
  let u : Bool→ℝ := fun _=>1/2
  have hp : ∀ b,0≤p b := prb_nonneg _ (historyWeight_nonneg mu hmu A t) B
  have hp1 : ∑ b,p b=1 := (sum_prb _ B).trans (historyWeight_total mu A t ht)
  have hu : ∀ b,0<u b := fun _=>by norm_num [u]
  have hu1 : ∑ b,u b=1 := by norm_num [u,Fintype.sum_bool]
  have hpf : p false=1-p true := by rw [Fintype.sum_bool] at hp1; linarith
  have hKL := LTIntRelease.LTInt.P04.finiteKL_eq_log p u hu (hp1.trans hu1.symm)
  have htv : LTIntRelease.LTInt.P04.totalVariation p u=|p true-1/2| := by
    unfold LTIntRelease.LTInt.P04.totalVariation
    rw [Fintype.sum_bool,hpf]
    simp only [u]
    rw [show 1-p true-1/2=-(p true-1/2) by ring,abs_neg]
    ring
  have hkl : LTIntRelease.LTInt.P04.finiteKL p u=
      Real.log 2-ent (historyWeight mu A t) B := by
    rw [hKL]
    unfold ent
    change (∑ b,p b*(Real.log (p b)-Real.log (u b)))=
      Real.log 2-∑ b,Real.negMulLog (p b)
    simp only [u,Real.log_div one_ne_zero (by norm_num : (2:ℝ)≠0),Real.log_one,
      zero_sub,sub_neg_eq_add,mul_add,Finset.sum_add_distrib,
      ← Finset.sum_mul,hp1,one_mul,Real.negMulLog,neg_mul,mul_neg,Finset.sum_neg_distrib,neg_sub]
    ring
  have H := LTIntRelease.LTInt.P04.finite_pinsker p u hp hu hp1 hu1
  rw [htv,hkl,sq_abs] at H
  change (2*p true-1)^2≤_
  nlinarith

include hmu h1 in
/- Paper: Proposition 843 "Merging of addresses" (Appendix G.5). -/
theorem posteriorSign_information (B : Ω→Bool) (A : Ω→T)
    (hb : prb mu B true=1/2) :
    ∑ t,prb mu A t*(posteriorSign mu B A t)^2≤2*addressMI mu B A := by
  have H : ∀ t,prb mu A t*(posteriorSign mu B A t)^2≤
      prb mu A t*(2*(Real.log 2-ent (historyWeight mu A t) B)) := by
    intro t
    by_cases ht : prb mu A t=0
    · simp [ht]
    · exact mul_le_mul_of_nonneg_left (posteriorSign_row_bound mu hmu B A t ht)
        (prb_nonneg mu hmu A t)
  calc
    _≤∑ t,prb mu A t*(2*(Real.log 2-ent (historyWeight mu A t) B)) :=
      Finset.sum_le_sum (fun t _=>H t)
    _=2*addressMI mu B A := by
      unfold addressMI
      rw [uniform_bit_entropy mu h1 B hb,weighted_history_entropy mu hmu B A]
      simp_rw [mul_sub,mul_left_comm (prb mu A _) 2,Finset.sum_sub_distrib,
        ← Finset.mul_sum,← Finset.sum_mul,sum_prb,h1]
      ring

-- Group actual natural and swapped responses by the same observed A.

include hmu in
/- Paper: Proposition 843 "Merging of addresses" (Appendix G.5). -/
theorem signed_response_conditioning (B : Ω→Bool) (A : Ω→T) (g : T→ℝ) :
    ∑ w,mu w*(bitSign (B w)*g (A w))=
      ∑ t,prb mu A t*(posteriorSign mu B A t*g t) := by
  classical
  have hgroup : (∑ w,mu w*(bitSign (B w)*g (A w)))=
      ∑ t,∑ b : Bool,prb mu (fun w=>(B w,A w)) (b,t)*(bitSign b*g t) := by
    rw [← Finset.sum_fiberwise (univ : Finset Ω) (fun w=>(B w,A w))
      (fun w=>mu w*(bitSign (B w)*g (A w)))]
    rw [Fintype.sum_prod_type,Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro t ht
    apply Finset.sum_congr rfl
    intro b hb
    rw [prb_mul]
    apply Finset.sum_congr rfl
    intro w hw
    have he := (Finset.mem_filter.mp hw).2
    have hB : B w=b := congrArg Prod.fst he
    have hA : A w=t := congrArg Prod.snd he
    rw [hB,hA]
  rw [hgroup]
  apply Finset.sum_congr rfl
  intro t ht
  by_cases hz : prb mu A t=0
  · have hzero (b : Bool) : prb mu (fun w=>(B w,A w)) (b,t)=0 := by
      rw [joint_mass_factor_history mu hmu B A b t,hz,zero_mul]
    simp [hz,hzero]
  · have hs := sum_prb (historyWeight mu A t) B
    rw [historyWeight_total mu A t hz,Fintype.sum_bool] at hs
    have hf : prb (historyWeight mu A t) B false=
        1-prb (historyWeight mu A t) B true := by linarith
    simp_rw [joint_mass_factor_history mu hmu B A]
    rw [Fintype.sum_bool,hf]
    simp [bitSign,posteriorSign]
    ring

include hmu h1

/- Paper: Proposition 843 "Merging of addresses" (Appendix G.5). -/
theorem posterior_reaction_bound (B : Ω→Bool) (A : Ω→T) (g : T→ℝ)
    (hb : prb mu B true=1/2) (M D : ℝ) (hM : 0≤M)
    (hg : ∀ t,0<prb mu A t→|g t|≤M)
    (hD : addressMI mu B A≤D) :
    |∑ w,mu w*(bitSign (B w)*g (A w))|≤M*Real.sqrt (2*D) := by
  rw [signed_response_conditioning mu hmu B A g]
  let p := prb mu A
  let z := posteriorSign mu B A
  have hp : ∀ t,0≤p t := prb_nonneg mu hmu A
  have hp1 : ∑ t,p t=1 := (sum_prb mu A).trans h1
  have hsq := weighted_abs_sum_sq p z hp hp1
  have hinf := posteriorSign_information mu hmu h1 B A hb
  have h2 : (∑ t,p t*|z t|)^2≤2*D := hsq.trans (hinf.trans (by linarith))
  have hn : 0≤∑ t,p t*|z t| := Finset.sum_nonneg (fun t _=>mul_nonneg (hp t) (abs_nonneg _))
  have hd : 0≤2*D := (sq_nonneg _).trans h2
  have hsqrt : (∑ t,p t*|z t|)≤Real.sqrt (2*D) := by
    nlinarith [Real.sq_sqrt hd,Real.sqrt_nonneg (2*D)]
  calc
    _≤∑ t,|p t*(z t*g t)| := Finset.abs_sum_le_sum_abs _ _
    _≤∑ t,M*(p t*|z t|) := by
      apply Finset.sum_le_sum
      intro t ht
      by_cases h : 0<p t
      · rw [abs_mul,abs_of_nonneg (hp t),abs_mul]
        have H := mul_le_mul_of_nonneg_left (hg t h) (mul_nonneg (hp t) (abs_nonneg (z t)))
        nlinarith
      · have hz : p t=0 := le_antisymm (le_of_not_gt h) (hp t)
        simp [hz]
    _=M*(∑ t,p t*|z t|) := by rw [Finset.mul_sum]
    _≤_ := mul_le_mul_of_nonneg_left hsqrt hM

-- Natural reaction a_s. eps is the actual RMS error, not a tolerance
-- attached to an arbitrary external classifier.

/- Paper: Proposition 843 "Merging of addresses" (Appendix G.5). -/
theorem natural_signed_response_lower (B : Ω→Bool) (g : Ω→ℝ) (eps : ℝ)
    (he : 0≤eps) (hrms : ∑ w,mu w*(g w-bitSign (B w))^2≤eps^2) :
    1-eps≤∑ w,mu w*(bitSign (B w)*g w) := by
  let z := fun w=>g w-bitSign (B w)
  have hC := weighted_abs_sum_sq mu z hmu h1
  have hnon : 0≤∑ w,mu w*|z w| := Finset.sum_nonneg (fun w _=>mul_nonneg (hmu w) (abs_nonneg _))
  have hb : ∑ w,mu w*|z w|≤eps := by
    have H := hC.trans hrms
    nlinarith
  have hl : -(∑ w,mu w*|z w|)≤∑ w,mu w*(bitSign (B w)*z w) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_le_sum
    intro w hw
    rw [← mul_neg]
    apply mul_le_mul_of_nonneg_left _ (hmu w)
    cases B w <;> simp [bitSign,neg_abs_le,le_abs_self]
  have heq : (∑ w,mu w*(bitSign (B w)*g w))=
      1+∑ w,mu w*(bitSign (B w)*z w) := by
    calc
      _=∑ w,(mu w+mu w*(bitSign (B w)*z w)) := by
        apply Finset.sum_congr rfl
        intro w hw
        have hs := bitSign_sq (B w)
        dsimp [z]
        linear_combination mu w * hs
      _=_ := by rw [Finset.sum_add_distrib,h1]
  rw [heq]
  linarith

-- Combine with actual_F6 for D, with natural and changed readings
-- of the SAME final marked port and the other arguments held fixed.

/- Paper: Proposition 843 "Merging of addresses" (Appendix G.5). -/
theorem actual_F7 (B : Ω→Bool) (A A' : Ω→T) (g : T→ℝ)
    (hb : prb mu B true=1/2) (M D eps : ℝ) (hM : 0≤M) (he : 0≤eps)
    (hrms : ∑ w,mu w*(g (A w)-bitSign (B w))^2≤eps^2)
    (hg : ∀ t,0<prb mu A' t→|g t|≤M)
    (hD : addressMI mu B A'≤D) :
    |∑ w,mu w*(bitSign (B w)*g (A' w))|≤M*Real.sqrt (2*D) ∧
    1-eps-M*Real.sqrt (2*D)≤
      (∑ w,mu w*(bitSign (B w)*g (A w)))-
      (∑ w,mu w*(bitSign (B w)*g (A' w))) := by
  have hn := natural_signed_response_lower mu hmu h1 B (g∘A) eps he hrms
  have hs := posterior_reaction_bound mu hmu h1 B A' g hb M D hM hg hD
  refine ⟨hs,?_⟩
  have ht := (le_abs_self _).trans hs
  simp only [Function.comp_apply] at hn
  linarith

-- Actual reader versus its deterministic proof code. The
-- uniform delta is required on the changed actual arguments.

/- Paper: Proposition 843 "Merging of addresses" (Appendix G.5). -/
theorem actual_F8 {K : Type*} [Fintype K] [DecidableEq K]
    (B : Ω→Bool) (A A' : Ω→T) (g : T→ℝ) (code : T→K) (gq : K→ℝ)
    (hb : prb mu B true=1/2) (M D eps delta : ℝ)
    (hM : 0≤M) (he : 0≤eps)
    (hrms : ∑ w,mu w*(g (A w)-bitSign (B w))^2≤eps^2)
    (hq : ∀ w,|g (A' w)-gq (code (A' w))|≤delta)
    (hg : ∀ k,0<prb mu (code∘A') k→|gq k|≤M)
    (hD : addressMI mu B (code∘A')≤D) :
    |∑ w,mu w*(bitSign (B w)*g (A' w))|≤delta+M*Real.sqrt (2*D) ∧
    1-eps-delta-M*Real.sqrt (2*D)≤
      (∑ w,mu w*(bitSign (B w)*g (A w)))-
      (∑ w,mu w*(bitSign (B w)*g (A' w))) := by
  have hquant := posterior_reaction_bound mu hmu h1 B (code∘A') gq hb M D hM hg hD
  have hd : |(∑ w,mu w*(bitSign (B w)*g (A' w)))-
      ∑ w,mu w*(bitSign (B w)*gq (code (A' w)))|≤delta := by
    rw [← Finset.sum_sub_distrib]
    calc
      _≤∑ w,|mu w*(bitSign (B w)*g (A' w))-
        mu w*(bitSign (B w)*gq (code (A' w)))| := Finset.abs_sum_le_sum_abs _ _
      _≤∑ w,mu w*delta := by
        apply Finset.sum_le_sum
        intro w hw
        rw [show mu w*(bitSign (B w)*g (A' w))-
            mu w*(bitSign (B w)*gq (code (A' w)))=
            mu w*(bitSign (B w)*(g (A' w)-gq (code (A' w)))) by ring,
          abs_mul,abs_of_nonneg (hmu w),abs_mul,bitSign_abs,one_mul]
        exact mul_le_mul_of_nonneg_left (hq w) (hmu w)
      _=delta := by rw [← Finset.sum_mul,h1,one_mul]
  have hs : |∑ w,mu w*(bitSign (B w)*g (A' w))|≤delta+M*Real.sqrt (2*D) := by
    have H := abs_add
      ((∑ w,mu w*(bitSign (B w)*g (A' w)))-∑ w,mu w*(bitSign (B w)*gq (code (A' w))))
      (∑ w,mu w*(bitSign (B w)*gq (code (A' w))))
    rw [sub_add_cancel] at H
    exact H.trans (add_le_add hd hquant)
  have hn := natural_signed_response_lower mu hmu h1 B (g∘A) eps he hrms
  refine ⟨hs,?_⟩
  have ht := (le_abs_self _).trans hs
  simp only [Function.comp_apply] at hn
  linarith

end Posterior

end

end LTIntRelease.LTInt.P05

