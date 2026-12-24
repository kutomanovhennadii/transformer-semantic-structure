/- Formation and reuse of semantic structures.
In the paper: Appendix G.5.
Related paper statements: Theorem 840. -/
import LTIntRelease.Chapter06.Core.LegacyMargin

namespace LTIntRelease.LTInt.P05

open Finset LTIntRelease.LTInt.P01R

open scoped BigOperators Classical

noncomputable section

section Code

variable {Ω U : Type*} [Fintype U] [DecidableEq U]

variable {J : ℕ} {Y : Fin J→Type*} [∀ j,PseudoMetricSpace (Y j)]

variable (u0 : U)

def roleIndex (r : Fin 3) (x : U×U) : U :=
  if r.val=0 then u0 else if r.val=1 then x.1 else x.2

def roleAddress (r : Fin 3) (u : U) : U×U :=
  if r.val=0 then (u0,u0) else if r.val=1 then (u,u0) else (u0,u)

def roleSep (S : ∀ j,Ω→U×U→Y j) (j : Fin J) (w : Ω) (r : Fin 3) : Prop :=
  ∀ x,S j w x=S j w (roleAddress u0 r (roleIndex u0 r x))

def sepWorld (S : ∀ j,Ω→U×U→Y j) (w : Ω) : Prop :=
  ∀ j,∃ r : Fin 3,roleSep u0 S j w r

def selectedRole (S : ∀ j,Ω→U×U→Y j) (w : Ω) (j : Fin J) : Fin 3 :=
  if h : ∃ r : Fin 3,roleSep u0 S j w r then Classical.choose h else 0

theorem selectedRole_spec (S : ∀ j,Ω→U×U→Y j) (w : Ω)
    (hw : sepWorld u0 S w) (j : Fin J) :
    roleSep u0 S j w (selectedRole u0 S w j) := by
  unfold selectedRole
  rw [dif_pos (hw j)]
  exact Classical.choose_spec (hw j)

abbrev RoleCode (U : Type*) {J : ℕ} (cap : Fin J→ℕ) :=
  (j : Fin J)→Fin 3×(U→Fin (cap j))

def actualRoleCode (S : ∀ j,Ω→U×U→Y j) (cap : Fin J→ℕ)
    (quant : ∀ j,Y j→Fin (cap j)) (w : Ω) : RoleCode U cap :=
  fun j=>⟨selectedRole u0 S w j,fun u=>
    quant j (S j w (roleAddress u0 (selectedRole u0 S w j) u))⟩

theorem role_code_equal_replies (S : ∀ j,Ω→U×U→Y j) (cap : Fin J→ℕ)
    (quant : ∀ j,Y j→Fin (cap j)) (w v : Ω)
    (hw : sepWorld u0 S w) (hv : sepWorld u0 S v)
    (he : actualRoleCode u0 S cap quant w=actualRoleCode u0 S cap quant v) :
    ∀ j x,quant j (S j w x)=quant j (S j v x) := by
  intro j x
  have hrole : selectedRole u0 S w j=selectedRole u0 S v j :=
    congrArg Prod.fst (congrFun he j)
  have hc := congrArg Prod.snd (congrFun he j)
  rw [selectedRole_spec u0 S w hw j x,selectedRole_spec u0 S v hv j x]
  change (actualRoleCode u0 S cap quant w j).2
    (roleIndex u0 (selectedRole u0 S w j) x)=
      (actualRoleCode u0 S cap quant v j).2
        (roleIndex u0 (selectedRole u0 S v j) x)
  rw [hrole,hc]

theorem role_code_actual_stability (S : ∀ j,Ω→U×U→Y j) (cap : Fin J→ℕ)
    (quant : ∀ j,Y j→Fin (cap j)) (eps : Fin J→ℝ)
    (a : Ω→U×U→ℝ) (gamma : ℝ)
    (hcover : ∀ j w v x,quant j (S j w x)=quant j (S j v x) →
      dist (S j w x) (S j v x)≤2*eps j)
    (hstable : ∀ w v x,(∀ j,dist (S j w x) (S j v x)≤2*eps j) →
      |a w x-a v x|<gamma)
    (w v : Ω) (hw : sepWorld u0 S w) (hv : sepWorld u0 S v)
    (he : actualRoleCode u0 S cap quant w=actualRoleCode u0 S cap quant v)
    (x : U×U) : |a w x-a v x|<gamma :=
  hstable w v x (fun j=>hcover j w v x
    (role_code_equal_replies u0 S cap quant w v hw hv he j x))

-- Exact padded alphabet count. No physical precision assumption.

theorem role_code_log_card (cap : Fin J→ℕ) (hc0 : ∀ j,0<cap j)
    (c : Fin J→ℝ) (hc : ∀ j,Real.log (cap j:ℝ)≤c j*Real.log 2) :
    Real.log (Fintype.card (RoleCode U cap)) ≤
      (∑ j:Fin J,(Real.log 3/Real.log 2+(Fintype.card U:ℝ)*c j))*Real.log 2 := by
  classical
  have hlog : 0<Real.log 2 := Real.log_pos (by norm_num)
  unfold RoleCode
  simp only [Fintype.card_pi,Fintype.card_prod,Fintype.card_fin,Fintype.card_fun,
    Finset.prod_const, Finset.card_univ, Nat.cast_prod,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  rw [Real.log_prod]
  · rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro j hj
    rw [Real.log_mul (by norm_num) (pow_ne_zero _ (by exact_mod_cast (hc0 j).ne')),
      Real.log_pow]
    have H := mul_le_mul_of_nonneg_left (hc j)
      (show 0≤(Fintype.card U:ℝ) by positivity)
    have h3 : Real.log 3/Real.log 2*Real.log 2=Real.log 3 := by field_simp [hlog.ne']
    rw [add_mul,h3]
    nlinarith
  · intro j hj
    have hj' := hc0 j
    positivity

end Code

section Flag

variable {Ω A : Type*} [Fintype Ω] [Fintype A] [DecidableEq A] [Nonempty A]

-- On the good set send the actual compressed code; elsewhere send
-- the original bits. The tag is recoverable from the transmitted sum.

def flaggedCode (good : Ω→Bool) (code : Ω→A) (B : ℕ→Ω→Bool)
    (m : ℕ) (w : Ω) : A ⊕ (Fin m→Bool) :=
  if good w then Sum.inl (code w) else Sum.inr (pre B m w)

theorem flagged_entropy_bound (mu : Ω→ℝ) (hmu : ∀ w,0≤ mu w)
    (h1 : ∑ w,mu w=1) (good : Ω→Bool) (code : Ω→A) (B : ℕ→Ω→Bool)
    (m : ℕ) (C : ℝ) (hC : Real.log (Fintype.card A)≤C*Real.log 2) :
    ent mu (flaggedCode good code B m) ≤
      (1+prb mu good true*C+(1-prb mu good true)*(m:ℝ))*Real.log 2 := by
  classical
  let X := flaggedCode good code B m
  let D : Bool→Type _ := fun t=>if t then A else ULift (Fin m→Bool)
  letI (t : Bool) : Fintype (D t) := by cases t <;> dsimp [D] <;> infer_instance
  letI (t : Bool) : DecidableEq (D t) := by cases t <;> dsimp [D] <;> infer_instance
  letI (t : Bool) : Nonempty (D t) := by cases t <;> dsimp [D] <;> infer_instance
  let K : ∀ t,Ω→D t := by intro t; cases t; exact fun w => ULift.up (pre B m w); exact code
  have hker : ∀ t w v,good w=t→ good v=t→K t w=K t v→X w=X v := by
    intro t w v hw hv he
    cases t
    · have e := congrArg ULift.down (show ULift.up (pre B m w) = ULift.up (pre B m v) from he)
      simpa [X,flaggedCode,hw,hv] using e
    · simpa [X,flaggedCode,hw,hv,K] using he
  let budget := fun t : Bool=>if t then C*Real.log 2 else (m:ℝ)*Real.log 2
  have hc : ∀ t,Real.log (Fintype.card (D t))≤budget t := by
    intro t
    cases t
    · simp [D,budget,Fintype.card_fun,Nat.cast_pow,Real.log_pow]
    · exact hC
  have hcond := history_entropy_card_bound mu hmu X good D K hker budget hc
  have htag : ∀ w,Sum.elim (fun _=>true) (fun _=>false) (X w)=good w := by
    intro w
    cases h : good w <;> simp [X,flaggedCode,h]
  have hj : ent mu (fun w=>(X w,good w))=ent mu X :=
    ent_congr mu (fun w v=>by
      simp only [Prod.mk.injEq]
      exact ⟨And.left,fun he=>⟨he,by rw [← htag w,← htag v,he]⟩⟩)
  unfold conditionalEnt at hcond
  rw [hj] at hcond
  have hflag := ent_card_bound mu hmu h1 good
  simp only [Fintype.card_bool,Nat.cast_ofNat] at hflag
  have hmass := sum_prb mu good
  rw [h1,Fintype.sum_bool] at hmass
  rw [Fintype.sum_bool] at hcond
  simp [budget] at hcond
  rw [show prb mu good false = 1 - prb mu good true by linarith] at hcond
  unfold X at hcond
  linarith

theorem typical_separation_probability (m C E p Hobs : ℝ)
    (hC : C< m) (hp : p≤1)
    (hlo : m*(1-E)≤Hobs)
    (hhi : Hobs≤1+p*C+(1-p)*m) :
    p≤ min 1 ((1+m*E)/(m-C)) := by
  apply le_min hp
  apply (le_div_iff₀ (sub_pos.mpr hC)).mpr
  nlinarith

end Flag

section T95

variable {Ω U : Type*} [Fintype Ω] [Nonempty Ω]
  [Fintype U] [DecidableEq U] {J : ℕ}

variable {Y : Fin J→Type*} [∀ j,PseudoMetricSpace (Y j)]

variable (u0 : U) (S : ∀ j,Ω→U×U→Y j) (cap : Fin J→ℕ)
  (quant : ∀ j,Y j→Fin (cap j))

local notation "K" => RoleCode U cap

local notation "code" => actualRoleCode u0 S cap quant

def reachedRepresentative (k : K) : Ω :=
  if h : ∃ w,sepWorld u0 S w ∧ code w=k then Classical.choose h else Classical.choice inferInstance

theorem reachedRepresentative_spec (w : Ω) (hw : sepWorld u0 S w) :
    sepWorld u0 S (reachedRepresentative u0 S cap quant (code w)) ∧
      code (reachedRepresentative u0 S cap quant (code w))=code w := by
  unfold reachedRepresentative
  have h : ∃ v,sepWorld u0 S v ∧ code v=code w := ⟨w,hw,rfl⟩
  rw [dif_pos h]
  exact Classical.choose_spec h

-- Complete variable-role bound, using the actual output contrast and the
-- bound on its bad margin obtained from the original NLL in packet 66.

/- Paper: Theorem 840 "Price of separate responses" (Appendix G.5). -/
theorem actual_T95_variable_roles
    (mu : Ω→ℝ) (hmu : ∀ w,0≤ mu w) (h1 : ∑ w,mu w=1)
    (m : ℕ) (hm : 0< m) (B : ℕ→Ω→Bool) (address : ℕ→U×U)
    (hunif : ∀ b : Fin m→Bool,prb mu (pre B m) b=1/(2:ℝ)^m)
    (hcap : ∀ j,0<cap j) (c : Fin J→ℝ)
    (hc : ∀ j,Real.log (cap j:ℝ)≤c j*Real.log 2)
    (eps : Fin J→ℝ) (a : Ω→U×U→ℝ) (gamma E : ℝ) (hE : E≤1/2)
    (hcover : ∀ j w v x,quant j (S j w x)=quant j (S j v x) →
      dist (S j w x) (S j v x)≤2*eps j)
    (hstable : ∀ w v x,(∀ j,dist (S j w x) (S j v x)≤2*eps j) →
      |a w x-a v x|<gamma)
    (hmargin : (∑ i∈range m,prb mu
      (fun w=>decide ((if B i w then 1 else -1)*a w (address i)≤gamma)) true)/(m:ℝ)≤E) :
    let Csep := ∑ j:Fin J,(Real.log 3/Real.log 2+(Fintype.card U:ℝ)*c j)
    let p := prb mu (fun w=>decide (sepWorld u0 S w)) true
    ((∀ w,sepWorld u0 S w) → (m:ℝ)*(1-binaryEntropyNats E/Real.log 2)≤Csep) ∧
    (Csep<(m:ℝ) → p≤ min 1 ((1+(m:ℝ)*(binaryEntropyNats E/Real.log 2))/((m:ℝ)-Csep))) := by
  classical
  letI (j : Fin J) : Nonempty (Fin (cap j)) := ⟨⟨0,hcap j⟩⟩
  let Csep := ∑ j:Fin J,(Real.log 3/Real.log 2+(Fintype.card U:ℝ)*c j)
  let good : Ω→Bool := fun w=>decide (sepWorld u0 S w)
  let p := prb mu good true
  let guess : ℕ→K→Bool := fun i k=>decide (0≤a
    (reachedRepresentative u0 S cap quant k) (address i))
  have hcode := role_code_log_card (U:=U) cap hcap c hc
  have hlog : 0<Real.log 2 := Real.log_pos (by norm_num)
  have hs (w : Ω) (i : ℕ) (hw : sepWorld u0 S w)
      (hb : gamma<(if B i w then 1 else -1)*a w (address i)) :
      B i w=guess i (code w) := by
    obtain ⟨hv,he⟩ := reachedRepresentative_spec u0 S cap quant w hw
    have hh := role_code_actual_stability u0 S cap quant eps a gamma hcover hstable
      w (reachedRepresentative u0 S cap quant (code w)) hw hv he.symm (address i)
    have habs := abs_lt.mp hh
    cases h : B i w <;> simp [h,guess] at hb ⊢ <;> linarith
  let obs := flaggedCode good code B m
  let guessF : ℕ→K⊕(Fin m→Bool)→Bool := fun i k=>
    match k with
    | .inl a => guess i a
    | .inr b => if h : i< m then b ⟨i,h⟩ else false
  have hbad (i : ℕ) (hi : i< m) :
      prb mu (fun w=>decide (B i w≠guessF i (obs w))) true ≤
      prb mu (fun w=>decide ((if B i w then 1 else -1)*a w (address i)≤gamma)) true := by
    unfold prb
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro w hw
      simp only [Finset.mem_filter,Finset.mem_univ,true_and,decide_eq_true_eq] at hw ⊢
      by_contra hn
      push_neg at hn
      by_cases hwG : sepWorld u0 S w
      · exact hw (by simpa [obs,flaggedCode,good,hwG,guessF] using hs w i hwG hn)
      · exact hw (by simp [obs,flaggedCode,good,hwG,guessF,hi,pre])
    · exact fun w _ _=>hmu w
  have herrF : (∑ i∈range m,prb mu (fun w=>decide (B i w≠guessF i (obs w))) true)/(m:ℝ)≤E :=
    (div_le_div_of_nonneg_right (Finset.sum_le_sum (fun i hi=>hbad i (mem_range.mp hi)))
      (by positivity)).trans hmargin
  refine ⟨?_,?_⟩
  · intro hall
    have herr : (∑ i∈range m,prb mu (fun w=>decide (B i w≠guess i (code w))) true)/(m:ℝ)≤E := by
      simpa [obs,flaggedCode,good,guessF,hall] using herrF
    have hlo := index_transcript_lower mu hmu h1 m hm B hunif code guess E hE herr
    exact hlo.trans ((div_le_div_of_nonneg_right
      ((ent_card_bound mu hmu h1 code).trans hcode) hlog.le).trans_eq (by field_simp [hlog.ne']))
  · intro hC
    have hlo := index_transcript_lower mu hmu h1 m hm B hunif obs guessF E hE herrF
    have hhi := flagged_entropy_bound mu hmu h1 good code B m Csep hcode
    have hhi' : ent mu obs/Real.log 2≤1+p*Csep+(1-p)*(m:ℝ) := by
      apply (div_le_iff₀ hlog).mpr
      exact hhi
    have hp : p≤1 := by
      have hsum := sum_prb mu good
      rw [h1,Fintype.sum_bool] at hsum
      linarith [prb_nonneg mu hmu good false]
    exact typical_separation_probability (m:ℝ) Csep
      (binaryEntropyNats E/Real.log 2) p (ent mu obs/Real.log 2) hC hp hlo hhi'

end T95

end

end LTIntRelease.LTInt.P05

