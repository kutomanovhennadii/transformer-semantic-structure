/- Shared formal support for the paper results. -/
import LTIntRelease.Support.Literature.ModernS61KL
import LTIntRelease.Support.Literature.ModernStoppedSampling

namespace LTIntRelease.Literature.ModernCausal.S61.KLTree
open scoped BigOperators
open Classical KL Stochastic Hardy Autoregressive Tail StoppedSampling
noncomputable section

local instance {A : Type*} [Fintype A] (n : ℕ) : Fintype (Path A n) :=
  pathFintype A n

theorem term_product (a b x y : ℝ)
    (ha:0≤a) (hb:0≤b) (hx:0≤x) (hy:0≤y)
    (hs:a=0↔b=0) (ht:x=0↔y=0) :
    term (a*x) (b*y)=x*term a b+a*term x y := by
  by_cases h:a=0
  · simp [term,h]
  · by_cases h':x=0
    · simp [term,h']
    · have hb0:b≠0:=fun hh=>h (hs.mpr hh)
      have hy0:y≠0:=fun hh=>h' (ht.mpr hh)
      unfold term
      rw [if_neg (mul_ne_zero h h'),if_neg h,if_neg h',
        show a*x/(b*y)=(a/b)*(x/y) by ring,
        Real.log_mul (div_ne_zero h hb0) (div_ne_zero h' hy0)]
      ring

def KernelSupport {A : Type*} [Fintype A] (p q : Kernel A) : Prop :=
  ∀ h,SameSupport (p h) (q h)

theorem path_support {A : Type*} [Fintype A] (p q : Kernel A) (hs:KernelSupport p q)
    (n : ℕ) (h : List A) :
    SameSupport (pathMass p n h) (pathMass q n h) := by
  induction n generalizing h with
  | zero=>intro w; rfl
  | succ n ih=>
    intro w
    change p h w.1*pathMass p n (h++[w.1]) w.2=0↔
      q h w.1*pathMass q n (h++[w.1]) w.2=0
    rw [mul_eq_zero,mul_eq_zero,hs h w.1,ih (h++[w.1]) w.2]

-- Proof helper: Path carries a second, otherwise free universe level, so the two
-- sides of path_kl_succ may live at different levels. First the same-level chain rule
-- (the original proof of path_kl_succ with the level made explicit).
theorem path_kl_succ_level.{uA,vP} {A : Type uA} [Fintype A] (p q : Kernel A)
    (hp:NormalKernel p) (hq:NormalKernel q) (hs:KernelSupport p q)
    (n : ℕ) (h : List A) :
    divergence (pathMass.{uA,vP} p (n+1) h) (pathMass.{uA,vP} q (n+1) h)=
      divergence (p h) (q h)+
        ∑ a,p h a*divergence (pathMass.{uA,vP} p n (h++[a])) (pathMass.{uA,vP} q n (h++[a])) := by
  unfold divergence
  change (∑ w : A×Stochastic.Path.{uA,vP} A n,term (p h w.1*pathMass.{uA,vP} p n (h++[w.1]) w.2)
      (q h w.1*pathMass.{uA,vP} q n (h++[w.1]) w.2))=_
  rw [Fintype.sum_prod_type,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _
  have hpc:=pathMass_normalized p hp n (h++[a])
  have hqc:=pathMass_normalized q hq n (h++[a])
  have hterm : ∀ w : Stochastic.Path.{uA,vP} A n,
      term (p h a*pathMass.{uA,vP} p n (h++[a]) w) (q h a*pathMass.{uA,vP} q n (h++[a]) w)=
        pathMass.{uA,vP} p n (h++[a]) w*term (p h a) (q h a)+
        p h a*term (pathMass.{uA,vP} p n (h++[a]) w) (pathMass.{uA,vP} q n (h++[a]) w) := by
    intro w
    exact term_product _ _ _ _ ((hp h).1 a) ((hq h).1 a) (hpc.1 w) (hqc.1 w)
      (hs h a) (path_support p q hs n (h++[a]) w)
  simp_rw [hterm]
  rw [Finset.sum_add_distrib,←Finset.sum_mul,←Finset.mul_sum,hpc.2,one_mul]

-- Proof helper: the path divergence does not depend on the free universe level of Path.
theorem path_kl_level_eq.{uA,vP,wP} {A : Type uA} [Fintype A] (p q : Kernel A)
    (hp:NormalKernel p) (hq:NormalKernel q) (hs:KernelSupport p q) (n : ℕ) (h : List A) :
    divergence (pathMass.{uA,vP} p n h) (pathMass.{uA,vP} q n h)=
      divergence (pathMass.{uA,wP} p n h) (pathMass.{uA,wP} q n h) := by
  induction n generalizing h with
  | zero =>
    change (∑ _ : PUnit,term 1 1)=(∑ _ : PUnit,term 1 1)
    simp
  | succ n ih =>
    rw [path_kl_succ_level.{uA,vP} p q hp hq hs n h,path_kl_succ_level.{uA,wP} p q hp hq hs n h]
    congr 1
    apply Finset.sum_congr rfl
    intro a _
    rw [ih (h++[a])]

theorem path_kl_succ {A : Type*} [Fintype A] (p q : Kernel A)
    (hp:NormalKernel p) (hq:NormalKernel q) (hs:KernelSupport p q)
    (n : ℕ) (h : List A) :
    divergence (pathMass p (n+1) h) (pathMass q (n+1) h)=
      divergence (p h) (q h)+
        ∑ a,p h a*divergence (pathMass p n (h++[a])) (pathMass q n (h++[a])) := by
  rw [path_kl_succ_level p q hp hq hs n h]
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  rw [path_kl_level_eq p q hp hq hs n (h++[a])]

theorem path_kl_bound {A : Type*} [Fintype A] (p q : Kernel A)
    (hp:NormalKernel p) (hq:NormalKernel q) (hs:KernelSupport p q)
    (e : ℕ→ℝ) (he:∀ t,0≤e t) (hstep:∀ h,divergence (p h) (q h)≤e h.length)
    (n : ℕ) (h : List A) :
    divergence (pathMass p n h) (pathMass q n h)≤∑ t∈Finset.range n,e (h.length+t) := by
  induction n generalizing h with
  | zero=>
    have heq : pathMass p 0 h=pathMass q 0 h := rfl
    rw [heq,KL.self]
    simp
  | succ n ih=>
    rw [path_kl_succ p q hp hq hs n h]
    let R:=∑ t∈Finset.range n,e (h.length+1+t)
    have hchild : ∀ a,divergence (pathMass p n (h++[a])) (pathMass q n (h++[a]))≤R := by
      intro a
      simpa [R,List.length_append,Nat.add_assoc] using ih (h++[a])
    have hs' : (∑ a,p h a*divergence (pathMass p n (h++[a]))
        (pathMass q n (h++[a])))≤R := by
      calc
        _≤∑ a,p h a*R:=Finset.sum_le_sum (fun a _=>mul_le_mul_of_nonneg_left (hchild a) ((hp h).1 a))
        _=R:=by rw [←Finset.sum_mul,(hp h).2,one_mul]
    have hr : (∑ t∈Finset.range (n+1),e (h.length+t))=e h.length+R := by
      rw [Finset.sum_range_succ',add_zero]
      have hs : (∑ i∈Finset.range n,e (h.length+(i+1)))=R := by
        simp only [R]
        apply Finset.sum_congr rfl
        intro t _
        congr 1
        omega
      rw [hs]
      ring
    rw [hr]
    exact add_le_add (hstep h) hs'

theorem disjoint_success_kl {A : Type*} [Fintype A] (p q : A→ℝ)
    (hp:Normalized p) (hq:Normalized q) (hs:SameSupport p q)
    (E F : Finset A) (hEF:Disjoint E F) :
    min (eventMass p E) (eventMass q F)≤(1+Real.sqrt (divergence p q/2))/2 := by
  have hE:=abs_le.mp (event_pinsker p q hp hq hs E)
  have hsum : eventMass q E+eventMass q F≤1 := by
    unfold eventMass
    rw [←Finset.sum_union hEF,←hq.2]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun a _ _=>hq.1 a)
  linarith [min_le_left (eventMass p E) (eventMass q F),min_le_right (eventMass p E) (eventMass q F)]

theorem sampling_support {A : Type*} [Fintype A] [Inhabited A] [DecidableEq A]
    (Z : Logits A A) (τ : ℝ) (stop : A→Bool) (absorb : A) (p q : List A) :
    KernelSupport (sampledKernel Z τ stop absorb p) (sampledKernel Z τ stop absorb q) := by
  intro w a
  unfold sampledKernel
  by_cases h:w.any stop=true
  · rw [if_pos h,if_pos h]
  · rw [if_neg h,if_neg h]
    simp [ne_of_gt (softmax_pos _ a)]

theorem sampled_step_kl {A : Type*} [Fintype A] [Inhabited A] [DecidableEq A]
    {Z : Logits A A} (C : RecurrenceCertificate Z)
    (τ : ℝ) (hτ:0<τ) (stop : A→Bool) (absorb : A)
    (p q : List A) (j : ℕ) (he:SingleEdit p q j) (w : List A) :
    divergence (sampledKernel Z τ stop absorb p w) (sampledKernel Z τ stop absorb q w)≤
      (scaledEnvelope C τ (lastIndex p+w.length))^2/2 := by
  unfold sampledKernel
  by_cases h:w.any stop=true
  · rw [if_pos h,if_pos h,KL.self]
    positivity
  · rw [if_neg h,if_neg h]
    apply softmax_kl
    intro a
    have hh:=list_singleEdit_sharp C (p++w) (q++w) j (singleEdit_append p q w j he) a
    rw [append_last_exact p q w j he] at hh
    rw [←sub_div,abs_div,abs_of_pos hτ]
    exact div_le_div_of_nonneg_right hh hτ.le

def klTail {A : Type*} {Z : Logits A A} (C : RecurrenceCertificate Z)
    (τ : ℝ) (i : ℕ) : ℝ := (sensitivityBudget C/τ)^2*tailBound (C.depth-1) i/2
theorem klTail_nonneg {A : Type*} {Z : Logits A A} (C : RecurrenceCertificate Z)
    (τ : ℝ) (i : ℕ) : 0≤klTail C τ i :=
  div_nonneg (mul_nonneg (sq_nonneg _) (tailBound_nonneg _ _)) (by norm_num)

theorem klTail_vanishes {A : Type*} {Z : Logits A A} (C : RecurrenceCertificate Z)
    (τ : ℝ) : Vanishes (klTail C τ) := by
  have hh:=vanish_scale ((sensitivityBudget C/τ)^2/2) _ (tailBound_vanishes (C.depth-1))
  have he:klTail C τ=fun i=>((sensitivityBudget C/τ)^2/2)*tailBound (C.depth-1) i := by
    funext i; unfold klTail; ring
  rwa [←he] at hh

theorem sampled_path_kl {A : Type*} [Fintype A] [Inhabited A] [DecidableEq A]
    {Z : Logits A A} (C : RecurrenceCertificate Z)
    (τ : ℝ) (hτ:0<τ) (stop : A→Bool) (absorb : A)
    (p q : List A) (j : ℕ) (he:SingleEdit p q j) (n : ℕ) :
    divergence (pathMass (sampledKernel Z τ stop absorb p) n [])
      (pathMass (sampledKernel Z τ stop absorb q) n [])≤klTail C τ (lastIndex p) := by
  have h:=path_kl_bound (sampledKernel Z τ stop absorb p) (sampledKernel Z τ stop absorb q)
    (sampled_normalized Z τ stop absorb p) (sampled_normalized Z τ stop absorb q)
    (sampling_support Z τ stop absorb p q)
    (fun t=>(scaledEnvelope C τ (lastIndex p+t))^2/2)
    (fun _=>by positivity) (sampled_step_kl C τ hτ stop absorb p q j he) n []
  simp only [List.length_nil,zero_add] at h
  apply h.trans
  have hs : ∀ t,(scaledEnvelope C τ (lastIndex p+t))^2/2=
      ((sensitivityBudget C/τ)^2/2)*envelope (C.depth-1) (lastIndex p+t)^2 := by
    intro t; unfold scaledEnvelope; ring
  simp_rw [hs]
  rw [←Finset.mul_sum]
  exact (mul_le_mul_of_nonneg_left (squared_envelope_tail _ _ _)
    (by positivity)).trans (le_of_eq (by unfold klTail; ring))

theorem finite_success_kl {A : Type*} [Fintype A] [Inhabited A] [DecidableEq A]
    {Z : Logits A A} (C : RecurrenceCertificate Z)
    (τ : ℝ) (hτ:0<τ) (stop : A→Bool) (absorb : A)
    (p q : List A) (j : ℕ) (he:SingleEdit p q j)
    (n : ℕ) (E F : Finset (Path A n)) (hd:Disjoint E F) :
    min (eventMass (pathMass (sampledKernel Z τ stop absorb p) n []) E)
      (eventMass (pathMass (sampledKernel Z τ stop absorb q) n []) F)≤
      (1+Real.sqrt (klTail C τ (lastIndex p)/2))/2 := by
  let P:=sampledKernel Z τ stop absorb p
  let Q:=sampledKernel Z τ stop absorb q
  have hp:=sampled_normalized Z τ stop absorb p
  have hq:=sampled_normalized Z τ stop absorb q
  have hs:=path_support P Q (sampling_support Z τ stop absorb p q) n []
  have h:=disjoint_success_kl _ _ (pathMass_normalized P hp n [])
    (pathMass_normalized Q hq n []) hs E F hd
  have hh:=Real.sqrt_le_sqrt (div_le_div_of_nonneg_right
    (sampled_path_kl C τ hτ stop absorb p q j he n) (by norm_num : (0:ℝ)≤2))
  linarith

-- Reuse finite success semantics and monotonicity. This argument is not
-- restricted to almost surely terminating kernels.
theorem stopped_kl_bound {A Y : Type*} [Fintype A] [Inhabited A] [DecidableEq A]
    [DecidableEq Y] {Z : Logits A A} (C : RecurrenceCertificate Z)
    (τ : ℝ) (hτ:0<τ) (stop : A→Bool) (absorb : A) (extract : List A→Y)
    (p q : List A) (j : ℕ) (he:SingleEdit p q j) (y z : Y) (hyz:y≠z) :
    min (eventualSuccess (sampledKernel Z τ stop absorb p) stop extract y)
      (eventualSuccess (sampledKernel Z τ stop absorb q) stop extract z)≤
      (1+Real.sqrt (klTail C τ (lastIndex p)/2))/2 := by
  let P:=sampledKernel Z τ stop absorb p
  let Q:=sampledKernel Z τ stop absorb q
  have hP:=sampled_normalized Z τ stop absorb p
  have hQ:=sampled_normalized Z τ stop absorb q
  let B:=(1+Real.sqrt (klTail C τ (lastIndex p)/2))/2
  have hf : ∀ n,min (successMass P stop extract y n [])
      (successMass Q stop extract z n [])≤B := by
    intro n
    rw [successMass_event,successMass_event]
    -- Universe fix: the statement does not mention paths; fix the free
    -- universe level of Path to 0 inside the proof.
    exact finite_success_kl.{_,0} C τ hτ stop absorb p q j he n _ _
      (successEvents_disjoint stop extract y z hyz n [])
  by_contra hn
  have hlt:B< min (eventualSuccess P stop extract y) (eventualSuccess Q stop extract z):=lt_of_not_ge hn
  have hp:B<eventualSuccess P stop extract y:=hlt.trans_le (min_le_left _ _)
  have hq:B<eventualSuccess Q stop extract z:=hlt.trans_le (min_le_right _ _)
  obtain ⟨m,hm⟩ : ∃ m,B<successMass P stop extract y m [] := by
    by_contra h
    push_neg at h
    have hh : eventualSuccess P stop extract y≤B := by
      refine csSup_le ⟨_,0,rfl⟩ ?_
      rintro _ ⟨n,rfl⟩
      exact h n
    linarith
  obtain ⟨n,hn'⟩ : ∃ n,B<successMass Q stop extract z n [] := by
    by_contra h
    push_neg at h
    have hh : eventualSuccess Q stop extract z≤B := by
      refine csSup_le ⟨_,0,rfl⟩ ?_
      rintro _ ⟨l,rfl⟩
      exact h l
    linarith
  exact (not_lt_of_ge (hf (max m n))) (lt_min
    (hm.trans_le (successMass_mono P hP stop extract y [] (le_max_left m n)))
    (hn'.trans_le (successMass_mono Q hQ stop extract z [] (le_max_right m n))))

end
end LTIntRelease.Literature.ModernCausal.S61.KLTree
