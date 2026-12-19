/- Shared formal support for the paper results. -/
import LTIntRelease.Support.Literature.ModernStochasticTree
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

namespace LTIntRelease.Literature.ModernCausal.S61.KL
open scoped BigOperators
open Classical Stochastic
noncomputable section
variable {A : Type*} [Fintype A]

-- Weighted log-MGF, allowing zeros in the base distribution.
def weight (q h : A→ℝ) (t : ℝ) (a : A) := q a*Real.exp (t*h a)
def Z (q h : A→ℝ) (t : ℝ) := ∑ a,weight q h t a
def J (q h : A→ℝ) (t : ℝ) := ∑ a,weight q h t a*h a
def K (q h : A→ℝ) (t : ℝ) := ∑ a,weight q h t a*(h a)^2
def F (q h : A→ℝ) (t : ℝ) := Real.log (Z q h t)
def S (q h : A→ℝ) (t : ℝ) := J q h t/Z q h t
def expect (q h : A→ℝ) := ∑ a,q a*h a

theorem weight_nonneg (q h : A→ℝ) (hq:Normalized q) (t : ℝ) (a : A) :
    0≤weight q h t a := mul_nonneg (hq.1 a) (Real.exp_pos _).le
theorem Z_pos (q h : A→ℝ) (hq:Normalized q) (t : ℝ) : 0<Z q h t := by
  have hs : ∃ a,0<q a := by
    by_contra hn
    push_neg at hn
    have he : (∑ a,q a)=0:=Finset.sum_eq_zero (fun a _=>le_antisymm (hn a) (hq.1 a))
    linarith [hq.2]
  obtain ⟨a,ha⟩:=hs
  exact (mul_pos ha (Real.exp_pos _)).trans_le
    (Finset.single_le_sum (fun b _=>weight_nonneg q h hq t b) (Finset.mem_univ a))

theorem finite_deriv {I : Type*} (s : Finset I) (f : I→ℝ→ℝ)
    (d : I→ℝ) (x : ℝ) (h:∀ i∈s,HasDerivAt (f i) (d i) x) :
    HasDerivAt (fun t=>∑ i∈s,f i t) (∑ i∈s,d i) x := by
  classical
  induction s using Finset.induction_on with
  | empty=>simpa using (hasDerivAt_const x (0:ℝ))
  | insert i s hi ih=>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add
      (ih (fun j hj=>h j (Finset.mem_insert_of_mem hj)))

theorem weight_deriv (q h : A→ℝ) (a : A) (t : ℝ) :
    HasDerivAt (fun x=>weight q h x a) (weight q h t a*h a) t := by
  unfold weight
  have h1:HasDerivAt (fun x:ℝ=>x*h a) (h a) t := by
    simpa using (hasDerivAt_id t).mul_const (h a)
  have h2:HasDerivAt (fun x:ℝ=>Real.exp (x*h a)) (Real.exp (t*h a)*h a) t :=
    h1.exp
  convert h2.const_mul (q a) using 1 <;> ring

theorem Z_deriv (q h : A→ℝ) (t : ℝ) :
    HasDerivAt (Z q h) (J q h t) t := by
  exact finite_deriv Finset.univ (fun a x=>weight q h x a) _ t (fun a _=>weight_deriv q h a t)

theorem J_deriv (q h : A→ℝ) (t : ℝ) :
    HasDerivAt (J q h) (K q h t) t := by
  unfold J K
  apply finite_deriv
  intro a _
  convert (weight_deriv q h a t).mul_const (h a) using 1 <;> ring

theorem F_deriv (q h : A→ℝ) (hq:Normalized q) (t : ℝ) :
    HasDerivAt (F q h) (S q h t) t := by
  have hz:=Z_deriv q h t
  have hp:=Z_pos q h hq t
  unfold F S
  convert (Real.hasDerivAt_log (ne_of_gt hp)).comp t hz using 1 <;> ring

theorem S_deriv (q h : A→ℝ) (hq:Normalized q) (t : ℝ) :
    HasDerivAt (S q h) (K q h t/Z q h t-(S q h t)^2) t := by
  unfold S
  convert (J_deriv q h t).div (Z_deriv q h t) (ne_of_gt (Z_pos q h hq t)) using 1
  field_simp [ne_of_gt (Z_pos q h hq t)]
  ring

theorem curvature_upper (q h : A→ℝ) (hq:Normalized q) (e : ℝ)
    (he:∀ a,|h a|≤e) (t : ℝ) :
    K q h t/Z q h t-(S q h t)^2≤e^2 := by
  have hs : K q h t≤e^2*Z q h t := by
    unfold K Z
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro a _
    have hpow: (h a)^2≤e^2 := by simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (he a) 2
    exact (mul_le_mul_of_nonneg_left hpow (weight_nonneg q h hq t a)).trans (le_of_eq (mul_comm _ _))
  have hh := (div_le_iff₀ (Z_pos q h hq t)).2 hs
  linarith [sq_nonneg (S q h t)]

-- Mean value theorem on a CLOSED interval. No differentiation beyond
-- actual HasDerivAt proofs; no assumed convexity or Hoeffding axiom.
theorem deriv_nonnegative_interval (f df : ℝ→ℝ) (a b : ℝ) (hab:a≤b)
    (hd:∀ x,HasDerivAt f (df x) x) (hn:∀ x∈Set.Ioo a b,0≤df x) :
    f a≤f b := by
  rcases lt_or_eq_of_le hab with hlt|rfl
  · have hc : ContinuousOn f (Set.Icc a b) := fun x _=>(hd x).continuousAt.continuousWithinAt
    have hdiff : DifferentiableOn ℝ f (Set.Ioo a b) :=
      fun x _=>(hd x).differentiableAt.differentiableWithinAt
    obtain ⟨c,hc',he⟩ : ∃ c∈Set.Ioo a b,deriv f c=(f b-f a)/(b-a) := by
      exact exists_deriv_eq_slope f hlt hc hdiff
    rw [(hd c).deriv] at he
    have hpos : 0≤(f b-f a)/(b-a) := he ▸ hn c hc'
    have hsub := (div_nonneg_iff.mp hpos).resolve_right
      (fun h=>not_le_of_gt (sub_pos.mpr hlt) h.2)
    linarith [hsub.1]
  · exact le_rfl

theorem slope_upper (q h : A→ℝ) (hq:Normalized q) (e : ℝ)
    (he:∀ a,|h a|≤e) (t : ℝ) (ht:0≤t) :
    S q h t-S q h 0≤e^2*t := by
  let g : ℝ→ℝ:=fun x=>e^2*x-S q h x
  let dg : ℝ→ℝ:=fun x=>e^2-(K q h x/Z q h x-(S q h x)^2)
  have hd : ∀ x,HasDerivAt g (dg x) x := by
    intro x
    convert ((hasDerivAt_id x).const_mul (e^2)).sub (S_deriv q h hq x) using 1 <;> simp [g,dg]
  have hh:=deriv_nonnegative_interval g dg 0 t ht hd (fun x _=>sub_nonneg.mpr (curvature_upper q h hq e he x))
  dsimp [g] at hh
  linarith

theorem Z_zero (q h : A→ℝ) (hq:Normalized q) : Z q h 0=1 := by
  simpa [Z,weight] using hq.2
theorem S_zero (q h : A→ℝ) (hq:Normalized q) : S q h 0=expect q h := by
  unfold S J expect
  rw [Z_zero q h hq]
  simp [weight]

theorem logmgf_quadratic (q h : A→ℝ) (hq:Normalized q) (e : ℝ)
    (he:∀ a,|h a|≤e) : Real.log (Z q h 1)-expect q h≤e^2/2 := by
  let g : ℝ→ℝ:=fun t=>F q h 0+S q h 0*t+e^2*t^2/2-F q h t
  let dg : ℝ→ℝ:=fun t=>S q h 0+e^2*t-S q h t
  have hd : ∀ t,HasDerivAt g (dg t) t := by
    intro t
    have hp:HasDerivAt (fun t:ℝ=>e^2*t^2/2) (e^2*t) t := by
      convert ((hasDerivAt_pow 2 t).const_mul (e^2)).div_const 2 using 1 <;> ring
    convert (((hasDerivAt_const t (F q h 0)).add
      ((hasDerivAt_id t).const_mul (S q h 0))).add hp).sub (F_deriv q h hq t) using 1 <;> ring
  have hh:=deriv_nonnegative_interval g dg 0 1 zero_le_one hd (fun t ht=>by
    dsimp [dg]
    linarith [slope_upper q h hq e he t ht.1.le])
  dsimp [g,F] at hh
  rw [Z_zero q h hq,Real.log_one,S_zero q h hq] at hh
  norm_num at hh
  linarith

-- Same-support KL with zero terms defined by continuity, no log(0) trick.
def SameSupport (p q : A→ℝ) : Prop := ∀ a,p a=0↔q a=0
def term (p q : ℝ) : ℝ := if p=0 then 0 else p*Real.log (p/q)
def divergence (p q : A→ℝ) : ℝ := ∑ a,term (p a) (q a)

theorem term_lower (p q : ℝ) (hp:0≤p) (hq:0≤q) (hs:p=0↔q=0) :
    p-q≤term p q := by
  by_cases h:p=0
  · simp [term,h,hs.mp h]
  · have hp':0<p:=lt_of_le_of_ne hp (Ne.symm h)
    have hq':0<q:=lt_of_le_of_ne hq (Ne.symm (fun hq0=>h (hs.mpr hq0)))
    have hl:=Real.log_le_sub_one_of_pos (div_pos hq' hp')
    have hh:=mul_le_mul_of_nonneg_left hl hp
    have he : p*(q/p-1)=q-p := by field_simp [h]
    rw [he,Real.log_div (ne_of_gt hq') h] at hh
    unfold term
    rw [if_neg h,Real.log_div h (ne_of_gt hq')]
    nlinarith only [hh]

theorem nonnegative (p q : A→ℝ) (hp:Normalized p) (hq:Normalized q) (hs:SameSupport p q) :
    0≤divergence p q := by
  have hh:=Finset.sum_le_sum (s:=(Finset.univ : Finset A))
    (fun a _=>term_lower (p a) (q a) (hp.1 a) (hq.1 a) (hs a))
  rw [Finset.sum_sub_distrib,hp.2,hq.2,sub_self] at hh
  exact hh

theorem self (p : A→ℝ) : divergence p p=0 := by
  unfold divergence
  apply Finset.sum_eq_zero
  intro a _
  by_cases h:p a=0 <;> simp [term,h]

def tilt (q h : A→ℝ) (a : A) := weight q h 1 a/Z q h 1
theorem tilt_normalized (q h : A→ℝ) (hq:Normalized q) : Normalized (tilt q h) := by
  constructor
  · intro a
    exact div_nonneg (weight_nonneg q h hq 1 a) (Z_pos q h hq 1).le
  · unfold tilt
    rw [←Finset.sum_div,show (∑ a,weight q h 1 a)=Z q h 1 from rfl,
      div_self (ne_of_gt (Z_pos q h hq 1))]

theorem tilt_support (q h : A→ℝ) (hq:Normalized q) : SameSupport q (tilt q h) := by
  intro a
  unfold tilt weight
  rw [div_eq_zero_iff,mul_eq_zero]
  simp [ne_of_gt (Z_pos q h hq 1),ne_of_gt (Real.exp_pos (1*h a))]

theorem tilt_identity (p q h : A→ℝ) (hp:Normalized p) (hq:Normalized q)
    (hs:SameSupport p q) :
    divergence p q=divergence p (tilt q h)+expect p h-Real.log (Z q h 1) := by
  have he : ∀ a,term (p a) (q a)=
      term (p a) (tilt q h a)+p a*h a-p a*Real.log (Z q h 1) := by
    intro a
    by_cases h0:p a=0
    · simp [term,h0]
    · have hq0:q a≠0:=fun hh=>h0 ((hs a).mpr hh)
      have hZ:=ne_of_gt (Z_pos q h hq 1)
      have hE:=ne_of_gt (Real.exp_pos (1*h a))
      have ht:tilt q h a≠0:=fun hh=>hq0 ((tilt_support q h hq a).mpr hh)
      unfold term
      rw [if_neg h0,if_neg h0,Real.log_div h0 hq0,Real.log_div h0 ht]
      unfold tilt weight
      rw [Real.log_div (mul_ne_zero hq0 hE) hZ,Real.log_mul hq0 hE,Real.log_exp]
      ring
  unfold divergence expect
  simp_rw [he]
  rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,←Finset.sum_mul,hp.2,one_mul]

theorem variational (p q h : A→ℝ) (hp:Normalized p) (hq:Normalized q) (hs:SameSupport p q) :
    expect p h-Real.log (Z q h 1)≤divergence p q := by
  have hs' : SameSupport p (tilt q h) := fun a=>(hs a).trans (tilt_support q h hq a)
  have hh:=nonnegative p _ hp (tilt_normalized q h hq) hs'
  rw [tilt_identity p q h hp hq hs]
  linarith

theorem softmax_tilt [Nonempty A] (z w : A→ℝ) :
    tilt (softmax z) (fun a=>w a-z a)=softmax w := by
  let P:=∑ a,Real.exp (z a)
  let Q:=∑ a,Real.exp (w a)
  have hp:0<P:=softmax_den_pos z
  have hq:0<Q:=softmax_den_pos w
  have he : ∀ a,weight (softmax z) (fun a=>w a-z a) 1 a=Real.exp (w a)/P := by
    intro a
    unfold weight softmax
    rw [one_mul,div_mul_eq_mul_div,←Real.exp_add,show z a+(w a-z a)=w a by ring]
  have hz : Z (softmax z) (fun a=>w a-z a) 1=Q/P := by
    unfold Z
    simp_rw [he]
    rw [Finset.sum_div]
  funext a
  unfold tilt
  rw [he,hz]
  change (Real.exp (w a)/P)/(Q/P)=Real.exp (w a)/Q
  field_simp [ne_of_gt hp,ne_of_gt hq]

-- Exact desired constant: D_KL(softmax z || softmax w) ≤ e²/2.
theorem softmax_kl [Nonempty A] (z w : A→ℝ) (e : ℝ)
    (he:∀ a,|z a-w a|≤e) :
    divergence (softmax z) (softmax w)≤e^2/2 := by
  let p:=softmax z
  let h : A→ℝ:=fun a=>w a-z a
  have hp:=softmax_normalized z
  have hbound : ∀ a,|h a|≤e:=fun a=>by dsimp [h]; rw [abs_sub_comm]; exact he a
  have hh:=logmgf_quadratic p h hp e hbound
  have hi:=tilt_identity p p h hp hp (fun _=>Iff.rfl)
  rw [self] at hi
  have ht:tilt p h=softmax w:=softmax_tilt z w
  rw [ht] at hi
  linarith

-- Indicator tilt with values ±2d gives exact Pinsker constant for any
-- finite event, including point masses with common zero support.
theorem event_pinsker (p q : A→ℝ) (hp:Normalized p) (hq:Normalized q)
    (hs:SameSupport p q) (E : Finset A) :
    |eventMass p E-eventMass q E|≤Real.sqrt (divergence p q/2) := by
  let d:=eventMass p E-eventMass q E
  let h : A→ℝ:=fun a=>if a∈E then 2*d else -2*d
  have he : ∀ a,|h a|≤2*|d|:=by
    intro a
    by_cases ha:a∈E <;> simp [h,ha,abs_mul]
  have hExp : ∀ v : A→ℝ,Normalized v→expect v h=4*d*eventMass v E-2*d := by
    intro v hv
    have ht : ∀ a,v a*h a= (if a∈E then 4*d*v a else 0)-2*d*v a := by
      intro a
      by_cases ha:a∈E <;> simp [h,ha] <;> ring
    unfold expect
    simp_rw [ht]
    rw [Finset.sum_sub_distrib,←Finset.sum_filter,←Finset.mul_sum,←Finset.mul_sum,hv.2,mul_one]
    simp [eventMass]
  have hv:=variational p q h hp hq hs
  have hm:=logmgf_quadratic q h hq (2*|d|) he
  rw [hExp p hp] at hv
  rw [hExp q hq,mul_pow,sq_abs] at hm
  have hh : 2*d^2≤divergence p q := by
    dsimp [d] at *
    nlinarith only [hv,hm]
  have hnn:=nonnegative p q hp hq hs
  have hroot:=Real.sq_sqrt (show 0≤divergence p q/2 by positivity)
  change |d|≤_
  by_contra hn
  have hlt:Real.sqrt (divergence p q/2)< |d|:=lt_of_not_ge hn
  nlinarith [sq_abs d,mul_pos (sub_pos.mpr hlt)
    (show 0< |d|+Real.sqrt (divergence p q/2) by linarith [abs_nonneg d,Real.sqrt_nonneg (divergence p q/2)])]

end
end LTIntRelease.Literature.ModernCausal.S61.KL
