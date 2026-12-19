/- Shared formal support for the paper results. -/
import LTIntRelease.Support.Literature.ModernHardy

namespace LTIntRelease.Literature.ModernCausal.Tail
open scoped BigOperators
open Classical Hardy
noncomputable section

-- Direct elementary tail estimate. No asymptotic-series API is needed.
def powerConstant (m : ℕ) : ℝ := max 1 (2*(m:ℝ))^m

theorem powerConstant_pos (m : ℕ) : 0<powerConstant m := by
  exact pow_pos (zero_lt_one.trans_le (le_max_left _ _)) m

theorem exp_nat_mul_local (m : ℕ) (x : ℝ) :
    Real.exp ((m:ℝ)*x)=Real.exp x^m := by
  induction m with
  | zero=>simp
  | succ m ih=>
    rw [Nat.cast_succ,add_mul,one_mul,Real.exp_add,ih,pow_succ]

theorem exp_half_log (u : ℝ) (hu:0<u) :
    Real.exp (Real.log u/2)=Real.sqrt u := by
  have he : Real.exp (Real.log u/2)^2=u := by
    rw [pow_two,←Real.exp_add]
    rw [show Real.log u/2+Real.log u/2=Real.log u by ring,Real.exp_log hu]
  have hs := Real.sq_sqrt hu.le
  nlinarith [Real.exp_pos (Real.log u/2),Real.sqrt_nonneg u]

theorem log_power_sqrt (m : ℕ) (u : ℝ) (hu:1≤u) :
    (1+Real.log u)^m≤powerConstant m*Real.sqrt u := by
  have hup:0<u := by linarith
  have hl := Real.log_nonneg hu
  by_cases hm:m=0
  · subst m
    have hs:1≤Real.sqrt u := by simpa using Real.sqrt_le_sqrt hu
    simpa [powerConstant] using hs
  · have hm1 : (1:ℝ)≤ m := by exact_mod_cast (show 1≤ m by omega)
    have hmpos : 0<2*(m:ℝ) := by positivity
    let x := Real.log u/(2*(m:ℝ))
    have hx:0≤x := div_nonneg hl hmpos.le
    have hmul : 2*(m:ℝ)*x=Real.log u := by
      dsimp [x]
      field_simp [ne_of_gt hmpos]
    have h : 1+Real.log u≤2*(m:ℝ)*Real.exp x := by
      have h1 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp x) hmpos.le
      nlinarith only [h1,hmul,hm1]
    have hpow := pow_le_pow_left₀ (by linarith : 0≤1+Real.log u) h m
    rw [mul_pow,←exp_nat_mul_local] at hpow
    have hmx : (m:ℝ)*x=Real.log u/2 := by nlinarith only [hmul]
    rw [hmx,exp_half_log u hup] at hpow
    exact hpow.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ hmpos.le (le_max_right _ _) m) (Real.sqrt_nonneg _))

def invCubeSqrt (x : ℝ) : ℝ := 1/(x*Real.sqrt x)

theorem invCubeSqrt_nonneg (x : ℝ) (hx:0≤x) : 0≤ invCubeSqrt x :=
  div_nonneg zero_le_one (mul_nonneg hx (Real.sqrt_nonneg _))

theorem invCube_step (x : ℝ) (hx:1≤x) :
    invCubeSqrt x≤6*(1/Real.sqrt x-1/Real.sqrt (x+1)) := by
  let a := Real.sqrt x
  let b := Real.sqrt (x+1)
  have ha:0<a := Real.sqrt_pos.2 (by linarith)
  have hb:0<b := Real.sqrt_pos.2 (by linarith)
  have ha2:a^2=x := Real.sq_sqrt (by linarith)
  have hb2:b^2=x+1 := Real.sq_sqrt (by linarith)
  have hab:a≤b := Real.sqrt_le_sqrt (by linarith)
  have hb_le:b≤2*a := by
    by_contra h
    have h' : 2*a<b := lt_of_not_ge h
    nlinarith [mul_pos (sub_pos.mpr h') (show 0<b+2*a by positivity)]
  have hab' : (b-a)*(b+a)=1 := by nlinarith
  have hden : b*(b+a)≤6*a^2 := by
    calc
      _ ≤ (2*a)*(b+a) := mul_le_mul_of_nonneg_right hb_le (by positivity)
      _ ≤ (2*a)*(3*a) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = _ := by ring
  have hpos:0<a*b*(b+a) := by positivity
  have hxpos:0<x := by linarith
  have hmain : (1/(x*a))≤6/(a*b*(b+a)) := by
    apply (div_le_div_iff₀ (mul_pos hxpos ha) hpos).2
    rw [←ha2]
    have h1 := mul_le_mul_of_nonneg_left hden ha.le
    nlinarith only [h1]
  have he : 6/(a*b*(b+a))=6*(1/a-1/b) := by
    rw [div_sub_div _ _ (ne_of_gt ha) (ne_of_gt hb),mul_div_assoc',
      div_eq_div_iff (ne_of_gt hpos) (mul_ne_zero (ne_of_gt ha) (ne_of_gt hb))]
    linear_combination (-(6*(a*b)))*hab'
  change 1/(x*a)≤_
  exact hmain.trans (le_of_eq he)

theorem inverse_cube_tail (i T : ℕ) :
    (∑ t∈Finset.range T,invCubeSqrt (N (i+t)))≤
      6*(1/Real.sqrt (N i)-1/Real.sqrt (N (i+T))) := by
  induction T with
  | zero=>simp
  | succ T ih=>
    rw [Finset.sum_range_succ]
    have h := invCube_step (N (i+T))
      (by unfold N; linarith [(Nat.cast_nonneg (i+T) : (0:ℝ)≤((i+T:ℕ):ℝ))])
    have he : N (i+(T+1))=N (i+T)+1 := by
      unfold N
      push_cast
      ring
    rw [he]
    linarith

theorem inverse_cube_tail_upper (i T : ℕ) :
    (∑ t∈Finset.range T,invCubeSqrt (N (i+t)))≤6/Real.sqrt (N i) := by
  have h := inverse_cube_tail i T
  have hp:0≤1/Real.sqrt (N (i+T)) := by positivity
  linarith only [h,hp,show 6/Real.sqrt (N i)=6*(1/Real.sqrt (N i)) by ring]

theorem envelope_sq_comparison (k i j : ℕ) (hij:i≤j) :
    envelope k j^2≤
      (powerConstant (2*k)*(1+Real.log (N i))^(2*k)/Real.sqrt (N i))*
        invCubeSqrt (N j) := by
  have hi := N_pos i
  have hj := N_pos j
  have hNi : 1≤N i := by unfold N; linarith [(Nat.cast_nonneg i : (0:ℝ)≤(i:ℝ))]
  have hNj : N i≤N j := by unfold N; exact_mod_cast (show i+1≤j+1 by omega)
  have hr : 1≤N j/N i := (le_div_iff₀ hi).2 (by simpa using hNj)
  have hli := Real.log_nonneg hNi
  have hlr := Real.log_nonneg hr
  have hl : 1+Real.log (N j)≤
      (1+Real.log (N i))*(1+Real.log (N j/N i)) := by
    rw [Real.log_div (ne_of_gt hj) (ne_of_gt hi)]
    have hdiff : 0≤Real.log (N j)-Real.log (N i) := by
      rwa [Real.log_div (ne_of_gt hj) (ne_of_gt hi)] at hlr
    nlinarith [mul_nonneg hli hdiff]
  have hh : Hardy.harmonic (j+1)≤1+Real.log (N j) := by
    simpa [N,Nat.cast_succ] using Hardy.harmonic_log (j+1) (by omega)
  have hp := pow_le_pow_left₀ (Hardy.harmonic_nonneg _) (hh.trans hl) (2*k)
  rw [mul_pow] at hp
  have hlog := log_power_sqrt (2*k) (N j/N i) hr
  have hpow : Hardy.harmonic (j+1)^(2*k)≤
      (1+Real.log (N i))^(2*k)*(powerConstant (2*k)*Real.sqrt (N j/N i)) :=
    hp.trans (mul_le_mul_of_nonneg_left hlog (by positivity))
  have hs_i := Real.sqrt_pos.2 hi
  have hs_j := Real.sqrt_pos.2 hj
  have hratio : Real.sqrt (N j/N i)=Real.sqrt (N j)/Real.sqrt (N i) := by
    exact Real.sqrt_div hj.le _
  rw [hratio] at hpow
  unfold envelope invCubeSqrt
  rw [div_pow,←pow_mul,show k*2=2*k by omega]
  calc
    _ ≤ ((1+Real.log (N i))^(2*k)*(powerConstant (2*k)*
        (Real.sqrt (N j)/Real.sqrt (N i))))/(N j)^2 :=
      div_le_div_of_nonneg_right hpow (sq_nonneg _)
    _ = _ := by
      have hs := Real.sq_sqrt hj.le
      field_simp [ne_of_gt hi,ne_of_gt hj,ne_of_gt hs_i,ne_of_gt hs_j]
      linear_combination (1+Real.log (N i))^(2*k)*powerConstant (2*k)*Real.sqrt (N i)*N j*hs

def tailBound (k i : ℕ) : ℝ :=
  6*powerConstant (2*k)*(1+Real.log (N i))^(2*k)/N i

theorem squared_envelope_tail (k i T : ℕ) :
    (∑ t∈Finset.range T,envelope k (i+t)^2)≤tailBound k i := by
  let C := powerConstant (2*k)*(1+Real.log (N i))^(2*k)/Real.sqrt (N i)
  have hC:0≤C := by
    have hl := Real.log_nonneg
      (show 1≤N i by unfold N; linarith [(Nat.cast_nonneg i : (0:ℝ)≤(i:ℝ))])
    dsimp [C]
    exact div_nonneg (mul_nonneg (powerConstant_pos _).le (pow_nonneg (by linarith) _))
      (Real.sqrt_nonneg _)
  calc
    _ ≤ ∑ t∈Finset.range T,C*invCubeSqrt (N (i+t)) :=
      Finset.sum_le_sum (fun t _=>envelope_sq_comparison k i (i+t) (by omega))
    _ = C*∑ t∈Finset.range T,invCubeSqrt (N (i+t)) := by rw [Finset.mul_sum]
    _ ≤ C*(6/Real.sqrt (N i)) :=
      mul_le_mul_of_nonneg_left (inverse_cube_tail_upper i T) hC
    _ = _ := by
      unfold tailBound C
      have hs := Real.mul_self_sqrt (N_pos i).le
      rw [div_mul_div_comm,hs]
      ring

theorem inv_sqrt_vanishes : Vanishes (fun i=>1/Real.sqrt (N i)) := by
  intro ε hε
  obtain ⟨k,hk⟩ := exists_nat_gt ((1/ε)^2)
  refine ⟨k,fun i hi=>?_⟩
  have hcast : (k:ℝ)≤ i := by exact_mod_cast hi
  have hN : (1/ε)^2<N i := by unfold N; linarith
  have hpos : 0<1/ε := by positivity
  have hs : 0<Real.sqrt (N i) := Real.sqrt_pos.2 (N_pos i)
  have hsq := Real.sq_sqrt (N_pos i).le
  have hlt : 1/ε<Real.sqrt (N i) := by
    by_contra hnot
    have hle : Real.sqrt (N i)≤1/ε := le_of_not_gt hnot
    nlinarith [mul_nonneg (sub_nonneg.mpr hle) (add_nonneg hpos.le hs.le)]
  rw [abs_of_nonneg (div_nonneg zero_le_one hs.le)]
  apply (div_lt_iff₀ hs).2
  have hh := (div_lt_iff₀ hε).1 hlt
  simpa [mul_comm] using hh

theorem tailBound_nonneg (k i : ℕ) : 0≤tailBound k i := by
  have hl := Real.log_nonneg
    (show 1≤N i by unfold N; linarith [(Nat.cast_nonneg i : (0:ℝ)≤(i:ℝ))])
  unfold tailBound
  exact div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (powerConstant_pos _).le)
    (pow_nonneg (by linarith) _)) (N_pos i).le

theorem tailBound_vanishes (k : ℕ) : Vanishes (tailBound k) := by
  let C := 6*(powerConstant (2*k))^2
  apply vanishes_of_nonneg_le _ _ (tailBound_nonneg k) _
    (vanish_scale C _ inv_sqrt_vanishes)
  intro i
  have hi : 1≤N i := by unfold N; linarith [(Nat.cast_nonneg i : (0:ℝ)≤(i:ℝ))]
  have h := log_power_sqrt (2*k) (N i) hi
  have hs := Real.sqrt_pos.2 (N_pos i)
  have hsq := Real.sq_sqrt (N_pos i).le
  unfold tailBound
  calc
    _ ≤ (6*powerConstant (2*k)*(powerConstant (2*k)*Real.sqrt (N i)))/N i :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left h (mul_nonneg (by norm_num) (powerConstant_pos _).le))
        (N_pos i).le
    _ = C*(1/Real.sqrt (N i)) := by
      unfold C
      field_simp [ne_of_gt hs,ne_of_gt (N_pos i)]
      nlinarith only [hsq]

end
end LTIntRelease.Literature.ModernCausal.Tail
