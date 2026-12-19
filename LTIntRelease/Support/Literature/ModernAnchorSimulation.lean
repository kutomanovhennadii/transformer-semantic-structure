/- Shared formal support for the paper results. -/
import LTIntRelease.Support.Literature.ModernBOSCode

namespace LTIntRelease.Literature.ModernCausal.AnchorSimulation
open scoped BigOperators
open Classical LocalMaps HeadKernel DenseHeads DenseDecoder
noncomputable section

-- All auxiliary registers are ordinary residual coordinates. The anchor is
-- part of the fixed embedding and is never changed by a residual branch.
def pack {d : ℕ} (s : ℝ) (u : V d) : V (d+1) :=
  Fin.cases 1 (fun j=>s*u j)
def unpack {d : ℕ} (s : ℝ) (x : V (d+1)) : V d :=
  fun j=>x j.succ/s
@[simp] theorem pack_zero {d : ℕ} (s : ℝ) (u : V d) :
    pack s u 0=1 := rfl
@[simp] theorem pack_succ {d : ℕ} (s : ℝ) (u : V d) (j : Fin d) :
    pack s u j.succ=s*u j := rfl
theorem unpack_pack {d : ℕ} (s : ℝ) (hs:0<s) (u : V d) :
    unpack s (pack s u)=u := by
  funext j
  simp [unpack,ne_of_gt hs]
theorem pack_unpack {d : ℕ} (s : ℝ) (hs:0<s) (x : V (d+1)) (h:x 0=1) :
    pack s (unpack s x)=x := by
  funext j
  refine Fin.cases ?_ (fun j=>?_) j
  · simpa using h.symm
  · simp [unpack,ne_of_gt hs]
    field_simp [ne_of_gt hs]

def baseDen (d : ℕ) (ε : ℝ) : ℝ := Real.sqrt (1/((d:ℝ)+1)+ε)
def den {d : ℕ} (ε s : ℝ) (u : V d) : ℝ :=
  Real.sqrt ((1+s^2*(∑ j,u j^2))/((d:ℝ)+1)+ε)
def rho {d : ℕ} (ε s : ℝ) (u : V d) : ℝ := baseDen d ε/den ε s u

theorem baseDen_pos (d : ℕ) (ε : ℝ) (he:0<ε) : 0<baseDen d ε := by
  unfold baseDen
  positivity
theorem den_ge {d : ℕ} (ε s : ℝ) (u : V d) : baseDen d ε≤den ε s u := by
  unfold baseDen den
  apply Real.sqrt_le_sqrt
  have hsum : 0≤∑ j,u j^2 := Finset.sum_nonneg (fun j _=>sq_nonneg _)
  have h : 1≤1+s^2*(∑ j,u j^2) := by nlinarith [mul_nonneg (sq_nonneg s) hsum]
  exact add_le_add_right (div_le_div_of_nonneg_right h (by positivity)) _
theorem den_pos {d : ℕ} (ε s : ℝ) (he:0<ε) (u : V d) : 0<den ε s u :=
  (baseDen_pos d ε he).trans_le (den_ge ε s u)
theorem rho_range {d : ℕ} (ε s : ℝ) (he:0<ε) (u : V d) :
    0<rho ε s u ∧ rho ε s u≤1 := by
  unfold rho
  exact ⟨div_pos (baseDen_pos d ε he) (den_pos ε s he u),
    (div_le_iff₀ (den_pos ε s he u)).2 (by simpa using den_ge ε s u)⟩

theorem square_pack {d : ℕ} (s : ℝ) (u : V d) :
    (∑ i : Fin (d+1),pack s u i^2)=1+s^2*(∑ j,u j^2) := by
  rw [Fin.sum_univ_succ]
  simp only [pack_zero,one_pow,pack_succ,mul_pow,Finset.mul_sum]

def normPack {d : ℕ} (ε : ℝ) (he:0<ε) (s : ℝ) (u : V d) : V (d+1) :=
  evalMap (rms (fun _=>1) ε he) (pack s u)
theorem normPack_formula {d : ℕ} (ε : ℝ) (he:0<ε) (s : ℝ) (u : V d) (i : Fin (d+1)) :
    normPack ε he s u i=pack s u i/den ε s u := by
  unfold normPack den
  rw [rms_eval,square_pack]
  simp [Nat.cast_succ]

def rhoError (d : ℕ) (ε s R : ℝ) : ℝ :=
  s^2*(d:ℝ)*R^2/(((d:ℝ)+1)*(baseDen d ε)^2)

theorem rhoError_nonneg (d : ℕ) (ε s R : ℝ) : 0≤rhoError d ε s R := by
  unfold rhoError
  positivity

theorem rho_error {d : ℕ} (ε s R : ℝ) (he:0<ε) (hR:0≤R) (u : V d) (hu:Cube R u) :
    1-rho ε s u≤rhoError d ε s R := by
  let a:=baseDen d ε
  let b:=den ε s u
  have ha:0<a := baseDen_pos d ε he
  have hb:0<b := den_pos ε s he u
  have hab:a≤b := den_ge ε s u
  have ha2:a^2=1/((d:ℝ)+1)+ε := by
    exact Real.sq_sqrt (by positivity)
  have hb2:b^2=(1+s^2*(∑ j,u j^2))/((d:ℝ)+1)+ε := by
    have hsum : 0≤∑ j,u j^2 := Finset.sum_nonneg (fun j _=>sq_nonneg _)
    exact Real.sq_sqrt (by positivity)
  have hdiff : b^2-a^2=s^2*(∑ j,u j^2)/((d:ℝ)+1) := by
    rw [hb2,ha2]
    ring
  have hsum : (∑ j,u j^2)≤(d:ℝ)*R^2 := by
    calc
      _ ≤ ∑ _ : Fin d,R^2 := by
        apply Finset.sum_le_sum
        intro j _
        have hh := pow_le_pow_left₀ (abs_nonneg _) (hu j) 2
        simpa [sq_abs] using hh
      _ = _ := by simp
  have hfirst : 1-a/b≤(b^2-a^2)/a^2 := by
    have h1 : 1-a/b=(b-a)/b := by field_simp [ne_of_gt hb]
    rw [h1]
    apply (div_le_div_iff₀ hb (sq_pos_of_pos ha)).2
    have h2 : 0≤b-a := sub_nonneg.mpr hab
    have h3 : a^2≤b*(b+a) := by
      nlinarith [mul_nonneg hb.le ha.le,mul_nonneg h2 (add_nonneg hb.le ha.le)]
    have h4 := mul_le_mul_of_nonneg_left h3 h2
    nlinarith only [h4]
  change 1-a/b≤_
  apply hfirst.trans
  rw [hdiff]
  unfold rhoError
  have h1 := mul_le_mul_of_nonneg_left hsum (sq_nonneg s)
  have h2 := div_le_div_of_nonneg_right h1
    (show 0≤((d:ℝ)+1)*a^2 by positivity)
  simpa [div_div,mul_assoc,a] using h2

def siluValue (x : ℝ) : ℝ := x/(1+Real.exp (-x))
def scaledSiLU (k x : ℝ) : ℝ := siluValue (k*x)/k

-- Global bound, not merely uniform on a compact interval.
theorem scaled_silu_relu (k x : ℝ) (hk:0<k) :
    |scaledSiLU k x-BOSCode.relu x|≤1/k := by
  have hp : 0<1+Real.exp (-(k*x)) := by positivity
  have he : scaledSiLU k x=x/(1+Real.exp (-(k*x))) := by
    unfold scaledSiLU siluValue
    field_simp [ne_of_gt hk,ne_of_gt hp]
    ring
  rw [he]
  unfold BOSCode.relu
  by_cases hx:0≤x
  · rw [max_eq_right hx]
    have hpos : 0<1+Real.exp (k*x) := by positivity
    have hd : x/(1+Real.exp (-(k*x)))-x= -(x/(1+Real.exp (k*x))) := by
      rw [Real.exp_neg]
      field_simp [ne_of_gt (Real.exp_pos (k*x)),ne_of_gt hpos]
      <;> ring
    rw [hd,abs_neg,abs_of_nonneg (div_nonneg hx hpos.le)]
    apply (div_le_div_iff₀ hpos hk).2
    nlinarith [Real.add_one_le_exp (k*x)]
  · rw [max_eq_left (le_of_not_ge hx),sub_zero,abs_div,abs_of_nonpos (le_of_not_ge hx),
      abs_of_pos hp]
    apply (div_le_div_iff₀ hp hk).2
    nlinarith [Real.add_one_le_exp (-(k*x))]

theorem relu_scale (ρ x : ℝ) (hρ:0≤ρ) :
    BOSCode.relu (ρ*x)=ρ*BOSCode.relu x := by
  unfold BOSCode.relu
  by_cases hx:0≤x
  · rw [max_eq_right hx,max_eq_right (mul_nonneg hρ hx)]
  · rw [max_eq_left (le_of_not_ge hx),max_eq_left (mul_nonpos_of_nonneg_of_nonpos hρ (le_of_not_ge hx)),mul_zero]

-- The normalized SwiGLU up branch contributes another factor rho.
theorem gate_error (ρ k x : ℝ) (hρ:0≤ρ) (hρ1:ρ≤1) (hk:0<k) :
    |ρ*scaledSiLU k (ρ*x)-BOSCode.relu x|≤1/k+2*(1-ρ)*|x| := by
  have he : ρ*scaledSiLU k (ρ*x)-BOSCode.relu x=
      ρ*(scaledSiLU k (ρ*x)-BOSCode.relu (ρ*x))+
        (ρ^2-1)*BOSCode.relu x := by
    rw [relu_scale ρ x hρ]
    ring
  rw [he]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_of_nonneg hρ]
  have hρ2 : ρ^2≤1 := by nlinarith [mul_nonneg hρ (sub_nonneg.mpr hρ1)]
  rw [abs_of_nonpos (sub_nonpos.mpr hρ2),
    abs_of_nonneg (show 0≤BOSCode.relu x from le_max_left 0 x)]
  have h1 := mul_le_mul_of_nonneg_left (scaled_silu_relu k (ρ*x) hk) hρ
  have h2 : ρ*(1/k)≤1/k := by simpa using mul_le_mul_of_nonneg_right hρ1 (by positivity : 0≤1/k)
  have hx : BOSCode.relu x≤|x| := max_le (abs_nonneg _) (le_abs_self _)
  have h3 : (1-ρ^2)*BOSCode.relu x≤(1-ρ^2)*|x| :=
    mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr hρ2)
  have h4 : 1-ρ^2≤2*(1-ρ) := by nlinarith [sq_nonneg (1-ρ)]
  have h5 := mul_le_mul_of_nonneg_right h4 (abs_nonneg x)
  linarith

-- Affine map over the ordinary unscaled signal registers.
def affineValue {d : ℕ} (w : Fin d→ℝ) (b : ℝ) (u : V d) : ℝ :=
  b+∑ j,w j*u j

-- Actual affine projection acting on RMS-normalized augmented registers.
-- Bias is represented by the unchanged anchor, not supplied at runtime.
def liftRead {d : ℕ} {J : Type*} (s c : ℝ) (W : J→Fin d→ℝ) (b : J→ℝ) :
    LocalMap (Fin (d+1)) J :=
  affine (fun j=>Fin.cases (c*b j) (fun i=>c/s*W j i)) (fun _=>0)

theorem liftRead_eval {d : ℕ} {J : Type*} (ε : ℝ) (he:0<ε) (s : ℝ) (hs:0<s)
    (W : J→Fin d→ℝ) (b : J→ℝ) (u : V d) (j : J) :
    evalMap (liftRead s (baseDen d ε) W b) (normPack ε he s u) j=
      rho ε s u*affineValue (W j) (b j) u := by
  unfold liftRead
  rw [affine_eval,zero_add,Fin.sum_univ_succ]
  simp only [Fin.cases_zero,Fin.cases_succ,normPack_formula,pack_zero,pack_succ]
  have hterm : ∀ i : Fin d,baseDen d ε/s*W j i*(s*u i/den ε s u)=
      (baseDen d ε/den ε s u)*(W j i*u i) := by
    intro i
    field_simp [ne_of_gt hs,ne_of_gt (den_pos ε s he u)]
    ring
  simp_rw [hterm]
  rw [←Finset.mul_sum]
  unfold rho affineValue
  ring

structure FFSpec (d : ℕ) where
  width : ℕ
  W : Fin width→Fin d→ℝ
  bias : Fin width→ℝ
  out : Fin d→Fin width→ℝ

def idealFF {d : ℕ} (F : FFSpec d) (u : V d) : V d :=
  fun j=>∑ h,F.out j h*BOSCode.relu (affineValue (F.W h) (F.bias h) u)

def affineRadius {d : ℕ} (w : Fin d→ℝ) (b R : ℝ) : ℝ :=
  |b|+(∑ j,|w j|)*R

theorem affineValue_bound {d : ℕ} (w : Fin d→ℝ) (b R : ℝ) (u : V d)
    (hR:0≤R) (hu:Cube R u) : |affineValue w b u|≤affineRadius w b R := by
  unfold affineValue affineRadius
  apply (abs_add_le _ _).trans
  apply add_le_add_left
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum (fun i _=>by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hu i) (abs_nonneg _))

-- Genuine finite SwiGLU module: gate and up are affine, down is affine.
-- Anchor row of down projection is zero; signal rows carry scale s/k.
def actualFF {d : ℕ} (F : FFSpec d) (ε s k : ℝ) : LocalMap (Fin (d+1)) (Fin (d+1)) :=
  swiglu
    (liftRead s (baseDen d ε) (fun h j=>k*F.W h j) (fun h=>k*F.bias h))
    (liftRead s (baseDen d ε) (fun (_ : Fin F.width) (_ : Fin d)=>0) (fun _=>1))
    (affine (fun i=>Fin.cases (fun _=>0) (fun j h=>s/k*F.out j h) i) (fun _=>0))

theorem actualFF_formula {d : ℕ} (F : FFSpec d) (ε s k : ℝ)
    (he:0<ε) (hs:0<s) (hk:0<k) (u : V d) :
    evalMap (actualFF F ε s k) (normPack ε he s u)=
      Fin.cases 0 (fun j=>s*∑ h,F.out j h*
        (rho ε s u*scaledSiLU k (rho ε s u*affineValue (F.W h) (F.bias h) u))) := by
  unfold actualFF
  rw [swiglu_eval]
  have hgate : ∀ h : Fin F.width,
      evalMap (liftRead s (baseDen d ε) (fun h j=>k*F.W h j) (fun h=>k*F.bias h))
        (normPack ε he s u) h=k*(rho ε s u*affineValue (F.W h) (F.bias h) u) := by
    intro h
    rw [liftRead_eval ε he s hs]
    unfold affineValue
    simp_rw [mul_assoc]
    rw [←Finset.mul_sum]
    ring
  have hup : ∀ h : Fin F.width,
      evalMap (liftRead s (baseDen d ε) (fun (_ : Fin F.width) (_ : Fin d)=>0) (fun _=>1))
        (normPack ε he s u) h=rho ε s u := by
    intro h
    rw [liftRead_eval ε he s hs]
    simp [affineValue]
  funext i
  rw [affine_eval]
  refine Fin.cases ?_ (fun j=>?_) i
  · simp
  · simp only [Fin.cases_succ,zero_add]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro h _
    change _ = s*(F.out j h*(rho ε s u*scaledSiLU k
      (rho ε s u*affineValue (F.W h) (F.bias h) u)))
    simp only [evalMap] at hgate hup
    rw [hgate,hup]
    unfold scaledSiLU siluValue
    ring

def decodedFF {d : ℕ} (F : FFSpec d) (ε s k : ℝ) (u : V d) : V d :=
  fun j=>∑ h,F.out j h*(rho ε s u*scaledSiLU k
    (rho ε s u*affineValue (F.W h) (F.bias h) u))

def ffError {d : ℕ} (F : FFSpec d) (ε s k R : ℝ) (j : Fin d) : ℝ :=
  ∑ h,|F.out j h| *(1/k+2*rhoError d ε s R*affineRadius (F.W h) (F.bias h) R)

theorem decodedFF_error {d : ℕ} (F : FFSpec d) (ε s k R : ℝ)
    (he:0<ε) (hk:0<k) (hR:0≤R) (u : V d) (hu:Cube R u) (j : Fin d) :
    |decodedFF F ε s k u j-idealFF F u j|≤ffError F ε s k R j := by
  have hρ := rho_range ε s he u
  have hE := rho_error ε s R he hR u hu
  unfold decodedFF idealFF ffError
  rw [←Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro h _
  rw [←mul_sub,abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  apply (gate_error _ _ _ hρ.1.le hρ.2 hk).trans
  apply add_le_add_left
  have hB := affineValue_bound (F.W h) (F.bias h) R u hR hu
  have h1 := mul_le_mul hE hB (abs_nonneg _) (rhoError_nonneg d ε s R)
  linarith

-- Uniform mean stage: normalized values are rho times an affine function.
structure MeanSpec (d : ℕ) where
  W : Fin d→Fin d→ℝ
  bias : Fin d→ℝ

def idealMean {d : ℕ} (F : MeanSpec d) (u : State d) (i : ℕ) : V d :=
  fun j=>Hardy.mean i (fun t=>affineValue (F.W j) (F.bias j) (u t))
def decodedMean {d : ℕ} (F : MeanSpec d) (ε s : ℝ) (u : State d) (i : ℕ) : V d :=
  fun j=>Hardy.mean i (fun t=>rho ε s (u t)*affineValue (F.W j) (F.bias j) (u t))

theorem mean_abs_bound (i : ℕ) (f : ℕ→ℝ) (B : ℝ)
    (hB:0≤B) (h:∀ j≤ i,|f j|≤B) : |Hardy.mean i f|≤B := by
  unfold Hardy.mean
  rw [abs_div,abs_of_pos (Hardy.N_pos i)]
  apply (div_le_iff₀ (Hardy.N_pos i)).2
  calc
    _ ≤ ∑ j∈Hardy.mask i,|f j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _∈Hardy.mask i,B := Finset.sum_le_sum (fun j hj=>
      h j (by simpa [Hardy.mask,Nat.lt_succ_iff] using hj))
    _ = _ := by simp [Hardy.card_mask,mul_comm]

theorem decodedMean_error {d : ℕ} (F : MeanSpec d) (ε s R : ℝ) (he:0<ε) (hR:0≤R)
    (u : State d) (hu:∀ t,Cube R (u t)) (i : ℕ) (j : Fin d) :
    |decodedMean F ε s u i j-idealMean F u i j|≤
      rhoError d ε s R*affineRadius (F.W j) (F.bias j) R := by
  unfold decodedMean idealMean
  have heq : Hardy.mean i (fun t=>rho ε s (u t)*affineValue (F.W j) (F.bias j) (u t))-
      Hardy.mean i (fun t=>affineValue (F.W j) (F.bias j) (u t))=
      Hardy.mean i (fun t=>(rho ε s (u t)-1)*affineValue (F.W j) (F.bias j) (u t)) := by
    unfold Hardy.mean
    rw [←sub_div,←Finset.sum_sub_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro t _
    ring
  rw [heq]
  apply mean_abs_bound
  · unfold affineRadius
    exact mul_nonneg (rhoError_nonneg d ε s R)
      (add_nonneg (abs_nonneg _) (mul_nonneg (Finset.sum_nonneg (fun i _=>abs_nonneg _)) hR))
  · intro t _
    rw [abs_mul,abs_of_nonpos (sub_nonpos.mpr (rho_range ε s he (u t)).2),neg_sub]
    exact mul_le_mul (rho_error ε s R he hR (u t) (hu t))
      (affineValue_bound _ _ R (u t) hR (hu t)) (abs_nonneg _) (rhoError_nonneg _ _ _ _)

end
end LTIntRelease.Literature.ModernCausal.AnchorSimulation
