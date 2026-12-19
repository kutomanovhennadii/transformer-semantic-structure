/- Shared formal support for the paper results. -/
import LTIntRelease.Support.Literature.CausalResourceCore
import LTIntRelease.Support.ScalingBounds

namespace LTIntRelease.Literature.CausalPrediction.Resources
open scoped BigOperators
open Classical
noncomputable section

def N (i : ℕ) : ℝ := (i:ℝ)+1
def mean (i : ℕ) (f : ℕ → ℝ) : ℝ := (∑ j ∈ mask i, f j)/N i
theorem N_pos (i : ℕ) : 0 < N i := by unfold N; positivity
theorem card_mask (i : ℕ) : ((mask i).card:ℝ)=N i := by simp [mask,N]

-- Elementary exponential Lipschitz bound on a bounded interval.
-- No differentiation, no assumption of unchanged attention weights.
theorem exp_diff_le (a b S : ℝ) (ha : a ≤ S) (hb : b ≤ S) :
    |Real.exp a-Real.exp b| ≤ Real.exp S*|a-b| := by
  have oneSide : ∀ u v : ℝ, v ≤ u → u ≤ S →
      Real.exp u-Real.exp v ≤ Real.exp S*(u-v) := by
    intro u v hv hu
    have he := Real.add_one_le_exp (v-u)
    have hm := mul_le_mul_of_nonneg_left he (Real.exp_pos u).le
    rw [← Real.exp_add] at hm
    have h' : u+(v-u)=v := by ring
    rw [h'] at hm
    calc
      Real.exp u-Real.exp v ≤ Real.exp u*(u-v) := by nlinarith
      _ ≤ Real.exp S*(u-v) := mul_le_mul_of_nonneg_right
        (Real.exp_le_exp.mpr hu) (sub_nonneg.mpr hv)
  rcases le_total b a with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr h)),
      abs_of_nonneg (sub_nonneg.mpr h)]
    exact oneSide a b h ha
  · rw [abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_exp.mpr h)),
      abs_of_nonpos (sub_nonpos.mpr h)]
    simpa only [neg_sub] using oneSide b a h hb

-- E01/S3: reuse exactly the verified scalar normalized mean (universe 0;
-- all actual indices here are Nat). No architecture identification needed.
def scalarMean {I : Type} (s : Finset I) (k x : I → ℝ) : ℝ :=
  LTIntRelease.Propagation.mean s k x

theorem scalarMean_abs {I : Type} (s : Finset I) (k x : I → ℝ) (R : ℝ)
    (hk : ∀ j ∈ s, 0 ≤ k j) (hden : 0 < ∑ j ∈ s,k j)
    (hx : ∀ j ∈ s, |x j| ≤ R) : |scalarMean s k x| ≤ R := by
  let Z := ∑ j ∈ s,k j
  have hw : ∀ j ∈ s, 0 ≤ k j/Z :=
    fun j hj => div_nonneg (hk j hj) hden.le
  have hs : (∑ j ∈ s,k j/Z)=1 := by
    rw [← Finset.sum_div]
    exact div_self (ne_of_gt hden)
  have he : scalarMean s k x = ∑ j ∈ s,(k j/Z)*x j := by
    unfold scalarMean LTIntRelease.Propagation.mean
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro j hj
    dsimp [Z]
    ring
  rw [he]
  exact LTIntRelease.ScalingBounds.weighted_abs_bound s (fun j => k j/Z) x R hw hs hx

-- Direct use of the exact finite-change identity verified in E01/S3 M-019.
theorem scalarMean_exact_moving {I : Type} (s : Finset I)
    (k l x y : I → ℝ) (hk : (∑ j ∈ s,k j) ≠ 0)
    (hl : (∑ j ∈ s,l j) ≠ 0) :
    scalarMean s k x-scalarMean s l y =
      ((∑ j ∈ s,(k j-l j)*(y j-scalarMean s l y))+
        ∑ j ∈ s,k j*(x j-y j))/(∑ j ∈ s,k j) := by
  exact LTIntRelease.Propagation.mean_exact_moving s l k y x hl hk

-- Normalized, variable-weight means. The centered term from E01 is
-- bounded by 2*V; the moving-value term is separate and exact.
theorem scalarMean_delta {I : Type} (s : Finset I)
    (k l x y d : I → ℝ) (E c V D K q : ℝ)
    (hc : 0 < c) (hE : 0 ≤ E) (hV : 0 ≤ V) (hD : 0 ≤ D)
    (hK : 0 ≤ K) (hq : 0 ≤ q) (hs : 0 < (s.card:ℝ))
    (hk : ∀ j ∈ s, c ≤ k j ∧ k j ≤ E)
    (hl : ∀ j ∈ s, c ≤ l j)
    (hy : ∀ j ∈ s, |y j| ≤ V)
    (hd : ∀ j ∈ s, 0 ≤ d j)
    (hxy : ∀ j ∈ s, |x j-y j| ≤ D*d j)
    (hkl : ∀ j ∈ s, |k j-l j| ≤ K*(q+d j)) :
    |scalarMean s k x-scalarMean s l y| ≤
      ((E*D+2*V*K)*(∑ j ∈ s,d j)+2*V*K*q*(s.card:ℝ))/(c*(s.card:ℝ)) := by
  have hmin (f : I → ℝ) (hf : ∀ j ∈ s,c ≤ f j) :
      c*(s.card:ℝ) ≤ ∑ j ∈ s,f j := by
    have h := Finset.sum_le_sum (s := s) (fun j hj => hf j hj)
    simpa [mul_comm] using h
  have hkden := hmin k (fun j hj => (hk j hj).1)
  have hlden := hmin l hl
  have hkp : 0 < ∑ j ∈ s,k j := (mul_pos hc hs).trans_le hkden
  have hlp : 0 < ∑ j ∈ s,l j := (mul_pos hc hs).trans_le hlden
  have hymean := scalarMean_abs s l y V (fun j hj => hc.le.trans (hl j hj)) hlp hy
  have hcenter (j : I) (hj : j ∈ s) :
      |y j-scalarMean s l y| ≤ 2*V := by
    have h : |y j-scalarMean s l y| ≤ |y j|+|scalarMean s l y| := by
      simpa [sub_eq_add_neg] using abs_add_le (y j) (-scalarMean s l y)
    linarith [h,hy j hj,hymean]
  have hweights :
      |∑ j ∈ s,(k j-l j)*(y j-scalarMean s l y)| ≤
        (2*V*K)*(q*(s.card:ℝ)+∑ j ∈ s,d j) := by
    calc
      _ ≤ ∑ j ∈ s,|(k j-l j)*(y j-scalarMean s l y)| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ s,(2*V*K)*(q+d j) := by
        apply Finset.sum_le_sum
        intro j hj
        rw [abs_mul]
        have h := mul_le_mul (hkl j hj) (hcenter j hj) (abs_nonneg _)
          (mul_nonneg hK (add_nonneg hq (hd j hj)))
        exact h.trans (le_of_eq (by ring))
      _ = (2*V*K)*(∑ j ∈ s,(q+d j)) := by rw [Finset.mul_sum]
      _ = _ := by rw [Finset.sum_add_distrib]; simp [mul_comm]
  have hvalues :
      |∑ j ∈ s,k j*(x j-y j)| ≤ (E*D)*(∑ j ∈ s,d j) := by
    calc
      _ ≤ ∑ j ∈ s,|k j*(x j-y j)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ s,(E*D)*d j := by
        apply Finset.sum_le_sum
        intro j hj
        rw [abs_mul,abs_of_nonneg (hc.le.trans (hk j hj).1)]
        have h := mul_le_mul (hk j hj).2 (hxy j hj) (abs_nonneg _) hE
        exact h.trans (le_of_eq (by ring))
      _ = _ := by rw [Finset.mul_sum]
  have htotal :
      |(∑ j ∈ s,(k j-l j)*(y j-scalarMean s l y))+
          ∑ j ∈ s,k j*(x j-y j)| ≤
        (E*D+2*V*K)*(∑ j ∈ s,d j)+2*V*K*q*(s.card:ℝ) := by
    apply (abs_add_le _ _).trans
    exact (add_le_add hweights hvalues).trans (le_of_eq (by ring))
  rw [scalarMean_exact_moving s k l x y (ne_of_gt hkp) (ne_of_gt hlp),
    abs_div,abs_of_pos hkp]
  apply (div_le_div_of_nonneg_right htotal hkp.le).trans
  have hsum : 0 ≤ ∑ j ∈ s,d j := Finset.sum_nonneg hd
  exact div_le_div_of_nonneg_left (by positivity) (mul_pos hc hs) hkden

def boundScore (A : Attention) (R : ℝ) : ℝ :=
  matMag A.Q*matMag A.K*R^2/Real.sqrt 2

def scoreSlope (A : Attention) (R : ℝ) : ℝ :=
  matMag A.Q*matMag A.K*R/Real.sqrt 2

theorem score_bound (A : Attention) (x y : Vec2) (R : ℝ) (hR : 0 ≤ R)
    (hx : mag x ≤ R) (hy : mag y ≤ R) : |score A x y| ≤ boundScore A R := by
  unfold score boundScore
  rw [abs_div,abs_of_nonneg (Real.sqrt_nonneg _)]
  apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
  apply (dot_bound _ _).trans
  have h₁ := (mv_bound A.Q x).trans (mul_le_mul_of_nonneg_left hx (matMag_nonneg _))
  have h₂ := (mv_bound A.K y).trans (mul_le_mul_of_nonneg_left hy (matMag_nonneg _))
  have h := mul_le_mul h₁ h₂ (mag_nonneg _) (mul_nonneg (matMag_nonneg _) hR)
  nlinarith

theorem score_delta (A : Attention) (x u y v : Vec2) (R : ℝ) (hR : 0 ≤ R)
    (hx : mag x ≤ R) (hu : mag u ≤ R) (hy : mag y ≤ R) (hv : mag v ≤ R) :
    |score A x y-score A u v| ≤ scoreSlope A R*(delta x u+delta y v) := by
  unfold score scoreSlope
  rw [← sub_div,abs_div,abs_of_nonneg (Real.sqrt_nonneg _)]
  rw [div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
  apply (dot_delta_bound _ _ _ _).trans
  have h₁ := mul_le_mul (mv_delta_bound A.Q x u)
    ((mv_bound A.K y).trans (mul_le_mul_of_nonneg_left hy (matMag_nonneg _)))
    (mag_nonneg _) (mul_nonneg (matMag_nonneg _) (delta_nonneg _ _))
  have h₂ := mul_le_mul
    ((mv_bound A.Q u).trans (mul_le_mul_of_nonneg_left hu (matMag_nonneg _)))
    (mv_delta_bound A.K y v) (delta_nonneg _ _)
    (mul_nonneg (matMag_nonneg _) hR)
  nlinarith

def kernel (A : Attention) (x : State) (i j : ℕ) : ℝ :=
  Real.exp (score A (x i) (x j))

def avgV (A : Attention) (x : State) (i : ℕ) : Vec2 :=
  (scalarMean (mask i) (kernel A x i) (fun j => (mv A.V (x j)).1),
   scalarMean (mask i) (kernel A x i) (fun j => (mv A.V (x j)).2))

theorem attention_as_mean (A : Attention) (x : State) (i : ℕ) :
    attEval A x i=add (x i) (mv A.O (avgV A x i)) := by
  unfold attEval avgV scalarMean LTIntRelease.Propagation.mean
  congr 1
  apply congrArg (mv A.O)
  apply Prod.ext <;> simp only [Prod.fst,Prod.snd,Finset.sum_div] <;>
    apply Finset.sum_congr rfl <;> intro j hj <;>
    simp only [weight,hj,if_true,den,kernel] <;> ring

def Bounded (x : State) (R : ℝ) : Prop := ∀ i, mag (x i) ≤ R

theorem avgV_bound (A : Attention) (x : State) (i : ℕ) (R : ℝ)
    (hR : 0 ≤ R) (hx : Bounded x R) :
    mag (avgV A x i) ≤ 2*matMag A.V*R := by
  have hk : ∀ j ∈ mask i, 0 ≤ kernel A x i j := fun _ _ => (Real.exp_pos _).le
  have hden : 0 < ∑ j ∈ mask i,kernel A x i j := den_pos _ _ _
  have hv j := (mv_bound A.V (x j)).trans
    (mul_le_mul_of_nonneg_left (hx j) (matMag_nonneg _))
  have h₁ := scalarMean_abs (mask i) (kernel A x i) (fun j => (mv A.V (x j)).1)
    (matMag A.V*R) hk hden (fun j _ => (mag_fst _).trans (hv j))
  have h₂ := scalarMean_abs (mask i) (kernel A x i) (fun j => (mv A.V (x j)).2)
    (matMag A.V*R) hk hden (fun j _ => (mag_snd _).trans (hv j))
  unfold avgV mag
  linarith

def expHi (A : Attention) (R : ℝ) : ℝ := Real.exp (boundScore A R)
def expLo (A : Attention) (R : ℝ) : ℝ := Real.exp (-boundScore A R)
def kernelLip (A : Attention) (R : ℝ) : ℝ := expHi A R*scoreSlope A R

theorem scoreSlope_nonneg (A : Attention) (R : ℝ) (hR : 0 ≤ R) :
    0 ≤ scoreSlope A R := by
  unfold scoreSlope
  exact div_nonneg (mul_nonneg (mul_nonneg (matMag_nonneg _) (matMag_nonneg _)) hR)
    (Real.sqrt_nonneg _)

theorem kernel_bounds (A : Attention) (x : State) (i j : ℕ)
    (R : ℝ) (hR : 0 ≤ R) (hx : Bounded x R) :
    expLo A R ≤ kernel A x i j ∧ kernel A x i j ≤ expHi A R := by
  have h := abs_le.mp (score_bound A (x i) (x j) R hR (hx i) (hx j))
  exact ⟨Real.exp_le_exp.mpr h.1,Real.exp_le_exp.mpr h.2⟩

theorem kernel_delta (A : Attention) (x y : State) (i j : ℕ) (R : ℝ)
    (hR : 0 ≤ R) (hx : Bounded x R) (hy : Bounded y R) :
    |kernel A x i j-kernel A y i j| ≤
      kernelLip A R*(delta (x i) (y i)+delta (x j) (y j)) := by
  unfold kernel kernelLip expHi
  apply (exp_diff_le _ _ _ (le_trans (le_abs_self _) (score_bound _ _ _ R hR (hx i) (hx j)))
    (le_trans (le_abs_self _) (score_bound _ _ _ R hR (hy i) (hy j)))).trans
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (score_delta _ _ _ _ _ R hR (hx i) (hy i) (hx j) (hy j)) (Real.exp_pos _).le

def Cq (A : Attention) (R : ℝ) : ℝ :=
  2*(2*(matMag A.V*R)*kernelLip A R/expLo A R)
def Cm (A : Attention) (R : ℝ) : ℝ :=
  2*((expHi A R*matMag A.V+2*(matMag A.V*R)*kernelLip A R)/expLo A R)

theorem Cq_nonneg (A : Attention) (R : ℝ) (hR : 0 ≤ R) : 0 ≤ Cq A R := by
  unfold Cq kernelLip expHi expLo
  have := matMag_nonneg A.V
  have := scoreSlope_nonneg A R hR
  positivity

theorem Cm_nonneg (A : Attention) (R : ℝ) (hR : 0 ≤ R) : 0 ≤ Cm A R := by
  unfold Cm kernelLip expHi expLo
  have := matMag_nonneg A.V
  have := scoreSlope_nonneg A R hR
  positivity

theorem avgV_delta (A : Attention) (x y : State) (i : ℕ) (R : ℝ)
    (hR : 0 ≤ R) (hx : Bounded x R) (hy : Bounded y R) :
    delta (avgV A x i) (avgV A y i) ≤
      Cq A R*delta (x i) (y i)+Cm A R*mean i (fun j => delta (x j) (y j)) := by
  let d : ℕ → ℝ := fun j => delta (x j) (y j)
  let q := d i
  let K := kernelLip A R
  let V := matMag A.V*R
  let D := matMag A.V
  let E := expHi A R
  let c := expLo A R
  have hc : 0 < c := Real.exp_pos _
  have hE : 0 ≤ E := (Real.exp_pos _).le
  have hD : 0 ≤ D := matMag_nonneg _
  have hV : 0 ≤ V := mul_nonneg hD hR
  have hK : 0 ≤ K := mul_nonneg hE (scoreSlope_nonneg A R hR)
  have hcard : 0 < ((mask i).card:ℝ) := by rw [card_mask]; exact N_pos _
  have hv j : mag (mv A.V (y j)) ≤ V :=
    (mv_bound _ _).trans (mul_le_mul_of_nonneg_left (hy j) hD)
  have hd j : delta (mv A.V (x j)) (mv A.V (y j)) ≤ D*d j := mv_delta_bound _ _ _
  have h₁ := scalarMean_delta (mask i) (kernel A x i) (kernel A y i)
    (fun j => (mv A.V (x j)).1) (fun j => (mv A.V (y j)).1) d E c V D K q
    hc hE hV hD hK (delta_nonneg _ _) hcard
    (fun j _ => kernel_bounds A x i j R hR hx)
    (fun j _ => (kernel_bounds A y i j R hR hy).1)
    (fun j _ => (mag_fst _).trans (hv j)) (fun j _ => delta_nonneg _ _)
    (fun j _ => (mag_fst (sub (mv A.V (x j)) (mv A.V (y j)))).trans (hd j))
    (fun j _ => kernel_delta A x y i j R hR hx hy)
  have h₂ := scalarMean_delta (mask i) (kernel A x i) (kernel A y i)
    (fun j => (mv A.V (x j)).2) (fun j => (mv A.V (y j)).2) d E c V D K q
    hc hE hV hD hK (delta_nonneg _ _) hcard
    (fun j _ => kernel_bounds A x i j R hR hx)
    (fun j _ => (kernel_bounds A y i j R hR hy).1)
    (fun j _ => (mag_snd _).trans (hv j)) (fun j _ => delta_nonneg _ _)
    (fun j _ => (mag_snd (sub (mv A.V (x j)) (mv A.V (y j)))).trans (hd j))
    (fun j _ => kernel_delta A x y i j R hR hx hy)
  unfold delta avgV mag sub
  change _ + _ ≤ _
  apply (add_le_add h₁ h₂).trans
  rw [card_mask]
  unfold Cq Cm mean
  change _ ≤ 2*(2*V*K/c)*q+2*((E*D+2*V*K)/c)*((∑ j ∈ mask i,d j)/N i)
  have hN : N i ≠ 0 := ne_of_gt (N_pos i)
  have hc' : c ≠ 0 := ne_of_gt hc
  apply le_of_eq
  field_simp [hc',hN]
  <;> ring

def attRadius (A : Attention) (R : ℝ) : ℝ :=
  (1+2*matMag A.O*matMag A.V)*R

def blockRadius (B : Block) (R : ℝ) : ℝ :=
  ffLip B.ff*attRadius B.att R+ffBias B.ff

def blockLocal (B : Block) (R : ℝ) : ℝ :=
  ffLip B.ff*(1+matMag B.att.O*Cq B.att R)
def blockMean (B : Block) (R : ℝ) : ℝ :=
  ffLip B.ff*matMag B.att.O*Cm B.att R

theorem attRadius_nonneg (A : Attention) (R : ℝ) (hR : 0 ≤ R) :
    0 ≤ attRadius A R := by
  unfold attRadius
  have := matMag_nonneg A.O
  have := matMag_nonneg A.V
  positivity

theorem blockRadius_nonneg (B : Block) (R : ℝ) (hR : 0 ≤ R) :
    0 ≤ blockRadius B R :=
  add_nonneg (mul_nonneg (ffLip_nonneg _) (attRadius_nonneg _ _ hR)) (ffBias_nonneg _)

theorem blockLocal_nonneg (B : Block) (R : ℝ) (hR : 0 ≤ R) :
    0 ≤ blockLocal B R := by
  unfold blockLocal
  have := ffLip_nonneg B.ff
  have := matMag_nonneg B.att.O
  have := Cq_nonneg B.att R hR
  positivity

theorem blockMean_nonneg (B : Block) (R : ℝ) (hR : 0 ≤ R) :
    0 ≤ blockMean B R := by
  unfold blockMean
  exact mul_nonneg (mul_nonneg (ffLip_nonneg _) (matMag_nonneg _)) (Cm_nonneg _ _ hR)

theorem att_bound (A : Attention) (x : State) (R : ℝ) (hR : 0 ≤ R)
    (hx : Bounded x R) (i : ℕ) : mag (attEval A x i) ≤ attRadius A R := by
  rw [attention_as_mean]
  have h := (mag_add_le (x i) (mv A.O (avgV A x i))).trans (add_le_add (hx i)
    ((mv_bound A.O (avgV A x i)).trans (mul_le_mul_of_nonneg_left (avgV_bound A x i R hR hx)
      (matMag_nonneg A.O))))
  unfold attRadius
  exact h.trans (le_of_eq (by ring))

theorem block_bound (B : Block) (x : State) (R : ℝ) (hR : 0 ≤ R)
    (hx : Bounded x R) : Bounded (blockEval B x) (blockRadius B R) := by
  intro i
  exact ff_bound _ _ _ (attRadius_nonneg _ _ hR) (att_bound _ _ _ hR hx i)

theorem block_delta (B : Block) (x y : State) (R : ℝ)
    (hR : 0 ≤ R) (hx : Bounded x R) (hy : Bounded y R) (i : ℕ) :
    delta (blockEval B x i) (blockEval B y i) ≤
      blockLocal B R*delta (x i) (y i)+
      blockMean B R*mean i (fun j => delta (x j) (y j)) := by
  unfold blockEval
  apply (ff_delta _ _ _).trans
  have ha : delta (attEval B.att x i) (attEval B.att y i) ≤
      (1+matMag B.att.O*Cq B.att R)*delta (x i) (y i)+
      matMag B.att.O*Cm B.att R*mean i (fun j => delta (x j) (y j)) := by
    rw [attention_as_mean,attention_as_mean]
    unfold delta
    rw [sub_add_pair]
    have h := (mag_add_le (sub (x i) (y i))
      (sub (mv B.att.O (avgV B.att x i)) (mv B.att.O (avgV B.att y i)))).trans (add_le_add_left
      ((mv_delta_bound B.att.O (avgV B.att x i) (avgV B.att y i)).trans (mul_le_mul_of_nonneg_left
        (avgV_delta B.att x y i R hR hx hy) (matMag_nonneg B.att.O))) (mag (sub (x i) (y i))))
    change mag (add (sub (x i) (y i))
      (sub (mv B.att.O (avgV B.att x i)) (mv B.att.O (avgV B.att y i)))) ≤
      (1+matMag B.att.O*Cq B.att R)*delta (x i) (y i)+
      matMag B.att.O*Cm B.att R*mean i (fun j => delta (x j) (y j))
    change _ ≤ mag (sub (x i) (y i)) + matMag B.att.O *
      (Cq B.att R * delta (x i) (y i) + Cm B.att R * mean i (fun j => delta (x j) (y j))) at h
    exact h.trans (le_of_eq (by unfold delta; ring))
  have h := mul_le_mul_of_nonneg_left ha (ffLip_nonneg B.ff)
  unfold blockLocal blockMean
  exact h.trans (le_of_eq (by ring))

end
end LTIntRelease.Literature.CausalPrediction.Resources
