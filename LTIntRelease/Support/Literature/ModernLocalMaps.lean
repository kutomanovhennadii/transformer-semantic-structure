/- Shared formal support for the paper results. -/
import LTIntRelease.Support.Literature.ModernHeadKernel

namespace LTIntRelease.Literature.ModernCausal.LocalMaps
open scoped BigOperators
open Classical HeadKernel
noncomputable section

abbrev Vec (I : Type*) := I→ℝ
def Cube {I : Type*} (R : ℝ) (x : Vec I) : Prop := ∀ i,|x i| ≤ R

theorem coord_le_delta {I : Type*} [Fintype I] (x y : Vec I) (i : I) :
    |x i-y i| ≤ l1Delta x y := by
  unfold l1Delta
  exact Finset.single_le_sum (fun j _=>abs_nonneg (x j-y j)) (Finset.mem_univ i)

theorem abs_sub_triangle (x y z : ℝ) : |x-z| ≤ |x-y|+|y-z| := by
  rw [show x-z=(x-y)+(y-z) by ring]
  exact abs_add_le _ _

theorem mul_delta (x y u v X Y d e : ℝ)
    (hx:|x| ≤ X) (hv:|v| ≤ Y) (hxy:|x-y| ≤ d) (huv:|u-v| ≤ e) :
    |x*u-y*v| ≤ X*e+Y*d := by
  rw [show x*u-y*v=x*(u-v)+(x-y)*v by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul]
  exact add_le_add (mul_le_mul hx huv (abs_nonneg _) ((abs_nonneg _).trans hx))
    ((mul_le_mul hxy hv (abs_nonneg _) ((abs_nonneg _).trans hxy)).trans
      (le_of_eq (mul_comm _ _)))

theorem max_fixed_delta (c x y : ℝ) : |max c x-max c y| ≤ |x-y| := by
  by_cases hx:c ≤ x <;> by_cases hy:c ≤ y
  · simp [max_eq_right hx,max_eq_right hy]
  · rw [max_eq_right hx,max_eq_left (le_of_not_ge hy)]
    rw [abs_of_nonneg (sub_nonneg.mpr hx),abs_of_nonneg (sub_nonneg.mpr (by linarith))]
    linarith
  · rw [max_eq_left (le_of_not_ge hx),max_eq_right hy]
    rw [abs_of_nonpos (sub_nonpos.mpr hy),abs_of_nonpos (sub_nonpos.mpr (by linarith))]
    linarith
  · simp [max_eq_left (le_of_not_ge hx),max_eq_left (le_of_not_ge hy)]

-- Proof-carrying pointwise operations; concrete constructors below derive
-- all bounds from the actual formulas. A certificate is not an LLM axiom.
structure Scalar (I : Type*) [Fintype I] where
  eval : Vec I→ℝ
  radius : ℝ→ℝ
  lip : ℝ→ℝ
  radius_nonneg : ∀ R,0 ≤ R→0 ≤ radius R
  lip_nonneg : ∀ R,0 ≤ R→0 ≤ lip R
  bounded : ∀ R,0 ≤ R→∀ x,Cube R x→|eval x| ≤ radius R
  delta : ∀ R,0 ≤ R→∀ x y,Cube R x→Cube R y→
    |eval x-eval y| ≤ lip R*l1Delta x y

def constant {I : Type*} [Fintype I] (c : ℝ) : Scalar I where
  eval := fun _=>c
  radius := fun _=>|c|
  lip := fun _=>0
  radius_nonneg := fun _ _=>abs_nonneg _
  lip_nonneg := fun _ _=>le_rfl
  bounded := fun _ _ _ _=>le_rfl
  delta := by intros; simp

def coord {I : Type*} [Fintype I] (i : I) : Scalar I where
  eval := fun x=>x i
  radius := id
  lip := fun _=>1
  radius_nonneg := fun _ h=>h
  lip_nonneg := fun _ _=>zero_le_one
  bounded := fun _ _ x h=>h i
  delta := fun _ _ x y _ _=>by simpa using coord_le_delta x y i

def add {I : Type*} [Fintype I] (f g : Scalar I) : Scalar I where
  eval := fun x=>f.eval x+g.eval x
  radius := fun R=>f.radius R+g.radius R
  lip := fun R=>f.lip R+g.lip R
  radius_nonneg := fun R h=>add_nonneg (f.radius_nonneg R h) (g.radius_nonneg R h)
  lip_nonneg := fun R h=>add_nonneg (f.lip_nonneg R h) (g.lip_nonneg R h)
  bounded := fun R h x hx=>(abs_add_le _ _).trans
    (add_le_add (f.bounded R h x hx) (g.bounded R h x hx))
  delta := by
    intro R h x y hx hy
    rw [show f.eval x+g.eval x-(f.eval y+g.eval y)=
      (f.eval x-f.eval y)+(g.eval x-g.eval y) by ring]
    exact (abs_add_le _ _).trans ((add_le_add (f.delta R h x y hx hy)
      (g.delta R h x y hx hy)).trans (le_of_eq (by ring)))

def mul {I : Type*} [Fintype I] (f g : Scalar I) : Scalar I where
  eval := fun x=>f.eval x*g.eval x
  radius := fun R=>f.radius R*g.radius R
  lip := fun R=>f.radius R*g.lip R+g.radius R*f.lip R
  radius_nonneg := fun R h=>mul_nonneg (f.radius_nonneg R h) (g.radius_nonneg R h)
  lip_nonneg := fun R h=>add_nonneg
    (mul_nonneg (f.radius_nonneg R h) (g.lip_nonneg R h))
    (mul_nonneg (g.radius_nonneg R h) (f.lip_nonneg R h))
  bounded := by
    intro R h x hx
    rw [abs_mul]
    exact mul_le_mul (f.bounded R h x hx) (g.bounded R h x hx)
      (abs_nonneg _) (f.radius_nonneg R h)
  delta := by
    intro R h x y hx hy
    exact (mul_delta _ _ _ _ _ _ _ _ (f.bounded R h x hx) (g.bounded R h y hy)
      (f.delta R h x y hx hy) (g.delta R h x y hx hy)).trans (le_of_eq (by ring))

def scale {I : Type*} [Fintype I] (c : ℝ) (f : Scalar I) : Scalar I := mul (constant c) f

def sum {I J : Type*} [Fintype I] [Fintype J] (f : J→Scalar I) : Scalar I where
  eval := fun x=>∑ j,(f j).eval x
  radius := fun R=>∑ j,(f j).radius R
  lip := fun R=>∑ j,(f j).lip R
  radius_nonneg := fun R h=>Finset.sum_nonneg (fun j _=>(f j).radius_nonneg R h)
  lip_nonneg := fun R h=>Finset.sum_nonneg (fun j _=>(f j).lip_nonneg R h)
  bounded := fun R h x hx=>(Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum (fun j _=>(f j).bounded R h x hx))
  delta := by
    intro R h x y hx hy
    rw [←Finset.sum_sub_distrib]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum (fun j _=>(f j).delta R h x y hx hy)

def expMap {I : Type*} [Fintype I] (f : Scalar I) : Scalar I where
  eval := fun x=>Real.exp (f.eval x)
  radius := fun R=>Real.exp (f.radius R)
  lip := fun R=>Real.exp (f.radius R)*f.lip R
  radius_nonneg := fun _ _=>(Real.exp_pos _).le
  lip_nonneg := fun R h=>mul_nonneg (Real.exp_pos _).le (f.lip_nonneg R h)
  bounded := by
    intro R h x hx
    rw [abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr ((le_abs_self _).trans (f.bounded R h x hx))
  delta := by
    intro R h x y hx hy
    apply (LTIntRelease.Literature.CausalPrediction.Resources.exp_diff_le _ _ _
      ((le_abs_self _).trans (f.bounded R h x hx))
      ((le_abs_self _).trans (f.bounded R h y hy))).trans
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (f.delta R h x y hx hy) (Real.exp_pos _).le

def reluMap {I : Type*} [Fintype I] (f : Scalar I) : Scalar I where
  eval := fun x=>max 0 (f.eval x)
  radius := f.radius
  lip := f.lip
  radius_nonneg := f.radius_nonneg
  lip_nonneg := f.lip_nonneg
  bounded := by
    intro R h x hx
    rw [abs_of_nonneg (le_max_left _ _)]
    exact max_le (f.radius_nonneg R h) ((le_abs_self _).trans (f.bounded R h x hx))
  delta := fun R h x y hx hy=>(max_fixed_delta _ _ _).trans (f.delta R h x y hx hy)

theorem inverse_delta_floor (c x y : ℝ) (hc:0 < c) :
    |1/max c x-1/max c y| ≤ |x-y|/c^2 := by
  let u:=max c x
  let v:=max c y
  have hu:0 < u := hc.trans_le (le_max_left _ _)
  have hv:0 < v := hc.trans_le (le_max_left _ _)
  have he : |1/u-1/v|=|u-v|/(u*v) := by
    rw [show 1/u-1/v=(v-u)/(u*v) by field_simp [ne_of_gt hu,ne_of_gt hv] <;> ring]
    rw [abs_div,abs_sub_comm,abs_of_pos (mul_pos hu hv)]
  change |1/u-1/v| ≤ _
  rw [he]
  have hd : c^2 ≤ u*v := by
    rw [pow_two]
    exact mul_le_mul (le_max_left _ _) (le_max_left _ _) hc.le hu.le
  exact (div_le_div_of_nonneg_right (max_fixed_delta c x y) (mul_pos hu hv).le).trans
    (div_le_div_of_nonneg_left (abs_nonneg _) (sq_pos_of_pos hc) hd)

def invFloor {I : Type*} [Fintype I] (c : ℝ) (hc:0 < c) (f : Scalar I) : Scalar I where
  eval := fun x=>1/max c (f.eval x)
  radius := fun _=>1/c
  lip := fun R=>f.lip R/c^2
  radius_nonneg := fun _ _=>div_nonneg zero_le_one hc.le
  lip_nonneg := fun R h=>div_nonneg (f.lip_nonneg R h) (sq_nonneg _)
  bounded := by
    intro R h x hx
    have hp : 0 < max c (f.eval x) := hc.trans_le (le_max_left _ _)
    rw [abs_of_nonneg (div_nonneg zero_le_one hp.le)]
    exact div_le_div_of_nonneg_left zero_le_one hc (le_max_left _ _)
  delta := by
    intro R h x y hx hy
    exact (inverse_delta_floor c _ _ hc).trans
      ((div_le_div_of_nonneg_right (f.delta R h x y hx hy) (sq_nonneg c)).trans
        (le_of_eq (by ring)))

theorem sqrt_delta_floor (c x y : ℝ) (hc:0 < c) :
    |Real.sqrt (max c x)-Real.sqrt (max c y)| ≤ |x-y|/(2*Real.sqrt c) := by
  let u:=max c x
  let v:=max c y
  have hu:0 < u := hc.trans_le (le_max_left _ _)
  have hv:0 < v := hc.trans_le (le_max_left _ _)
  have hs:0 < Real.sqrt u+Real.sqrt v := by positivity
  have he : (Real.sqrt u-Real.sqrt v)*(Real.sqrt u+Real.sqrt v)=u-v := by
    nlinarith [Real.sq_sqrt hu.le,Real.sq_sqrt hv.le]
  have hab : |Real.sqrt u-Real.sqrt v|=|u-v|/(Real.sqrt u+Real.sqrt v) := by
    apply (eq_div_iff (ne_of_gt hs)).2
    rw [←abs_of_pos hs,←abs_mul,he]
  change |Real.sqrt u-Real.sqrt v| ≤ _
  rw [hab]
  have hlow : 2*Real.sqrt c ≤ Real.sqrt u+Real.sqrt v := by
    linarith [Real.sqrt_le_sqrt (show c ≤ u from le_max_left _ _),
      Real.sqrt_le_sqrt (show c ≤ v from le_max_left _ _)]
  exact (div_le_div_of_nonneg_right (max_fixed_delta c x y) hs.le).trans
    (div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) hlow)

def sqrtFloor {I : Type*} [Fintype I] (c : ℝ) (hc:0 < c) (f : Scalar I) : Scalar I where
  eval := fun x=>Real.sqrt (max c (f.eval x))
  radius := fun R=>Real.sqrt (max c (f.radius R))
  lip := fun R=>f.lip R/(2*Real.sqrt c)
  radius_nonneg := fun _ _=>Real.sqrt_nonneg _
  lip_nonneg := fun R h=>div_nonneg (f.lip_nonneg R h) (by positivity)
  bounded := by
    intro R h x hx
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_sqrt (max_le_max le_rfl ((le_abs_self _).trans (f.bounded R h x hx)))
  delta := by
    intro R h x y hx hy
    exact (sqrt_delta_floor c _ _ hc).trans
      ((div_le_div_of_nonneg_right (f.delta R h x y hx hy) (by positivity)).trans
        (le_of_eq (by ring)))

abbrev LocalMap (I J : Type*) [Fintype I] := J→Scalar I
def evalMap {I J : Type*} [Fintype I] (F : LocalMap I J) (x : Vec I) : Vec J :=
  fun j=>(F j).eval x
def mapRadius {I J : Type*} [Fintype I] [Fintype J] (F : LocalMap I J) (R : ℝ) : ℝ :=
  ∑ j,(F j).radius R
def mapLip {I J : Type*} [Fintype I] [Fintype J] (F : LocalMap I J) (R : ℝ) : ℝ :=
  ∑ j,(F j).lip R
theorem mapRadius_nonneg {I J : Type*} [Fintype I] [Fintype J]
    (F : LocalMap I J) (R : ℝ) (hR:0 ≤ R) : 0 ≤ mapRadius F R :=
  Finset.sum_nonneg (fun j _=>(F j).radius_nonneg R hR)
theorem mapLip_nonneg {I J : Type*} [Fintype I] [Fintype J]
    (F : LocalMap I J) (R : ℝ) (hR:0 ≤ R) : 0 ≤ mapLip F R :=
  Finset.sum_nonneg (fun j _=>(F j).lip_nonneg R hR)
theorem map_bounded {I J : Type*} [Fintype I] [Fintype J]
    (F : LocalMap I J) (R : ℝ) (hR:0 ≤ R) (x : Vec I) (hx:Cube R x) :
    Cube (mapRadius F R) (evalMap F x) := by
  intro j
  exact ((F j).bounded R hR x hx).trans
    (Finset.single_le_sum (fun k _=>(F k).radius_nonneg R hR) (Finset.mem_univ j))
theorem map_delta {I J : Type*} [Fintype I] [Fintype J]
    (F : LocalMap I J) (R : ℝ) (hR:0 ≤ R) (x y : Vec I) (hx:Cube R x) (hy:Cube R y) :
    l1Delta (evalMap F x) (evalMap F y) ≤ mapLip F R*l1Delta x y := by
  unfold l1Delta evalMap mapLip
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum (fun j _=>(F j).delta R hR x y hx hy)

def composeScalar {I J : Type*} [Fintype I] [Fintype J]
    (g : Scalar J) (F : LocalMap I J) : Scalar I where
  eval := fun x=>g.eval (evalMap F x)
  radius := fun R=>g.radius (mapRadius F R)
  lip := fun R=>g.lip (mapRadius F R)*mapLip F R
  radius_nonneg := fun R h=>g.radius_nonneg _ (mapRadius_nonneg F R h)
  lip_nonneg := fun R h=>mul_nonneg (g.lip_nonneg _ (mapRadius_nonneg F R h)) (mapLip_nonneg F R h)
  bounded := fun R h x hx=>g.bounded _ (mapRadius_nonneg F R h) _ (map_bounded F R h x hx)
  delta := by
    intro R h x y hx hy
    have hr:=mapRadius_nonneg F R h
    apply (g.delta _ hr _ _ (map_bounded F R h x hx) (map_bounded F R h y hy)).trans
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (map_delta F R h x y hx hy) (g.lip_nonneg _ hr)

def compose {I J K : Type*} [Fintype I] [Fintype J]
    (G : LocalMap J K) (F : LocalMap I J) : LocalMap I K :=
  fun k=>composeScalar (G k) F

def affine {I J : Type*} [Fintype I] (W : J→I→ℝ) (b : J→ℝ) : LocalMap I J :=
  fun j=>add (constant (b j)) (sum (fun i=>scale (W j i) (coord i)))

theorem affine_eval {I J : Type*} [Fintype I] (W : J→I→ℝ) (b : J→ℝ) (x : Vec I) (j : J) :
    evalMap (affine W b) x j=b j+∑ i,W j i*x i := rfl

def identity {I : Type*} [Fintype I] : LocalMap I I := coord
def meanScalar {I : Type*} [Fintype I] : Scalar I :=
  scale (1/(Fintype.card I:ℝ)) (sum (fun i : I=>coord i))
def squareMean {I : Type*} [Fintype I] : Scalar I :=
  scale (1/(Fintype.card I:ℝ)) (sum (fun i : I=>mul (coord i) (coord i)))

def rmsDen {I : Type*} [Fintype I] (ε : ℝ) (hε:0 < ε) : Scalar I :=
  sqrtFloor ε hε (add squareMean (constant ε))
def rms {I : Type*} [Fintype I] (g : Vec I) (ε : ℝ) (hε:0 < ε) : LocalMap I I :=
  fun i=>mul (scale (g i) (coord i))
    (invFloor (Real.sqrt ε) (Real.sqrt_pos.2 hε) (rmsDen ε hε))

theorem squareMean_eval {I : Type*} [Fintype I] (x : Vec I) :
    (squareMean : Scalar I).eval x=(∑ i,x i^2)/(Fintype.card I:ℝ) := by
  simp [squareMean,scale,mul,sum,coord,constant,pow_two,div_eq_mul_inv,mul_comm]
theorem rms_eval {I : Type*} [Fintype I] (g : Vec I) (ε : ℝ) (hε:0 < ε) (x : Vec I) (i : I) :
    evalMap (rms g ε hε) x i=
      g i*x i/Real.sqrt ((∑ j,x j^2)/(Fintype.card I:ℝ)+ε) := by
  have hs : 0 ≤ (∑ j,x j^2)/(Fintype.card I:ℝ) :=
    div_nonneg (Finset.sum_nonneg (fun j _=>sq_nonneg _)) (by positivity)
  have he : ε ≤ (∑ j,x j^2)/(Fintype.card I:ℝ)+ε := by linarith
  have hroot := Real.sqrt_le_sqrt he
  change g i*x i*(1/max (Real.sqrt ε)
      (Real.sqrt (max ε ((squareMean : Scalar I).eval x+ε))))=_
  rw [squareMean_eval,max_eq_right he,max_eq_right hroot]
  ring

def center {I : Type*} [Fintype I] : LocalMap I I :=
  fun i=>add (coord i) (scale (-1) meanScalar)
def layerNorm {I : Type*} [Fintype I] (g b : Vec I) (ε : ℝ) (hε:0 < ε) : LocalMap I I :=
  fun i=>add (composeScalar (rms g ε hε i) center) (constant (b i))

theorem center_eval {I : Type*} [Fintype I] (x : Vec I) (i : I) :
    evalMap center x i=x i-(∑ j,x j)/(Fintype.card I:ℝ) := by
  simp [center,evalMap,meanScalar,add,scale,mul,coord,sum,constant,div_eq_mul_inv]
  ring
theorem layerNorm_eval {I : Type*} [Fintype I] (g b : Vec I) (ε : ℝ) (hε:0 < ε)
    (x : Vec I) (i : I) :
    evalMap (layerNorm g b ε hε) x i=
      g i*(evalMap center x i)/Real.sqrt
        ((∑ j,(evalMap center x j)^2)/(Fintype.card I:ℝ)+ε)+b i := by
  change evalMap (rms g ε hε) (evalMap center x) i+b i=_
  rw [rms_eval]

def silu {I : Type*} [Fintype I] (f : Scalar I) : Scalar I :=
  mul f (invFloor 1 zero_lt_one (add (constant 1) (expMap (scale (-1) f))))

theorem silu_eval {I : Type*} [Fintype I] (f : Scalar I) (x : Vec I) :
    (silu f).eval x=f.eval x/(1+Real.exp (-f.eval x)) := by
  have he : 1 ≤ 1+Real.exp (-f.eval x) := by linarith [Real.exp_pos (-f.eval x)]
  change f.eval x*(1/max 1 (1+Real.exp (-1*f.eval x)))=_
  rw [neg_one_mul,max_eq_right he]
  ring

def swiglu {I J K : Type*} [Fintype I] [Fintype J]
    (gate up : LocalMap I J) (down : LocalMap J K) : LocalMap I K :=
  compose down (fun j=>mul (silu (gate j)) (up j))
theorem swiglu_eval {I J K : Type*} [Fintype I] [Fintype J]
    (gate up : LocalMap I J) (down : LocalMap J K) (x : Vec I) :
    evalMap (swiglu gate up down) x=evalMap down
      (fun j=>((gate j).eval x/(1+Real.exp (-(gate j).eval x)))*(up j).eval x) := by
  unfold swiglu evalMap compose composeScalar
  simp only [mul,silu_eval]
  rfl

end
end LTIntRelease.Literature.ModernCausal.LocalMaps
