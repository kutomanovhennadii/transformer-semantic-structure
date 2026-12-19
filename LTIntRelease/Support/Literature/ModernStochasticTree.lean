/- Shared formal support for the paper results. -/
import LTIntRelease.Support.Literature.ModernCausalSemantics

namespace LTIntRelease.Literature.ModernCausal.Stochastic
open scoped BigOperators
open Classical
noncomputable section

-- Finite distributions and finite trees. No external sampling oracle.
def Normalized {A : Type*} [Fintype A] (p : A→ℝ) : Prop :=
  (∀ a,0≤p a) ∧ ∑ a,p a=1

def affinity {A : Type*} [Fintype A] (p q : A→ℝ) : ℝ :=
  ∑ a,Real.sqrt (p a)*Real.sqrt (q a)
def deficit {A : Type*} [Fintype A] (p q : A→ℝ) : ℝ :=
  1-affinity p q

theorem affinity_nonneg {A : Type*} [Fintype A] (p q : A→ℝ) : 0≤affinity p q :=
  Finset.sum_nonneg (fun a _=>mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

theorem twice_deficit {A : Type*} [Fintype A] (p q : A→ℝ)
    (hp:Normalized p) (hq:Normalized q) :
    ∑ a,(Real.sqrt (p a)-Real.sqrt (q a))^2=2*deficit p q := by
  have he : ∀ a,(Real.sqrt (p a)-Real.sqrt (q a))^2=
      p a+q a-2*(Real.sqrt (p a)*Real.sqrt (q a)) := by
    intro a
    nlinarith [Real.sq_sqrt (hp.1 a),Real.sq_sqrt (hq.1 a)]
  simp_rw [he]
  rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,←Finset.mul_sum,hp.2,hq.2]
  unfold deficit affinity
  ring

theorem deficit_nonneg {A : Type*} [Fintype A] (p q : A→ℝ)
    (hp:Normalized p) (hq:Normalized q) : 0≤deficit p q := by
  have h := Finset.sum_nonneg (s:=(Finset.univ : Finset A))
    (fun a _=>sq_nonneg (Real.sqrt (p a)-Real.sqrt (q a)))
  rw [twice_deficit p q hp hq] at h
  linarith

theorem affinity_le_one {A : Type*} [Fintype A] (p q : A→ℝ)
    (hp:Normalized p) (hq:Normalized q) : affinity p q≤1 := by
  have h := deficit_nonneg p q hp hq
  unfold deficit at h
  linarith

def softmax {A : Type*} [Fintype A] (z : A→ℝ) (a : A) : ℝ :=
  Real.exp (z a)/(∑ b,Real.exp (z b))

theorem softmax_den_pos {A : Type*} [Fintype A] [Nonempty A] (z : A→ℝ) :
    0<∑ b,Real.exp (z b) := by
  let a : A := Classical.choice (inferInstance : Nonempty A)
  exact (Real.exp_pos _).trans_le (Finset.single_le_sum
    (fun b _=>(Real.exp_pos (z b)).le) (Finset.mem_univ a))

theorem softmax_pos {A : Type*} [Fintype A] [Nonempty A] (z : A→ℝ) (a : A) :
    0<softmax z a := div_pos (Real.exp_pos _) (softmax_den_pos z)

theorem softmax_normalized {A : Type*} [Fintype A] [Nonempty A] (z : A→ℝ) :
    Normalized (softmax z) := by
  refine ⟨fun a=>(softmax_pos z a).le,?_⟩
  unfold softmax
  rw [←Finset.sum_div,div_self (ne_of_gt (softmax_den_pos z))]

-- A direct ratio estimate, valid even when logits have no positive margin.
theorem exp_comparison (x y e : ℝ) (h:|x-y|≤e) :
    Real.exp (-e)*Real.exp x≤Real.exp y ∧
      Real.exp y≤Real.exp e*Real.exp x := by
  have hh := abs_le.mp h
  constructor
  · rw [←Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  · rw [←Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)

theorem denominator_comparison {A : Type*} [Fintype A] (z w : A→ℝ) (e : ℝ)
    (h:∀ a,|z a-w a|≤e) :
    Real.exp (-e)*(∑ a,Real.exp (z a))≤∑ a,Real.exp (w a) ∧
      (∑ a,Real.exp (w a))≤Real.exp e*(∑ a,Real.exp (z a)) := by
  constructor
  · rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun a _=>(exp_comparison _ _ _ (h a)).1)
  · rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun a _=>(exp_comparison _ _ _ (h a)).2)

theorem softmax_ratio_bounds {A : Type*} [Fintype A] [Nonempty A]
    (z w : A→ℝ) (e : ℝ) (h:∀ a,|z a-w a|≤e) (a : A) :
    Real.exp (-2*e)*softmax z a≤softmax w a ∧
      softmax w a≤Real.exp (2*e)*softmax z a := by
  let Z := ∑ b,Real.exp (z b)
  let W := ∑ b,Real.exp (w b)
  have hZ:0<Z := softmax_den_pos z
  have hW:0<W := softmax_den_pos w
  have hd := denominator_comparison z w e h
  change Real.exp (-e)*Z≤W ∧ W≤Real.exp e*Z at hd
  have hn := exp_comparison _ _ _ (h a)
  change Real.exp (-2*e)*(Real.exp (z a)/Z)≤Real.exp (w a)/W ∧
    Real.exp (w a)/W≤Real.exp (2*e)*(Real.exp (z a)/Z)
  constructor
  · apply (le_div_iff₀ hW).2
    calc
      _ ≤ (Real.exp (-2*e)*(Real.exp (z a)/Z))*(Real.exp e*Z) :=
        mul_le_mul_of_nonneg_left hd.2 (by positivity)
      _ = Real.exp (-e)*Real.exp (z a) := by
        have he : Real.exp (-2*e)*Real.exp e=Real.exp (-e) := by
          rw [←Real.exp_add]; congr 1; ring
        rw [←he]
        calc Real.exp (-2*e)*(Real.exp (z a)/Z)*(Real.exp e*Z)
            = Real.exp (-2*e)*Real.exp e*Real.exp (z a)*(Z/Z) := by ring
          _ = Real.exp (-2*e)*Real.exp e*Real.exp (z a) := by
            rw [div_self (ne_of_gt hZ),mul_one]
      _ ≤ _ := hn.1
  · apply (div_le_iff₀ hW).2
    calc
      Real.exp (w a) ≤ Real.exp e*Real.exp (z a) := hn.2
      _ = (Real.exp (2*e)*(Real.exp (z a)/Z))*(Real.exp (-e)*Z) := by
        have he : Real.exp (2*e)*Real.exp (-e)=Real.exp e := by
          rw [←Real.exp_add]; congr 1; ring
        rw [←he]
        calc Real.exp (2*e)*Real.exp (-e)*Real.exp (z a)
            = Real.exp (2*e)*Real.exp (-e)*Real.exp (z a)*(Z/Z) := by
              rw [div_self (ne_of_gt hZ),mul_one]
          _ = Real.exp (2*e)*(Real.exp (z a)/Z)*(Real.exp (-e)*Z) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hd.1 (by positivity)

theorem sqrt_ratio_bound {A : Type*} [Fintype A] [Nonempty A]
    (z w : A→ℝ) (e : ℝ) (he:0≤e) (h:∀ a,|z a-w a|≤e) (a : A) :
    |Real.sqrt (softmax z a)-Real.sqrt (softmax w a)|≤
      (Real.exp e-1)*Real.sqrt (softmax z a) := by
  have hratio := softmax_ratio_bounds z w e h a
  have hp := (softmax_pos z a).le
  have hq := (softmax_pos w a).le
  have h1 := Real.sqrt_le_sqrt hratio.1
  have h2 := Real.sqrt_le_sqrt hratio.2
  have hE (x : ℝ) : Real.sqrt (Real.exp (2*x))=Real.exp x := by
    rw [show Real.exp (2*x)=(Real.exp x)^2 from by
      rw [show 2*x=x+x by ring,Real.exp_add,pow_two]]
    rw [Real.sqrt_sq_eq_abs,abs_of_pos (Real.exp_pos _)]
  rw [Real.sqrt_mul (Real.exp_pos _).le,
    show Real.sqrt (Real.exp (-2*e))=Real.exp (-e) from by
      rw [show -2*e=2*(-e) by ring,hE]] at h1
  rw [Real.sqrt_mul (Real.exp_pos _).le,hE] at h2
  have hE1 : 1≤Real.exp e := by simpa using Real.exp_le_exp.mpr he
  have hEinv : Real.exp (-e)*Real.exp e=1 := by rw [←Real.exp_add]; simp
  have h3 : 1-Real.exp (-e)≤Real.exp e-1 := by
    have hs := sq_nonneg (Real.exp e-1)
    have hh := mul_le_mul_of_nonneg_left
      (show 2*Real.exp e≤(Real.exp e)^2+1 by nlinarith) (Real.exp_pos (-e)).le
    nlinarith [hEinv]
  apply abs_le.mpr
  constructor
  · linarith [h2]
  · have hh := mul_le_mul_of_nonneg_right h3 (Real.sqrt_nonneg (softmax z a))
    linarith [h1]

-- Conservative quadratic constant suffices for the uniform infinite-horizon limit.
theorem softmax_deficit_bound {A : Type*} [Fintype A] [Nonempty A]
    (z w : A→ℝ) (e : ℝ) (he:0≤e) (h:∀ a,|z a-w a|≤e) :
    deficit (softmax z) (softmax w)≤(Real.exp e-1)^2/2 := by
  have hp := softmax_normalized z
  have hq := softmax_normalized w
  have hE : 0≤Real.exp e-1 := by
    have h1 : 1≤Real.exp e := by simpa using Real.exp_le_exp.mpr he
    linarith
  have hs : ∑ a,(Real.sqrt (softmax z a)-Real.sqrt (softmax w a))^2≤
      (Real.exp e-1)^2 := by
    calc
      _ ≤ ∑ a,(Real.exp e-1)^2*softmax z a := by
        apply Finset.sum_le_sum
        intro a _
        have hh := pow_le_pow_left₀ (abs_nonneg _)
          (sqrt_ratio_bound z w e he h a) 2
        rw [sq_abs,mul_pow,Real.sq_sqrt (hp.1 a)] at hh
        exact hh
      _ = _ := by rw [←Finset.mul_sum,hp.2,mul_one]
  rw [twice_deficit _ _ hp hq] at hs
  linarith

theorem exp_sub_one_small (e : ℝ) (h0:0≤e) (h1:e≤1) :
    Real.exp e-1≤Real.exp 1*e := by
  have h := Real.add_one_le_exp (-e)
  have hp := mul_le_mul_of_nonneg_right h (Real.exp_pos e).le
  have he : Real.exp (-e)*Real.exp e=1 := by rw [←Real.exp_add]; simp
  rw [he] at hp
  have hm := mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr h1) h0
  nlinarith only [hp,hm]

theorem softmax_deficit_quadratic {A : Type*} [Fintype A] [Nonempty A]
    (z w : A→ℝ) (e : ℝ) (h0:0≤e) (h1:e≤1) (h:∀ a,|z a-w a|≤e) :
    deficit (softmax z) (softmax w)≤(Real.exp 1)^2*e^2/2 := by
  have hb := softmax_deficit_bound z w e h0 h
  have he : 0≤Real.exp e-1 := by
    have hh : 1≤Real.exp e := by simpa using Real.exp_le_exp.mpr h0
    linarith
  have h2 := pow_le_pow_left₀ he (exp_sub_one_small e h0 h1) 2
  rw [mul_pow] at h2
  linarith

-- Exact finite paths as recursively typed products. Histories are append-only.
def Path (A : Type*) : ℕ→Type _
  | 0=>PUnit
  | n+1=>A×Path A n

noncomputable def pathFintype (A : Type*) [Fintype A] (n : ℕ) : Fintype (Path A n) := by
  induction n with
  | zero=>change Fintype PUnit; infer_instance
  | succ n ih=>
    letI : Fintype (Path A n) := ih
    change Fintype (A×Path A n)
    infer_instance
local instance {A : Type*} [Fintype A] (n : ℕ) : Fintype (Path A n) := pathFintype A n

def Kernel (A : Type*) := List A→A→ℝ
def NormalKernel {A : Type*} [Fintype A] (k : Kernel A) : Prop :=
  ∀ h,Normalized (k h)

def pathMass {A : Type*} (k : Kernel A) : (n : ℕ)→List A→Path A n→ℝ
  | 0,_,_=>1
  | n+1,h,x=>k h x.1*pathMass k n (h++[x.1]) x.2

theorem pathMass_normalized {A : Type*} [Fintype A] (k : Kernel A)
    (hk:NormalKernel k) (n : ℕ) (h : List A) :
    Normalized (pathMass k n h) := by
  induction n generalizing h with
  | zero =>
    constructor
    · intro a; exact zero_le_one
    · change (∑ _ : PUnit,(1:ℝ))=1
      simp
  | succ n ih =>
    constructor
    · intro x
      exact mul_nonneg ((hk h).1 x.1) ((ih (h++[x.1])).1 x.2)
    · change (∑ x : A×Path A n,k h x.1*pathMass k n (h++[x.1]) x.2)=1
      rw [Fintype.sum_prod_type]
      calc
        _ = ∑ a,k h a := by
          apply Finset.sum_congr rfl
          intro a _
          dsimp only
          rw [←Finset.mul_sum,(ih (h++[a])).2,mul_one]
        _ = 1 := (hk h).2

-- Proof helper: Path carries a second, otherwise free universe level, so the two
-- sides of pathAffinity_succ may live at different levels. First the same-level decomposition.
theorem pathAffinity_succ_level.{uA,vP} {A : Type uA} [Fintype A] (p q : Kernel A)
    (hp:NormalKernel p) (hq:NormalKernel q) (n : ℕ) (h : List A) :
    affinity (pathMass.{uA,vP} p (n+1) h) (pathMass.{uA,vP} q (n+1) h)=
      ∑ a,Real.sqrt (p h a)*Real.sqrt (q h a)*
        affinity (pathMass.{uA,vP} p n (h++[a])) (pathMass.{uA,vP} q n (h++[a])) := by
  change (∑ x : A×Path.{uA,vP} A n,
    Real.sqrt (p h x.1*pathMass.{uA,vP} p n (h++[x.1]) x.2)*
    Real.sqrt (q h x.1*pathMass.{uA,vP} q n (h++[x.1]) x.2))=_
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro a _
  unfold affinity
  dsimp only
  have hsum : ∀ y,Real.sqrt (p h a*pathMass.{uA,vP} p n (h++[a]) y)*
      Real.sqrt (q h a*pathMass.{uA,vP} q n (h++[a]) y)=
      Real.sqrt (p h a)*Real.sqrt (q h a)*
        (Real.sqrt (pathMass.{uA,vP} p n (h++[a]) y)*
          Real.sqrt (pathMass.{uA,vP} q n (h++[a]) y)) := by
    intro y
    rw [Real.sqrt_mul ((hp h).1 a),Real.sqrt_mul ((hq h).1 a)]
    ring
  calc (∑ y,Real.sqrt (p h a*pathMass.{uA,vP} p n (h++[a]) y)*
          Real.sqrt (q h a*pathMass.{uA,vP} q n (h++[a]) y))
      = ∑ y,Real.sqrt (p h a)*Real.sqrt (q h a)*
          (Real.sqrt (pathMass.{uA,vP} p n (h++[a]) y)*
            Real.sqrt (pathMass.{uA,vP} q n (h++[a]) y)) :=
        Finset.sum_congr rfl (fun y _=>hsum y)
    _ = Real.sqrt (p h a)*Real.sqrt (q h a)*
          ∑ y,Real.sqrt (pathMass.{uA,vP} p n (h++[a]) y)*
            Real.sqrt (pathMass.{uA,vP} q n (h++[a]) y) :=
        (Finset.mul_sum _ _ _).symm

-- Proof helper: the path affinity does not depend on the free universe level of Path.
theorem pathAffinity_level_eq.{uA,vP,wP} {A : Type uA} [Fintype A] (p q : Kernel A)
    (hp:NormalKernel p) (hq:NormalKernel q) (n : ℕ) (h : List A) :
    affinity (pathMass.{uA,vP} p n h) (pathMass.{uA,vP} q n h)=
      affinity (pathMass.{uA,wP} p n h) (pathMass.{uA,wP} q n h) := by
  induction n generalizing h with
  | zero =>
    change (∑ _ : PUnit,Real.sqrt 1*Real.sqrt 1)=(∑ _ : PUnit,Real.sqrt 1*Real.sqrt 1)
    simp
  | succ n ih =>
    rw [pathAffinity_succ_level.{uA,vP} p q hp hq n h,pathAffinity_succ_level.{uA,wP} p q hp hq n h]
    apply Finset.sum_congr rfl
    intro a _
    rw [ih (h++[a])]

theorem pathAffinity_succ {A : Type*} [Fintype A] (p q : Kernel A)
    (hp:NormalKernel p) (hq:NormalKernel q) (n : ℕ) (h : List A) :
    affinity (pathMass p (n+1) h) (pathMass q (n+1) h)=
      ∑ a,Real.sqrt (p h a)*Real.sqrt (q h a)*
        affinity (pathMass p n (h++[a])) (pathMass q n (h++[a])) := by
  rw [pathAffinity_succ_level p q hp hq n h]
  apply Finset.sum_congr rfl
  intro a _
  rw [pathAffinity_level_eq p q hp hq n (h++[a])]

-- A finite-horizon chain inequality, uniform in the common generated history.
-- e is an arbitrary nonnegative per-step upper bound on conditional deficit.
theorem path_deficit_bound {A : Type*} [Fintype A] (p q : Kernel A)
    (hp:NormalKernel p) (hq:NormalKernel q) (e : ℕ→ℝ)
    (he:∀ t,0≤e t)
    (hstep:∀ h,deficit (p h) (q h)≤e h.length)
    (n : ℕ) (h : List A) :
    deficit (pathMass p n h) (pathMass q n h)≤
      ∑ t∈Finset.range n,e (h.length+t) := by
  induction n generalizing h with
  | zero =>
    change 1-(∑ _ : PUnit,Real.sqrt 1*Real.sqrt 1)≤0
    simp
  | succ n ih =>
    let R := ∑ t∈Finset.range n,e (h.length+1+t)
    have hR : 0≤R := Finset.sum_nonneg (fun t _=>he _)
    have hchild : ∀ a,deficit (pathMass p n (h++[a]))
        (pathMass q n (h++[a]))≤R := by
      intro a
      simpa [R,List.length_append,Nat.add_assoc] using ih (h++[a])
    have hidentity :
        deficit (pathMass p (n+1) h) (pathMass q (n+1) h)=
        deficit (p h) (q h)+
          ∑ a,Real.sqrt (p h a)*Real.sqrt (q h a)*
            deficit (pathMass p n (h++[a])) (pathMass q n (h++[a])) := by
      unfold deficit
      rw [pathAffinity_succ p q hp hq]
      simp_rw [mul_sub,mul_one]
      rw [Finset.sum_sub_distrib]
      unfold affinity
      ring
    rw [hidentity]
    have hsum :
        (∑ a,Real.sqrt (p h a)*Real.sqrt (q h a)*
          deficit (pathMass p n (h++[a])) (pathMass q n (h++[a])))≤R := by
      calc
        _ ≤ ∑ a,Real.sqrt (p h a)*Real.sqrt (q h a)*R :=
          Finset.sum_le_sum (fun a _=>mul_le_mul_of_nonneg_left (hchild a) (by positivity))
        _ = affinity (p h) (q h)*R := by unfold affinity; rw [Finset.sum_mul]
        _ ≤ 1*R := mul_le_mul_of_nonneg_right (affinity_le_one _ _ (hp h) (hq h)) hR
        _ = R := one_mul _
    have heq : (∑ t∈Finset.range (n+1),e (h.length+t))=e h.length+R := by
      rw [Finset.sum_range_succ',add_zero]
      have hs : (∑ i∈Finset.range n,e (h.length+(i+1)))=R := by
        simp only [R]
        apply Finset.sum_congr rfl
        intro t _
        congr 1
        omega
      rw [hs]
      ring
    rw [heq]
    exact add_le_add (hstep h) hsum

def eventMass {A : Type*} [Fintype A] (p : A→ℝ) (E : Finset A) : ℝ :=
  ∑ a∈E,p a

-- Finite total variation bound via Hellinger affinity.
theorem event_difference_bound {A : Type*} [Fintype A] (p q : A→ℝ)
    (hp:Normalized p) (hq:Normalized q) (E : Finset A) :
    |eventMass p E-eventMass q E|≤Real.sqrt (2*deficit p q) := by
  let x : A→ℝ := fun a=>|Real.sqrt (p a)-Real.sqrt (q a)|
  let y : A→ℝ := fun a=>Real.sqrt (p a)+Real.sqrt (q a)
  let S := ∑ a,|p a-q a|
  have hx : ∑ a,x a^2=2*deficit p q := by
    simp only [x,sq_abs]
    exact twice_deficit p q hp hq
  have hy : ∑ a,y a^2≤4 := by
    have he : ∀ a,y a^2=p a+q a+2*(Real.sqrt (p a)*Real.sqrt (q a)) := by
      intro a
      dsimp [y]
      nlinarith [Real.sq_sqrt (hp.1 a),Real.sq_sqrt (hq.1 a)]
    simp_rw [he]
    rw [Finset.sum_add_distrib,Finset.sum_add_distrib,←Finset.mul_sum,hp.2,hq.2]
    change 1+1+2*affinity p q≤4
    linarith [affinity_le_one p q hp hq]
  have hxy : S=∑ a,x a*y a := by
    unfold S
    apply Finset.sum_congr rfl
    intro a _
    dsimp [x,y]
    have he : p a-q a=(Real.sqrt (p a)-Real.sqrt (q a))*
        (Real.sqrt (p a)+Real.sqrt (q a)) := by
      nlinarith [Real.sq_sqrt (hp.1 a),Real.sq_sqrt (hq.1 a)]
    rw [he,abs_mul,abs_of_nonneg (by positivity : 0≤Real.sqrt (p a)+Real.sqrt (q a))]
  have hcs : S^2≤(∑ a,x a^2)*(∑ a,y a^2) := by
    rw [hxy]
    exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ x y
  have hdef := deficit_nonneg p q hp hq
  have hS : S≤2*Real.sqrt (2*deficit p q) := by
    have h1 := mul_le_mul_of_nonneg_left hy (show 0≤∑ a,x a^2 from
      Finset.sum_nonneg (fun a _=>sq_nonneg _))
    rw [hx] at h1 hcs
    have h2 := Real.sq_sqrt (show 0≤2*deficit p q by linarith)
    have hs0 : 0≤S := Finset.sum_nonneg (fun a _=>abs_nonneg _)
    nlinarith [Real.sqrt_nonneg (2*deficit p q)]
  let d : ℝ := eventMass p E-eventMass q E
  let F := (Finset.univ : Finset A) \ E
  have hF : eventMass p F-eventMass q F= -d := by
    have h1 := Finset.sum_sdiff (f:=p) (Finset.subset_univ E)
    have h2 := Finset.sum_sdiff (f:=q) (Finset.subset_univ E)
    rw [hp.2] at h1
    rw [hq.2] at h2
    unfold d F eventMass
    linarith
  have hE : |d|≤∑ a∈E,|p a-q a| := by
    unfold d eventMass
    rw [←Finset.sum_sub_distrib]
    exact Finset.abs_sum_le_sum_abs _ _
  have hFc : |d|≤∑ a∈F,|p a-q a| := by
    have h := Finset.abs_sum_le_sum_abs (fun a=>p a-q a) F
    rw [Finset.sum_sub_distrib,show (∑ a∈F,p a)-(∑ a∈F,q a)= -d from hF,abs_neg] at h
    exact h
  have hpartition : (∑ a∈F,|p a-q a|)+(∑ a∈E,|p a-q a|)=S := by
    unfold F S
    exact Finset.sum_sdiff (Finset.subset_univ E)
  change |d|≤_
  linarith

theorem disjoint_success_bound {A : Type*} [Fintype A] (p q : A→ℝ)
    (hp:Normalized p) (hq:Normalized q) (E F : Finset A) (hd:Disjoint E F) :
    min (eventMass p E) (eventMass q F)≤
      (1+Real.sqrt (2*deficit p q))/2 := by
  have hE := abs_le.mp (event_difference_bound p q hp hq E)
  have hsum : eventMass q E+eventMass q F≤1 := by
    unfold eventMass
    rw [←Finset.sum_union hd,←hq.2]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun a _ _=>hq.1 a)
  have h1 := min_le_left (eventMass p E) (eventMass q F)
  have h2 := min_le_right (eventMass p E) (eventMass q F)
  linarith

theorem finite_trajectory_bound {A : Type*} [Fintype A] (p q : Kernel A)
    (hp:NormalKernel p) (hq:NormalKernel q) (e : ℕ→ℝ)
    (he:∀ t,0≤e t) (hstep:∀ h,deficit (p h) (q h)≤e h.length)
    (n : ℕ) (E F : Finset (Path A n)) (hd:Disjoint E F) :
    min (eventMass (pathMass p n []) E) (eventMass (pathMass q n []) F)≤
      (1+Real.sqrt (2*∑ t∈Finset.range n,e t))/2 := by
  have h := disjoint_success_bound _ _ (pathMass_normalized p hp n [])
    (pathMass_normalized q hq n []) E F hd
  have hh := path_deficit_bound p q hp hq e he hstep n []
  simp only [List.length_nil,zero_add] at hh
  have hs := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ)≤2))
  linarith

end
end LTIntRelease.Literature.ModernCausal.Stochastic
